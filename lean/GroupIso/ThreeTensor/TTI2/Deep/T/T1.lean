import GroupIso.ThreeTensor.TTI2.Deep.T.Inst2
import GroupIso.ThreeTensor.TTI2.Deep.T.Step
import GroupIso.ThreeTensor.TTI2.Deep.G4.Orbit
import GroupIso.GroupIsoSec.ModuleTransport.SocleLists

/-!
# Step T1: matching a high-rank contraction

Step T1 of Algorithm `tensor:algorithm` (`tensor:T1`) and `tensor:ordinary-contraction`
(`tensor:T1-proof`), on an ordinary comparison `C(gH; A; Z, ρ; Z; 0; T, T')` with nonzero
tensors, for the argument `A₁ = V₁^*` (the module `0` of the call):

* for each `F ∈ {T, T'}`, test whether `rank C_v(F) ≥ dim A₁ / 64` for some `v ∈ A₁` (the marks are
  all `p^{dim A₁}` vectors of `A₁`, listed when `p^{dim A₁}` is within the budget);
* if this holds for exactly one tensor, return emptiness; if for neither, go to Step T4
  (`t1With` returns `none`: every contraction of either tensor has rank below `dim A₁/64`);
* otherwise take the first mark `v` passing for `T`; for every candidate image `w ∈ A₁` compute,
  by `transport:degree-two-evaluation`, the `h ∈ H` with `h v = w` and `C_w(ρ_h(T)) = C_w(T')`
  (`evalInst2`; by covariance, `h·(v, C_v(T)) = (w, C_w(T'))`); the nonempty answers `u_w K` have
  the common group `K = Stab_H(v, C_v(T)) ≤ H_v`, and they cover the transporter. The remaining
  candidates lie in the cosets `u_w K`, in each of which the whole tensor equation is retained by
  `(tensor:restricted-call)` (`CoreOK`, `TTI2/Deep/T/Step.lean`).

The paper enumerates the orbit `H·v` with representatives `r` and compares the contractions under
`H_v`; one degree-2 comparison of the pair `(v, C_v(T))` with `(w, C_w(T'))` per candidate image
gives the same cosets `r u K` (an equivalent arrangement; at most `p^{dim A₁}` candidates, as in
`tensor:T1`, `tensor:ordinary-contraction`). The test of Step T0 (the types of `A₂` and `A₃^*` differ) only selects
Step T1 for the cost argument (`tensor:g7-offdiagonal-progress`); the correctness
and the progress below do not use it.

* `t1With alg2 f`: the step, for an algorithm `alg2` of `transport:degree-two-evaluation`.
* `t1_spec`: on an ordinary comparison satisfying the invariant whose argument `A₁` is nonzero and
  has no nonzero `H`-fixed vector (`NoFixed`, true for an irreducible `V₁` of dimension at least
  `2`, `noFixed_of_irred`), and whose action on `A₁` is determined by the action on the original
  spaces (`ArgFactor`, automatic for a call listing only its arguments, `argFactor_of_three`), an
  outcome of `t1With` is correct (`CoreOK`: emptiness is the transporter; the cosets cover it,
  with generators in `H`, at most `L²` of them, and `|K| ≤ |H|/2` on the original spaces), and if
  there is none, every contraction of both tensors has rank below `dim A₁/64` (the hypothesis of
  Step T4).
-/

namespace GroupIso.W11DeepT

open Matrix
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL instM compress compress_spec
  permsOK_of_forall₂ closure_eq_genGroup)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT rootShape callOK_valid tr_subsetT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (imgCard origCard origRep)
open GroupIso.W4Deep (castL D_root L_root parOK_of_tinv)
open GroupIso.W5Deep (sgT sgT_ok)
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_complete)

/-! ### The actions on `A₁` and on `V₂ ⊗ V₃` -/

section Act

variable {G : Type*} [Group G] {K : Type*} [CommRing K] {d : ℕ → ℕ}
  (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) K)

/-- The action on `A₁ = V₁^*`: `a ↦ (ρ₀(h)^{-1})^T a`. -/
noncomputable def actA (h : G) (a : Fin (d 0) → K) : Fin (d 0) → K := (ρ 0 h)⁻¹ᵀ *ᵥ a

/-- The action on `V₂ ⊗ V₃` (as `d₁ × d₂` matrices): `C ↦ ρ₁(h) C ρ₂(h)^T`. -/
def actC (h : G) (C : Matrix (Fin (d 1)) (Fin (d 2)) K) : Matrix (Fin (d 1)) (Fin (d 2)) K :=
  ρ 1 h * C * (ρ 2 h)ᵀ

theorem inv_rho (i : ℕ) (g : G) : (ρ i g)⁻¹ = ρ i g⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])

theorem actA_eq (h : G) (a : Fin (d 0) → K) : actA ρ h a = (ρ 0 h⁻¹)ᵀ *ᵥ a := by
  rw [actA, inv_rho]

theorem actA_mul (g h : G) (a : Fin (d 0) → K) : actA ρ (g * h) a = actA ρ g (actA ρ h a) := by
  rw [actA_eq, actA_eq, actA_eq, mulVec_mulVec, ← transpose_mul, ← map_mul, _root_.mul_inv_rev]

theorem actA_one (a : Fin (d 0) → K) : actA ρ 1 a = a := by
  rw [actA_eq, inv_one, map_one, transpose_one, one_mulVec]

theorem actA_inj (g : G) {a b : Fin (d 0) → K} (h : actA ρ g a = actA ρ g b) : a = b := by
  have := congrArg (actA ρ g⁻¹) h
  rwa [← actA_mul, ← actA_mul, inv_mul_cancel, actA_one, actA_one] at this

theorem actC_mul (g h : G) (C : Matrix (Fin (d 1)) (Fin (d 2)) K) :
    actC ρ (g * h) C = actC ρ g (actC ρ h C) := by
  simp only [actC, map_mul, transpose_mul, Matrix.mul_assoc]

theorem actC_one (C : Matrix (Fin (d 1)) (Fin (d 2)) K) : actC ρ 1 C = C := by
  simp [actC]

theorem actC_inj (g : G) {C C' : Matrix (Fin (d 1)) (Fin (d 2)) K}
    (h : actC ρ g C = actC ρ g C') : C = C' := by
  have := congrArg (actC ρ g⁻¹) h
  rwa [← actC_mul, ← actC_mul, inv_mul_cancel, actC_one, actC_one] at this

/-- **The candidates of a coset have the stabilizer of the source as group**: if `u` maps
`(a, C)` to `(a', C')`, then `u h` does exactly when `h` fixes `(a, C)`. -/
theorem coset_iff {u : G} {a a' : Fin (d 0) → K} {C C' : Matrix (Fin (d 1)) (Fin (d 2)) K}
    (ha : actA ρ u a = a') (hC : actC ρ u C = C') (h : G) :
    (actA ρ (u * h) a = a' ∧ actC ρ (u * h) C = C') ↔ (actA ρ h a = a ∧ actC ρ h C = C) := by
  rw [actA_mul, actC_mul, ← ha, ← hC]
  exact ⟨fun ⟨h1, h2⟩ => ⟨actA_inj ρ u h1, actC_inj ρ u h2⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1],
    by rw [h2]⟩⟩

end Act

/-! ### Hypotheses on the argument `A₁` -/

/-- **`A₁ = V₁^*` has no nonzero `H`-fixed vector.** -/
def NoFixed (f : CallSt) : Prop :=
  ∀ ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)),
    f.1.RepOK (decFp (pOf f)) ρ → ∀ a : Fin (f.1.d 0) → ZMod (pOf f),
      (∀ h, actA ρ h a = a) → a = 0

/-- **The action on `A₁` is determined by the action on the original spaces** (`tensor:state`: the group is a matrix group on the original spaces, and the arguments are subquotients
of them). -/
def ArgFactor (R : TRoot) (f : CallSt) : Prop :=
  ∀ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ → ∀ σ τ : grp f R.m,
    origRep R f σ = origRep R f τ → ρ 0 σ = ρ 0 τ

/-! ### The algorithm -/

/-- The marks: all vectors of `A₁` (when `p^{dim A₁}` is within the budget). -/
def marks (I : QTMTInst) : List FVec := allVecs I.field.p (I.d 0) I.budget

/-- **The rank test of Step T1** for the listed tensor `T` at the mark `v` (`tensor:T1`):
`rank C_v(T) ≥ dim A₁ / 64`. -/
noncomputable def rkB (I : QTMTInst) (T v : FVec) : Bool :=
  decide (I.d 0 ≤ 64 * FpLA.rank I.field.p (I.d 1) (I.d 2) (cM I.field.p (I.d 0) (I.d 1) (I.d 2) v T))

/-- The first mark passing the rank test for `T`. -/
noncomputable def firstMark (I : QTMTInst) (T : FVec) : Option FVec := (marks I).find? (rkB I T)

/-- The nonempty answers of the degree-2 comparisons, one per candidate image `w`. -/
noncomputable def ansT1 (alg2 : EvalQTMTInst → TransOut) (I : QTMTInst) (v : FVec) :
    List (List ℕ × List (List ℕ)) :=
  (marks I).filterMap fun w => alg2 (evalInst2 I v w)

/-- **The cosets of Step T1**: the witnesses of the nonempty answers, with a succinct generating set
of the common group `K`. -/
noncomputable def cosT1 (alg2 : EvalQTMTInst → TransOut) (I : QTMTInst) (v : FVec) : TCore :=
  (none, (ansT1 alg2 I v).map Prod.fst, compress sgT I.m ((ansT1 alg2 I v).headD ([], [])).2)

/-- **Step T1** (`tensor:T1`): `none` if no tensor passes the rank test (continue at Step
T4), emptiness if exactly one does, otherwise the cosets of `cosT1` for the first mark of `T`. -/
noncomputable def t1With (alg2 : EvalQTMTInst → TransOut) (f : CallSt) : Option TCore :=
  (firstMark f.1 f.1.x).elim
    ((firstMark f.1 f.1.y).elim none fun _ => some (some none, [], []))
    fun v => (firstMark f.1 f.1.y).elim (some (some none, [], [])) fun _ => some (cosT1 alg2 f.1 v)

/-! ### Correctness -/

section Spec

variable {p : ℕ} [Fact p.Prime]

theorem rkB_iff {I : QTMTInst} (hp : I.field.p = p) (T v : FVec) :
    rkB I T v = true ↔ I.d 0 ≤ 64 * (contr I.d (decVec (decFp p) (I.d 0) v)
      (decVec (decFp p) (shapeDim I.d rootShape) T)).rank := by
  subst hp
  rw [rkB, decide_eq_true_iff, FpLA.rank_eq, decMat_cM]

end Spec

section Rank

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {d : ℕ → ℕ}
  (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) (ZMod p))

theorem isUnit_det_rho (i : ℕ) (g : G) : IsUnit (ρ i g).det :=
  Matrix.isUnit_det_of_right_inverse (B := ρ i g⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])

theorem rank_actC (g : G) (C : Matrix (Fin (d 1)) (Fin (d 2)) (ZMod p)) :
    (actC ρ g C).rank = C.rank := by
  rw [actC, Matrix.rank_mul_eq_left_of_isUnit_det, Matrix.rank_mul_eq_right_of_isUnit_det]
  · exact isUnit_det_rho ρ 1 g
  · rw [Matrix.det_transpose]; exact isUnit_det_rho ρ 2 g

/-- **Covariance at a transporter element** (`tensor:ordinary-contraction`): if `h` maps `T` to `T'`, it
maps `C_a(T)` to `C_{h a}(T')`. -/
theorem contr_actA {T T' : Fin (shapeDim d rootShape) → ZMod p} (g : G)
    (hT : shapeMat p d (fun i => ρ i g) rootShape *ᵥ T = T') (a : Fin (d 0) → ZMod p) :
    contr d (actA ρ g a) T' = actC ρ g (contr d a T) := by
  rw [← hT, actA]
  exact contr_cov p d (fun i => ρ i g) (by rw [inv_rho, ← map_mul, inv_mul_cancel, map_one]) a T

end Rank

section Spec2

variable {p : ℕ} [Fact p.Prime]

/-- The rank test passes for some mark exactly when some contraction has rank at least
`dim A₁/64`. -/
theorem firstMark_isSome {I : QTMTInst} (hp : I.field.p = p) (hb : p ^ I.d 0 ≤ I.budget)
    (T : FVec) : (firstMark I T).isSome ↔ ∃ a : Fin (I.d 0) → ZMod p,
      I.d 0 ≤ 64 * (contr I.d a (decVec (decFp p) (shapeDim I.d rootShape) T)).rank := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
    exact ⟨_, (rkB_iff hp T v).1 (List.find?_some hv)⟩
  · rintro ⟨a, ha⟩
    obtain ⟨w, hw, rfl⟩ := allVecs_complete hb a
    rw [← hp] at hw
    cases e : firstMark I T with
    | some _ => rfl
    | none =>
      exact absurd ((rkB_iff hp T w).2 ha) (List.find?_eq_none.1 e w hw)

end Spec2

/-! ### The transporter of an ordinary comparison in the coordinates of `V₁ ⊗ V₂ ⊗ V₃` -/

theorem castL_decVec {p : ℕ} [Fact p.Prime] {J : QTMTInst} (hs : J.shape = rootShape) (v : FVec) :
    castL (p := p) (D_root hs) (decVec (decFp p) J.D v) =
      decVec (decFp p) (shapeDim J.d rootShape) v := by
  funext i; rfl

/-- **The transporter of an ordinary comparison** in the coordinates of `V₁ ⊗ V₂ ⊗ V₃`. -/
theorem trans_root {f : CallSt} [Fact (pOf f).Prime] (hv : f.1.ValidOver (decFp (pOf f)) 3)
    (hs : f.1.shape = rootShape)
    (hP0 : f.1.P = []) (ho : Ordinary f)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) (σ : Equiv.Perm (Fin f.1.m)) :
    σ ∈ tr f f.1.m ↔ ∃ h : f.1.H, h.1 = σ ∧
      shapeMat (pOf f) f.1.d (fun i => ρ i h) rootShape *ᵥ
          decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x =
        decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.y := by
  have hp : f.1.field.p = pOf f := rfl
  rw [trans_ordinary hv hP0 ho hρ]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  rw [← castL_decVec hs, ← castL_decVec hs, ← L_root hp hs]
  exact (GroupIso.W4Deep.castL_injective (D_root hs)).eq_iff.symm

/-! ### The cosets of Step T1 -/

/-- **The cosets of Step T1 are a correct outcome** (`tensor:T1`, `tensor:ordinary-contraction`). -/
theorem cosT1_ok (C : ℕ) {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C → J.base.SpecFp (alg2 J))
    {R : TRoot} {f : CallSt} (hf : TInv R f) (hord : Ordinary f) (hd0 : 0 < f.1.d 0)
    (hnf : NoFixed f) (hfac : ArgFactor R f) {v : FVec} (hvr : rkB f.1 f.1.x v = true) :
    CoreOK R f (cosT1 alg2 f.1 v) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv : f.1.ValidOver (decFp (pOf f)) 3 := hf.ok.1.2.2
  have hm : f.1.m = R.m := hf.ok.2
  have hs3 : 3 ≤ f.1.dims.length := by rcases hf.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hb : pOf f ^ f.1.d 0 ≤ f.1.budget := GroupIso.W4Deep.pd_le_budget hf (by norm_num)
  have hmL : R.m ≤ R.L := hf.m_le
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm hmL
  subst hm
  obtain ⟨ρ, hρ⟩ := hv.rep
  set dv := decVec (decFp (pOf f)) (f.1.d 0) v with hdv
  set dT := decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x with hdT
  set dT' := decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.y with hdT'
  set Cv := contr f.1.d dv dT with hCv
  -- the stabilizer of the source `(v, C_v(T))`
  set S : Set (Equiv.Perm (Fin f.1.m)) :=
    {σ | ∃ h : f.1.H, h.1 = σ ∧ actA ρ h dv = dv ∧ actC ρ h Cv = Cv} with hS
  -- the transporters of the degree-2 comparisons
  set Tw : FVec → Set (Equiv.Perm (Fin f.1.m)) := fun w =>
    {σ | ∃ h : f.1.H, h.1 = σ ∧ actA ρ h dv = decVec (decFp (pOf f)) (f.1.d 0) w ∧
      actC ρ h Cv = contr f.1.d (decVec (decFp (pOf f)) (f.1.d 0) w) dT'} with hTw
  have hspec : ∀ w, TransOutSpec f.1.H (Tw w) (alg2 (evalInst2 f.1 v w)) := by
    intro w
    have hval := valid2 hf.ok.1 hs3 v w 0 0 C
    obtain ⟨ch, hch⟩ := hval.base.2.2.cocycle ρ hρ
    have h1 := halg _ hval ρ hρ ch hch
    have h2 : Tw w = (evalInst2 f.1 v w).base.Trans
        (decFp (evalInst2 f.1 v w).base.field.p) ρ ch := by
      ext σ; exact (trans2_iff rfl v w hch σ).symm
    rw [h2]; exact h1
  -- the group of a nonempty answer is the stabilizer of the source
  have hgrp : ∀ w u gs, alg2 (evalInst2 f.1 v w) = some (u, gs) →
      (∃ u', PermRep f.1.m u u' ∧ u' ∈ f.1.H) ∧
      ∃ gs' : List (Equiv.Perm (Fin f.1.m)), List.Forall₂ (PermRep f.1.m) gs gs' ∧
        (∀ g ∈ gs', g ∈ f.1.H) ∧ ∀ h, h ∈ Subgroup.closure {g | g ∈ gs'} ↔ h ∈ f.1.H ∧ h ∈ S := by
    intro w u gs he
    have hsp := hspec w
    rw [he] at hsp
    obtain ⟨u', hu', huH, ⟨h0, rfl, ha0, hc0⟩, gs', hgs', hgsH, hcl⟩ := hsp
    refine ⟨⟨_, hu', huH⟩, gs', hgs', hgsH, fun h => ?_⟩
    rw [hcl h]
    constructor
    · rintro ⟨hH, h1, rfl', h2, h3⟩
      refine ⟨hH, ⟨h, hH⟩, rfl, ?_⟩
      have e : h1 = h0 * ⟨h, hH⟩ := Subtype.ext rfl'
      subst e
      exact (coset_iff ρ ha0 hc0 _).1 ⟨h2, h3⟩
    · rintro ⟨hH, h1, rfl', h2, h3⟩
      refine ⟨hH, h0 * ⟨h, hH⟩, rfl, ?_⟩
      have e : h1 = ⟨h, hH⟩ := Subtype.ext rfl'
      subst e
      exact (coset_iff ρ ha0 hc0 _).2 ⟨h2, h3⟩
  -- the generators of `K`
  have hmemA : ∀ x ∈ ansT1 alg2 f.1 v, ∃ w, alg2 (evalInst2 f.1 v w) = some x := fun x hx => by
    obtain ⟨w, -, hw⟩ := List.mem_filterMap.1 hx
    exact ⟨w, hw⟩
  have hgs0 : PermsOK f.1.m ((ansT1 alg2 f.1 v).headD ([], [])).2 ∧
      (∀ l ∈ ((ansT1 alg2 f.1 v).headD ([], [])).2, ∀ σ, PermRep f.1.m l σ → σ ∈ f.1.H) ∧
      ∀ σ ∈ genGroup f.1.m ((ansT1 alg2 f.1 v).headD ([], [])).2, σ ∈ S := by
    rcases hAe : ansT1 alg2 f.1 v with _ | ⟨⟨u, gs⟩, A'⟩
    · simp only [List.headD_nil]
      refine ⟨fun l hl => by simp at hl, fun l hl => by simp at hl, fun σ hσ => ?_⟩
      have : σ = 1 := by
        have : genGroup f.1.m ([] : List (List ℕ)) = ⊥ := by simp [genGroup]
        rw [this] at hσ; exact hσ
      subst this
      exact ⟨1, rfl, actA_one ρ _, actC_one ρ _⟩
    · simp only [List.headD_cons]
      obtain ⟨w, hw⟩ := hmemA (u, gs) (by rw [hAe]; exact List.mem_cons_self)
      obtain ⟨-, gs', hgs', hgsH, hcl⟩ := hgrp w u gs hw
      refine ⟨permsOK_of_forall₂ hgs', fun l hl σ hσ => ?_, fun σ hσ => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
        have := List.Forall₂.get hgs' hi (hgs'.length_eq ▸ hi)
        exact hgsH _ (List.getElem_mem _) |> fun h => (hσ.unique this) ▸ h
      · rw [← closure_eq_genGroup hgs'] at hσ
        exact ((hcl σ).1 hσ).2
  obtain ⟨hcm, hcg, hcl⟩ := compress_spec sgT_ok hgs0.1
  -- the head answer generates the stabilizer
  have hhead : (ansT1 alg2 f.1 v) ≠ [] → ∀ σ, σ ∈ f.1.H → σ ∈ S →
      σ ∈ genGroup f.1.m ((ansT1 alg2 f.1 v).headD ([], [])).2 := by
    intro hne σ hσH hσS
    rcases hAe : ansT1 alg2 f.1 v with _ | ⟨⟨u, gs⟩, A'⟩
    · exact absurd hAe hne
    · simp only [List.headD_cons]
      obtain ⟨w, hw⟩ := hmemA (u, gs) (by rw [hAe]; exact List.mem_cons_self)
      obtain ⟨-, gs', hgs', -, hcl'⟩ := hgrp w u gs hw
      rw [← closure_eq_genGroup hgs']
      exact (hcl' σ).2 ⟨hσH, hσS⟩
  refine ⟨fun a ha => by simp [cosT1] at ha, fun _ => ?_, fun _ => ?_⟩
  · refine ⟨fun u hu => ?_, fun l hl => hgs0.1 l (hcm l hl),
      fun l hl σ hσ => hgs0.2.1 l (hcm l hl) σ hσ, le_trans hcl (Nat.mul_le_mul hmL hmL),
      fun g hg => ?_⟩
    · simp only [cosT1, List.mem_map] at hu
      obtain ⟨⟨u', gs⟩, hx, rfl⟩ := hu
      obtain ⟨w, hw⟩ := hmemA _ hx
      exact (hgrp w _ _ hw).1
    · obtain ⟨h0, rfl, hT⟩ := (trans_root hv hf.shape hf.P_nil hord hρ g).1 hg
      obtain ⟨w, hwm, hwd⟩ := allVecs_complete hb (actA ρ h0 dv)
      have hgT : h0.1 ∈ Tw w := ⟨h0, rfl, hwd.symm, by rw [hwd]; exact (contr_actA ρ h0 hT dv).symm⟩
      have hsp := hspec w
      rcases he : alg2 (evalInst2 f.1 v w) with _ | ⟨u, gs⟩
      · rw [he] at hsp
        exact absurd hgT (hsp _ h0.2)
      · have hmem : (u, gs) ∈ ansT1 alg2 f.1 v := List.mem_filterMap.2 ⟨w, hwm, he⟩
        rw [he] at hsp
        obtain ⟨u', hu', -, ⟨h1, rfl, ha1, hc1⟩, -⟩ := hsp
        refine ⟨u, List.mem_map.2 ⟨(u, gs), hmem, rfl⟩, h1.1, hu', ?_⟩
        rw [show cosT1 alg2 f.1 v = (none, (ansT1 alg2 f.1 v).map Prod.fst,
          compress sgT f.1.m ((ansT1 alg2 f.1 v).headD ([], [])).2) from rfl]
        dsimp only
        rw [hcg]
        refine hhead (List.ne_nil_of_mem hmem) _ (f.1.H.mul_mem (f.1.H.inv_mem h1.2) h0.2) ?_
        refine ⟨h1⁻¹ * h0, rfl, ?_⟩
        have hh : h1 * (h1⁻¹ * h0) = h0 := by group
        have := (coset_iff ρ ha1 hc1 (h1⁻¹ * h0)).1 (by rw [hh]; exact ⟨hwd.symm,
          by rw [hwd]; exact (contr_actA ρ h0 hT dv).symm⟩)
        exact this
  · -- the half order
    have hdv : dv ≠ 0 := by
      intro h0
      have hr := (rkB_iff rfl f.1.x v).1 hvr
      rw [← hdv, h0, contr_zero_left, Matrix.rank_zero] at hr
      omega
    obtain ⟨σ, hσ⟩ : ∃ σ : f.1.H, actA ρ σ dv ≠ dv :=
      not_forall.1 fun hc => hdv (hnf ρ hρ dv hc)
    refine two_mul_imgCard_le hf.ok _ ⟨σ, fun τ hτ he => ?_⟩
    have hτS : τ.1 ∈ S := hgs0.2.2 _ (by rw [← hcg]; exact hτ)
    obtain ⟨τ', hτ', hτa, -⟩ := hτS
    have e1 : τ' = τ := Subtype.ext hτ'
    subst e1
    have e2 := hfac ρ hρ τ' σ he
    apply hσ
    calc actA ρ σ dv = actA ρ τ' dv := congrArg (fun M => M⁻¹ᵀ *ᵥ dv) e2.symm
      _ = dv := hτa

/-! ### The rank test -/

/-- **The rank test is invariant** (`tensor:ordinary-contraction`): if the transporter is nonempty, the rank test
passes for `T` exactly when it passes for `T'`. -/
theorem pass_iff_of_tr {R : TRoot} {f : CallSt} (hf : TInv R f) (hord : Ordinary f)
    {g : Equiv.Perm (Fin R.m)} (hg : g ∈ tr f R.m) :
    (firstMark f.1 f.1.x).isSome ↔ (firstMark f.1 f.1.y).isSome := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv : f.1.ValidOver (decFp (pOf f)) 3 := hf.ok.1.2.2
  have hm : f.1.m = R.m := hf.ok.2
  have hb : pOf f ^ f.1.d 0 ≤ f.1.budget := GroupIso.W4Deep.pd_le_budget hf (by norm_num)
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm hg
  subst hm
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨h0, -, hT⟩ := (trans_root hv hf.shape hf.P_nil hord hρ g).1 hg
  rw [firstMark_isSome rfl hb, firstMark_isSome rfl hb]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨actA ρ h0 a, ?_⟩
    rw [contr_actA ρ h0 hT, rank_actC]
    exact ha
  · rintro ⟨a', ha'⟩
    refine ⟨actA ρ h0⁻¹ a', ?_⟩
    have e : actA ρ h0 (actA ρ h0⁻¹ a') = a' := by
      rw [← actA_mul, mul_inv_cancel, actA_one]
    rw [← rank_actC ρ h0, ← contr_actA ρ h0 hT, e]
    exact ha'

/-- **Step T1 is correct** (`tensor:T1`, `tensor:ordinary-contraction`, `tensor:T1-proof`): on an
ordinary comparison satisfying the invariant, with `A₁ ≠ 0` without nonzero `H`-fixed vectors and
with the action on `A₁` determined by the action on the original spaces, every outcome of `t1With`
is correct (emptiness, or candidate cosets of a group of at most half the order covering the
transporter), and if `t1With` returns `none`, every contraction of both tensors has rank below
`dim A₁ / 64` (the hypothesis of Step T4, `tensor:T1`, `tensor:ordinary-contraction`). The algorithm `alg2` is
any algorithm of `transport:degree-two-evaluation` for `r = 2`, `κ = β = 0` and some threshold
constant `C` (`Deg2.transport_degree_two_evaluation`). -/
theorem t1_spec (C : ℕ) {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C → J.base.SpecFp (alg2 J))
    {R : TRoot} {f : CallSt} (hf : TInv R f) (hord : Ordinary f) (hd0 : 0 < f.1.d 0)
    (hnf : NoFixed f) (hfac : ArgFactor R f) :
    (∀ o, t1With alg2 f = some o → CoreOK R f o) ∧
    (t1With alg2 f = none → ∀ a : Fin (f.1.d 0) → ZMod (pOf f),
      64 * (contr f.1.d a (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x)).rank <
        f.1.d 0 ∧
      64 * (contr f.1.d a (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.y)).rank <
        f.1.d 0) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hb : pOf f ^ f.1.d 0 ≤ f.1.budget := GroupIso.W4Deep.pd_le_budget hf (by norm_num)
  have hX := firstMark_isSome (p := pOf f) rfl hb f.1.x
  have hY := firstMark_isSome (p := pOf f) rfl hb f.1.y
  -- emptiness when exactly one tensor passes
  have hempty : (firstMark f.1 f.1.x).isSome ≠ (firstMark f.1 f.1.y).isSome →
      CoreOK R f (some none, [], []) := by
    intro hne
    refine ⟨fun a ha => ?_, fun h => by simp at h, fun h => by simp at h⟩
    simp only [Option.some.injEq] at ha
    subst ha
    refine ⟨fun g _ hg => hne (Bool.eq_iff_iff.2 (pass_iff_of_tr hf hord hg)), fun w gs h => by
      simp at h⟩
  unfold t1With
  rcases ex : firstMark f.1 f.1.x with _ | v <;> rcases ey : firstMark f.1 f.1.y with _ | v'
  · refine ⟨fun o h => by simp at h, fun _ a => ?_⟩
    rw [ex, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists] at hX
    rw [ey, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists] at hY
    exact ⟨Nat.lt_of_not_le (hX a), Nat.lt_of_not_le (hY a)⟩
  · refine ⟨fun o h => ?_, fun h => by simp at h⟩
    simp only [Option.elim, Option.some.injEq] at h
    subst h
    exact hempty (by rw [ex, ey]; simp)
  · refine ⟨fun o h => ?_, fun h => by simp at h⟩
    simp only [Option.elim, Option.some.injEq] at h
    subst h
    exact hempty (by rw [ex, ey]; simp)
  · refine ⟨fun o h => ?_, fun h => by simp at h⟩
    simp only [Option.elim, Option.some.injEq] at h
    subst h
    exact cosT1_ok C halg hf hord hd0 hnf hfac (List.find?_some ex)

/-! ### The hypotheses on `A₁` -/

/-- **For a call listing only its arguments**, the original spaces are the arguments, so the
action on `A₁` is determined by the action on the original spaces. -/
theorem argFactor_of_three {R : TRoot} {f : CallSt} (hf : CallOK R f)
    (h3 : f.1.dims.length = 3) : ArgFactor R f := by
  have : Fact (pOf f).Prime := ⟨hf.1.1⟩
  intro ρ hρ σ τ he
  have hρ' : ∃ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ := ⟨ρ, hρ⟩
  have h0 := congrFun he ⟨0, by norm_num⟩
  rw [GroupIso.ThreeTensor.W3Deep.origRep_apply hρ',
    GroupIso.ThreeTensor.W3Deep.origRep_apply hρ'] at h0
  have hidx : origIdx f 0 = 0 := by simp [origIdx, h3]
  have e := GroupIso.Deg2.Alg.rep_unique (Classical.choose_spec hρ') hρ
  have key : ∀ j, j = 0 → (Classical.choose hρ') j σ = (Classical.choose hρ') j τ →
      ρ 0 σ = ρ 0 τ := by
    intro j hj h; subst hj; rw [e] at h; exact h
  exact key _ hidx h0

/-- **An irreducible `V₁` of dimension at least `2` gives no nonzero fixed vector of `A₁ = V₁^*`**:
a fixed vector `a ≠ 0` would make the hyperplane `ker a` of `V₁` invariant. -/
theorem noFixed_of_irred {f : CallSt} [Fact (pOf f).Prime] (hirr : IrredArg f 0)
    (hd : 2 ≤ f.1.d 0) : NoFixed f := by
  intro ρ hρ a ha
  by_contra hne
  set φ : (Fin (f.1.d 0) → ZMod (pOf f)) →ₗ[ZMod (pOf f)] (Fin 1 → ZMod (pOf f)) :=
    Matrix.toLin' (Matrix.of fun (_ : Fin 1) j => a j) with hφ
  have hmem : ∀ x, x ∈ LinearMap.ker φ ↔ a ⬝ᵥ x = 0 := by
    intro x
    rw [LinearMap.mem_ker, hφ, Matrix.toLin'_apply]
    constructor
    · intro h; have := congrFun h 0; simpa [Matrix.mulVec, dotProduct] using this
    · intro h; funext i; simpa [Matrix.mulVec, dotProduct] using h
  have hfix : ∀ h : f.1.H, (ρ 0 h)ᵀ *ᵥ a = a := by
    intro h
    have := ha h⁻¹
    rwa [actA, inv_rho, inv_inv] at this
  have hinv : ∀ h : f.1.H, (LinearMap.ker φ).map (Matrix.toLin' (ρ 0 h)) ≤ LinearMap.ker φ := by
    intro h
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, hmem] at hx
    rw [hmem, Matrix.toLin'_apply, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hfix, hx]
  rcases hirr ρ hρ (LinearMap.ker φ) hinv with hbot | htop
  · -- the kernel has dimension at least `dim V₁ - 1 ≥ 1`
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    have hle : Module.finrank (ZMod (pOf f)) (LinearMap.range φ) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range φ)
      simpa using this
    rw [hbot, finrank_bot, Module.finrank_fin_fun] at hr
    omega
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have : Pi.single j 1 ∈ LinearMap.ker φ := by rw [htop]; trivial
    rw [hmem] at this
    simp only [dotProduct_single, mul_one] at this
    exact hj this

end GroupIso.W11DeepT
