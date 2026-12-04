import GroupIso.ThreeTensor.TTI2.Deep.T.T23Defs
import GroupIso.ThreeTensor.TTI2.Deep.T.T23Cos
import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.Glue
import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.Cands
import GroupIso.ThreeTensor.TTI2.Deep.W17FMaps.Sys

/-!
# Step T3: the kernel of the field-value map

Step T3 of Algorithm `tensor:algorithm` (`tensor:T3`) and
`tensor:ordinary-kernel-reduction` (`tensor:T3-proof`), with the kernel `W = ker λ_T` of the
field-value map read off the ranks of the contractions: by `(tensor:T3-zero-rank)` (`tensor:ordinary-field-maps`), `λ_T(v) = 0` exactly when `rank C_v(T) ≤ f r ≤ dim A₂ / 32`, and otherwise
`O(v)` is invertible on `U_v` of `𝔽`-dimension at least `a - r > a / 32`, so
`W = {v ∈ A₁ : 32 rank C_v(T) ≤ dim A₂}`. This set is defined and computed from the ranks alone,
and its covariance under a tensor solution is the covariance of the ranks (`tensor:ordinary-contraction`);
the field-value maps are needed only for Step T3(b) (`t3_field_maps`).

`t3With t3b`:

* **Step T3(c)** (`tensor:T3`): if `W = A₁`, reject unless also `W' = A₁` (a solution maps
  `W` onto `W'`), and otherwise continue at Step T4 (`none`): every contraction of either tensor
  has rank at most `dim A₂ / 32`;
* **Step T3(a)** (`tensor:T3`): if `0 < ⟨W⟩ < A₁`, match `⟨W⟩` to `⟨W'⟩` by
  `transport:frames` (through the orthogonal complements in `V₁`, `W12T.subTr` in the module `0`):
  one coset of the stabilizer, a proper subgroup since `A₁` is irreducible (`W12T.coreOf_ok`);
* **Step T3(b)** (`tensor:T3`): otherwise the complete answer of `t3b`
  (`t3b_step`).

* `t3_field_maps`: the field-value maps `λ_T, λ_{T'} : A₁ → 𝕂` of
  `tensor:ordinary-field-maps` (`tensor:T3-proof`), with `(tensor:T3-zero-rank)` and
  `(tensor:T3-covariance)`, the field `𝕂` represented by matrices over `F_p`; proved
  (`TTI2/Deep/W17FMaps/`) using `W17FMaps.field_sys_alg` (the
  construction of the compatible embeddings of `tensor:compatible-field-quotients`).
* `t3b_cands`: the candidate actions on `A₁` of the tensor solutions in the case `W = 0`, one
  for each map `ψ : z ↦ κ z^{p^j}` (`tensor:T3`; `W16T3b.candsOf`).
* `t3b_step`: Step T3(b), proved from `t3b_cands` by one degree-2 comparison per candidate and
  `(transport:union)` (`W16T3b.t3bOf`).
* `t3With_ok`: `t3With t3b` meets the specification of `t3_step` when `t3b` meets that of
  `t3b_step`.
-/

namespace GroupIso.W14T23

open Matrix Turing.MultiTapeTM
open GroupIso.Deg2 (EvalQTMTInst FramesInst)
open GroupIso.Deg2.Alg (CallSt encCallSt pOf grp tr)
open GroupIso.ThreeTensor.TTI (TRoot rootShape PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (TCore encTCore CoreOK contr actA actC marks cM trans_root contr_actA
  rank_actC inv_rho)
open GroupIso.W12Glue (TIn)
open GroupIso.W13T (sameType)
open GroupIso.W12T (coreOf subTr xPerp perp xPerp_spec perp_map coreOf_ok exists_move
  perp_eq_top_iff perp_eq_bot_iff)
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_complete)

/-! ### The algorithm -/

/-- **The rank test of Step T3** for the listed tensor `F` at `v`: `32 rank C_v(F) ≤ dim A₂`. -/
noncomputable def lowB (I : QTMTInst) (F v : FVec) : Bool :=
  decide (32 * FpLA.rank I.field.p (I.d 1) (I.d 2) (cM I.field.p (I.d 0) (I.d 1) (I.d 2) v F) ≤ I.d 1)

/-- **The kernel `W` of the field-value map**, as the listed vectors passing the rank test. -/
noncomputable def wL (I : QTMTInst) (F : FVec) : List FVec := (marks I).filter (lowB I F)

/-- **Step T3** (`tensor:T3`), with Step T3(b) computed by `t3b`. -/
noncomputable def t3With (t3b : CallSt → TransOut) (g : CallSt) : Option TCore :=
  if (wL g.1 g.1.x).length = (marks g.1).length then
    (if (wL g.1 g.1.y).length = (marks g.1).length then none else some (some none, [], []))
  else if 0 < (FpLA.spanBasis g.1.field.p (g.1.d 0) (wL g.1 g.1.x)).length ∧
      (FpLA.spanBasis g.1.field.p (g.1.d 0) (wL g.1 g.1.x)).length < g.1.d 0 then
    some (coreOf g.1.m (subTr GroupIso.W13Glue.frA g.1 0 (xPerp g.1.field.p (g.1.d 0) (wL g.1 g.1.x))
      (xPerp g.1.field.p (g.1.d 0) (wL g.1 g.1.y))))
  else some (some (t3b g), [], [])

/-! ### The kernel -/

/-- The low-rank set `{a ∈ A₁ : 32 rank C_a(F) ≤ dim A₂}`. -/
def lowSet (d : ℕ → ℕ) {p : ℕ} (F : Fin (shapeDim d rootShape) → ZMod p) : Set (Fin (d 0) → ZMod p) :=
  {a | 32 * (contr d a F).rank ≤ d 1}


section W

variable {p : ℕ} [Fact p.Prime]

theorem lowB_iff {I : QTMTInst} (hp : I.field.p = p) (F v : FVec) :
    lowB I F v = true ↔ 32 * (contr I.d (decVec (decFp p) (I.d 0) v)
      (decVec (decFp p) (shapeDim I.d rootShape) F)).rank ≤ I.d 1 := by
  subst hp
  rw [lowB, decide_eq_true_iff, FpLA.rank_eq, GroupIso.W11DeepT.decMat_cM]

theorem span_wL {I : QTMTInst} (hp : I.field.p = p) (hb : p ^ I.d 0 ≤ I.budget) (F : FVec) :
    spanVecs (decFp p) (I.d 0) (wL I F) =
      Submodule.span (ZMod p) (lowSet I.d (decVec (decFp p) (shapeDim I.d rootShape) F)) := by
  subst hp
  unfold spanVecs
  congr 1
  ext a
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨-, hl⟩ := List.mem_filter.1 hw
    exact (lowB_iff rfl F w).1 hl
  · intro ha
    obtain ⟨w, hwm, hwd⟩ := allVecs_complete hb a
    refine ⟨w, List.mem_filter.2 ⟨hwm, (lowB_iff rfl F w).2 ?_⟩, hwd⟩
    rw [hwd]; exact ha

theorem wL_all_iff {I : QTMTInst} (hp : I.field.p = p) (hb : p ^ I.d 0 ≤ I.budget) (F : FVec) :
    (wL I F).length = (marks I).length ↔
      ∀ a : Fin (I.d 0) → ZMod p, 32 * (contr I.d a (decVec (decFp p) (shapeDim I.d rootShape) F)).rank ≤ I.d 1 := by
  subst hp
  unfold wL
  rw [List.length_filter_eq_length_iff]
  constructor
  · intro h a
    obtain ⟨w, hwm, hwd⟩ := allVecs_complete hb a
    have := h w hwm
    rw [lowB_iff rfl F w, hwd] at this
    exact this
  · intro h w _
    exact (lowB_iff rfl F w).2 (h _)

/-- **The low-rank set is covariant** (`tensor:ordinary-contraction`): a tensor solution maps it onto the
low-rank set of the target tensor. -/
theorem lowSet_cov {G : Type*} [Group G] {d : ℕ → ℕ}
    (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) {T T' : Fin (shapeDim d rootShape) → ZMod p}
    (h : G) (hT : shapeMat p d (fun i => ρ i h) rootShape *ᵥ T = T') (a : Fin (d 0) → ZMod p) :
    actA ρ h a ∈ lowSet d T' ↔ a ∈ lowSet d T := by
  simp only [lowSet, Set.mem_ofPred_eq, contr_actA ρ h hT, rank_actC]

theorem lowSet_map {G : Type*} [Group G] {d : ℕ → ℕ}
    (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) {T T' : Fin (shapeDim d rootShape) → ZMod p}
    (h : G) (hT : shapeMat p d (fun i => ρ i h) rootShape *ᵥ T = T') :
    (Submodule.span (ZMod p) (lowSet d T)).map (Matrix.toLin' (ρ 0 h⁻¹)ᵀ) =
      Submodule.span (ZMod p) (lowSet d T') := by
  rw [Submodule.map_span]
  congr 1
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Matrix.toLin'_apply, ← inv_rho]
    exact (lowSet_cov ρ h hT a).2 ha
  · intro hb'
    refine ⟨actA ρ h⁻¹ b, ?_, ?_⟩
    · have e : actA ρ h (actA ρ h⁻¹ b) = b := by rw [← GroupIso.W11DeepT.actA_mul, mul_inv_cancel,
        GroupIso.W11DeepT.actA_one]
      rw [← lowSet_cov ρ h hT, e]; exact hb'
    · rw [Matrix.toLin'_apply, ← inv_rho]
      show actA ρ h (actA ρ h⁻¹ b) = b
      rw [← GroupIso.W11DeepT.actA_mul, mul_inv_cancel, GroupIso.W11DeepT.actA_one]

end W

/-! ### Step T3(b) -/

/-- **The field-value maps of Step T3** (`tensor:ordinary-field-maps`, `tensor:T3-proof`, with
`tensor:compatible-field-quotients` `tensor:putting-field-values-one-field`, in the form used by Step T3, `tensor:T3`). For every threshold constant `C ≥ lcC1` there is a
polynomial-time algorithm `fm` computing, on every call `g`, a size `L`, a number `N`, a list
`κs` of `L × L` matrices and the listed images `λ_T(e₁), …, λ_T(e_a)` and
`λ_{T'}(e₁), …, λ_{T'}(e_a)` of the unit vectors of `A₁` (`L × L` matrices; `λ = W16T3b.lamM`)
such that on every input of the tensor reductions with nonzero tensors, `dim A₁` least and the
same type (Step T0), on which every triple of vectors of `A₁` with a nonzero entry passes the test
of Step T2 for `T`:

* the values of `λ_T` and the scalars in `κs` lie in a field `K ≤ Mat_L(F_p)`, and every scalar
  in `κs` is nonzero (`κs` lists the image of `𝔽^×`). The manuscript bounds the degree of its
  field for each tensor by `p^{O(d)}` (`(tensor:T3-field-size)`, `tensor:ordinary-field-maps`).
  Here `L` is the prime-field degree of the shared compositum constructed by `W17FMaps.field_sys_alg`;
* (`(tensor:T3-zero-rank)`, `tensor:ordinary-field-maps`) `λ_T(v) = 0` exactly when
  `32 rank C_v(T) ≤ dim A₂` (`rank C_v(T) ≤ f r ≤ n / 32` when `λ_T(v) = 0`, and otherwise
  `rank C_v(T) ≥ dim U_v ≥ f (a - r) > n / 32`);
* (`(tensor:T3-covariance)`, `tensor:ordinary-field-maps`) every tensor solution `h` satisfies
  `λ_{T'}(h v) = κ λ_T(v)^{p^j}` for all `v ∈ A₁`, for one `κ ∈ κs` and one `j < N`
  (`β_h ∈ 𝔽^×`, and `θ_h` a Frobenius power; the algorithm outputs `N = L² ≥ [𝕂 : F_p]`).

When `T'` fails some tuple test, there is no tensor solution (`tensor:ordinary-tuples`), and the last item holds trivially.

Proof (`W17FMaps.fieldMaps_spec`): the algorithm of `W17FMaps.field_sys_alg` computes the
field `K`, the images under `ε : 𝔽 → K` of a basis of `𝔽` (from which `W17FMaps.kapL` enumerates
the scalars `κs = ε(𝔽^×)`, `W17FMaps.kap_spec`) and the listed maps `λ_T`, `λ_{T'}`, forming
compatible
field-value systems (`W17FMaps.CompSys`: `λ(v)` is the image of `O(v)` in the field quotient of
each triple algebra with the large annihilator, embedded compatibly in `K`) for each tensor that
passes all tests. The values lie in `K`; `(tensor:T3-zero-rank)` follows from the annihilators of
dimension at least `f (a - r)` and `dim A₂ = f a` (`𝔽` is a division ring by Schur's lemma;
`W17FMaps.zero_rank`). For a tensor solution `h`, conjugation by `q = h_{A₂}` identifies `𝓑_S` with
`𝓑'_{hS}` and `O'(h v) = β_h q O(v) q^{-1}` with `β_h ∈ 𝔽^×` (`W17FMaps.op_cov`,
`W17FMaps.beta_facts`), so `T'` passes all tests (`W17FMaps.passes_of_solution`) and the pulled
back system of `T'` is a second compatible system for `T`; two such systems differ by one common
Frobenius power (`W17FMaps.compSys_unique`: equal kernels of the large-annihilator quotients, the
pair discrepancies and the generalised Chinese remainder theorem), which gives
`λ_{T'}(h v) = ε(β_h) λ_T(v)^{p^j}` (`W17FMaps.covariance`). -/
theorem t3_field_maps : ∀ C ≥ GroupIso.W9Deep.lcC1,
    ∃ fm : CallSt → ℕ × ℕ × List FMat × List FMat × List FMat,
    ComputableInPolyTime fm encCallSt (encPair encUnary (encPair encUnary
      (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
        (encList QTMTInst.encFMat))))) ∧
    ∀ (R : TRoot) (g : CallSt), TIn R C g → g.1.d 0 ≤ g.1.d 1 → g.1.d 0 ≤ g.1.d 2 →
      decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
      sameType C g.1 ≠ none →
      (∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
        ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
          (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ → Passes g ρ C (pairN C g) (dT g) S) →
      ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
        (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ →
      (∃ K : Subalgebra (ZMod (pOf g)) (Matrix (Fin (fm g).1) (Fin (fm g).1) (ZMod (pOf g))),
        IsField K ∧
        (∀ i < g.1.d 0, decMat (decFp (pOf g)) (fm g).1 (fm g).1 ((fm g).2.2.2.1.getD i []) ∈ K) ∧
        ∀ κ ∈ (fm g).2.2.1, decMat (decFp (pOf g)) (fm g).1 (fm g).1 κ ∈ K ∧
          decMat (decFp (pOf g)) (fm g).1 (fm g).1 κ ≠ 0) ∧
      (∀ v : Fin (g.1.d 0) → ZMod (pOf g),
        GroupIso.W16T3b.lamM (pOf g) (fm g).1 (g.1.d 0) (fm g).2.2.2.1 v = 0 ↔
          32 * (contr g.1.d v (dT g)).rank ≤ g.1.d 1) ∧
      ∀ h : g.1.H, shapeMat (pOf g) g.1.d (fun i => ρ i h) rootShape *ᵥ dT g = dT' g →
        ∃ κ ∈ (fm g).2.2.1, ∃ j < (fm g).2.1, ∀ v : Fin (g.1.d 0) → ZMod (pOf g),
          GroupIso.W16T3b.lamM (pOf g) (fm g).1 (g.1.d 0) (fm g).2.2.2.2 (actA ρ h v) =
            decMat (decFp (pOf g)) (fm g).1 (fm g).1 κ *
              (GroupIso.W16T3b.lamM (pOf g) (fm g).1 (g.1.d 0) (fm g).2.2.2.1 v) ^ (pOf g ^ j) := by
  intro C hC
  obtain ⟨fs, hfp, hfs⟩ := GroupIso.W17FMaps.field_sys_alg C hC
  refine ⟨fun g => ((fs g).1, (fs g).1 * (fs g).1,
    GroupIso.W17FMaps.kapL (pOf g) (fs g).1 (GroupIso.W15T23.fdegL C g.1) g.1.budget (fs g).2.1,
    (fs g).2.2), ?_, ?_⟩
  · have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc :=
      Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
    have hp := GroupIso.W9Deep.qp_polyTime.comp hI
    have hb := GroupIso.W9Deep.qbudget_polyTime.comp hI
    have hf := (GroupIso.W15T23.fdegL_polyTime hC).comp hI
    have h1 := (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp hfp
    have h2 := (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hfp)
    have h3 := (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hfp)
    have hk := GroupIso.W17FMaps.kapL_polyTime.comp (g := fun g : CallSt =>
      (pOf g, (fs g).1, GroupIso.W15T23.fdegL C g.1, g.1.budget, (fs g).2.1))
      (hp.prod (h1.prod (hf.prod (hb.prod h2))))
    have hmul := (by polytime : ComputableInPolyTime (fun z : ℕ => z * z) encUnary encUnary).comp h1
    simp only [Function.comp_def] at h1 h3 hk hmul
    exact h1.prod (hmul.prod (hk.prod h3))
  · intro R g hT h01 h02 hx hy hs hall _ ρ hρ
    obtain ⟨K, hK, ε, hε, hsT, hsT'⟩ := hfs R g hT h01 h02 hx hy hs ρ hρ
    obtain ⟨hκ1, hκ2⟩ := GroupIso.W17FMaps.kap_spec hT hC hρ hK ε hε
    have key := GroupIso.W17FMaps.fieldMaps_spec (L := (fs g).1)
      (κs := GroupIso.W17FMaps.kapL (pOf g) (fs g).1 (GroupIso.W15T23.fdegL C g.1) g.1.budget
        (fs g).2.1) (lT := (fs g).2.2.1) (lT' := (fs g).2.2.2) hT hC hs hρ
      ⟨K, hK, ε, hκ1, hκ2, hsT, hsT'⟩ (fun S hS => hall S hS ρ hρ)
    dsimp only
    exact key

/-- **The candidate actions of Step T3(b) on `A₁`** (`tensor:T3` and the injective case of
`tensor:g7-field-value-exits`). For every threshold constant `C ≥ lcC1` there is a
polynomial-time algorithm `cands` listing candidate actions on `A₁`, each as the list of the
images of the unit vectors `e₁, …, e_{dim A₁}`, such that on every input of `t3b_step` the action
on `A₁` of every tensor solution `h` (`h·T = T'`) is listed.

Proof: with the field-value maps of `t3_field_maps`, `ker λ_T` is the low-rank set `W`
(`(tensor:T3-zero-rank)`), a subspace other than `A₁` (some contraction has high rank), so
`W = 0` and `λ_T` is injective. For each `κ` and `j < N` the candidate solves
`λ_{T'}(M eᵢ) = κ λ_T(eᵢ)^{p^j}` (`W16T3b.candsOf`); by `(tensor:T3-covariance)` `λ_{T'}` is
injective when a tensor solution exists, so the candidate of its map is its action
(`W16T3b.candsOf_spec`). -/
theorem t3b_cands : ∀ C ≥ GroupIso.W9Deep.lcC1, ∃ cands : CallSt → List (List FVec),
    ComputableInPolyTime cands encCallSt (encList (encList QTMTInst.encFVec)) ∧
    ∀ (R : TRoot) (g : CallSt), TIn R C g → g.1.d 0 ≤ g.1.d 1 → g.1.d 0 ≤ g.1.d 2 →
      decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
      sameType C g.1 ≠ none →
      (∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
        ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
          (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ → Passes g ρ C (pairN C g) (dT g) S) →
      (∃ a : Fin (g.1.d 0) → ZMod (pOf g), g.1.d 1 < 32 * (contr g.1.d a (dT g)).rank) →
      (Submodule.span (ZMod (pOf g)) (lowSet g.1.d (dT g)) = ⊥ ∨
        Submodule.span (ZMod (pOf g)) (lowSet g.1.d (dT g)) = ⊤) →
      ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
        (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ → ∀ h : g.1.H,
        shapeMat (pOf g) g.1.d (fun i => ρ i h) rootShape *ᵥ dT g = dT' g →
        ∃ c ∈ cands g, ∀ i : Fin (g.1.d 0),
          decVec (decFp (pOf g)) (g.1.d 0) (c.getD i []) = actA ρ h (Pi.single i 1) := by
  intro C hC
  obtain ⟨fm, hfp, hfs⟩ := t3_field_maps C hC
  refine ⟨fun g => GroupIso.W16T3b.candsOf (pOf g) (fm g).1 (fm g).2.1 (g.1.d 0) (fm g).2.2.1
    (fm g).2.2.2.1 (fm g).2.2.2.2, ?_, ?_⟩
  · have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc :=
      Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
    have hp := GroupIso.W9Deep.qp_polyTime.comp hI
    have hd0 := (GroupIso.W9Deep.qdk_polyTime 0).comp hI
    have h1 := (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp hfp
    have h2 := (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hfp)
    have h3 := (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hfp))
    have h4 := (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
          ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hfp)))
    have h5 := (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
          ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hfp)))
    exact GroupIso.W16T3b.candsOf_polyTime.comp (g := fun g : CallSt =>
      (pOf g, (fm g).1, (fm g).2.1, g.1.d 0, (fm g).2.2.1, (fm g).2.2.2.1, (fm g).2.2.2.2))
      (hp.prod (h1.prod (h2.prod (hd0.prod (h3.prod (h4.prod h5))))))
  · intro R g hT h01 h02 hx hy hs hall hhi hW _ ρ hρ h hTh
    obtain ⟨⟨K, hK, hTK, hkap⟩, hzero, hcov⟩ := hfs R g hT h01 h02 hx hy hs hall ρ hρ
    -- `λ_T` is injective
    have hinj : ∀ v, GroupIso.W16T3b.lamM (pOf g) (fm g).1 (g.1.d 0) (fm g).2.2.2.1 v = 0 →
        v = 0 := by
      intro v hv
      rcases hW with hb | ht
      · have hvl : v ∈ lowSet g.1.d (dT g) := (hzero v).1 hv
        have hmem := Submodule.subset_span (R := ZMod (pOf g)) hvl
        rw [hb] at hmem
        exact (Submodule.mem_bot _).1 hmem
      · obtain ⟨a, ha⟩ := hhi
        let S : Submodule (ZMod (pOf g)) (Fin (g.1.d 0) → ZMod (pOf g)) :=
          { carrier := {v | GroupIso.W16T3b.lamM (pOf g) (fm g).1 (g.1.d 0) (fm g).2.2.2.1 v = 0}
            add_mem' := fun {u w} hu hw => by
              show GroupIso.W16T3b.lamM _ _ _ _ (u + w) = 0
              rw [GroupIso.W16T3b.lamM_add, show GroupIso.W16T3b.lamM _ _ _ _ u = 0 from hu,
                show GroupIso.W16T3b.lamM _ _ _ _ w = 0 from hw, add_zero]
            zero_mem' := GroupIso.W16T3b.lamM_zero _ _ _ _
            smul_mem' := fun c u hu => by
              show GroupIso.W16T3b.lamM _ _ _ _ (c • u) = 0
              rw [GroupIso.W16T3b.lamM_smul, show GroupIso.W16T3b.lamM _ _ _ _ u = 0 from hu,
                smul_zero] }
        have hle : Submodule.span (ZMod (pOf g)) (lowSet g.1.d (dT g)) ≤ S :=
          Submodule.span_le.2 fun u hu => (hzero u).2 hu
        have haS : a ∈ S := hle (ht ▸ Submodule.mem_top)
        have := (hzero a).1 haS
        omega
    -- the action of `h` on `A₁` is a linear bijection
    have hsurj : Function.Surjective (Matrix.mulVecLin (ρ 0 h)⁻¹ᵀ) := fun b => by
      refine ⟨actA ρ h⁻¹ b, ?_⟩
      show actA ρ h (actA ρ h⁻¹ b) = b
      rw [← GroupIso.W11DeepT.actA_mul, mul_inv_cancel, GroupIso.W11DeepT.actA_one]
    obtain ⟨κ, hκ, j, hj, hcv⟩ := hcov h hTh
    exact GroupIso.W16T3b.candsOf_spec K hK hTK hkap hinj (Matrix.mulVecLin (ρ 0 h)⁻¹ᵀ) hsurj
      ⟨κ, hκ, j, hj, fun v => hcv v⟩

/-- **Step T3(b)** (`tensor:T3`, `tensor:ordinary-field-maps` `tensor:T3-proof` and
`tensor:ordinary-kernel-reduction` `tensor:T3-proof`, with `tensor:compatible-field-quotients`,
and `tensor:g7-field-value-exits`). For every threshold constant `C ≥ lcC1` and every
polynomial-time algorithm `alg2` of `transport:degree-two-evaluation` (`r = 2`, `κ = β = 0`) there
is a polynomial-time algorithm `t3b` computing the complete answer (`PostT`) on every input of the
tensor reductions with nonzero tensors, `dim A₁` least and the same type (Step T0), on which every
triple of vectors of `A₁` with a nonzero entry passes the test of Step T2 for `T` (`Passes`), some
contraction of `T` has rank above `dim A₂ / 32`, and the span of the low-rank set
`W = {v : 32 rank C_v(T) ≤ dim A₂}` is `0` or `A₁`.

Under these hypotheses `W = ker λ_T` (`(tensor:T3-zero-rank)`) is a subspace other than `A₁`, so
`W = 0`: this is the case `W = 0` of Step T3 (the alternative `⟨W⟩ = A₁` does not occur; it
records the case split of `t3With`).

Proof: the candidate actions on `A₁` of the tensor solutions are listed by `t3b_cands` (the
field-value maps and the maps `ψ : z ↦ κ z^{p^j}`, `tensor:T3`). "Injectivity fixes the
action on `A₁` within each coset, so the remaining tensor comparison there is bilinear"
(`tensor:T3`): the solutions acting on `A₁` by a candidate `M` are the `h` mapping each
pair `(eᵢ, C_{eᵢ}(T))` to `(M eᵢ, C_{M eᵢ}(T'))` (a tensor is determined by its contractions at a
basis), one degree-2 comparison (`W16T3b.instK`) solved completely by `alg2`; the answers are
combined by `(transport:union)` (`tensor:T3`, `prelim:transporter-unions`; `W16T3b.t3bOf`,
`W16T3b.t3bOf_spec`). -/
theorem t3b_step : ∀ C ≥ GroupIso.W9Deep.lcC1, ∀ (C₀ : ℕ) (alg2 : EvalQTMTInst → TransOut),
    ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut →
    (∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J)) →
    ∃ t3b : CallSt → TransOut,
      ComputableInPolyTime t3b encCallSt QTMTInst.encOut ∧
      ∀ (R : TRoot) (g : CallSt), TIn R C g → g.1.d 0 ≤ g.1.d 1 → g.1.d 0 ≤ g.1.d 2 →
        decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
        sameType C g.1 ≠ none →
        (∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
          ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
            (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ → Passes g ρ C (pairN C g) (dT g) S) →
        (∃ a : Fin (g.1.d 0) → ZMod (pOf g), g.1.d 1 < 32 * (contr g.1.d a (dT g)).rank) →
        (Submodule.span (ZMod (pOf g)) (lowSet g.1.d (dT g)) = ⊥ ∨
          Submodule.span (ZMod (pOf g)) (lowSet g.1.d (dT g)) = ⊤) →
        PostT R g (t3b g) := by
  intro C hC C₀ alg2 halg2 halg
  obtain ⟨cands, hcp, hcs⟩ := t3b_cands C hC
  refine ⟨GroupIso.W16T3b.t3bOf alg2 cands, GroupIso.W16T3b.t3bOf_polyTime halg2 hcp, ?_⟩
  intro R g hT h01 h02 hx hy hs hall hhi hW
  exact GroupIso.W16T3b.t3bOf_spec C₀ halg hT.tinv hT.ord
    (fun ρ hρ h hTh => hcs R g hT h01 h02 hx hy hs hall hhi hW ρ hρ h hTh)

/-! ### Correctness -/

variable {R : TRoot} {C : ℕ}

theorem coreOf_len (m : ℕ) (a : TransOut) : (coreOf m a).2.1.length ≤ 1 := by
  rcases a with _ | ⟨u, gs⟩ <;> simp [coreOf]

/-- **Step T3 is correct** (`tensor:T3`): `t3With t3b` meets the specification of `t3_step`
when `t3b` computes the complete answer of Step T3(b) (`t3b_step`). -/
theorem t3With_ok {t3b : CallSt → TransOut}
    (ht3b : ∀ (g : CallSt), TIn R C g → g.1.d 0 ≤ g.1.d 1 → g.1.d 0 ≤ g.1.d 2 →
        decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
        sameType C g.1 ≠ none →
        (∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
          ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
            (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ → Passes g ρ C (pairN C g) (dT g) S) →
        (∃ a : Fin (g.1.d 0) → ZMod (pOf g), g.1.d 1 < 32 * (contr g.1.d a (dT g)).rank) →
        (Submodule.span (ZMod (pOf g)) (lowSet g.1.d (dT g)) = ⊥ ∨
          Submodule.span (ZMod (pOf g)) (lowSet g.1.d (dT g)) = ⊤) →
        PostT R g (t3b g))
    (g : CallSt) (hT : TIn R C g) (h01 : g.1.d 0 ≤ g.1.d 1) (h02 : g.1.d 0 ≤ g.1.d 2)
    (hx : decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0) (hy : decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0)
    (hs : sameType C g.1 ≠ none)
    (hall : ∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
      ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
        (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ → Passes g ρ C (pairN C g) (dT g) S) :
    (∀ o, t3With t3b g = some o → CoreOK R g o ∧ (o.1 ≠ none ∨ o.2.1.length ≤ 1)) ∧
    (t3With t3b g = none → ∀ a : Fin (g.1.d 0) → ZMod (pOf g),
      32 * (contr g.1.d a (dT g)).rank ≤ g.1.d 1 ∧ 32 * (contr g.1.d a (dT' g)).rank ≤ g.1.d 1) := by
  have : Fact (pOf g).Prime := ⟨hT.tinv.ok.1.1⟩
  have hf := hT.tinv
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hf.ok.1.2.2
  have hI : g.1.ValidFp 3 := hf.ok.1
  have hs3 : 3 ≤ g.1.dims.length := by rcases hf.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hb : pOf g ^ g.1.d 0 ≤ g.1.budget := GroupIso.W4Deep.pd_le_budget hf (by norm_num)
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hm : g.1.m = R.m := hf.ok.2
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  -- the transporter acts through tensor solutions
  have htr : ∀ σ ∈ tr g g.1.m, ∃ h : g.1.H, h.1 = σ ∧
      shapeMat (pOf g) g.1.d (fun i => ρ i h) rootShape *ᵥ dT g = dT' g := fun σ hσ =>
    (trans_root hv hf.shape hf.P_nil hT.ord hρ σ).1 hσ
  have hallX := wL_all_iff (I := g.1) rfl hb g.1.x
  have hallY := wL_all_iff (I := g.1) rfl hb g.1.y
  unfold t3With
  split_ifs with hX hY hW
  · -- Step T3(c): continue at Step T4
    refine ⟨fun o ho => by simp at ho, fun _ a => ⟨hallX.1 hX a, hallY.1 hY a⟩⟩
  · -- Step T3(c): rejection
    refine ⟨fun o ho => ?_, fun ho => by simp at ho⟩
    simp only [Option.some.injEq] at ho
    subst ho
    refine ⟨⟨fun a ha => ?_, fun h => by simp at h, fun h => by simp at h⟩, Or.inl (by simp)⟩
    simp only [Option.some.injEq] at ha
    subst ha
    refine ⟨fun σ _ hσ => hY ?_, fun w gs h => by simp at h⟩
    obtain ⟨h, -, hT'⟩ := htr σ hσ
    refine hallY.2 fun b => ?_
    have e : actA ρ h (actA ρ h⁻¹ b) = b := by
      rw [← GroupIso.W11DeepT.actA_mul, mul_inv_cancel, GroupIso.W11DeepT.actA_one]
    have := (lowSet_cov ρ h hT' (actA ρ h⁻¹ b)).2 (hallX.1 hX _)
    rw [e] at this
    exact this
  · -- Step T3(a): one coset
    refine ⟨fun o ho => ?_, fun ho => by simp at ho⟩
    simp only [Option.some.injEq] at ho
    subst ho
    refine ⟨?_, Or.inr (coreOf_len _ _)⟩
    set X := spanVecs (decFp (pOf g)) (g.1.d 0) (wL g.1 g.1.x) with hXdef
    set X' := spanVecs (decFp (pOf g)) (g.1.d 0) (wL g.1 g.1.y) with hX'def
    have hbX : Module.finrank (ZMod (pOf g)) X =
        (FpLA.spanBasis g.1.field.p (g.1.d 0) (wL g.1 g.1.x)).length :=
      GroupIso.W12T.finrank_spanVecs_spanBasis (I := g.1) (g.1.d 0) _
    refine coreOf_ok hf (hT.fac 0 (by norm_num)) hρ
      (GroupIso.W12T.subTr_spec GroupIso.W13Glue.frA_spec hI (by omega) ρ hρ _ _) ?_ ?_
    · intro σ hσ
      obtain ⟨h, rfl, hT'⟩ := htr σ hσ
      refine ⟨h, rfl, ?_⟩
      rw [xPerp_spec, xPerp_spec, ← hXdef, ← hX'def]
      have hmap : X.map (Matrix.toLin' (ρ 0 h⁻¹)ᵀ) = X' := by
        rw [hXdef, hX'def, span_wL rfl hb, span_wL rfl hb]
        exact lowSet_map ρ h hT'
      rw [← hmap]
      exact (perp_map (ρ 0 h) (ρ 0 h⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
        (by rw [← map_mul, inv_mul_cancel, map_one]) X).symm
    · rw [xPerp_spec, ← hXdef]
      refine exists_move (hT.irr 0 (by norm_num)) hρ (fun hbot => ?_) fun htop => ?_
      · have hXt : X = ⊤ := (perp_eq_bot_iff X).1 hbot
        rw [hXt, finrank_top, Module.finrank_fin_fun] at hbX
        omega
      · have hXb : X = ⊥ := (perp_eq_top_iff X).1 htop
        rw [hXb, finrank_bot] at hbX
        omega
  · -- Step T3(b): the complete answer
    refine ⟨fun o ho => ?_, fun ho => by simp at ho⟩
    simp only [Option.some.injEq] at ho
    subst ho
    refine ⟨⟨fun a ha => ?_, fun h => by simp at h, fun h => by simp at h⟩, Or.inl (by simp)⟩
    simp only [Option.some.injEq] at ha
    subst ha
    refine ht3b g hT h01 h02 hx hy hs hall ?_ ?_
    · by_contra hc
      push Not at hc
      exact hX (hallX.2 hc)
    · have hbX : Module.finrank (ZMod (pOf g)) (spanVecs (decFp (pOf g)) (g.1.d 0) (wL g.1 g.1.x)) =
          (FpLA.spanBasis g.1.field.p (g.1.d 0) (wL g.1 g.1.x)).length :=
        GroupIso.W12T.finrank_spanVecs_spanBasis (I := g.1) (g.1.d 0) _
      rw [span_wL rfl hb] at hbX
      rcases Nat.eq_zero_or_pos (FpLA.spanBasis g.1.field.p (g.1.d 0) (wL g.1 g.1.x)).length with
        h0 | h0
      · left
        rw [h0] at hbX
        exact Submodule.finrank_eq_zero.1 hbX
      · right
        have hge : g.1.d 0 ≤ (FpLA.spanBasis g.1.field.p (g.1.d 0) (wL g.1 g.1.x)).length := by
          by_contra hlt
          exact hW ⟨h0, by omega⟩
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [hbX, Module.finrank_fin_fun]
        have hle := Submodule.finrank_le (Submodule.span (ZMod (pOf g)) (lowSet g.1.d (dT g)))
        rw [Module.finrank_fin_fun, hbX] at hle
        omega

end GroupIso.W14T23
