import GroupIso.ThreeTensor.TTI2.Deep.G7.Mark1
import GroupIso.ThreeTensor.TTI2.Deep.T.T1
import GroupIso.ThreeTensor.TTI2.Deep.G6.Exit
import GroupIso.GroupIsoSec.ModuleTransport.LiftSuccinct
import GroupIso.MatrixGroup.AltReal.Letters

/-!
# Step G7: candidate cosets of one marked vector

The marked contraction alternatives of Step G7 (`tensor:affine-reduction`)
fix a source mark and enumerate its possible images in `H`: "Fix this source tuple and enumerate
its possible images in `H`. First compute the mark transporter `rH_0` in the original group. ...
The marks include a nonzero vector of a nontrivial irreducible argument. Therefore `K ≤ H_0 < H`."
(`tensor:affine-reduction`). The candidate cosets are then children
`(tensor:restricted-call)` that retain the whole affine equation (`tensor:affine-reduction`:
"Every original solution has one of these images, and after the observation comparison the
original affine equation is still solved in the resulting coset").

This file constructs the family of candidate cosets for one marked vector `v` in an argument of
least dimension: the cosets `u_w H_v` of the mark stabilizer, one for each image `w ∈ H·v`. In each
coset the whole affine equation is retained. This is only the first step of the paper's marked
alternative: there is no observation comparison (`ε(x)` against `ε(α_{r⁻¹}(y))` under `H_0`,
`tensor:affine-reduction`), no test of field quotients, and no choice of the mark by
`tensor:field-quotient-alternative`, so the centralizer progress of
`tensor:g7-centralizer-progress` and the charges of `tensor:g7-image-budget` are not obtained. The
family is a correct local outcome of the remaining alternatives (`W12G7.CoreOK7`, with at most
`p^c ≤ p^{6c}` cosets), which is all `W12G7.g7_core` asks for.

* `kMin I`: an argument of least dimension (`W12G7.minDim`);
* `movedB I k v`: some listed generator moves `v ∈ V_k`; `mark1 I`: the first vector of `V_k`,
  `k = kMin I`, moved by a listed generator;
* `ans1 alg2 I k v`, `cos1 alg2 I`: the nonempty mark transporters `{h : ρ_k(h) v = w}`, one per
  candidate image `w ∈ V_k`, computed by an algorithm `alg2` of
  `transport:degree-two-evaluation` on `W13G7.evalInst1`, and the outcome listing their witnesses
  with a succinct generating set of the common group `H_v` (a `W11DeepT.TCore`);
* `cos1_ok`: on a call satisfying the invariant whose action on `V_k` is determined by the action on
  the original spaces, if the mark is moved by a listed generator, the outcome is correct
  (`W11DeepT.CoreOK`: the cosets cover the transporter, with generators in `H`, at most `L²` of
  them, and `|H_v| ≤ |H|/2` on the original spaces);
* `length_cos1`: there are at most `p^{dim V_k}` cosets;
* `find_movedB_isSome`: a moved mark exists when some element of `H` moves some vector of `V_k`,
  which holds for an irreducible `V_k` of dimension at least `2` (`exists_moved`), and every
  argument with a large classical component has dimension at least `2` (`two_le_of_largeCl`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W13G7

open Matrix
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf instM compress compress_spec
  permsOK_of_forall₂ closure_eq_genGroup)
open GroupIso.ThreeTensor.TTI (TRoot CallOK callOK_valid)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (imgCard origCard origRep)
open GroupIso.W5Deep (sgT sgT_ok)
open GroupIso.W11DeepT (TCore CoreOK two_mul_imgCard_le)
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_complete allVecs_iter mulVecF mulVecF_dec
  IsDigitVec)
open GroupIso.MatrixGroup (GLin centralQuotCard)

/-! ### The algorithm -/

/-- **An argument of least dimension** (`tensor:affine-reduction`: the marks lie "in
arguments of minimum current dimension"). -/
def kMin (I : QTMTInst) : ℕ :=
  if I.d 0 ≤ I.d 1 then (if I.d 0 ≤ I.d 2 then 0 else 2) else (if I.d 1 ≤ I.d 2 then 1 else 2)

/-- The candidate marks and images: all vectors of `V_k` (when `p^{dim V_k}` is within the
budget). -/
def marks1 (I : QTMTInst) (k : ℕ) : List FVec := allVecs I.field.p (I.d k) I.budget

/-- **Some listed generator moves `v ∈ V_k`.** -/
def movedB (I : QTMTInst) (k : ℕ) (v : FVec) : Bool :=
  I.reps.any fun r => !decide (mulVecF I.field.p (I.d k) (r.getD k []) v = v)

/-- **The mark**: the first vector of `V_k`, `k = kMin I`, moved by a listed generator. -/
def mark1 (I : QTMTInst) : FVec := ((marks1 I (kMin I)).find? (movedB I (kMin I))).getD []

/-- The nonempty mark transporters `{h : ρ_k(h) v = w}`, one per candidate image `w`. -/
noncomputable def ans1 (alg2 : EvalQTMTInst → TransOut) (I : QTMTInst) (k : ℕ) (v : FVec) :
    List (List ℕ × List (List ℕ)) :=
  (marks1 I k).filterMap fun w => alg2 (evalInst1 I k v w)

/-- **The candidate cosets of the mark**: the witnesses of the nonempty mark transporters, with a
succinct generating set of the common group, the mark stabilizer. -/
noncomputable def cos1 (alg2 : EvalQTMTInst → TransOut) (I : QTMTInst) : TCore :=
  (none, (ans1 alg2 I (kMin I) (mark1 I)).map Prod.fst,
    compress sgT I.m ((ans1 alg2 I (kMin I) (mark1 I)).headD ([], [])).2)

/-! ### The argument of least dimension -/

theorem kMin_lt (I : QTMTInst) : kMin I < 3 := by
  unfold kMin; split_ifs <;> omega

theorem d_kMin (I : QTMTInst) : I.d (kMin I) = min (I.d 0) (min (I.d 1) (I.d 2)) := by
  unfold kMin; split_ifs <;> omega

/-! ### The mark stabilizer and its cosets -/

section Coset

variable {G : Type*} [Group G] {K : Type*} [CommRing K] {n : ℕ}
  (ρ : G →* Matrix (Fin n) (Fin n) K)

/-- **The candidates of a coset have the stabilizer of the mark as group**: if `u` maps `a` to `a'`,
then `u h` does exactly when `h` fixes `a`. -/
theorem coset1_iff {u : G} {a a' : Fin n → K} (ha : ρ u *ᵥ a = a') (h : G) :
    ρ (u * h) *ᵥ a = a' ↔ ρ h *ᵥ a = a := by
  rw [map_mul, ← mulVec_mulVec, ← ha]
  constructor
  · intro e
    have := congrArg (fun z => ρ u⁻¹ *ᵥ z) e
    simp only [mulVec_mulVec, ← map_mul, inv_mul_cancel_left, inv_mul_cancel, map_one,
      one_mulVec] at this
    exact this
  · intro e; rw [e]

end Coset

/-! ### Correctness -/

section Spec

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem mem_allVecs_digit {a budget : ℕ} (hb : p ^ a ≤ budget) (hp : 1 ≤ p) {w : FVec}
    (hw : w ∈ allVecs p a budget) : IsDigitVec p a w :=
  ((allVecs_iter budget hp a hb).2 w).1 hw

omit [Fact p.Prime] in
theorem length_allVecs_le {a budget : ℕ} (hb : p ^ a ≤ budget) (hp : 1 ≤ p) :
    (allVecs p a budget).length ≤ p ^ a :=
  (allVecs_iter budget hp a hb).1.le

/-- A moved mark is moved by an element of `H`. -/
theorem moved_of_movedB {I : QTMTInst} (hp : I.field.p = p) (hv : I.ValidOver (decFp p) 3)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)} (hρ : I.RepOK (decFp p) ρ)
    {k : ℕ} (hk : k < I.dims.length) {v : FVec} (hvd : IsDigitVec p (I.d k) v)
    (hm : movedB I k v = true) :
    ∃ h : I.H, ρ k h *ᵥ decVec (decFp p) (I.d k) v ≠ decVec (decFp p) (I.d k) v := by
  subst hp
  obtain ⟨r, hr, hne⟩ := List.any_eq_true.1 hm
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  have hjg : j < I.gens.length := hv.reps_len ▸ hj
  obtain ⟨σ, hσ⟩ := hv.perms _ (List.getElem_mem hjg)
  refine ⟨⟨σ, mem_genGroup_of_permRep (List.getElem_mem hjg) hσ⟩, fun he => hne ?_⟩
  have hρj := hρ k hk j hjg σ hσ
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map] at hρj
  refine GroupIso.W4AltDom.digit_eq_of_dec
    (GroupIso.GroupIsoSec.ModAlg3.mulVecF_digit _ _) hvd ?_
  rw [mulVecF_dec, ← hρj]
  exact he

/-- An element of `H` moving a vector of `V_k` gives a listed generator moving a listed vector. -/
theorem movedB_of_moved {I : QTMTInst} (hp : I.field.p = p) (hv : I.ValidOver (decFp p) 3)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)} (hρ : I.RepOK (decFp p) ρ)
    {k : ℕ} (hk : k < I.dims.length) {v : FVec} {h : I.H}
    (hne : ρ k h *ᵥ decVec (decFp p) (I.d k) v ≠ decVec (decFp p) (I.d k) v) :
    movedB I k v = true := by
  subst hp
  set x := decVec (decFp I.field.p) (I.d k) v with hx
  by_contra hno
  rw [Bool.not_eq_true, movedB, List.any_eq_false] at hno
  -- every generator fixes `x`
  have hgen : ∀ (j : ℕ) (hj : j < I.gens.length) (σ : Equiv.Perm (Fin I.m))
      (hσ : PermRep I.m I.gens[j] σ),
      ρ k ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ *ᵥ x = x := by
    intro j hj σ hσ
    have hjr : j < I.reps.length := hv.reps_len ▸ hj
    have h1 := hno _ (List.getElem_mem hjr)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h1
    have hρj := hρ k hk j hj σ hσ
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjr), List.getElem_map] at hρj
    erw [hρj]
    rw [hx, ← mulVecF_dec, h1]
  -- hence every element of `H` fixes `x`
  set S : Subgroup I.H :=
    { carrier := {g | ρ k g *ᵥ x = x}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul, ← mulVec_mulVec] at ha hb ⊢
        rw [hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have := congrArg (fun z => ρ k a⁻¹ *ᵥ z) ha
        simp only [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec] at this
        exact this.symm } with hS
  have hle : I.H ≤ S.map I.H.subtype := by
    refine Subgroup.closure_le _ |>.2 ?_
    rintro σ ⟨l, hl, hσ⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact ⟨⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩, hgen j hj σ hσ, rfl⟩
  obtain ⟨h', hh', he⟩ := hle h.2
  have : h' = h := Subtype.ext he
  subst this
  exact hne hh'

/-- **An irreducible `V_k` of dimension at least `2` has a vector moved by `H`**: a vector fixed by
all of `H` would span an invariant line. -/
theorem exists_moved {f : CallSt} [Fact (pOf f).Prime] {k : ℕ} (hirr : IrredArg f k)
    (hd : 2 ≤ f.1.d k)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) :
    ∃ (x : Fin (f.1.d k) → ZMod (pOf f)) (h : f.1.H), ρ k h *ᵥ x ≠ x := by
  set x : Fin (f.1.d k) → ZMod (pOf f) := Pi.single ⟨0, by omega⟩ 1 with hx
  refine ⟨x, ?_⟩
  by_contra hno
  push Not at hno
  have hinv : ∀ h : f.1.H, (Submodule.span (ZMod (pOf f)) {x}).map (Matrix.toLin' (ρ k h)) ≤
      Submodule.span (ZMod (pOf f)) {x} := by
    intro h
    rw [Submodule.map_span_le]
    intro y hy
    rw [Set.mem_singleton_iff.1 hy, Matrix.toLin'_apply, hno h]
    exact Submodule.subset_span rfl
  rcases hirr ρ hρ _ hinv with hbot | htop
  · have : x ∈ Submodule.span (ZMod (pOf f)) {x} := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at this
    have h1 := congrFun this ⟨0, by omega⟩
    simp [hx] at h1
  · have h1 := finrank_span_le_card (R := ZMod (pOf f)) ({x} : Set (Fin (f.1.d k) → ZMod (pOf f)))
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    simp at h1
    omega

/-- The transporter of a call satisfying the invariant lies in its group. -/
theorem tr_sub {R : TRoot} {f : CallSt} (hf : TInv R f)
    {g : Equiv.Perm (Fin f.1.m)} (hg : g ∈ tr f f.1.m) : ∃ h : f.1.H, h.1 = g := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv : f.1.ValidOver (decFp (pOf f)) 3 := hf.ok.1.2.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  obtain ⟨h, rfl, -⟩ := hg ρ ch hρ hch
  exact ⟨h, rfl⟩

/-- **The candidate cosets of the mark are a correct outcome** (`tensor:affine-reduction`): on a call
satisfying the invariant whose action on `V_k`, `k = kMin`, is determined by the action on the
original spaces, if the mark is moved by a listed generator, the cosets `u_w H_v` cover the
transporter, their generators lie in `H` (at most `L²` of them), and `|H_v| ≤ |H|/2` on the
original spaces. -/
theorem cos1_ok (C : ℕ) {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C → J.base.SpecFp (alg2 J))
    {R : TRoot} {f : CallSt} (hf : TInv R f)
    (hfac : ∀ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ → ∀ σ τ : grp f R.m,
      origRep R f σ = origRep R f τ → ρ (kMin f.1) σ = ρ (kMin f.1) τ)
    (hs : ((marks1 f.1 (kMin f.1)).find? (movedB f.1 (kMin f.1))).isSome = true) :
    CoreOK R f (cos1 alg2 f.1) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv : f.1.ValidOver (decFp (pOf f)) 3 := hf.ok.1.2.2
  have hm : f.1.m = R.m := hf.ok.2
  have hs3 : 3 ≤ f.1.dims.length := by rcases hf.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hk3 := kMin_lt f.1
  have hkl : kMin f.1 < f.1.dims.length := by omega
  have hb : pOf f ^ f.1.d (kMin f.1) ≤ f.1.budget := GroupIso.W4Deep.pd_le_budget hf hk3
  have hp1 : 1 ≤ pOf f := (Fact.out : (pOf f).Prime).one_lt.le
  have hmL : R.m ≤ R.L := hf.m_le
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm hmL
  subst hm
  obtain ⟨ρ, hρ⟩ := hv.rep
  set k := kMin f.1 with hk
  set v := mark1 f.1 with hvdef
  set dv := decVec (decFp (pOf f)) (f.1.d k) v with hdv
  -- the mark is a listed vector, moved by an element of `H`
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.1 hs
  have hvw : v = w0 := by rw [hvdef, mark1, ← hk, hw0, Option.getD_some]
  have hvd : IsDigitVec (pOf f) (f.1.d k) v := by
    rw [hvw]
    exact mem_allVecs_digit hb hp1 (List.mem_of_find?_eq_some hw0)
  have hmv : movedB f.1 k v = true := by rw [hvw]; exact List.find?_some hw0
  obtain ⟨σ0, hσ0⟩ := moved_of_movedB rfl hv hρ hkl hvd hmv
  -- the stabilizer of the mark
  set S : Set (Equiv.Perm (Fin f.1.m)) := {σ | ∃ h : f.1.H, h.1 = σ ∧ ρ k h *ᵥ dv = dv} with hS
  -- the mark transporters
  set Tw : FVec → Set (Equiv.Perm (Fin f.1.m)) := fun w =>
    {σ | ∃ h : f.1.H, h.1 = σ ∧ ρ k h *ᵥ dv = decVec (decFp (pOf f)) (f.1.d k) w} with hTw
  have hspec : ∀ w, TransOutSpec f.1.H (Tw w) (alg2 (evalInst1 f.1 k v w)) := by
    intro w
    have hval := valid1 hf.ok.1 hkl v w 0 0 C
    obtain ⟨ch, hch⟩ := hval.base.2.2.cocycle ρ hρ
    have h1 := halg _ hval ρ hρ ch hch
    have h2 : Tw w = (evalInst1 f.1 k v w).base.Trans
        (decFp (evalInst1 f.1 k v w).base.field.p) ρ ch := by
      ext σ; exact (trans1_iff rfl k v w hch σ).symm
    rw [h2]; exact h1
  -- the group of a nonempty answer is the stabilizer of the mark
  have hgrp : ∀ w u gs, alg2 (evalInst1 f.1 k v w) = some (u, gs) →
      (∃ u', PermRep f.1.m u u' ∧ u' ∈ f.1.H) ∧
      ∃ gs' : List (Equiv.Perm (Fin f.1.m)), List.Forall₂ (PermRep f.1.m) gs gs' ∧
        (∀ g ∈ gs', g ∈ f.1.H) ∧ ∀ h, h ∈ Subgroup.closure {g | g ∈ gs'} ↔ h ∈ f.1.H ∧ h ∈ S := by
    intro w u gs he
    have hsp := hspec w
    rw [he] at hsp
    obtain ⟨u', hu', huH, ⟨h0, rfl, ha0⟩, gs', hgs', hgsH, hcl⟩ := hsp
    refine ⟨⟨_, hu', huH⟩, gs', hgs', hgsH, fun h => ?_⟩
    rw [hcl h]
    constructor
    · rintro ⟨hH, h1, rfl', h2⟩
      refine ⟨hH, ⟨h, hH⟩, rfl, ?_⟩
      have e : h1 = h0 * ⟨h, hH⟩ := Subtype.ext rfl'
      subst e
      exact (coset1_iff (ρ k) ha0 _).1 h2
    · rintro ⟨hH, h1, rfl', h2⟩
      refine ⟨hH, h0 * ⟨h, hH⟩, rfl, ?_⟩
      have e : h1 = ⟨h, hH⟩ := Subtype.ext rfl'
      subst e
      exact (coset1_iff (ρ k) ha0 _).2 h2
  -- the generators of the mark stabilizer
  have hmemA : ∀ x ∈ ans1 alg2 f.1 k v, ∃ w, alg2 (evalInst1 f.1 k v w) = some x := fun x hx => by
    obtain ⟨w, -, hw⟩ := List.mem_filterMap.1 hx
    exact ⟨w, hw⟩
  have hgs0 : PermsOK f.1.m ((ans1 alg2 f.1 k v).headD ([], [])).2 ∧
      (∀ l ∈ ((ans1 alg2 f.1 k v).headD ([], [])).2, ∀ σ, PermRep f.1.m l σ → σ ∈ f.1.H) ∧
      ∀ σ ∈ genGroup f.1.m ((ans1 alg2 f.1 k v).headD ([], [])).2, σ ∈ S := by
    rcases hAe : ans1 alg2 f.1 k v with _ | ⟨⟨u, gs⟩, A'⟩
    · simp only [List.headD_nil]
      refine ⟨fun l hl => by simp at hl, fun l hl => by simp at hl, fun σ hσ => ?_⟩
      have : σ = 1 := by
        have : genGroup f.1.m ([] : List (List ℕ)) = ⊥ := by simp [genGroup]
        rw [this] at hσ; exact hσ
      subst this
      exact ⟨1, rfl, by rw [map_one, one_mulVec]⟩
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
  have hhead : (ans1 alg2 f.1 k v) ≠ [] → ∀ σ, σ ∈ f.1.H → σ ∈ S →
      σ ∈ genGroup f.1.m ((ans1 alg2 f.1 k v).headD ([], [])).2 := by
    intro hne σ hσH hσS
    rcases hAe : ans1 alg2 f.1 k v with _ | ⟨⟨u, gs⟩, A'⟩
    · exact absurd hAe hne
    · simp only [List.headD_cons]
      obtain ⟨w, hw⟩ := hmemA (u, gs) (by rw [hAe]; exact List.mem_cons_self)
      obtain ⟨-, gs', hgs', -, hcl'⟩ := hgrp w u gs hw
      rw [← closure_eq_genGroup hgs']
      exact (hcl' σ).2 ⟨hσH, hσS⟩
  refine ⟨fun a ha => by simp [cos1] at ha, fun _ => ?_, fun _ => ?_⟩
  · refine ⟨fun u hu => ?_, fun l hl => hgs0.1 l (hcm l hl),
      fun l hl σ hσ => hgs0.2.1 l (hcm l hl) σ hσ, le_trans hcl (Nat.mul_le_mul hmL hmL),
      fun g hg => ?_⟩
    · simp only [cos1, List.mem_map] at hu
      obtain ⟨⟨u', gs⟩, hx, rfl⟩ := hu
      obtain ⟨w, hw⟩ := hmemA _ hx
      exact (hgrp w _ _ hw).1
    · obtain ⟨h0, rfl⟩ := tr_sub hf hg
      obtain ⟨w, hwm, hwd⟩ := allVecs_complete hb (ρ k h0 *ᵥ dv)
      have hgT : h0.1 ∈ Tw w := ⟨h0, rfl, hwd.symm⟩
      have hsp := hspec w
      rcases he : alg2 (evalInst1 f.1 k v w) with _ | ⟨u, gs⟩
      · rw [he] at hsp
        exact absurd hgT (hsp _ h0.2)
      · have hmem : (u, gs) ∈ ans1 alg2 f.1 k v := List.mem_filterMap.2 ⟨w, hwm, he⟩
        rw [he] at hsp
        obtain ⟨u', hu', -, ⟨h1, rfl, ha1⟩, -⟩ := hsp
        refine ⟨u, List.mem_map.2 ⟨(u, gs), hmem, rfl⟩, h1.1, hu', ?_⟩
        rw [show cos1 alg2 f.1 = (none, (ans1 alg2 f.1 k v).map Prod.fst,
          compress sgT f.1.m ((ans1 alg2 f.1 k v).headD ([], [])).2) from rfl]
        dsimp only
        rw [hcg]
        refine hhead (List.ne_nil_of_mem hmem) _ (f.1.H.mul_mem (f.1.H.inv_mem h1.2) h0.2) ?_
        refine ⟨h1⁻¹ * h0, rfl, ?_⟩
        have hh : h1 * (h1⁻¹ * h0) = h0 := by group
        exact (coset1_iff (ρ k) ha1 (h1⁻¹ * h0)).1 (by rw [hh]; exact hwd.symm)
  · -- the half order
    refine two_mul_imgCard_le hf.ok _ ⟨σ0, fun τ hτ he => ?_⟩
    have hτS : τ.1 ∈ S := hgs0.2.2 _ (by rw [← hcg]; exact hτ)
    obtain ⟨τ', hτ', hτa⟩ := hτS
    have e1 : τ' = τ := Subtype.ext hτ'
    subst e1
    have e2 := hfac ρ hρ τ' σ0 he
    apply hσ0
    calc ρ k σ0 *ᵥ dv = ρ k τ' *ᵥ dv := congrArg (fun M => M *ᵥ dv) e2.symm
      _ = dv := hτa

/-- **At most `p^{dim V_k}` candidate cosets**, `k = kMin`. -/
theorem length_cos1 {R : TRoot} {f : CallSt} (hf : TInv R f) (alg2 : EvalQTMTInst → TransOut) :
    (cos1 alg2 f.1).2.1.length ≤ pOf f ^ f.1.d (kMin f.1) := by
  have hb : pOf f ^ f.1.d (kMin f.1) ≤ f.1.budget :=
    GroupIso.W4Deep.pd_le_budget hf (kMin_lt f.1)
  have hp1 : 1 ≤ pOf f := hf.ok.1.1.one_lt.le
  simp only [cos1, List.length_map, ans1]
  exact (List.length_filterMap_le _ _).trans (length_allVecs_le hb hp1)

/-- **A moved mark exists** when some element of `H` moves some vector of `V_k`, `k = kMin`. -/
theorem find_movedB_isSome {R : TRoot} {f : CallSt} (hf : TInv R f)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) {x : Fin (f.1.d (kMin f.1)) → ZMod (pOf f)} {h : f.1.H}
    (hx : ρ (kMin f.1) h *ᵥ x ≠ x) :
    ((marks1 f.1 (kMin f.1)).find? (movedB f.1 (kMin f.1))).isSome = true := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv : f.1.ValidOver (decFp (pOf f)) 3 := hf.ok.1.2.2
  have hs3 : 3 ≤ f.1.dims.length := by rcases hf.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hkl : kMin f.1 < f.1.dims.length := by have := kMin_lt f.1; omega
  have hb : pOf f ^ f.1.d (kMin f.1) ≤ f.1.budget :=
    GroupIso.W4Deep.pd_le_budget hf (kMin_lt f.1)
  obtain ⟨w, hwm, hwd⟩ := allVecs_complete hb x
  have hw : movedB f.1 (kMin f.1) w = true := movedB_of_moved rfl hv hρ hkl (h := h)
    (by rw [hwd]; exact hx)
  rw [List.find?_isSome]
  exact ⟨w, hwm, hw⟩

end Spec

/-! ### Arguments with a large classical component

Copied from `W12Glue.two_le_of_largeCl` (`TTI2/Deep/W12Glue/G7.lean`), which this file does not
import, so that the files of Step G7 stay independent of the glue. -/

theorem end_one_comm {K : Type*} [CommRing K] (a b : (Fin 1 → K) →ₗ[K] (Fin 1 → K)) :
    a * b = b * a := by
  apply LinearMap.toMatrix'.injective
  rw [LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem glin_comm_of_eq_one {K : Type*} [CommRing K] {d : ℕ} (hd : d = 1)
    (a b : GLin K (Fin d → K)) : a * b = b * a := by
  subst hd
  ext1
  exact end_one_comm _ _

/-- In a commutative group every central quotient is trivial. -/
theorem centralQuotCard_le_one {G : Type*} [Group G] (hc : ∀ a b : G, a * b = b * a)
    (A N : Subgroup G) : centralQuotCard A N ≤ 1 := by
  classical
  unfold centralQuotCard
  split_ifs with h
  · have hQ : ∀ x y : A ⧸ N.subgroupOf A, x * y = y * x := by
      intro x y
      induction x using QuotientGroup.induction_on with | H a => ?_
      induction y using QuotientGroup.induction_on with | H b => ?_
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1
      exact Subtype.ext (hc a b)
    have htop : Subgroup.center (A ⧸ N.subgroupOf A) = ⊤ := by
      ext x
      simp only [Subgroup.mem_top, iff_true]
      exact Subgroup.mem_center_iff.2 fun y => hQ y x
    rw [htop]
    have : Subsingleton ((A ⧸ N.subgroupOf A) ⧸ (⊤ : Subgroup (A ⧸ N.subgroupOf A))) :=
      QuotientGroup.subsingleton_quotient_top
    rw [Nat.card_unique]
  · omega

/-- **An argument with a large classical component has dimension at least `2`**: on a line the
group `GL_1` is commutative, so `|S/Z(S)| = 1`. -/
theorem two_le_of_largeCl {R : TRoot} {C : ℕ} {f : CallSt} (hf : TInv R f) {k : ℕ}
    (hd : 0 < f.1.d k) (h : GroupIso.W11Deep.LargeCl C f k) : 2 ≤ f.1.d k := by
  by_contra hlt
  have h1 : f.1.d k = 1 := by omega
  obtain ⟨-, -, -, -, hbig⟩ := h
  have hle := lt_of_lt_of_le hbig (centralQuotCard_le_one
    (glin_comm_of_eq_one (K := ZMod (GroupIso.W5Deep.matK f.1 k).p)
      (d := (GroupIso.W5Deep.matK f.1 k).d) h1) _ _)
  have hp : 1 ≤ pOf f ^ (C * origDim f) := Nat.one_le_pow _ _ hf.ok.1.1.pos
  omega

/-- **On a call with `N ≠ 0` every argument is nonzero**: if some `V_k` were zero, so would be
`Z = V_0 ⊗ V_1 ⊗ V_2`. -/
theorem pos_of_not_zeroN {R : TRoot} {f : CallSt} (hf : TInv R f) (hz : ¬ ZeroN f) {k : ℕ}
    (hk : k < 3) : 0 < f.1.d k := by
  by_contra h0
  apply hz
  have h0' : f.1.d k = 0 := by omega
  have hD : f.1.D = 0 := by
    show shapeDim f.1.d f.1.shape = 0
    rw [hf.shape]
    interval_cases k <;> simp [shapeDim, compDim, GroupIso.ThreeTensor.TTI.rootShape, h0']
  rw [ZeroN, Submodule.eq_bot_iff]
  intro v _
  funext i
  exact absurd i.2 (by omega)

end GroupIso.W13G7
