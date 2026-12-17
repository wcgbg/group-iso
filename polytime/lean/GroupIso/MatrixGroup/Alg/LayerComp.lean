import GroupIso.MatrixGroup.Alg.LayerOps

/-!
# `app:matrix-layer`: the components algorithm

`app:matrix-layer`, with the operations of `app:matrix-operations`. Given
generators of `A ≤ GL(d, p)`, `compAlg` lists generators of the components of `A`:

1. a composition series `A = P_0 ▷ P_1 ▷ ⋯ ▷ P_{t-1} = 1` (`serM`, `Cited.kl90_compositionSeries`);
2. for each `i < t - 1`, the centraliser `C_i = C_{P_i}(P_{i+1})` of the normal subgroup
   `P_{i+1} ⊴ P_i` (`cenM`, `Cited.kl90_centralizer`);
3. its derived subgroup `[C_i, C_i]` (`derM`, `Cited.sims71_normalClosure`);
4. the nontrivial ones (`nontriv`: some generator moves a vector).

`compAlg_spec`: the listed groups are exactly the components, each listed once. The group theory is
in `GroupIso.MatrixGroup.Alg.LayerGroup`: `C_i ∩ P_{i+1}` is central in `C_i` and `C_i/(C_i ∩
P_{i+1})` is trivial or simple, so `[C_i, C_i]` is trivial or quasisimple; a component
not contained in `P_{i+1}` but contained in `P_i` centralises `P_{i+1}` and equals `[C_i, C_i]`.

-/

namespace GroupIso.MatrixGroup.W3Layer

open Turing.MultiTapeTM GroupIso.MatrixGroup.LCLinks GroupIso.GroupIsoSec.ModAlg

/-! ### The algorithm -/

/-- Some listed matrix moves a vector: the generated group is nontrivial. -/
def nontriv (c : Ctx) (gs : List FMat) : Bool :=
  gs.any fun M => !(vecPermL c.1 c.2.1 c.2.2 M == List.range (deg c))

/-- The derived subgroup of `C_{P_i}(P_{i+1})`, for the series `ser`. -/
def stepD (cen : QuotGrp × List (List ℕ) → ElemsOut) (nc : PermGrp × List (List ℕ) → ElemsOut)
    (cs : Ctx × List (List FMat)) (i : ℕ) : List FMat :=
  derM nc cs.1 (cenM cen cs.1 (cs.2.getD i [], cs.2.getD (i + 1) []))

/-- **The components algorithm**, given the cited operations. -/
def compAlg (cs : QuotGrp → List ElemsOut) (cen : QuotGrp × List (List ℕ) → ElemsOut)
    (nc : PermGrp × List (List ℕ) → ElemsOut) (I : MatGrpInst) : List (List FMat) :=
  ((List.range ((serM cs (I.p, I.d, I.budget) I.gens).length - 1)).map
    (stepD cen nc ((I.p, I.d, I.budget), serM cs (I.p, I.d, I.budget) I.gens))).filter
    (nontriv (I.p, I.d, I.budget))

/-! ### Correctness -/

section Spec

variable {p : ℕ} [Fact p.Prime] {d b : ℕ}

theorem permRep_range (m : ℕ) : PermRep m (List.range m) 1 :=
  ⟨List.length_range, fun i => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_range]; exact i.2), List.getElem_range]
    rfl⟩

theorem permRep_list_unique {m : ℕ} {l l' : List ℕ} {σ : Equiv.Perm (Fin m)}
    (h : PermRep m l σ) (h' : PermRep m l' σ) : l = l' := by
  apply List.ext_getElem (h.1.trans h'.1.symm)
  intro i hi hi'
  have hm : i < m := h.1 ▸ hi
  have e1 := h.2 ⟨i, hm⟩
  have e2 := h'.2 ⟨i, hm⟩
  rw [List.getD_eq_getElem _ _ hi] at e1
  rw [List.getD_eq_getElem _ _ hi'] at e2
  rw [e1, e2]

/-- **The nontriviality test**: for lifts, `nontriv` holds exactly when the generated group is
nontrivial. -/
theorem nontriv_iff (hb : p ^ d ≤ b) {H : Subgroup (GLin (ZMod p) (Vec p d))} {gs : List FMat}
    (h : LiftsOK p d H gs) : nontriv (p, d, b) gs = true ↔ matGroup p d gs ≠ ⊥ := by
  obtain ⟨es, hes, -⟩ := exists_forall₂_lifts h
  rw [matGroup_eq_closure hes, Ne, Subgroup.closure_eq_bot_iff]
  simp only [nontriv, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne,
    ne_eq, Set.subset_def, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_forall]
  constructor
  · rintro ⟨M, hM, hne⟩
    obtain ⟨e, he, hMe⟩ := forall₂_mem_left hes hM
    refine ⟨e, he, fun he1 => hne ?_⟩
    have h1 := vecPermL_rep hb hMe
    rw [he1, map_one] at h1
    exact permRep_list_unique h1 (permRep_range _)
  · rintro ⟨e, he, hne⟩
    obtain ⟨M, hM, hMe⟩ := forall₂_mem_right hes he
    refine ⟨M, hM, fun heq => hne ?_⟩
    have h1 := vecPermL_rep hb hMe
    rw [heq] at h1
    exact vecHom_injective hb ((h1.unique (permRep_range _)).trans (map_one _).symm)

theorem liftsOK_gens (I : MatGrpInst) (hI : I.Valid) : LiftsOK I.p I.d I.H I.gens := by
  have : Fact I.p.Prime := ⟨hI.prime⟩
  exact fun M hM => ⟨hI.gens M hM, Alg.gen_mem I.gens hI.gens hM⟩

theorem liftsOK_getD {H : Subgroup (GLin (ZMod p) (Vec p d))} {L : List (List FMat)}
    (h : ∀ X ∈ L, LiftsOK p d H X) (i : ℕ) : LiftsOK p d H (L.getD i []) := by
  rcases lt_or_ge i L.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]
    intro M hM
    simp at hM

/-- The specification of one step: lifts generating `[C_{P_i}(P_{i+1}), C_{P_i}(P_{i+1})]`. -/
theorem stepD_spec (hb : p ^ d ≤ b) {cs : QuotGrp → List ElemsOut} (hcs : CompSpecA cs)
    {cen : QuotGrp × List (List ℕ) → ElemsOut} (hcen : CenSpecA cen)
    {nc : PermGrp × List (List ℕ) → ElemsOut} (hnc : NCSpecA nc)
    {H : Subgroup (GLin (ZMod p) (Vec p d))} {gs : List FMat} (h : LiftsOK p d H gs) {i : ℕ}
    (hi : i + 1 < (serM cs (p, d, b) gs).length) :
    LiftsOK p d H (stepD cen nc ((p, d, b), serM cs (p, d, b) gs) i) ∧
      matGroup p d (stepD cen nc ((p, d, b), serM cs (p, d, b) gs) i) =
        compD (fun i => matGroup p d ((serM cs (p, d, b) gs).getD i [])) i := by
  obtain ⟨hser, hcomp⟩ := serM_spec hb hcs h
  have hstep := hcomp.step i hi
  obtain ⟨hC, hCeq⟩ := cenM_spec hb hcen (liftsOK_getD hser i) (liftsOK_getD hser (i + 1))
    hstep.le hstep.normal
  obtain ⟨hD, hDeq⟩ := derM_spec hb hnc hC
  exact ⟨hD, by rw [stepD, hDeq, hCeq]; rfl⟩

/-- **Correctness of `compAlg`**: the listed groups are exactly the components of `A`, each
listed once, by lifts in `A`. -/
theorem compAlg_spec {cs : QuotGrp → List ElemsOut} (hcs : CompSpecA cs)
    {cen : QuotGrp × List (List ℕ) → ElemsOut} (hcen : CenSpecA cen)
    {nc : PermGrp × List (List ℕ) → ElemsOut} (hnc : NCSpecA nc) (I : MatGrpInst)
    (hI : I.Valid) :
    (∀ c ∈ compAlg cs cen nc I, LiftsOK I.p I.d I.H c ∧
      ((matGroup I.p I.d c).subgroupOf I.H).IsSubnormal ∧ IsQuasisimple (matGroup I.p I.d c)) ∧
    (∀ Q : Subgroup (GLin (ZMod I.p) (Vec I.p I.d)), Q ≤ I.H → (Q.subgroupOf I.H).IsSubnormal →
      IsQuasisimple Q → ∃ c ∈ compAlg cs cen nc I, matGroup I.p I.d c = Q) ∧
    (compAlg cs cen nc I).Pairwise fun c c' => matGroup I.p I.d c ≠ matGroup I.p I.d c' := by
  have : Fact I.p.Prime := ⟨hI.prime⟩
  have hb : I.p ^ I.d ≤ I.budget := hI.budget
  have hgens := liftsOK_gens I hI
  obtain ⟨-, hcomp⟩ := serM_spec hb hcs hgens
  set ser := serM cs (I.p, I.d, I.budget) I.gens with hser
  set P := fun i => matGroup I.p I.d (ser.getD i []) with hP
  have hH : matGroup I.p I.d I.gens = I.H := rfl
  rw [hH] at hcomp
  have hcompAlg : compAlg cs cen nc I = ((List.range (ser.length - 1)).map
      (stepD cen nc ((I.p, I.d, I.budget), ser))).filter (nontriv (I.p, I.d, I.budget)) := rfl
  have hspec : ∀ i, i + 1 < ser.length →
      LiftsOK I.p I.d I.H (stepD cen nc ((I.p, I.d, I.budget), ser) i) ∧
        matGroup I.p I.d (stepD cen nc ((I.p, I.d, I.budget), ser) i) = compD P i :=
    fun i hi => stepD_spec hb hcs hcen hnc hgens hi
  have hmem : ∀ c ∈ compAlg cs cen nc I, ∃ i, i + 1 < ser.length ∧
      c = stepD cen nc ((I.p, I.d, I.budget), ser) i ∧ compD P i ≠ ⊥ := by
    intro c hc
    rw [hcompAlg, List.mem_filter, List.mem_map] at hc
    obtain ⟨⟨i, hi, rfl⟩, hnt⟩ := hc
    rw [List.mem_range] at hi
    have hi' : i + 1 < ser.length := by omega
    refine ⟨i, hi', rfl, ?_⟩
    rw [← (hspec i hi').2]
    exact (nontriv_iff hb (hspec i hi').1).1 hnt
  refine ⟨fun c hc => ?_, fun Q hQA hQs hQq => ?_, ?_⟩
  · obtain ⟨i, hi, rfl, hne⟩ := hmem c hc
    obtain ⟨hsub, hq⟩ := series_comp hcomp hi hne
    rw [(hspec i hi).2]
    exact ⟨(hspec i hi).1, (subnIn_iff_isSubnormal hsub.le).1 hsub, hq⟩
  · obtain ⟨i, hi, hiQ⟩ := series_complete hcomp hQq ((subnIn_iff_isSubnormal hQA).2 hQs)
    refine ⟨stepD cen nc ((I.p, I.d, I.budget), ser) i, ?_, by rw [(hspec i hi).2, hiQ]⟩
    rw [hcompAlg, List.mem_filter, List.mem_map]
    refine ⟨⟨i, List.mem_range.2 (by omega), rfl⟩, (nontriv_iff hb (hspec i hi).1).2 ?_⟩
    rw [(hspec i hi).2, hiQ]
    intro hbot
    obtain ⟨x, hx, y, hy, hxy⟩ := hQq.exists_ne_comm
    rw [hbot, Subgroup.mem_bot] at hx hy
    rw [hx, hy] at hxy
    exact hxy rfl
  · rw [hcompAlg, List.pairwise_filter, List.pairwise_map]
    refine (List.pairwise_lt_range (n := ser.length - 1)).imp_of_mem fun {i j} hi hj hij hnti hntj => ?_
    rw [List.mem_range] at hi hj
    have hi' : i + 1 < ser.length := by omega
    have hj' : j + 1 < ser.length := by omega
    rw [(hspec i hi').2, (hspec j hj').2]
    refine series_ne hcomp hij hj' ?_
    rw [← (hspec i hi').2]
    exact (nontriv_iff hb (hspec i hi').1).1 hnti

end Spec

end GroupIso.MatrixGroup.W3Layer
