import GroupIso.MTC.Alg.StepSpec
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The point affine transporter along a flag: the whole algorithm

`subsec:lifting` (`prop:affine-transporter-flag`). The algorithm `algT` on the tuple form of the
instances: move the source point to `0` (`initL`, `targetL`), run the loop over the layers
(`loopL`), and forget the matrices of the output.

* `algT_spec`: on data satisfying the hypotheses of `prop:affine-transporter-flag`, the output is
  the complete transporter `Trans_{H,α}(u, v)` (`TransOutSpec`).
* `length_cplL_add`: the number of points of a layer is `q^e` with `e = dim(Q_{j+1}/Q_j)`, so the
  hypothesis `dim(Q_{j+1}/Q_j) ≤ d` and the budget `q^d ≤ budget` bound it.
-/

namespace GroupIso.MTC.Alg

open Equiv Matrix GroupIso.FqLA GroupIso.GroupIsoSec.SmallSubsetAlg

/-! ### Definitions -/

/-- The instances of the point affine transporter, as tuples
`((p, poly), m, gens, D, Lmat, c, flag, u, v, d, budget)` (`ATInst.Tuple`). -/
abbrev ATTup : Type :=
  (ℕ × List ℕ) × ℕ × List (List ℕ) × ℕ × List FMat × List FVec × List (List FVec) × FVec ×
    FVec × ℕ × ℕ

variable (F : FieldPres)

/-- The matrix of the translation by `u`. -/
def transL (D : ℕ) (u : FVec) : FMat := affL F D (idMat F D) u

/-- The matrix of the generator `k` of the action moved to the source point `u`:
`T⁻¹ A_k T`. -/
def genMatL (D : ℕ) (Lmat : List FMat) (c : List FVec) (u : FVec) (k : ℕ) : FMat :=
  matMul F (D + 1) (matMul F (D + 1) (invMat F (D + 1) (transL F D u))
    (affL F D (Lmat.getD k []) (c.getD k []))) (transL F D u)

/-- The initial state: the identity, and the generators with their matrices. -/
def initL (m D : ℕ) (gens : List (List ℕ)) (Lmat : List FMat) (c : List FVec) (u : FVec) : St :=
  some ((List.range m, idMat F (D + 1)),
    (List.range gens.length).map fun k => (gens.getD k [], genMatL F D Lmat c u k))

/-- The target `v - u`. -/
def targetL (D : ℕ) (u v : FVec) : FVec :=
  (mulVecR F (D + 1) (D + 1) (invMat F (D + 1) (transL F D u)) (extL D v)).take D

/-- The output: the witness and the generators, without their matrices. -/
def outL (st : St) : TransOut := st.map fun s => (s.1.1, s.2.map Prod.fst)

/-- **The algorithm** on tuples. -/
def algT (tr : TrPAlg) (sg : SgPAlg) (x : ATTup) : TransOut :=
  outL (loopL tr sg (x.1, x.2.1, x.2.2.2.1, x.2.2.2.2.2.2.1,
      targetL ⟨x.1.1, x.1.2⟩ x.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2.2)
    (initL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.2.1 x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
      x.2.2.2.2.2.2.2.1))

/-! ### Dimensions of the layers -/

variable {F}

theorem length_cplL_add (hF : F.Valid) (D : ℕ) (vs ws : List FVec) :
    (cplL F D vs ws).length + Module.finrank F.K ↥(spanVecs F.dec D ws) =
      Module.finrank F.K ↥(spanVecs F.dec D vs ⊔ spanVecs F.dec D ws) := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  have h1 := finrank_span_eq_card (spanBasis_linearIndependent hF D (vs ++ ws))
  have h2 := finrank_span_eq_card (spanBasis_linearIndependent hF D ws)
  rw [span_range_eq_spanVecs, spanBasis_span hF, spanVecs_append, Fintype.card_fin] at h1
  rw [span_range_eq_spanVecs, spanBasis_span hF, Fintype.card_fin] at h2
  rw [h1, h2, spanBasis_append, List.length_append]

/-! ### The loop -/

section Loop

variable (hF : F.Valid) {m D : ℕ} {H : Subgroup (Perm (Fin m))} {A : AffAct H F.K D}
  {tr : TrPAlg} {sg : SgPAlg} (htr : TrPSpec tr) (hsg : SgSpec sg)
  (flag : List (List FVec)) (t : FVec) (cap : ℕ)
  (hQ : ∀ k ≤ flag.length, A.Invariant (QL F D flag k))
  (hle : ∀ k < flag.length, QL F D flag k ≤ QL F D flag (k + 1))
  (hcap : ∀ k < flag.length,
    F.p ^ ((cplL F D (flag.getD k []) (wsOf flag k)).length * F.deg) ≤ cap)
include hF htr hsg hle hcap

theorem loop_spec_aux (n : ℕ) (hn : n ≤ flag.length) {st : St}
    (hst : Inv A (hQ n hn) (decVec F.dec D t) st) :
    Inv A (hQ 0 (Nat.zero_le _)) (decVec F.dec D t)
      ((List.range n).reverse.foldl (stepL tr sg ((F.p, F.poly), m, D, flag, t, cap)) st) := by
  induction n generalizing st with
  | zero => exact hst
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    exact ih (by omega) (stepL_spec hF htr hsg flag t cap (hQ n (by omega)) (hQ (n + 1) hn)
      (hle n (by omega)) (hcap n (by omega)) hst)

/-- **The loop.** From the coset for `Q_r = Q` to the coset for `Q_0 = 0`. -/
theorem loopL_spec {st : St} (hst : Inv A (hQ _ le_rfl) (decVec F.dec D t) st) :
    Inv A (hQ 0 (Nat.zero_le _)) (decVec F.dec D t)
      (loopL tr sg ((F.p, F.poly), m, D, flag, t, cap) st) :=
  loop_spec_aux hF htr hsg flag t cap hQ hle hcap _ le_rfl hst

end Loop

/-! ### The whole algorithm -/

section Whole

variable (hF : F.Valid) {m : ℕ} {gens : List (List ℕ)} (hperms : PermsOK m gens) {D : ℕ}

include hperms in
theorem decPerm_mem_genGroup {k : ℕ} (hk : k < gens.length) : decPerm m gens[k] ∈ genGroup m gens := by
  obtain ⟨σ, hσ⟩ := hperms _ (List.getElem_mem hk)
  rw [decPerm_eq hσ]
  exact mem_genGroup_of_permRep (List.getElem_mem hk) hσ

include hperms in
/-- The listed generators, as elements of `H = ⟨gens⟩`. -/
noncomputable def gensH : List (genGroup m gens) :=
  (List.finRange gens.length).map fun k : Fin gens.length =>
    ⟨decPerm m gens[k.1], decPerm_mem_genGroup hperms k.2⟩

theorem closure_gensH : Subgroup.closure {x | x ∈ gensH hperms} = ⊤ := by
  apply Subgroup.map_injective (genGroup m gens).subtype_injective
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  conv_rhs => rw [genGroup_eq_closure_decPerm hperms]
  congr 1
  ext σ
  simp only [gensH, Set.mem_image, Set.mem_ofPred_eq, List.mem_map, List.mem_finRange, true_and,
    Subgroup.coe_subtype]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨_, List.getElem_mem k.2, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩

variable {Lmat : List FMat} {c : List FVec} {flag : List (List FVec)} {u v : FVec} {cap : ℕ}
  (A0 : AffAct (genGroup m gens) F.K D)
  (hgen : ∀ (k : ℕ) (hk : k < gens.length),
    A0.mat ⟨decPerm m gens[k], decPerm_mem_genGroup hperms hk⟩ =
      affMat (decMat F.dec D D (Lmat.getD k [])) (decVec F.dec D (c.getD k [])))
  (hQ : ∀ k ≤ flag.length, A0.Invariant (QL F D flag k))
  (hle : ∀ k < flag.length, QL F D flag k ≤ QL F D flag (k + 1))
  (htop : QL F D flag flag.length = ⊤)
  (hcap : ∀ k < flag.length,
    F.p ^ ((cplL F D (flag.getD k []) (wsOf flag k)).length * F.deg) ≤ cap)

include hF in
theorem decMat_transL (u : FVec) :
    decMat F.dec (D + 1) (D + 1) (transL F D u) = affMat 1 (decVec F.dec D u) := by
  rw [transL, decMat_affL hF, decMat_idMat hF]

include hF in
theorem decMat_inv_transL (u : FVec) :
    decMat F.dec (D + 1) (D + 1) (invMat F (D + 1) (transL F D u)) =
      affMat 1 (-decVec F.dec D u) := by
  refine decMat_invMat hF _ _ ?_
  rw [decMat_transL hF, affMat_mul, one_mul, one_mulVec, neg_add_cancel, affMat_one_zero]

include hF in
theorem decVec_targetL (u v : FVec) :
    decVec F.dec D (targetL F D u v) = decVec F.dec D v - decVec F.dec D u := by
  rw [targetL, decVec_take, decVec_mulVecR hF, decVec_extL, decMat_inv_transL hF,
    AffAct.affMat_mulVec_neg, pr_ext]

include hF hgen htop in
theorem init_spec :
    Inv (A0.shift (decVec F.dec D u)) (hQ _ le_rfl)
      (decVec F.dec D (targetL F D u v)) (initL F m D gens Lmat c u) := by
  set A := A0.shift (decVec F.dec D u)
  refine ⟨1, ⟨permRep_range, by rw [decMat_idMat hF, map_one]⟩, by rw [htop]; trivial,
    gensH hperms, ?_, fun g _ => by show _ ∈ QL F D flag flag.length; rw [htop]; trivial, ?_⟩
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [gensH], fun i h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, gensH,
      List.getElem_finRange, Fin.val_cast]
    have hi : i < gens.length := by simpa using h₁
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ hi]
      exact permRep_decPerm (hperms _ (List.getElem_mem hi))
    · rw [genMatL, decMat_matMul hF, decMat_matMul hF, decMat_inv_transL hF, decMat_affL hF,
        decMat_transL hF, AffAct.shift_mat]
      congr 2
      exact (hgen i hi).symm
  · rw [closure_gensH hperms]
    symm
    ext g
    simp only [Subgroup.mem_top, iff_true]
    show A.c g ∈ QL F D flag flag.length
    rw [htop]; trivial

variable {tr : TrPAlg} {sg : SgPAlg} (htr : TrPSpec tr) (hsg : SgSpec sg)

include hF htr hsg hgen hQ hle htop hcap in
/-- **Correctness of the algorithm.** On data satisfying the hypotheses of
`prop:affine-transporter-flag`, the output is the complete transporter `Trans_{H,α}(u, v)`. -/
theorem algT_spec :
    TransOutSpec (genGroup m gens)
      {σ | ∃ h : genGroup m gens, h.1 = σ ∧ A0.act h (decVec F.dec D u) = decVec F.dec D v}
      (outL (loopL tr sg ((F.p, F.poly), m, D, flag, targetL F D u v, cap)
        (initL F m D gens Lmat c u))) := by
  set A := A0.shift (decVec F.dec D u)
  have hQ' : ∀ k ≤ flag.length, A.Invariant (QL F D flag k) := hQ
  have hfin := loopL_spec hF htr hsg flag (targetL F D u v) cap hQ' hle hcap
    (init_spec hF hperms A0 hgen hQ' htop)
  rw [decVec_targetL hF] at hfin
  have hact : ∀ h : genGroup m gens, A.act h 0 = A0.act h (decVec F.dec D u) - decVec F.dec D u :=
    fun h => by rw [AffAct.shift_act, zero_add]
  generalize loopL tr sg _ _ = st at hfin ⊢
  rcases st with _ | ⟨⟨a, Aa⟩, gens'⟩
  · rintro σ hσ ⟨h, rfl, hh⟩
    apply hfin h
    rw [QL_zero, Submodule.mem_bot, hact, hh, sub_self]
  · obtain ⟨ha, haOK, hat, gs, hgsOK, -, hgscl⟩ := hfin
    rw [QL_zero, Submodule.mem_bot, sub_eq_zero, hact, sub_left_inj] at hat
    refine ⟨ha.1, haOK.1, ha.2, ⟨ha, rfl, hat⟩, gs.map Subtype.val, ?_, ?_, fun h => ?_⟩
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hgsOK.imp fun _ _ hOK => hOK.1
    · intro g hg
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg
      exact x.2
    · have hset : {x | x ∈ gs.map Subtype.val} = (genGroup m gens).subtype '' {x | x ∈ gs} := by
        ext x; simp
      rw [hset, ← MonoidHom.map_closure, hgscl]
      constructor
      · rintro ⟨g, hg, rfl⟩
        refine ⟨g.2, ha * g, rfl, ?_⟩
        have hg0 : A.act g 0 = 0 := by
          have := (AffAct.mem_stab _ g).1 hg
          rwa [QL_zero, Submodule.mem_bot] at this
        have := A.act_mul ha g 0
        rw [hg0, hact, hact, hat] at this
        rw [← sub_left_inj, ← this]
      · rintro ⟨hH, k, hk, hkv⟩
        have hk' : k = ha * ⟨h, hH⟩ := Subtype.ext hk
        refine ⟨⟨h, hH⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, AffAct.mem_stab, QL_zero, Submodule.mem_bot]
        have h1 : A.act (ha * ⟨h, hH⟩) 0 = A.act ha 0 := by
          rw [← hk', hact, hact, hkv, hat]
        rw [A.act_mul] at h1
        have h2 := congrArg (A.act ha⁻¹) h1
        rwa [AffAct.act_inv_act, AffAct.act_inv_act] at h2

end Whole

end GroupIso.MTC.Alg
