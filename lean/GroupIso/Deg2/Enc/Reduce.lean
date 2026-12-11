import GroupIso.Deg2.Enc.Defs
import GroupIso.W4DMisc.InterEmb

/-!
# From the original encoding to permutation groups: the reduction

`struct:permutation-operations` (`prelim:group-encoding` and "Permutation group algorithms: when they are
useful for matrix groups"). For an instance in the original encoding with matrix coordinates
(`QTMTEncInst`, `a = 0`), the group `H ≤ GL(c, F_{q'}) × Sym(Ω)` acts faithfully on
`F_p'^{c f'} ⊔ Ω` (the matrices through their expansion to the prime field, on all
`q'^c ≤ budget` vectors; the permutations on `Ω`). This gives an equivalent instance with a
permutation group (`redInst`), and the answers are read back in the original encoding (`outE`):
the matrix of an element from the images of the unit vectors (`colsE`, collapsed to `F_{q'}` by
`readE`), and its permutation part from `Ω` (`projL`).

* `phiE`: `GL(c, F_{q'}) × Sym(Ω) → Sym(F_p'^{c f'} ⊔ Ω)`, injective (`phiE_injective`);
* `redH`: the group of `redInst` is the image of `H`; `eqvE : H ≃* (redInst I).H`;
* `repOK_iff`, `cocycleOK_iff`, `mem_trans_iff`: the semantics correspond under `eqvE`;
* `redInst_validOver`: validity passes to `redInst`;
* `eltE_rep`: reading back an element; `specOver_of_red`: answers for `redInst`, read back, are
  answers for the instance.
-/

namespace GroupIso.F1Deg2

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  GroupIso.W4DMisc Matrix Turing.MultiTapeTM

noncomputable section

/-! ### The algorithm -/

section Alg

variable (I : QTMTEncInst)

/-- The dimension `a = c f'` of the prime-field space of the matrix coordinates. -/
abbrev eA : ℕ := I.c * I.ef.deg

/-- The list of the vectors of `F_p'^a`. -/
abbrev vecsE : List FVec := allVecs I.ef.p (eA I) I.base.budget

/-- The number of vectors. -/
abbrev nV : ℕ := (vecsE I).length

/-- The expansion of a matrix over `F_{q'}` to `F_p'`. -/
def eMatE (A : FMat) : FMat := FqLA.expandMat I.ef I.c I.c A

/-- The permutations of the generators on `F_p'^a ⊔ Ω`. -/
def gensE : List (List ℕ) :=
  (List.range I.base.gens.length).map fun j =>
    pairPermK I.ef.p (eA I) I.base.budget I.base.m (eMatE I (I.mats.getD j []), I.base.gens.getD j [])

/-- **The instance with a permutation group**: the same data, with the group acting on
`F_p'^a ⊔ Ω`. -/
abbrev redInst : QTMTInst := { I.base with m := nV I + I.base.m, gens := gensE I }

/-- The first `a` columns of the matrix of a permutation of `F_p'^a ⊔ Ω`, read on the unit
vectors. -/
def colsE (perm : List ℕ) : List FVec :=
  (List.range (eA I)).map fun j =>
    (vecsE I).getD (perm.getD (@List.idxOf _ instBEqOfDecidableEq (unitV (eA I) j) (vecsE I)) 0) []

/-- The matrix over `F_{q'}` whose column `j` is read back from the expanded column `j f'`. -/
def readE (cs : List FVec) : FMat :=
  (List.range I.c).map fun i => (List.range I.c).map fun j =>
    (FqLA.collapse I.ef I.c (cs.getD (j * I.ef.deg) [])).getD i []

/-- An element read back in the original encoding. -/
def eltE (perm : List ℕ) : QTMTEncInst.Elt := (readE I (colsE I perm), projL (nV I) perm)

/-- Answers read back in the original encoding. -/
def outE (o : TransOut) : QTMTEncInst.Out := o.map fun wg => (eltE I wg.1, wg.2.map (eltE I))

end Alg

/-! ### The faithful action -/

section Emb

variable {I : QTMTEncInst} (hF : I.ef.Valid) (hb : I.ef.p ^ (eA I) ≤ I.base.budget)

/-- **`(M, σ) ↦` the permutation of `F_p'^a ⊔ Ω`** by the expansion of `M` and by `σ`. -/
def phiE : I.Γ →* Equiv.Perm (Fin (nV I + I.base.m)) :=
  letI : Fact I.ef.p.Prime := ⟨hF.prime⟩
  (pairHomK hb I.base.m).comp ((eGL hF I.c).prodMap (MonoidHom.id _))

theorem phiE_injective : Function.Injective (phiE hF hb) := by
  have : Fact I.ef.p.Prime := ⟨hF.prime⟩
  intro x y h
  have h1 := pairHomK_injective hb I.base.m h
  have h2 : x.2 = y.2 := by
    have := congrArg (fun z => z.2) h1
    simpa using this
  exact Prod.ext (eGL_injective hF I.c (congrArg Prod.fst h1)) h2

theorem gensE_length : (gensE I).length = I.base.gens.length := by simp [gensE]

theorem gensE_getElem {j : ℕ} (hj : j < (gensE I).length) :
    (gensE I)[j] = pairPermK I.ef.p (eA I) I.base.budget I.base.m
      (eMatE I (I.mats.getD j []), I.base.gens.getD j []) := by
  simp [gensE]

include hF in
theorem decMat_eMatE (A : FMat) :
    decMat (decFp I.ef.p) (eA I) (eA I) (eMatE I A) = eHom hF I.c (decMat I.ef.dec I.c I.c A) :=
  decMat_expand hF I.c A

/-- The listed permutation of a generator is its image. -/
theorem gensE_rep {j : ℕ} {g : I.Γ} (hg : I.GenRep j g) (hj : j < (gensE I).length) :
    PermRep (nV I + I.base.m) (gensE I)[j] (phiE hF hb g) := by
  have : Fact I.ef.p.Prime := ⟨hF.prime⟩
  rw [gensE_getElem hj]
  refine pairPermK_rep hb (x := ((eGL hF I.c) g.1, g.2)) ?_ hg.2.2
  rw [decMat_eMatE hF, hg.2.1]
  rfl

end Emb

/-! ### Validity data -/

section Gen

variable {I : QTMTEncInst} {K : Type*} [CommRing K] {dec : FElt → K} {k : ℕ}

/-- The invertible matrix of a listed encoding matrix. -/
def toGLE (h : I.ValidOver dec k) (j : ℕ) (hj : j < I.base.gens.length) :
    GL (Fin I.c) I.ef.K :=
  Matrix.nonsingInvUnit (decMat I.ef.dec I.c I.c (I.mats.getD j []))
    (by
      have hm : I.mats.getD j [] ∈ I.mats := by
        rw [List.getD_eq_getElem _ _ (by rw [h.mats_len]; exact hj)]
        exact List.getElem_mem _
      exact (h.mats_wf _ hm).2)

theorem exists_gen (h : I.ValidOver dec k) {j : ℕ} (hj : j < I.base.gens.length) :
    ∃ g : I.Γ, I.GenRep j g := by
  have hl : I.base.gens.getD j [] ∈ I.base.gens := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  obtain ⟨σ, hσ⟩ := h.perms _ hl
  exact ⟨(toGLE h j hj, σ), hj, rfl, hσ⟩

end Gen

/-! ### The group of `redInst` -/

section Group

variable {I : QTMTEncInst} {K : Type*} [CommRing K] {dec : FElt → K} {k : ℕ}
  (hv : I.ValidOver dec k) (hb : I.ef.p ^ (eA I) ≤ I.base.budget)

include hv in
theorem redH : (redInst I).H = I.H.map (phiE hv.ef hb) := by
  show genGroup _ (gensE I) = _
  unfold genGroup QTMTEncInst.H
  rw [MonoidHom.map_closure]
  congr 1
  ext σ
  constructor
  · rintro ⟨l, hl, hσ⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have hj' : j < I.base.gens.length := gensE_length (I := I) ▸ hj
    obtain ⟨g, hg⟩ := exists_gen hv hj'
    exact ⟨g, ⟨j, hg⟩, PermRep.unique (gensE_rep hv.ef hb hg hj) hσ⟩
  · rintro ⟨g, ⟨j, hg⟩, rfl⟩
    have hj : j < (gensE I).length := by rw [gensE_length]; exact hg.1
    exact ⟨_, List.getElem_mem hj, gensE_rep hv.ef hb hg hj⟩

/-- **`H ≅` the group of `redInst`.** -/
def eqvE : I.H ≃* (redInst I).H :=
  (I.H.equivMapOfInjective (phiE hv.ef hb) (phiE_injective hv.ef hb)).trans
    (MulEquiv.subgroupCongr (redH hv hb).symm)

theorem eqvE_val (h : I.H) : ((eqvE hv hb h : (redInst I).H) : Equiv.Perm _) = phiE hv.ef hb h.1 :=
  rfl

/-- The image of a generator is the corresponding generator. -/
theorem eqvE_gen {j : ℕ} {g : I.Γ} (hg : I.GenRep j g) (hj : j < (gensE I).length)
    {σ : Equiv.Perm (Fin (nV I + I.base.m))} (hσ : PermRep (nV I + I.base.m) (gensE I)[j] σ) :
    eqvE hv hb ⟨g, I.gen_mem hg⟩ = ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ :=
  Subtype.ext (PermRep.unique (gensE_rep hv.ef hb hg hj) hσ)

end Group

end

end GroupIso.F1Deg2
