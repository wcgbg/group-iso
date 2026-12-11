import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.XEqs

/-!
# Degree two with trivial coefficients: coordinates of the tensor modules

Supporting lemmas for the grade instances through `κ` and `λ` (`group:degree-two`): their tensor
modules `D ⊗ C^*` and `(D ⊗ C^*) ⊗ V^*` append dual factors to the single argument `D = Z_B` of
an instance of degree two (`Valid.single`), so their actions are computed slice by slice
(`slice_mulVec_append'`, `Prelim/TensorMatrixValues.lean`). This file collects:

* `d0_eq`, `shape_eq`: the shape of `Z_B` and its dimension `D = d_0`;
* `slice_sum`, `slice_smul`, `slice_vv`: slices are linear;
* `mv_dual_hom`: the matrix of a dual factor whose representation is a reindexed homomorphism;
* `coordFunK_inv_sEltK`: the action on `Hom(K, F_p)` evaluated at the dual elements;
* `matD`, `decMat_matD`: the listed matrices of `α_0`, in normal form.
-/

namespace GroupIso.GroupIsoSec.CohomAlg6

open Turing.MultiTapeTM GroupIso.CayleyTable Matrix GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3 GroupIso.GroupIsoSec.CohomAlg4

/-- The listed matrix of `α_0(g)` for the generator with index `g`, in normal form (the identity
when `alphaΓ` lists no row for `g`, as in `HomOnGens`). -/
def matD (p D : ℕ) (alphaΓ : List (List FMat)) (g : ℕ) : FMat :=
  if g < alphaΓ.length then normMat p D (matAt alphaΓ g 0) else idMat D

/-! ### Slices -/

section Slices

variable {K : Type*} [AddCommMonoid K]

theorem vv_sum {N : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin N → K) (k : ℕ) :
    vv (∑ i ∈ s, v i) k = ∑ i ∈ s, vv (v i) k := by
  unfold vv
  split
  · simp [Finset.sum_apply]
  · simp

theorem slice_sum {R D N : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin N → K) (l : ℕ) :
    slice R D (∑ i ∈ s, v i) l = ∑ i ∈ s, slice R D (v i) l := by
  funext a
  simp only [slice, Finset.sum_apply]
  exact vv_sum s v _

theorem slice_smul {S : Type*} [SMulZeroClass S K] {R D N : ℕ} (c : S) (v : Fin N → K) (l : ℕ) :
    slice R D (c • v) l = c • slice R D v l := by
  funext a
  simp only [slice, vv, Pi.smul_apply]
  split <;> simp

end Slices

/-! ### Dual factors -/

section Dual

variable {K : Type*} [CommRing K]

/-- The matrix of a dual factor whose representation is a reindexed homomorphism `R`: the entry
`(m, m')` is `R(g⁻¹)_{m' m}`. -/
theorem mv_dual_hom {H : Type*} [Group H] (p : ℕ) (d' : ℕ → ℕ)
    (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) K) (i s : ℕ) (h : s = d' i)
    (R : H →* Matrix (Fin s) (Fin s) K) (g : H)
    (hM : M' i = reindex (finCongr h) (finCongr h) (R g)) (m m' : ℕ) (hm : m < s)
    (hm' : m' < s) :
    mv (factorMat p d' M' ⟨i, true, 0⟩) m m' = R g⁻¹ ⟨m', hm'⟩ ⟨m, hm⟩ := by
  rw [mv_factorMat_dual, hM, mv_inv_reindex]
  have hinv : (R g)⁻¹ = R g⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [hinv]
  exact mv_fin _ ⟨m', hm'⟩ ⟨m, hm⟩

end Dual

/-! ### Instances of degree two -/

section Deg2

variable {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 2)
include hI hj

theorem shape_eq : I.shape = [[⟨0, false, 0⟩]] := (hI.single hj).1

/-- The dimension of `Z_B = V_1` is `d_0`. -/
theorem d0_eq : I.d 0 = I.D := by
  simp [CohomTransInst.D, shape_eq hI hj, shapeDim, compDim]

theorem gD_eq_d0 : gD I = I.d 0 := by
  rw [gD_eq hI, d0_eq hI hj]

theorem dims_sum : I.dims.sum = I.d 0 := by
  have h := (hI.single hj).2.1
  obtain ⟨a, ha⟩ : ∃ a, I.dims = [a] := List.length_eq_one_iff.1 h
  simp [CohomTransInst.d, ha]

end Deg2

/-! ### The action on `Hom(K, F_p)` at the dual elements -/

section HomK

variable {p : ℕ} [Fact p.Prime] {T : CayleyTable} (hT : IsGroupTable T)
  {K : letI := hT.group; Subgroup (TableGroup T)} {Kl : List ℕ}
  (hKl : ∀ x : TableGroup T, x.1 ∈ Kl ↔ x ∈ K)

theorem coordFunK_inv_sEltK {H : Type*} [Group H] (β : H →* TableAut hT)
    (hβ : ∀ g, letI := hT.group; ∀ x ∈ K, β g x ∈ K) (g : H) (m m' : Fin (rkK p T Kl)) :
    coordFunK p T Kl ((β g)⁻¹ (sEltK hT hKl m)) m' = repVHomK hT hKl β hβ g⁻¹ m' m := by
  rw [show (β g)⁻¹ = β g⁻¹ from (map_inv β g).symm,
    coordFunK_repVHomK hT hKl β hβ g⁻¹ (sEltK_mem hT hKl m), coordFunK_sEltK]
  simp [mulVec, dotProduct, Pi.single_apply]

end HomK

/-! ### The listed matrices of `α_0` -/

theorem decMat_matD {p : ℕ} [Fact p.Prime] {d D : ℕ} (h : d = D) (alphaΓ : List (List FMat))
    (g : ℕ) {A : Matrix (Fin d) (Fin d) (ZMod p)}
    (hA : A = (alphaΓ.map fun r => decMat (decFp p) d d (r.getD 0 [])).getD g 1) :
    decMat (decFp p) D D (matD p D alphaΓ g) = reindex (finCongr h) (finCongr h) A := by
  subst h
  rw [hA, matD]
  simp only [reindex_apply, finCongr_refl, Equiv.refl_symm, Equiv.coe_refl, submatrix_id_id]
  split_ifs with hg
  · rw [H1Triv.decMat_normMat, List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map,
      matAt, List.getD_eq_getElem _ _ hg]
  · rw [List.getD_eq_default _ _ (by simpa using hg), H1Triv.decMat_idMat]

/-! ### Well-formed listed matrices -/

section WF

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem wf_sq (n : ℕ) (F : ℕ → ℕ → ℕ) (hF : ∀ x y, F x y < p) :
    WellFormedMat p 1 n n ((List.range n).map fun x => (List.range n).map fun y => [F x y]) := by
  refine ⟨by simp, fun row hrow => ?_⟩
  simp only [List.mem_map, List.mem_range] at hrow
  obtain ⟨x, -, rfl⟩ := hrow
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨y, -, rfl⟩ := he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact hF x y⟩

theorem wf_matD (D : ℕ) (alphaΓ : List (List FMat)) (g : ℕ) :
    WellFormedMat p 1 D D (matD p D alphaΓ g) := by
  unfold matD
  split_ifs
  · exact wf_sq D _ fun x y => Nat.mod_lt _ hp.out.pos
  · exact wf_sq D _ fun x y => by split_ifs <;> [exact hp.out.one_lt; exact hp.out.pos]

theorem wf_repV (hs : List FVec) (ss βl : List ℕ) :
    WellFormedMat p 1 hs.length hs.length (repV p hs ss βl) :=
  wf_sq hs.length _ fun _ _ => hval_lt _ _ _

end WF

end GroupIso.GroupIsoSec.CohomAlg6
