import GroupIso.ThreeTensor.Alg3.CubicTgtDefs
import GroupIso.ThreeTensor.Alg3.PairingInstMath

/-!
# The cubic targets of `cubic:detection`: the invariant forms

`tensor:defining-fields-prime-field-pairing-coordinates`: the spaces `B_i = (X_j^* ⊗ X_k^*)^D` of invariant bilinear forms. The
computed forms `formsJK` (a basis of the kernel of `invRows`) span exactly the forms `β` with
`A_sᵀ β B_s = β` for the listed generator matrices `A_s`, `B_s` (`span_formsJK`).
-/

namespace GroupIso.W4Cubic

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.GroupIsoSec.CohomAlg2

variable {p : ℕ} [hp : Fact p.Prime]

/-- The forms `β` with `A_sᵀ β B_s = β` for every listed pair of matrices. -/
def invSub (dj dk : ℕ) (As Bs : List FMat) : Submodule (ZMod p) (Matrix (Fin dj) (Fin dk) (ZMod p)) where
  carrier := {β | ∀ s < As.length, (decMat (decFp p) dj dj (As.getD s []))ᵀ * β *
    decMat (decFp p) dk dk (Bs.getD s []) = β}
  add_mem' {β β'} hβ hβ' s hs := by
    rw [Matrix.mul_add, Matrix.add_mul, hβ s hs, hβ' s hs]
  zero_mem' s _ := by simp
  smul_mem' c β hβ s hs := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hβ s hs]

theorem decMat_unflatL (r c : ℕ) (v : FVec) :
    decMat (decFp p) r c (unflatL p r c v) = (flatE r c).symm (decVec (decFp p) (r * c) v) := by
  ext x y
  rw [flatE_symm_apply]
  simp only [decMat, unflatL, decVec]
  rw [getD_map_range _ _ x.2, getD_map_range _ _ y.2, decFp_singleton, cast_md]
  congr 2
  simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

/-- A matrix-vector product vanishes iff every row is orthogonal to the vector. -/
theorem mulVec_eq_zero_iff_rows (m : ℕ) (K : FMat) (v : Fin m → ZMod p) :
    decMat (decFp p) K.length m K *ᵥ v = 0 ↔
      ∀ row ∈ K, ∑ c : Fin m, decFp p (row.getD c []) * v c = 0 := by
  constructor
  · intro h row hrow
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    have := congrFun h ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, decMat, Pi.zero_apply] at this
    rwa [List.getD_eq_getElem _ _ hi] at this
  · intro h
    funext i
    simp only [Matrix.mulVec, dotProduct, decMat, Pi.zero_apply]
    rw [List.getD_eq_getElem _ _ i.2]
    exact h _ (List.getElem_mem i.2)

theorem natCast_sub_one : (((p - 1 : ℕ) : ℕ) : ZMod p) = -1 := by
  have h1 : 1 ≤ p := hp.out.one_lt.le
  rw [Nat.cast_sub h1, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- The row `r` of the block of a generator, applied to a flattened form, is the entry `(x, y)`
of `Aᵀ β B - β` (`r = x dk + y`). -/
theorem invRow_apply (dj dk : ℕ) (A B : FMat) (β : Matrix (Fin dj) (Fin dk) (ZMod p))
    (x : Fin dj) (y : Fin dk) :
    ∑ c : Fin (dj * dk), decFp p (((List.range (dj * dk)).map fun c =>
        [invEnt p dk A B (finProdFinEquiv (x, y) : ℕ) c]).getD c []) * flatE dj dk β c =
      ((decMat (decFp p) dj dj A)ᵀ * β * decMat (decFp p) dk dk B - β) x y := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Fintype.sum_prod_type]
  have hdk : 0 < dk := Nat.pos_of_ne_zero fun h => by subst h; exact y.elim0
  have key : ∀ (u : Fin dj) (v : Fin dk),
      decFp p (((List.range (dj * dk)).map fun c =>
        [invEnt p dk A B (finProdFinEquiv (x, y) : ℕ) c]).getD (finProdFinEquiv (u, v)) []) *
          flatE dj dk β (finProdFinEquiv (u, v)) =
        decMat (decFp p) dj dj A u x * β u v * decMat (decFp p) dk dk B v y -
          (if u = x ∧ v = y then β u v else 0) := by
    intro u v
    rw [getD_map_range _ _ (finProdFinEquiv (u, v)).2, decFp_singleton, flatE_apply,
      Equiv.symm_apply_apply]
    simp only [invEnt, cast_md, Nat.cast_add, Nat.cast_mul, finProdFinEquiv_apply_val]
    have e1 : (↑v + dk * ↑u) / dk = (u : ℕ) := by
      rw [Nat.add_mul_div_left _ _ hdk, Nat.div_eq_of_lt v.2, zero_add]
    have e2 : (↑v + dk * ↑u) % dk = (v : ℕ) := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2]
    have e3 : (↑y + dk * ↑x) / dk = (x : ℕ) := by
      rw [Nat.add_mul_div_left _ _ hdk, Nat.div_eq_of_lt y.2, zero_add]
    have e4 : (↑y + dk * ↑x) % dk = (y : ℕ) := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
    rw [e1, e2, e3, e4]
    have hiff : ((↑v + dk * ↑u == ↑y + dk * ↑x) = true) ↔ (u = x ∧ v = y) := by
      rw [beq_iff_eq]
      constructor
      · intro h
        have hh : finProdFinEquiv (u, v) = finProdFinEquiv (x, y) :=
          Fin.ext (by simpa [finProdFinEquiv_apply_val] using h)
        have := finProdFinEquiv.injective hh
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
      · rintro ⟨rfl, rfl⟩; rfl
    by_cases h : u = x ∧ v = y
    · have h1 : (↑v + dk * ↑u == ↑y + dk * ↑x) = true := hiff.2 h
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h), natCast_sub_one]
      simp only [decMat, decFp, elt]
      ring
    · have h1 : ¬ (↑v + dk * ↑u == ↑y + dk * ↑x) = true := fun h' => h (hiff.1 h')
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h), Nat.cast_zero,
        add_zero, sub_zero]
      simp only [decMat, decFp, elt]
      ring
  simp_rw [key]
  rw [Matrix.sub_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
  · rw [Finset.sum_eq_single x (fun u _ hu => by simp [hu]) (by simp)]
    rw [Finset.sum_eq_single y (fun v _ hv => by simp [hv]) (by simp)]
    simp

/-- **The computed forms span the invariant forms.** -/
theorem span_formsJK (dj dk : ℕ) (As Bs : List FMat) :
    Submodule.span (ZMod p) {B | ∃ β ∈ formsJK p dj dk As Bs, decMat (decFp p) dj dk β = B} =
      invSub dj dk As Bs := by
  have hk := FpLA.kernel_span (p := p) (invRows p dj dk As Bs).length (dj * dk)
    (invRows p dj dk As Bs)
  have hmap := congrArg (Submodule.map (flatE (K := ZMod p) dj dk).symm.toLinearMap) hk
  have hl : Submodule.map (flatE (K := ZMod p) dj dk).symm.toLinearMap
      (spanVecs (decFp p) (dj * dk) (FpLA.kernel p (invRows p dj dk As Bs).length (dj * dk)
        (invRows p dj dk As Bs))) =
      Submodule.span (ZMod p) {B | ∃ β ∈ formsJK p dj dk As Bs, decMat (decFp p) dj dk β = B} := by
    rw [spanVecs, Submodule.map_span]
    congr 1
    ext B
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, List.mem_map.2 ⟨v, hv, rfl⟩, decMat_unflatL dj dk v⟩
    · rintro ⟨_, hβ, rfl⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hβ
      exact ⟨_, ⟨v, hv, rfl⟩, (decMat_unflatL dj dk v).symm⟩
  rw [← hl, hmap]
  ext β
  simp only [Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨v, hv, rfl⟩ s hs
    rw [mulVec_eq_zero_iff_rows] at hv
    ext x y
    have hrow := hv ((List.range (dj * dk)).map fun c =>
      [invEnt p dk (As.getD s []) (Bs.getD s []) (finProdFinEquiv (x, y) : ℕ) c])
      (List.mem_flatMap.2 ⟨s, List.mem_range.2 hs, List.mem_map.2
        ⟨_, List.mem_range.2 (finProdFinEquiv (x, y)).2, rfl⟩⟩)
    have := invRow_apply dj dk (As.getD s []) (Bs.getD s []) ((flatE dj dk).symm v) x y
    rw [LinearEquiv.apply_symm_apply, hrow] at this
    exact sub_eq_zero.1 this.symm
  · intro hβ
    refine ⟨flatE dj dk β, ?_, LinearEquiv.symm_apply_apply _ _⟩
    rw [mulVec_eq_zero_iff_rows]
    intro row hrow
    obtain ⟨s, hs, hrow⟩ := List.mem_flatMap.1 hrow
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrow
    obtain ⟨⟨x, y⟩, hxy⟩ := finProdFinEquiv.surjective ⟨r, List.mem_range.1 hr⟩
    have hrv : r = (finProdFinEquiv (x, y) : ℕ) := by rw [hxy]
    subst hrv
    rw [invRow_apply, hβ s (List.mem_range.1 hs), sub_self, Matrix.zero_apply]

end GroupIso.W4Cubic
