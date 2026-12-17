import GroupIso.Classical.Alg.Cogen.W5.UnivShape
import GroupIso.Classical.Alg.Cogen.W4.FieldSpec

/-!
# The odd-characteristic cogenerator: the summands of the chain components

Helpers for `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`; the chain injectives of
`family:chain-injectives`, sit in full matrix summands over the defining
fields), namespace `GroupIso.Classical.W5Cogen`.

A chain component `V_i ⊗ V_i^*` of `I` is `Mat(d_i, F_p)` with `g` acting by `A ↦ g A g⁻¹`; its
numerator is the commutant of the primitive element `θ_i` (the `L_i`-linear maps). Its summand in
the model is `Mat(n_i, L_i)` with the natural and dual coordinates `E_i`, `E_i^*` of the field
data, and the block `A ↦ (E_i A E_i⁻¹)_{(x, t), (y, 0)}` of `toModel` reads the matrix over `L_i`
of `A` in the coordinates `ξ = presCoord E_i` (`psiS_chain`: the block map is
`W4Cogen.CoordOK.linMat`).

* `isUnit_iE`, `presCoord_invL`, `linMat_apply'`: the coordinates and their inverse.
* `chainSum_basic`, `chainSum_facts`: `SumBasic` and `SumFacts` for these summands.
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.W4Cogen GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Coords

/-! ### Rows of decoded matrices -/

theorem vget_decMat_mulVec {p : ℕ} (m k : ℕ) (A : FMat) (v : Fin k → ZMod p) {r : ℕ}
    (hr : r < m) : vget (decMat (decFp p) m k A *ᵥ v) r =
      ∑ l : Fin k, decFp p ((A.getD r []).getD l []) * v l := by
  rw [vget_of_lt _ hr]; rfl

theorem decFp_entry {p : ℕ} [NeZero p] (A : FMat) (i j : ℕ) :
    ((FpLA.entry p A i j : ℕ) : ZMod p) = decFp p ((A.getD i []).getD j []) := by
  rw [entry_cast]; rfl

section Chain

variable (I : ReprRedInst) [Fact I.p.Prime] (hI : I.Valid) {i : ℕ} (hi : i < I.t)


include hI hi in
theorem d_eq_mul : I.d i = iN I i * (coordField I.p (iPoly I i)).deg := by
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  let _ : Algebra (ZMod I.p) (Fs ⟨i, hi⟩).K := ZMod.algebra (Fs ⟨i, hi⟩).K I.p
  obtain ⟨-, -, -, -, -, hd, -⟩ := witness_key I hI hw hi
  exact hd

variable [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)]

include hI hi in
theorem presCoord_vget (y : Fin (I.d i) → ZMod I.p) (j : Fin (iN I i)) :
    presCoord (coordField I.p (iPoly I i)) (iN I i) (iE I i) y j = ∑ t : Fin (coordField I.p (iPoly I i)).deg,
      algebraMap (ZMod I.p) (coordField I.p (iPoly I i)).K
        (vget (decMat (decFp I.p) (I.d i) (I.d i) (iE I i) *ᵥ y) ((j : ℕ) * (coordField I.p (iPoly I i)).deg + t)) *
        AdjoinRoot.root (coordField I.p (iPoly I i)).toPoly ^ (t : ℕ) := by
  rw [presCoord_apply_alg]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  have hlt : (j : ℕ) * (coordField I.p (iPoly I i)).deg + t < iN I i * (coordField I.p (iPoly I i)).deg := by
    have := j.2; have := t.2
    calc (j : ℕ) * (coordField I.p (iPoly I i)).deg + t < (j + 1) * (coordField I.p (iPoly I i)).deg := by rw [Nat.succ_mul]; omega
      _ ≤ iN I i * (coordField I.p (iPoly I i)).deg := Nat.mul_le_mul_right _ (by omega)
  have hval : ((finProdFinEquiv (j, t) : Fin (iN I i * (coordField I.p (iPoly I i)).deg)) : ℕ) =
      (j : ℕ) * (coordField I.p (iPoly I i)).deg + t := by
    rw [finProdFinEquiv_apply_val]; ring
  by_cases hd : (j : ℕ) * (coordField I.p (iPoly I i)).deg + t < I.d i
  · rw [vget_decMat_mulVec _ _ _ _ hd]
    simp only [Matrix.mulVec, dotProduct, decMat, hval]
  · exact absurd (by rw [d_eq_mul I hI hi]; exact hlt) hd

include hI hi in
theorem isUnit_iE : IsUnit (decMat (decFp I.p) (I.d i) (I.d i) (iE I i)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro y y' h
  apply (coordOK I hI hi).bij.1
  funext j
  rw [presCoord_vget I hI hi, presCoord_vget I hI hi, h]

include hI hi in
theorem iE_mul_invL : decMat (decFp I.p) (I.d i) (I.d i) (iE I i) *
    decMat (decFp I.p) (I.d i) (I.d i) (invL I.p (I.d i) (iE I i)) = 1 := by
  rw [(invL_dec (I.d i) (iE I i) (isUnit_iE I hI hi)).1]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_iE I hI hi))

include hI hi in
theorem presCoord_invL (w : Fin (I.d i) → ZMod I.p) (j : Fin (iN I i)) :
    presCoord (coordField I.p (iPoly I i)) (iN I i) (iE I i)
      (decMat (decFp I.p) (I.d i) (I.d i) (invL I.p (I.d i) (iE I i)) *ᵥ w) j =
      ∑ t : Fin (coordField I.p (iPoly I i)).deg,
        algebraMap (ZMod I.p) (coordField I.p (iPoly I i)).K (vget w ((j : ℕ) *
          (coordField I.p (iPoly I i)).deg + t)) *
          AdjoinRoot.root (coordField I.p (iPoly I i)).toPoly ^ (t : ℕ) := by
  rw [presCoord_vget I hI hi, Matrix.mulVec_mulVec, iE_mul_invL I hI hi, Matrix.one_mulVec]

/-- The unit vector `e_k` of `F_p^{d_i}`. -/
def unitD (d k : ℕ) : Fin d → ZMod I.p := fun l => if (l : ℕ) = k then 1 else 0

theorem vget_unitD (d k r : ℕ) (hr : r < d) : vget (unitD I d k) r = if r = k then 1 else 0 := by
  rw [vget_of_lt _ hr]; rfl

theorem lt_mul_deg {n f x t : ℕ} (hx : x < n) (ht : t < f) : x * f + t < n * f := by
  calc x * f + t < (x + 1) * f := by rw [Nat.succ_mul]; omega
    _ ≤ n * f := Nat.mul_le_mul_right _ (by omega)

include hI hi in
theorem equiv_symm_single (y : Fin (iN I i)) :
    (coordOK I hI hi).equiv.symm (Pi.single y 1) =
      decMat (decFp I.p) (I.d i) (I.d i) (invL I.p (I.d i) (iE I i)) *ᵥ
        unitD I (I.d i) ((y : ℕ) * (coordField I.p (iPoly I i)).deg) := by
  apply (coordOK I hI hi).equiv.injective
  rw [LinearEquiv.apply_symm_apply, CoordOK.equiv_apply]
  funext j
  rw [presCoord_invL I hI hi]
  have hd := d_eq_mul I hI hi
  have hf : 0 < (coordField I.p (iPoly I i)).deg := by
    have := (field_valid I hI hi).deg_pos; omega
  by_cases hjy : j = y
  · subst hjy
    rw [Fintype.sum_eq_single (⟨0, hf⟩ : Fin (coordField I.p (iPoly I i)).deg)]
    · rw [vget_unitD _ _ _ _ (by rw [hd]; exact lt_mul_deg j.2 hf)]; simp
    · intro t ht
      rw [vget_unitD _ _ _ _ (by rw [hd]; exact lt_mul_deg j.2 t.2), ite_eq_right]; · simp
      intro h; exact ht (Fin.ext (by simp only; omega))
  · rw [show (Pi.single y (1 : (coordField I.p (iPoly I i)).K) : Fin (iN I i) → _) j = 0 from
      Pi.single_eq_of_ne hjy _]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    rw [vget_unitD _ _ _ _ (by rw [hd]; exact lt_mul_deg j.2 t.2), ite_eq_right]; · simp
    intro h
    have e1 : ((j : ℕ) * (coordField I.p (iPoly I i)).deg + t) /
        (coordField I.p (iPoly I i)).deg = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hf, Nat.div_eq_of_lt t.2, Nat.zero_add]
    have e2 : ((y : ℕ) * (coordField I.p (iPoly I i)).deg) / (coordField I.p (iPoly I i)).deg =
        y := Nat.mul_div_cancel _ hf
    exact hjy (Fin.ext (by rw [← e1, h, e2]))

/-- The entries of `E_i A E_i⁻¹`. -/
def conjE (U : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) (r k : ℕ) : ZMod I.p :=
  ∑ u : Fin (I.d i), ∑ v : Fin (I.d i), decFp I.p (((iE I i).getD r []).getD u []) * U u v *
    decFp I.p (((invL I.p (I.d i) (iE I i)).getD v []).getD k [])

include hI hi in
/-- **The matrix over `L_i` in coordinates.** -/
theorem linMat_apply' (U : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) (x y : Fin (iN I i)) :
    (coordOK I hI hi).linMat U x y = ∑ t : Fin (coordField I.p (iPoly I i)).deg,
      algebraMap (ZMod I.p) (coordField I.p (iPoly I i)).K
        (conjE I U ((x : ℕ) * (coordField I.p (iPoly I i)).deg + t)
          ((y : ℕ) * (coordField I.p (iPoly I i)).deg)) *
        AdjoinRoot.root (coordField I.p (iPoly I i)).toPoly ^ (t : ℕ) := by
  have hd := d_eq_mul I hI hi
  simp only [CoordOK.linMat, Matrix.of_apply, CoordOK.conj_apply]
  rw [equiv_symm_single I hI hi, presCoord_vget I hI hi]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  rw [vget_decMat_mulVec _ _ _ _ (by rw [hd]; exact lt_mul_deg x.2 t.2)]
  have hyd : (y : ℕ) * (coordField I.p (iPoly I i)).deg < I.d i := by
    rw [hd]; exact lt_mul_deg y.2
      (show 0 < (coordField I.p (iPoly I i)).deg by have := (field_valid I hI hi).deg_pos; omega)
  simp only [conjE, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_eq_single ⟨_, hyd⟩]
  · simp [unitD, decMat]; ring
  · intro l hl
    simp only [unitD]
    rw [ite_eq_right (fun h => hl (Fin.ext h))]
    simp

/-- A `d²`-vector as a `d × d` matrix. -/
def unvecM (d : ℕ) {n : ℕ} (u : Fin n → ZMod I.p) : Matrix (Fin d) (Fin d) (ZMod I.p) :=
  Matrix.of fun a b => vget u ((a : ℕ) * d + b)

/-- The block of `toModel` of a chain component of the factor `i`, with the field data of the
instance. -/
def chainBlk (i : ℕ) : FMat :=
  (List.range (iN I i * iN I i * (coordField I.p (iPoly I i)).deg)).map (fun r =>
      chainRow I.p (iN I i) (coordField I.p (iPoly I i)).deg (I.d i) (iE I i)
        (invL I.p (I.d i) (iE I i)) r) ++
    List.replicate (iN I i * iN I i * (coordField I.p (iPoly I i)).deg) []

omit [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] in
theorem decMat_chainBlk_lt (m n' : ℕ) (hn' : n' = I.d i * I.d i) {r : ℕ}
    (hr : r < iN I i * iN I i * (coordField I.p (iPoly I i)).deg) (rr : Fin m) (hrr : (rr : ℕ) = r)
    (k : Fin n') : decMat (decFp I.p) m n' (chainBlk I i) rr k =
      decFp I.p (((iE I i).getD (r / (coordField I.p (iPoly I i)).deg / iN I i *
        (coordField I.p (iPoly I i)).deg + r % (coordField I.p (iPoly I i)).deg) []).getD
          (k / I.d i) []) *
      decFp I.p (((invL I.p (I.d i) (iE I i)).getD (k % I.d i) []).getD
        (r / (coordField I.p (iPoly I i)).deg % iN I i * (coordField I.p (iPoly I i)).deg) []) := by
  have hk : (k : ℕ) < I.d i * I.d i := hn' ▸ k.2
  simp only [decMat, chainBlk, hrr]
  rw [List.getD_append _ _ _ _ (by simpa using hr), getD_map_range _ _ _ hr, chainRow,
    getD_map_range _ _ _ hk, decFp_cast, chainEntry, ZMod.natCast_mod, Nat.cast_mul,
    decFp_entry, decFp_entry]

omit [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] in
theorem decMat_chainBlk_ge (m n' : ℕ) {r : ℕ}
    (hr : iN I i * iN I i * (coordField I.p (iPoly I i)).deg ≤ r) (rr : Fin m) (hrr : (rr : ℕ) = r)
    (k : Fin n') : decMat (decFp I.p) m n' (chainBlk I i) rr k = 0 := by
  simp only [decMat, chainBlk, hrr]
  rw [List.getD_append_right _ _ _ _ (by simpa using hr)]
  have : (List.replicate (iN I i * iN I i * (coordField I.p (iPoly I i)).deg) ([] : FVec)).getD
      (r - ((List.range (iN I i * iN I i * (coordField I.p (iPoly I i)).deg)).map fun r =>
        chainRow I.p (iN I i) (coordField I.p (iPoly I i)).deg (I.d i) (iE I i)
          (invL I.p (I.d i) (iE I i)) r).length) [] = [] := by
    by_cases h : r - ((List.range (iN I i * iN I i * (coordField I.p (iPoly I i)).deg)).map
        fun r => chainRow I.p (iN I i) (coordField I.p (iPoly I i)).deg (I.d i) (iE I i)
          (invL I.p (I.d i) (iE I i)) r).length <
        iN I i * iN I i * (coordField I.p (iPoly I i)).deg
    · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
    · rw [List.getD_eq_default _ _ (by simp at h ⊢; omega)]
  rw [this]; simp [decFp]

theorem div_mod_aux {A f t : ℕ} (ht : t < f) : (A * f + t) / f = A ∧ (A * f + t) % f = t := by
  have hf : 0 < f := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hf, Nat.div_eq_of_lt ht, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

omit [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] in
theorem vget_chainBlk (u : Fin (I.d i * I.d i) → ZMod I.p) (x y : Fin (iN I i))
    (t : Fin (coordField I.p (iPoly I i)).deg) :
    vget (decMat (decFp I.p) (2 * (iN I i * iN I i * (coordField I.p (iPoly I i)).deg))
        (I.d i * I.d i) (chainBlk I i) *ᵥ u)
        (0 + ((x : ℕ) * iN I i + y) * (coordField I.p (iPoly I i)).deg + t) =
      conjE I (unvecM I (I.d i) u) ((x : ℕ) * (coordField I.p (iPoly I i)).deg + t)
        ((y : ℕ) * (coordField I.p (iPoly I i)).deg) := by
  have hx : (x : ℕ) < iN I i := x.2
  have hy : (y : ℕ) < iN I i := y.2
  have ht : (t : ℕ) < (coordField I.p (iPoly I i)).deg := t.2
  have hr' : 0 + ((x : ℕ) * iN I i + y) * (coordField I.p (iPoly I i)).deg + t = ((x : ℕ) * iN I i + y) * (coordField I.p (iPoly I i)).deg + t := by ring
  rw [hr']
  have hrn : ((x : ℕ) * iN I i + y) * (coordField I.p (iPoly I i)).deg + t < iN I i * iN I i * (coordField I.p (iPoly I i)).deg :=
    lt_mul_deg (n := iN I i * iN I i) (f := (coordField I.p (iPoly I i)).deg) (x := (x : ℕ) * iN I i + y) (by
      calc (x : ℕ) * iN I i + y < (x + 1) * iN I i := by rw [Nat.succ_mul]; omega
        _ ≤ iN I i * iN I i := Nat.mul_le_mul_right _ (by omega)) ht
  have hrs : ((x : ℕ) * iN I i + y) * (coordField I.p (iPoly I i)).deg + t < 2 * (iN I i * iN I i * (coordField I.p (iPoly I i)).deg) := by omega
  obtain ⟨e1, e2⟩ := div_mod_aux (A := (x : ℕ) * iN I i + y) ht
  obtain ⟨e3, e4⟩ := div_mod_aux (A := (x : ℕ)) hy
  rw [vget_of_lt _ hrs]
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [decMat_chainBlk_lt I (2 * (iN I i * iN I i * (coordField I.p (iPoly I i)).deg)) (I.d i * I.d i) rfl hrn ⟨_, hrs⟩ rfl]
  rw [e1, e2, e3, e4, conjE]
  rw [← (finProdFinEquiv (m := I.d i) (n := I.d i)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hb : (b : ℕ) < I.d i := b.2
  have hk : ((finProdFinEquiv (a, b) : Fin (I.d i * I.d i)) : ℕ) = (a : ℕ) * I.d i + b := by
    rw [finProdFinEquiv_apply_val]; ring
  obtain ⟨e5, e6⟩ := div_mod_aux (A := (a : ℕ)) hb
  rw [hk, e5, e6]
  simp only [unvecM, Matrix.of_apply]
  rw [vget_of_lt _ (by rw [← hk]; exact (finProdFinEquiv (a, b)).2)]
  have : (⟨(a : ℕ) * I.d i + b, by rw [← hk]; exact (finProdFinEquiv (a, b)).2⟩ : Fin (I.d i * I.d i)) =
      finProdFinEquiv (a, b) := Fin.ext hk.symm
  rw [this]; ring

omit [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] in
theorem vget_chainBlk_ge (u : Fin (I.d i * I.d i) → ZMod I.p) {r : ℕ}
    (hr : iN I i * iN I i * (coordField I.p (iPoly I i)).deg ≤ r) :
    vget (decMat (decFp I.p) (2 * (iN I i * iN I i * (coordField I.p (iPoly I i)).deg))
        (I.d i * I.d i) (chainBlk I i) *ᵥ u) r = 0 := by
  by_cases hlt : r < 2 * (iN I i * iN I i * (coordField I.p (iPoly I i)).deg)
  · rw [vget_of_lt _ hlt]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [decMat_chainBlk_ge I _ _ hr ⟨_, hlt⟩ rfl, zero_mul]
  · exact vget_of_le _ (Nat.le_of_not_lt hlt)

include hI hi in
/-- **The block map of a chain summand** is the matrix over `L_i` in the coordinates `ξ`. -/
theorem psiS_chain (n' : ℕ) (hn' : n' = I.d i * I.d i) (s1 s2 : Option (ℕ × Bool)) (E2 : FMat)
    (k : ℕ) (fm : FMat) (u : Fin n' → ZMod I.p) :
    psiS I ⟨coordField I.p (iPoly I i), iN I i, iN I i, s1, iE I i, s2, E2, k, fm⟩ n'
        (chainBlk I i) u = ((coordOK I hI hi).linMat (unvecM I (I.d i) u), 0) := by
  subst hn'
  refine Prod.ext (funext fun x => funext fun y => ?_) (funext fun x => funext fun y => ?_)
  · simp only [psiS, SumPres.unflat]
    dsimp only [SumPres.size]
    rw [linMat_apply' I hI hi]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [natCast_val_K _ rfl]
    exact congrArg (fun z => algebraMap (ZMod I.p) (coordField I.p (iPoly I i)).K z *
      AdjoinRoot.root (coordField I.p (iPoly I i)).toPoly ^ (t : ℕ)) (vget_chainBlk I u x y t)
  · simp only [psiS, SumPres.unflat]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hx : (x : ℕ) < iN I i := x.2
    have h1 : iN I i * iN I i ≤ (iN I i + (x : ℕ)) * iN I i + y := by nlinarith
    have hge : iN I i * iN I i * (coordField I.p (iPoly I i)).deg ≤
        0 + ((iN I i + (x : ℕ)) * iN I i + y) * (coordField I.p (iPoly I i)).deg + t := by
      have := Nat.mul_le_mul_right (coordField I.p (iPoly I i)).deg h1
      omega
    dsimp only [SumPres.size]
    rw [vget_chainBlk_ge I u hge]
    simp

end Chain

/-! ### The facts of a chain summand -/

section ChainFacts

variable (I : ReprRedInst) [Fact I.p.Prime]

omit [Fact I.p.Prime] in
theorem fdE_fieldData {i : ℕ} (hi : i < I.t) :
    fdE (fieldData I) i = (iPoly I i, iN I i, iE I i, iE' I i) := by
  rw [fdE, fdAt, fieldData, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getElem_range, fieldOf_eq]
  rfl

omit [Fact I.p.Prime] in
theorem chainSumL_eq {i : ℕ} (hi : i < I.t) : chainSumL I.p (fieldData I) i =
    ⟨coordField I.p (iPoly I i), iN I i, iN I i, some (i, false), iE I i, some (i, true),
      iE' I i, 0, []⟩ := by
  rw [chainSumL, fdE_fieldData I hi]

omit [Fact I.p.Prime] in
theorem chainTL_eq {i : ℕ} (hi : i < I.t) : chainTL I.p I.dims (fieldData I) i = chainBlk I i := by
  rw [chainTL, fdE_fieldData I hi]
  rfl

/-- The numerator of a chain component: the matrices commuting with `θ_i`. -/
def numChain (i n : ℕ) : AddSubgroup (Fin n → ZMod I.p) where
  carrier := {u | decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) * unvecM I (I.d i) u =
    unvecM I (I.d i) u * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i)}
  zero_mem' := by
    have : unvecM I (I.d i) (0 : Fin n → ZMod I.p) = 0 := by
      ext a b; simp [unvecM, vget_zero]
    simp [this]
  add_mem' := by
    intro u v hu hv
    have : unvecM I (I.d i) (u + v) = unvecM I (I.d i) u + unvecM I (I.d i) v := by
      ext a b; simp [unvecM, vget_add]
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    rw [this, Matrix.mul_add, Matrix.add_mul, hu, hv]
  neg_mem' := by
    intro u hu
    have : unvecM I (I.d i) (-u) = -unvecM I (I.d i) u := by
      ext a b; simp only [unvecM, Matrix.of_apply, Matrix.neg_apply]
      unfold vget; split <;> simp
    simp only [Set.mem_ofPred_eq] at hu ⊢
    rw [this, Matrix.mul_neg, Matrix.neg_mul, hu]

variable (hI : I.Valid) {i : ℕ} (hi : i < I.t)

include hI hi in
theorem chainSum_basic : SumBasic I (chainSumL I.p (fieldData I) i) := by
  rw [chainSumL_eq I hi]
  have hV := field_valid I hI hi
  have : Fact (Irreducible (coordField I.p (iPoly I i)).toPoly) := ⟨hV.irreducible⟩
  exact ⟨hV, rfl, ⟨_, basicOK_nat I hI hi⟩, ⟨_, basicOK_dual I hI hi⟩, rfl⟩

variable [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)]

include hI hi in
theorem linMat_mul3 {A U B : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)}
    (hA : A * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) =
      decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) * A)
    (hU : U * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) =
      decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) * U)
    (hB : B * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) =
      decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) * B) :
    (coordOK I hI hi).linMat (A * U * B) =
      (coordOK I hI hi).linMat A * (coordOK I hI hi).linMat U * (coordOK I hI hi).linMat B := by
  have hAUB : A * U * B * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) =
      decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) * (A * U * B) := by
    calc A * U * B * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i)
        = A * U * (B * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i)) := by
          simp only [Matrix.mul_assoc]
      _ = A * (U * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i)) * B := by
          rw [hB]; simp only [Matrix.mul_assoc]
      _ = A * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) * U * B := by
          rw [hU]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA]; simp only [Matrix.mul_assoc]
  refine (coordOK I hI hi).linMat_eq (fun y => ?_) hAUB
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (coordOK I hI hi).linMat_mulVec hB,
    (coordOK I hI hi).linMat_mulVec hU, (coordOK I hI hi).linMat_mulVec hA, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

theorem dualHom_val_transpose {K : Type*} [Field K] {n : ℕ} (x : GL (Fin n) K) :
    ((dualHom n x : GL _ _) : Matrix (Fin n) (Fin n) K)ᵀ = ((x⁻¹ : GL _ _) : Matrix _ _ K) := by
  simp [dualHom]

include hI hi in
theorem natRep_val (g : I.grp) :
    ((natRep I hI hi g : GL _ _) : Matrix (Fin (iN I i)) (Fin (iN I i))
      (coordField I.p (iPoly I i)).K) = (coordOK I hI hi).linMat (I.natGL i g) := rfl

include hI hi in
omit [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] in
theorem natGL_theta (g : I.grp) :
    ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) =
      decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) * ((I.natGL i g : GL _ _) : Matrix _ _ _) :=
  theta_comm I hI hi g

include hI hi in
/-- **The facts of a chain summand.** -/
theorem chainFacts_aux (n' : ℕ) (hn' : n' = I.d i * I.d i)
    (C : I.grp → Matrix (Fin n') (Fin n') (ZMod I.p))
    (hC : ∀ g w (A : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)),
      (∀ (x y : Fin (I.d i)), vget w ((x : ℕ) * I.d i + y) = A x y) →
        ∀ (x y : Fin (I.d i)), vget (C g *ᵥ w) ((x : ℕ) * I.d i + y) =
          (((I.natGL i g : GL _ _) : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) * A *
            ((I.natGL i g⁻¹ : GL _ _) : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))) x y) :
    SumFacts I ⟨coordField I.p (iPoly I i), iN I i, iN I i, some (i, false), iE I i, some (i, true),
      iE' I i, 0, []⟩ n' (chainBlk I i) (numChain I i n') C := by
  have h := coordOK I hI hi
  have hψ := psiS_chain I hI hi n' hn' (some (i, false)) (some (i, true)) (iE' I i) 0 []
  have hr1 : canonRep I (coordField I.p (iPoly I i)) (iN I i) (some (i, false)) (iE I i) =
      natRep I hI hi := canonRep_eq I (basicOK_nat I hI hi)
  have hr2 : canonRep I (coordField I.p (iPoly I i)) (iN I i) (some (i, true)) (iE' I i) =
      (dualHom (iN I i)).comp (natRep I hI hi) := canonRep_eq I (basicOK_dual I hI hi)
  have hdpos : ∀ k : Fin n', 0 < I.d i := fun k => by
    have : (k : ℕ) < I.d i * I.d i := hn' ▸ k.2
    exact Nat.pos_of_ne_zero (by rintro h0; rw [h0] at this; simp at this)
  -- every index splits into a row and a column
  have hsplit : ∀ k : Fin n', (k : ℕ) / I.d i < I.d i ∧ (k : ℕ) % I.d i < I.d i ∧
      (k : ℕ) = (k : ℕ) / I.d i * I.d i + (k : ℕ) % I.d i := by
    intro k
    have hk : (k : ℕ) < I.d i * I.d i := hn' ▸ k.2
    exact ⟨(Nat.div_lt_iff_lt_mul (hdpos k)).2 hk, Nat.mod_lt _ (hdpos k),
      (Nat.div_add_mod' _ _).symm⟩
  have hentry : ∀ (u : Fin n' → ZMod I.p) (k : Fin n'),
      u k = unvecM I (I.d i) u ⟨_, (hsplit k).1⟩ ⟨_, (hsplit k).2.1⟩ := by
    intro u k
    simp only [unvecM, Matrix.of_apply]
    rw [← (hsplit k).2.2, vget_of_lt _ k.2]
  refine ⟨fun u => by rw [hψ], fun u hu h0 => ?_, fun B => ?_, fun g u hu => ?_, ?_⟩
  · -- injectivity
    rw [hψ] at h0
    simp only at h0
    have hU : unvecM I (I.d i) u * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) =
        decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) * unvecM I (I.d i) u := hu.symm
    have hU0 : unvecM I (I.d i) u = 0 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
      apply h.bij.1
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← h.linMat_mulVec hU, h0, Matrix.zero_mulVec,
        Matrix.zero_mulVec]
      exact (map_zero (presLin (iPoly I i) (iN I i) (I.d i) (iE I i))).symm
    funext k
    rw [hentry u k, hU0]; rfl
  · -- surjectivity
    let φ : (Fin (I.d i) → ZMod I.p) →+ (Fin (I.d i) → ZMod I.p) :=
      { toFun := fun v => h.equiv.symm (B *ᵥ h.equiv v)
        map_zero' := by simp
        map_add' := fun v w => by simp [Matrix.mulVec_add] }
    obtain ⟨U, hUφ⟩ := exists_mat_of_addHom I φ
    have hξ : ∀ y, presCoord (coordField I.p (iPoly I i)) (iN I i) (iE I i) (U *ᵥ y) =
        B *ᵥ presCoord (coordField I.p (iPoly I i)) (iN I i) (iE I i) y := by
      intro y
      rw [hUφ]
      change presCoord _ _ _ (h.equiv.symm _) = _
      rw [CoordOK.apply_symm, CoordOK.equiv_apply]
    have hU : U * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) =
        decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) * U := by
      refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
      apply h.bij.1
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hξ, h.theta, h.theta, hξ, Matrix.mulVec_smul]
    let u : Fin n' → ZMod I.p := fun k => U ⟨_, (hsplit k).1⟩ ⟨_, (hsplit k).2.1⟩
    have hu : unvecM I (I.d i) u = U := by
      ext a b
      simp only [unvecM, Matrix.of_apply]
      have hlt : (a : ℕ) * I.d i + b < n' := by
        rw [hn']; exact lt_mul_deg a.2 b.2
      obtain ⟨e1, e2⟩ := div_mod_aux (A := (a : ℕ)) b.2
      rw [vget_of_lt _ hlt]
      simp only [u, e1, e2]
    refine ⟨u, ?_, ?_⟩
    · show _ * unvecM I (I.d i) u = unvecM I (I.d i) u * _
      rw [hu]; exact hU.symm
    · rw [hψ, hu]
      exact h.linMat_eq (fun y => (hξ y).symm) hU
  · -- equivariance
    have hU : unvecM I (I.d i) u * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) =
        decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) * unvecM I (I.d i) u := hu.symm
    have hCU : unvecM I (I.d i) (C g *ᵥ u) =
        ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) * unvecM I (I.d i) u *
          ((I.natGL i g⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) := by
      ext x y
      exact hC g u (unvecM I (I.d i) u) (fun _ _ => rfl) x y
    have hG := natGL_theta I hI hi g
    have hG' := natGL_theta I hI hi g⁻¹
    have hm : ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) * unvecM I (I.d i) u *
        ((I.natGL i g⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) *
          decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) =
        decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) *
          (((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) * unvecM I (I.d i) u *
            ((I.natGL i g⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p))) := by
      calc _ = ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) * unvecM I (I.d i) u *
            (((I.natGL i g⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) *
              decMat (decFp I.p) (I.d i) (I.d i) (iθ I i)) := by simp only [Matrix.mul_assoc]
        _ = ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) *
            (unvecM I (I.d i) u * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i)) *
              ((I.natGL i g⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) := by
            rw [hG']; simp only [Matrix.mul_assoc]
        _ = ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) *
            decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) * unvecM I (I.d i) u *
              ((I.natGL i g⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) := by
            rw [hU]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hG]; simp only [Matrix.mul_assoc]
    refine ⟨?_, ?_⟩
    · show _ * unvecM I (I.d i) (C g *ᵥ u) = unvecM I (I.d i) (C g *ᵥ u) * _
      rw [hCU]; exact hm.symm
    · rw [hψ, hψ, hCU, linMat_mul3 I hI hi hG hU hG', hr1, hr2]
      refine Prod.ext ?_ (by simp)
      simp only [MonoidHom.comp_apply]
      rw [dualHom_val_transpose, ← map_inv, natRep_val, natRep_val]
  · intro Fs Φ hw
    rw [hr1, hr2]
    exact ⟨isBasicRep_nat I hI hi Fs Φ hw,
      by rw [MonoidHom.comp_assoc]; exact W3Cogen.isBasicRep_dual Fs _ (isBasicRep_nat I hI hi Fs Φ hw)⟩

end ChainFacts

end GroupIso.Classical.W5Cogen
