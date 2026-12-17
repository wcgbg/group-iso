import GroupIso.MTC.Leaves.SSQGlueSpec
import GroupIso.MTC.Alg.Arith

/-!
# A basis of the algebra `F` by linear algebra

`linear:framework-reduction`: "An `F_q`-basis of `F` can be efficiently computed by Gaussian elimination",
for `F = {(U, V) ∈ M(n, q) × M(n, q) : U B_i = B_i V, U B_iᵗ = B_iᵗ V}` (eq. (4.2)).

* `augT n Bs`: the tuple `(B_1, …, B_m, B_1ᵗ, …, B_mᵗ)`.
* `kerMatL F n Bs`: the matrix of the linear map `(U, V) ↦ (U C - C V)_{C ∈ augT}` on the
  coordinates `x[a n + b] = U_{ab}`, `x[n² + a n + b] = V_{ab}` of `E = M(n) × M(n)`; its row
  `c n² + r n + s` is the entry `(r, s)` of `U C_c - C_c V`.
* `fBasisL F n Bs`: the kernel (`FqLA.kernel`), read back as pairs of matrices (`vecToPair`).
* `fBasisL_li`, `fBasisL_span`, `fBasisL_wf`: the listed pairs form an `F_q`-basis of
  `FAlg B` and are well formed.
-/

namespace GroupIso.W6MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.FqLA Matrix

variable (F : FieldPres)

/-! ### Definitions -/

/-- The tuple `(B_1, …, B_m, B_1ᵗ, …, B_mᵗ)`. -/
def augT (n : ℕ) (Bs : List FMat) : List FMat := Bs ++ Bs.map (transF n)

/-- The coefficient of the coordinate `col` in the entry `(r, s)` of `U C - C V`: for
`col = a n + b < n²` (the coordinate `U_{ab}`) it is `[a = r] C_{bs}`, and for
`col = n² + a n + b` (the coordinate `V_{ab}`) it is `-[b = s] C_{ra}`. -/
def kerEntry (n : ℕ) (C : FMat) (r s col : ℕ) : FElt :=
  if col < n * n then (if col / n = r then entry C (col % n) s else [])
  else (if (col - n * n) % n = s then scaleE (F.p - 1) (entry C r ((col - n * n) / n)) else [])

/-- The matrix of `(U, V) ↦ (U C - C V)_{C ∈ augT n Bs}`; row `c n² + r n + s` is the entry
`(r, s)` for `C = (augT n Bs)[c]`. -/
def kerMatL (n : ℕ) (Bs : List FMat) : FMat :=
  (List.range ((augT n Bs).length * (n * n))).map fun idx =>
    (List.range (n * n + n * n)).map fun col =>
      kerEntry F n ((augT n Bs).getD (idx / (n * n)) []) (idx % (n * n) / n) (idx % n) col

/-- The pair of matrices with coordinates `v[a n + b] = U_{ab}`, `v[n² + a n + b] = V_{ab}`. -/
def vecToPair (n : ℕ) (v : FVec) : FPair :=
  ((List.range n).map fun a => (List.range n).map fun b => v.getD (a * n + b) [],
    (List.range n).map fun a => (List.range n).map fun b => v.getD (n * n + (a * n + b)) [])

/-- **An `F_q`-basis of `F`** (`linear:framework-reduction`), by Gaussian elimination. -/
def fBasisL (n : ℕ) (Bs : List FMat) : List FPair :=
  (kernel F ((augT n Bs).length * (n * n)) (n * n + n * n) (kerMatL F n Bs)).map (vecToPair n)

/-! ### Coordinates of `E` -/

section Coords

variable {K : Type*} [CommRing K] {n : ℕ}

theorem idx_lt {a b : ℕ} (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  have : a * n + b < (a + 1) * n := by rw [Nat.succ_mul]; omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ ha)

/-- The pair of matrices with the coordinates `x`. -/
def toE (x : Fin (n * n + n * n) → K) : E n K :=
  (Matrix.of fun a b => x ⟨a * n + b, by have := idx_lt a.2 b.2; omega⟩,
    Matrix.of fun a b => x ⟨n * n + (a * n + b), by have := idx_lt a.2 b.2; omega⟩)

theorem div_mod_lt_of_lt {c : ℕ} (hc : c < n * n) : c / n < n ∧ c % n < n := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h] at hc
    · exact h
  exact ⟨Nat.div_lt_of_lt_mul hc, Nat.mod_lt _ hn⟩

/-- The coordinates of a pair of matrices. -/
def ofE (z : E n K) : Fin (n * n + n * n) → K := fun c =>
  if h : (c : ℕ) < n * n then z.1 ⟨c / n, (div_mod_lt_of_lt h).1⟩ ⟨c % n, (div_mod_lt_of_lt h).2⟩
  else z.2 ⟨(c - n * n) / n, (div_mod_lt_of_lt (by omega)).1⟩
    ⟨(c - n * n) % n, (div_mod_lt_of_lt (by omega)).2⟩

theorem idx_div {a b : ℕ} (hb : b < n) : (a * n + b) / n = a := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, zero_add]

theorem idx_mod {a b : ℕ} (hb : b < n) : (a * n + b) % n = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

omit [CommRing K] in
theorem ofE_toE (x : Fin (n * n + n * n) → K) : ofE (toE x) = x := by
  funext c
  simp only [ofE, toE, Matrix.of_apply]
  split_ifs with h
  · congr 1; ext; simp only; exact Nat.div_add_mod' c n
  · congr 1; ext; simp only; rw [Nat.div_add_mod']; omega

omit [CommRing K] in
theorem toE_ofE (z : E n K) : toE (ofE z) = z := by
  refine Prod.ext ?_ ?_ <;> ext a b
  · simp only [toE, ofE, Matrix.of_apply, dite_eq_left (idx_lt a.2 b.2)]
    exact congrArg₂ z.1 (Fin.ext (idx_div b.2)) (Fin.ext (idx_mod b.2))
  · simp only [toE, ofE, Matrix.of_apply]
    rw [dite_eq_right (by omega)]
    exact congrArg₂ z.2 (Fin.ext (by simp only; rw [Nat.add_sub_cancel_left]; exact idx_div b.2))
      (Fin.ext (by simp only; rw [Nat.add_sub_cancel_left]; exact idx_mod b.2))

/-- The coordinates, as a linear equivalence. -/
def toELin : (Fin (n * n + n * n) → K) ≃ₗ[K] E n K where
  toFun := toE
  invFun := ofE
  map_add' x y := by refine Prod.ext ?_ ?_ <;> ext <;> simp [toE]
  map_smul' c x := by refine Prod.ext ?_ ?_ <;> ext <;> simp [toE]
  left_inv := ofE_toE
  right_inv := toE_ofE

theorem decPair_vecToPair (dec : FElt → K) (v : FVec) :
    decPair dec n (vecToPair n v) = toE (decVec dec (n * n + n * n) v) := by
  refine Prod.ext ?_ ?_ <;> ext a b <;>
    simp [decPair, vecToPair, decMat, decVec, toE]

end Coords

/-! ### The equations -/

section Eqs

variable {F} (hF : F.Valid)

include hF in
theorem dec_kerEntry (n : ℕ) (C : FMat) (r s col : ℕ) :
    F.dec (kerEntry F n C r s col) =
      if col < n * n then (if col / n = r then F.dec (entry C (col % n) s) else 0)
      else (if (col - n * n) % n = s then -F.dec (entry C r ((col - n * n) / n)) else 0) := by
  unfold kerEntry
  split_ifs
  · rfl
  · exact dec_nil
  · rw [dec_scaleE]
    have hp := hF.prime.one_le
    rw [Nat.cast_sub hp, natCast_p, Nat.cast_one, zero_sub, neg_one_mul]
  · exact dec_nil

include hF in
/-- The entry `c n² + r n + s` of `kerMatL x` is the entry `(r, s)` of `U C_c - C_c V`. -/
theorem kerMatL_mulVec (n : ℕ) (Bs : List FMat) (x : Fin (n * n + n * n) → F.K) {c r s : ℕ}
    (hc : c < (augT n Bs).length) (hr : r < n) (hs : s < n) :
    (decMat F.dec ((augT n Bs).length * (n * n)) (n * n + n * n) (kerMatL F n Bs) *ᵥ x)
        ⟨c * (n * n) + (r * n + s), by
          have := idx_lt hr hs
          have : c * (n * n) + n * n ≤ (augT n Bs).length * (n * n) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
          omega⟩ =
      ((toE x).1 * decMat F.dec n n ((augT n Bs).getD c []) -
        decMat F.dec n n ((augT n Bs).getD c []) * (toE x).2) ⟨r, hr⟩ ⟨s, hs⟩ := by
  have hrs := idx_lt hr hs
  have hlt : c * (n * n) + (r * n + s) < (augT n Bs).length * (n * n) := by
    have : c * (n * n) + n * n ≤ (augT n Bs).length * (n * n) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
    omega
  set C := (augT n Bs).getD c [] with hC
  have hidx1 : (c * (n * n) + (r * n + s)) / (n * n) = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hrs, zero_add]
  have hidx2 : (c * (n * n) + (r * n + s)) % (n * n) = r * n + s := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrs]
  have hidx3 : (c * (n * n) + (r * n + s)) % n = s := by
    rw [← Nat.mod_mod_of_dvd _ (Dvd.intro_left n rfl), hidx2, idx_mod hs]
  have hrow : ∀ col : Fin (n * n + n * n),
      decMat F.dec ((augT n Bs).length * (n * n)) (n * n + n * n) (kerMatL F n Bs)
        ⟨c * (n * n) + (r * n + s), hlt⟩ col = F.dec (kerEntry F n C r s col) := by
    intro col
    change F.dec (((kerMatL F n Bs).getD _ []).getD col []) = _
    rw [kerMatL, getD_map_range _ _ _ hlt, getD_map_range _ _ _ col.2, hidx1, hidx2, hidx3,
      idx_div hs]
  simp only [mulVec, dotProduct, hrow]
  have e1 : ∀ g : Fin (n * n) → F.K, ∑ i, g i = ∑ ab : Fin n × Fin n,
      g ⟨ab.1 * n + ab.2, idx_lt ab.1.2 ab.2.2⟩ := by
    intro g
    refine (Fintype.sum_equiv (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n))
      (fun ab => g ⟨ab.1 * n + ab.2, idx_lt ab.1.2 ab.2.2⟩) g fun ab => ?_).symm
    congr 1; ext; simp [finProdFinEquiv_apply_val]; ring
  have hlt' : ∀ a b : Fin n, (a : ℕ) * n + b < n * n := fun a b => idx_lt a.2 b.2
  have hge' : ∀ a b : Fin n, ¬ n * n + ((a : ℕ) * n + b) < n * n := fun a b => by omega
  rw [Fin.sum_univ_add, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_eq_add_neg]
  congr 1
  · rw [e1, Fintype.sum_prod_type]
    simp only [Fin.val_castAdd, dec_kerEntry hF, hlt', ite_true, idx_div (Fin.isLt _),
      idx_mod (Fin.isLt _)]
    rw [Finset.sum_eq_single (⟨r, hr⟩ : Fin n) (fun a _ ha => Finset.sum_eq_zero fun b _ => by
        rw [ite_eq_right (fun h => ha (Fin.ext h)), zero_mul]) (by simp)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [ite_true, toE, Matrix.of_apply, decMat, entry]
    exact mul_comm _ _
  · rw [e1, Fintype.sum_prod_type]
    simp only [Fin.val_natAdd, dec_kerEntry hF, hge', ite_false, Nat.add_sub_cancel_left,
      idx_div (Fin.isLt _), idx_mod (Fin.isLt _)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (⟨s, hs⟩ : Fin n) (fun b _ hb => by
        rw [ite_eq_right (fun h => hb (Fin.ext h)), zero_mul]) (by simp)]
    simp only [ite_true, toE, Matrix.of_apply, decMat, entry]
    rw [neg_mul]
    rfl

include hF in
/-- The entries of `kerMatL x` vanish exactly when `U C = C V` for every `C ∈ augT`. -/
theorem kerMatL_mulVec_eq_zero_iff (n : ℕ) (Bs : List FMat) (x : Fin (n * n + n * n) → F.K) :
    decMat F.dec ((augT n Bs).length * (n * n)) (n * n + n * n) (kerMatL F n Bs) *ᵥ x = 0 ↔
      ∀ c < (augT n Bs).length, (toE x).1 * decMat F.dec n n ((augT n Bs).getD c []) =
        decMat F.dec n n ((augT n Bs).getD c []) * (toE x).2 := by
  constructor
  · intro h c hc
    ext ⟨r, hr⟩ ⟨s, hs⟩
    have := kerMatL_mulVec hF n Bs x hc hr hs
    rw [h, Pi.zero_apply, eq_comm, Matrix.sub_apply, sub_eq_zero] at this
    exact this
  · intro h
    funext ⟨idx, hidx⟩
    have hn : 0 < n * n := by
      rcases Nat.eq_zero_or_pos (n * n) with h0 | h0
      · simp [h0] at hidx
      · exact h0
    have hc : idx / (n * n) < (augT n Bs).length := Nat.div_lt_of_lt_mul (by
      rwa [Nat.mul_comm] at hidx)
    obtain ⟨hr, hs⟩ := div_mod_lt_of_lt (Nat.mod_lt idx hn)
    have key := kerMatL_mulVec hF n Bs x hc hr hs
    have e : idx / (n * n) * (n * n) + (idx % (n * n) / n * n + idx % (n * n) % n) = idx := by
      rw [Nat.div_add_mod', Nat.mul_comm, Nat.div_add_mod]
    simp only [e] at key
    rw [key, h _ hc, sub_self]
    rfl

end Eqs

/-! ### The algebra `F` -/

section FAlg

variable {K : Type*} [CommRing K] (dec : FElt → K)

theorem getD_augT_lt (n : ℕ) (Bs : List FMat) {c : ℕ} (hc : c < Bs.length) :
    (augT n Bs).getD c [] = Bs.getD c [] := by
  rw [augT, List.getD_append _ _ _ _ hc]

theorem getD_augT_ge (n : ℕ) (Bs : List FMat) {c : ℕ} (hc : c < Bs.length) :
    (augT n Bs).getD (Bs.length + c) [] = transF n (Bs.getD c []) := by
  rw [augT, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getD_eq_getElem _ _ hc]

theorem length_augT (n : ℕ) (Bs : List FMat) : (augT n Bs).length = Bs.length + Bs.length := by
  simp [augT]

/-- The equations of `augT` are those of `FAlg`. -/
theorem forall_augT_iff (n : ℕ) (Bs : List FMat) (z : E n K) :
    (∀ c < (augT n Bs).length, z.1 * decMat dec n n ((augT n Bs).getD c []) =
        decMat dec n n ((augT n Bs).getD c []) * z.2) ↔
      z ∈ FAlg (decTuple dec n Bs Bs.length) := by
  rw [mem_FAlg, length_augT]
  constructor
  · intro h i
    refine ⟨?_, ?_⟩
    · have := h i (by omega)
      rwa [getD_augT_lt n Bs i.2] at this
    · have := h (Bs.length + i) (by omega)
      rwa [getD_augT_ge n Bs i.2, decMat_transF] at this
  · intro h c hc
    by_cases hcl : c < Bs.length
    · rw [getD_augT_lt n Bs hcl]
      exact (h ⟨c, hcl⟩).1
    · obtain ⟨d, rfl⟩ : ∃ d, c = Bs.length + d := ⟨c - Bs.length, by omega⟩
      rw [getD_augT_ge n Bs (by omega), decMat_transF]
      exact (h ⟨d, by omega⟩).2

end FAlg

section Basis

variable {F} (hF : F.Valid) (n : ℕ) (Bs : List FMat)

include hF in
theorem toE_mem_iff (x : Fin (n * n + n * n) → F.K) :
    x ∈ LinearMap.ker (decMat F.dec ((augT n Bs).length * (n * n)) (n * n + n * n)
      (kerMatL F n Bs)).mulVecLin ↔ toE x ∈ FAlg (decTuple F.dec n Bs Bs.length) := by
  rw [LinearMap.mem_ker, mulVecLin_apply, kerMatL_mulVec_eq_zero_iff hF, forall_augT_iff]

include hF in
/-- **The listed pairs are linearly independent.** -/
theorem fBasisL_li :
    LinearIndependent F.K fun j : Fin (fBasisL F n Bs).length =>
      decPair F.dec n (fBasisL F n Bs)[j] := by
  have h := (kernel_linearIndependent hF ((augT n Bs).length * (n * n)) (n * n + n * n)
    (kerMatL F n Bs)).map' (toELin (K := F.K) (n := n)).toLinearMap
    (LinearEquiv.ker _)
  have hl : (fBasisL F n Bs).length = (kernel F ((augT n Bs).length * (n * n)) (n * n + n * n)
      (kerMatL F n Bs)).length := by simp [fBasisL]
  convert h.comp (Fin.cast hl) (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) using 1
  funext j
  have e : (fBasisL F n Bs)[j] = vecToPair n (kernel F ((augT n Bs).length * (n * n))
      (n * n + n * n) (kerMatL F n Bs))[(Fin.cast hl j : ℕ)] := by
    change (List.map _ _)[(j : ℕ)] = _
    rw [List.getElem_map]
    rfl
  rw [e, decPair_vecToPair]
  rfl

include hF in
/-- **The listed pairs span `F`.** -/
theorem fBasisL_span :
    Submodule.span F.K (Set.range fun j : Fin (fBasisL F n Bs).length =>
      decPair F.dec n (fBasisL F n Bs)[j]) =
      Subalgebra.toSubmodule (FAlg (decTuple F.dec n Bs Bs.length)) := by
  have hK := kernel_span hF ((augT n Bs).length * (n * n)) (n * n + n * n) (kerMatL F n Bs)
  rw [range_getElem_eq (decPair F.dec n)]
  have hset : {v | ∃ b ∈ fBasisL F n Bs, decPair F.dec n b = v} =
      (toELin (K := F.K) (n := n)) '' {w | ∃ v ∈ kernel F ((augT n Bs).length * (n * n))
        (n * n + n * n) (kerMatL F n Bs), decVec F.dec (n * n + n * n) v = w} := by
    ext z
    simp only [fBasisL, List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, (decPair_vecToPair _ v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, decPair_vecToPair _ v⟩
  rw [hset, ← LinearEquiv.coe_toLinearMap, Submodule.span_image, ← spanVecs, hK]
  ext z
  simp only [Submodule.mem_map, Subalgebra.mem_toSubmodule]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (toE_mem_iff hF n Bs x).1 hx
  · intro hz
    refine ⟨ofE z, (toE_mem_iff hF n Bs _).2 ?_, toE_ofE z⟩
    rwa [toE_ofE]

include hF in
/-- **The listed pairs are well formed.** -/
theorem fBasisL_wf : ∀ b ∈ fBasisL F n Bs,
    WellFormedMat F.p F.deg n n b.1 ∧ WellFormedMat F.p F.deg n n b.2 := by
  intro b hb
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
  obtain ⟨hvl, hve⟩ := kernel_wellFormed hF _ _ _ v hv
  have hmem : ∀ k < v.length, v.getD k [] ∈ v := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  refine ⟨⟨by simp [vecToPair], fun row hrow => ?_⟩, ⟨by simp [vecToPair], fun row hrow => ?_⟩⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hrow
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 he
    have := idx_lt (List.mem_range.1 ha) (List.mem_range.1 hb')
    exact hve _ (hmem _ (by omega))
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hrow
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 he
    have := idx_lt (List.mem_range.1 ha) (List.mem_range.1 hb')
    exact hve _ (hmem _ (by omega))

end Basis

end GroupIso.W6MTC
