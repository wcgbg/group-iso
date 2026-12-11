import GroupIso.Classical.Alg.Cogen.W5.UnivDefs

/-!
# The odd-characteristic cogenerator: block calculus

Helpers for `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`), namespace
`GroupIso.Classical.W5Cogen`.

* Blocks of a tensor module: `blkV` (the coordinates of the component `j`), `placeV` (a vector of
  the component `j`, zero elsewhere), `blkV_placeV`, `ext_blkV`, `blkV_shapeMat`.
* Decoding of the list helpers: `placeL`, `addVL`, `mulVecRL`, rows of a `flatMap` over a range.
* `isoVia_of_exact`: an additive map that is injective and surjective from the numerator onto the
  numerator, exactly equivariant on the numerator and carries the denominator onto the
  denominator, is an explicit isomorphism of subquotients (`IsoVia`).
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg

/-! ### Blocks of a tensor module -/

section Blocks

variable {P : ℕ} {d : ℕ → ℕ}

theorem compOff_succ (Z : TensorShape) (j : ℕ) (hj : j < Z.length) :
    compOff d Z (j + 1) = compOff d Z j + compDim d Z[j] := by
  unfold compOff
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.map_append, List.sum_append]
  simp

theorem compOff_mono (Z : TensorShape) {j j' : ℕ} (h : j ≤ j') : compOff d Z j ≤ compOff d Z j' := by
  unfold compOff
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

theorem compOff_add_le (Z : TensorShape) {j j' : ℕ} (hj : j < Z.length) (h : j < j') :
    compOff d Z j + compDim d Z[j] ≤ compOff d Z j' := by
  rw [← compOff_succ Z j hj]
  exact compOff_mono Z h

theorem compOff_length (Z : TensorShape) : compOff d Z Z.length = shapeDim d Z := by
  simp [compOff, shapeDim]

/-- The coordinates of the component `j`. -/
def blkV (Z : TensorShape) (j : ℕ) (hj : j < Z.length) (v : Fin (shapeDim d Z) → ZMod P) :
    Fin (compDim d Z[j]) → ZMod P := fun r => vget v (compOff d Z j + r)

/-- A vector of the component `j`, zero elsewhere. -/
def placeV (Z : TensorShape) (j : ℕ) (hj : j < Z.length) (u : Fin (compDim d Z[j]) → ZMod P) :
    Fin (shapeDim d Z) → ZMod P := fun k =>
  if compOff d Z j ≤ (k : ℕ) then vget u (k - compOff d Z j) else 0

theorem vget_of_lt {N : ℕ} (v : Fin N → ZMod P) {k : ℕ} (hk : k < N) : vget v k = v ⟨k, hk⟩ := by
  simp [vget, hk]

theorem vget_of_le {N : ℕ} (v : Fin N → ZMod P) {k : ℕ} (hk : N ≤ k) : vget v k = 0 := by
  simp [vget, Nat.not_lt.2 hk]

theorem vget_add {N : ℕ} (v w : Fin N → ZMod P) (k : ℕ) : vget (v + w) k = vget v k + vget w k := by
  unfold vget; split <;> simp

theorem vget_sub {N : ℕ} (v w : Fin N → ZMod P) (k : ℕ) : vget (v - w) k = vget v k - vget w k := by
  unfold vget; split <;> simp

theorem vget_zero {N : ℕ} (k : ℕ) : vget (0 : Fin N → ZMod P) k = 0 := by
  unfold vget; split <;> rfl

theorem vget_smul {N : ℕ} (c : ZMod P) (v : Fin N → ZMod P) (k : ℕ) :
    vget (c • v) k = c * vget v k := by
  unfold vget; split <;> simp

theorem vget_sum {N : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin N → ZMod P) (k : ℕ) :
    vget (∑ i ∈ s, v i) k = ∑ i ∈ s, vget (v i) k := by
  unfold vget; split <;> simp

theorem blkV_placeV (Z : TensorShape) {j j' : ℕ} (hj : j < Z.length) (hj' : j' < Z.length)
    (u : Fin (compDim d Z[j]) → ZMod P) (r : Fin (compDim d Z[j'])) :
    blkV Z j' hj' (placeV Z j hj u) r = if j' = j then vget u r else 0 := by
  have hlt : compOff d Z j' + r < shapeDim d Z := compOff_add_lt Z j' hj' r r.2
  have hr := r.2
  simp only [blkV, placeV, vget_of_lt _ hlt]
  rcases lt_trichotomy j' j with h | rfl | h
  · have h1 := compOff_add_le (d := d) Z hj' h
    have e1 : ¬ compOff d Z j ≤ compOff d Z j' + r := by omega
    have e2 : ¬ j' = j := by omega
    rw [ite_eq_right e1, ite_eq_right e2]
  · simp
  · have h1 := compOff_add_le (d := d) Z hj h
    have e1 : compOff d Z j ≤ compOff d Z j' + r := by omega
    have e2 : ¬ j' = j := by omega
    rw [ite_eq_left e1, ite_eq_right e2]
    have hge : compDim d Z[j] ≤ compOff d Z j' + r - compOff d Z j := by omega
    exact vget_of_le u hge

theorem ext_blkV (Z : TensorShape) {v w : Fin (shapeDim d Z) → ZMod P}
    (h : ∀ j (hj : j < Z.length) r, blkV Z j hj v r = blkV Z j hj w r) : v = w := by
  funext k
  obtain ⟨j, hj, r, hr, hk⟩ := exists_blk Z k k.2
  have := h j hj ⟨r, hr⟩
  simp only [blkV] at this
  rw [← hk, vget_of_lt _ k.2, vget_of_lt _ k.2] at this
  exact this

theorem blkV_add (Z : TensorShape) (j : ℕ) (hj : j < Z.length) (v w : Fin (shapeDim d Z) → ZMod P) :
    blkV Z j hj (v + w) = blkV Z j hj v + blkV Z j hj w := by
  funext r; simp [blkV, vget_add]

theorem blkV_zero (Z : TensorShape) (j : ℕ) (hj : j < Z.length) :
    blkV Z j hj (0 : Fin (shapeDim d Z) → ZMod P) = 0 := by
  funext r; simp [blkV, vget_zero]

theorem blkV_smul (Z : TensorShape) (j : ℕ) (hj : j < Z.length) (c : ZMod P)
    (v : Fin (shapeDim d Z) → ZMod P) : blkV Z j hj (c • v) = c • blkV Z j hj v := by
  funext r; simp [blkV, vget_smul]

/-- `blkV` as an additive map. -/
def blkHom (Z : TensorShape) (j : ℕ) (hj : j < Z.length) :
    (Fin (shapeDim d Z) → ZMod P) →+ (Fin (compDim d Z[j]) → ZMod P) where
  toFun := blkV Z j hj
  map_zero' := blkV_zero Z j hj
  map_add' := blkV_add Z j hj

theorem placeV_add (Z : TensorShape) (j : ℕ) (hj : j < Z.length)
    (u u' : Fin (compDim d Z[j]) → ZMod P) :
    placeV Z j hj (u + u') = placeV Z j hj u + placeV Z j hj u' := by
  funext k; simp only [placeV, Pi.add_apply]; split <;> simp [vget_add]

theorem placeV_zero (Z : TensorShape) (j : ℕ) (hj : j < Z.length) :
    placeV Z j hj (0 : Fin (compDim d Z[j]) → ZMod P) = 0 := by
  funext k; simp only [placeV, Pi.zero_apply]; split <;> simp [vget_zero]

theorem placeV_smul (Z : TensorShape) (j : ℕ) (hj : j < Z.length) (c : ZMod P)
    (u : Fin (compDim d Z[j]) → ZMod P) : placeV Z j hj (c • u) = c • placeV Z j hj u := by
  funext k; simp only [placeV, Pi.smul_apply, smul_eq_mul]; split <;> simp [vget_smul]

/-- `placeV` as an additive map. -/
def placeHom (Z : TensorShape) (j : ℕ) (hj : j < Z.length) :
    (Fin (compDim d Z[j]) → ZMod P) →+ (Fin (shapeDim d Z) → ZMod P) where
  toFun := placeV Z j hj
  map_zero' := placeV_zero Z j hj
  map_add' := placeV_add Z j hj

theorem blkV_shapeMat (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod P))
    (Z : TensorShape) (j : ℕ) (hj : j < Z.length) (v : Fin (shapeDim d Z) → ZMod P) :
    blkV Z j hj (shapeMat p d M Z *ᵥ v) = compMat p d M Z[j] *ᵥ blkV Z j hj v := by
  funext r
  exact shapeMat_mulVec_blk p M Z v j hj r r.2

end Blocks

/-! ### Decoding the list helpers -/

section Decode

variable {p : ℕ}

theorem decFp_nil : decFp p [] = 0 := by simp [decFp]

theorem decVec_placeL (N off : ℕ) (w : FVec) (k : Fin N) :
    decVec (decFp p) N (placeL off w) k =
      if off ≤ (k : ℕ) then decFp p (w.getD (k - off) []) else 0 := by
  simp only [decVec, placeL]
  split_ifs with h
  · rw [List.getD_append_right _ _ _ _ (by simpa using h), List.length_replicate]
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    have : (List.replicate off ([] : FElt)).getD k [] = [] := by
      rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
    rw [this]; exact decFp_nil

theorem decFp_getD_of_length_le {w : FVec} {k : ℕ} (h : w.length ≤ k) : decFp p (w.getD k []) = 0 := by
  rw [List.getD_eq_default _ _ h]; exact decFp_nil

theorem decFp_cast [Fact p.Prime] (a : ℕ) : decFp p [a] = (a : ZMod p) := rfl

theorem decVec_addVL [Fact p.Prime] (N : ℕ) (u v : FVec) :
    decVec (decFp p) N (addVL p N u v) = decVec (decFp p) N u + decVec (decFp p) N v := by
  funext k
  simp only [decVec, addVL, Pi.add_apply]
  rw [getD_map_range N _ _ k.2]
  simp only [decFp, List.headD_cons, Nat.cast_add, ZMod.natCast_mod, velt]

theorem decVec_mulVecRL [Fact p.Prime] (m n : ℕ) (A : FMat) (v : FVec) :
    decVec (decFp p) m (mulVecRL p m n A v) = decMat (decFp p) m n A *ᵥ decVec (decFp p) n v := by
  funext i
  simp only [decVec, mulVecRL]
  rw [getD_map_range m _ _ i.2]
  simp only [decFp, List.headD_cons]
  rw [dotRow_cast]
  simp only [Matrix.mulVec, dotProduct, decMat, decVec, decFp, velt]

theorem sum_range_add_le (g : ℕ → ℕ) {j : ℕ} : ∀ {n : ℕ}, j < n →
    ((List.range j).map g).sum + g j ≤ ((List.range n).map g).sum
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [List.sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (sum_range_add_le g h).trans (Nat.le_add_right _ _)
    · exact le_refl _

/-- Rows of a `flatMap` over a range. -/
theorem getD_flatMap_range {α : Type*} (F : ℕ → List α) (dflt : α) :
    ∀ (n j r : ℕ), j < n → r < (F j).length →
      ((List.range n).flatMap F).getD (((List.range j).map fun k => (F k).length).sum + r) dflt =
        (F j).getD r dflt
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, r, hj, hr => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · have hlen : ((List.range j).map fun k => (F k).length).sum + r <
          ((List.range n).flatMap F).length := by
        rw [List.length_flatMap]
        have := sum_range_add_le (fun k => (F k).length) h
        omega
      rw [List.getD_append _ _ _ _ hlen]
      exact getD_flatMap_range F dflt n j r h hr
    · rw [List.getD_append_right _ _ _ _ (by rw [List.length_flatMap]; omega)]
      rw [List.length_flatMap]
      congr 1
      omega

theorem length_flatMap_range {α : Type*} (F : ℕ → List α) (n : ℕ) :
    ((List.range n).flatMap F).length = ((List.range n).map fun k => (F k).length).sum := by
  rw [List.length_flatMap]

end Decode

/-! ### Explicit isomorphisms of subquotients from exact maps -/

/-- **An exact map gives an explicit isomorphism of subquotients.** -/
theorem isoVia_of_exact {D W W' : Type*} [Group D] [AddCommGroup W] [AddCommGroup W']
    (ρ : Representation ℤ D W) (ρ' : Representation ℤ D W') (N P : AddSubgroup W)
    (N' R : AddSubgroup W') (f : W →+ W') (hN : ∀ x ∈ N, f x ∈ N') (hPR : P.map f = R)
    (hPN : P ≤ N) (he : ∀ g, ∀ x ∈ N, f (ρ g x) = ρ' g (f x))
    (hinj : ∀ x ∈ N, f x = 0 → x = 0) (hsurj : ∀ y ∈ N', ∃ x ∈ N, f x = y) :
    IsoVia ρ N P ρ' N' R f := by
  refine ⟨map_add f, hN, fun x hx => hPR ▸ ⟨x, hx, rfl⟩, fun g x hx => ?_, fun x hx hfx => ?_,
    fun y hy => ?_⟩
  · rw [he g x hx, sub_self]; exact zero_mem _
  · rw [← hPR] at hfx
    obtain ⟨r, hr, hrx⟩ := hfx
    have h0 := hinj (x - r) (sub_mem hx (hPN hr)) (by rw [map_sub, hrx, sub_self])
    rw [sub_eq_zero.1 h0]; exact hr
  · obtain ⟨x, hx, rfl⟩ := hsurj y hy
    exact ⟨x, hx, by rw [sub_self]; exact zero_mem _⟩

end GroupIso.Classical.W5Cogen
