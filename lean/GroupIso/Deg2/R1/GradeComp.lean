import GroupIso.Deg2.R1.GradeAbs
import GroupIso.Deg2.R1.Search

/-!
# The summand of a coordinate

`def:tensor-module`: the coordinates of a tensor module are those of its summands, in order. For a
coordinate `s`, `compIdx` is the index of its summand and `compOff` the offset of that summand.
The grade labels `κ` (`Deg2/R1/Kap.lean`) stay in the summand (`comp_kapS`), and `compAt`
(`Deg2/R1/Defs.lean`) computes the summand of a coordinate (`compAt_eq`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3

section Comp

variable (d : ℕ → ℕ)

/-- The index of the summand of the coordinate `s`. -/
def compIdx : TensorShape → ℕ → ℕ
  | [], _ => 0
  | c :: Z, s => if s < compDim d c then 0 else compIdx Z (s - compDim d c) + 1

/-- The offset of the summand of the coordinate `s`. -/
def compOff : TensorShape → ℕ → ℕ
  | [], _ => 0
  | c :: Z, s => if s < compDim d c then 0 else compDim d c + compOff Z (s - compDim d c)

/-- The offset of the summand `i`. -/
def offOf (Z : TensorShape) (i : ℕ) : ℕ := ((Z.take i).map (compDim d)).sum

variable {d}

theorem compIdx_spec {Z : TensorShape} {s : ℕ} (hs : s < shapeDim d Z) :
    compIdx d Z s < Z.length ∧ compOff d Z s ≤ s ∧
      s < compOff d Z s + compDim d (Z.getD (compIdx d Z s) []) := by
  induction Z generalizing s with
  | nil => simp [shapeDim] at hs
  | cons c Z ih =>
    simp only [shapeDim, List.map_cons, List.sum_cons] at hs
    simp only [compIdx, compOff]
    split_ifs with h
    · simp only [List.length_cons, List.getD_cons_zero]
      omega
    · obtain ⟨h1, h2, h3⟩ := ih (s := s - compDim d c) (by unfold shapeDim; omega)
      simp only [List.length_cons, List.getD_cons_succ]
      omega

theorem compOff_eq_offOf {Z : TensorShape} {s : ℕ} (hs : s < shapeDim d Z) :
    compOff d Z s = offOf d Z (compIdx d Z s) := by
  induction Z generalizing s with
  | nil => simp [shapeDim] at hs
  | cons c Z ih =>
    simp only [shapeDim, List.map_cons, List.sum_cons] at hs
    simp only [compIdx, compOff]
    split_ifs with h
    · simp [offOf]
    · rw [ih (by unfold shapeDim; omega)]
      simp [offOf, List.take_succ_cons]

theorem kapS_eq_off {lf : Factor → ℕ → ℕ} {Z : TensorShape} {s : ℕ} (hs : s < shapeDim d Z) :
    kapS d lf Z s = compOff d Z s + kapC d lf (Z.getD (compIdx d Z s) []) (s - compOff d Z s) := by
  induction Z generalizing s with
  | nil => simp [shapeDim] at hs
  | cons c Z ih =>
    simp only [shapeDim, List.map_cons, List.sum_cons] at hs
    rw [kapS_cons]
    simp only [compIdx, compOff]
    split_ifs with h
    · simp
    · rw [ih (by unfold shapeDim; omega)]
      simp only [List.getD_cons_succ]
      rw [Nat.add_assoc]
      congr 3
      omega

/-- **`κ` stays in the summand.** -/
theorem comp_kapS {lf : Factor → ℕ → ℕ} (hlf : LfLt d lf) {Z : TensorShape} {s : ℕ}
    (hs : s < shapeDim d Z) :
    compIdx d Z (kapS d lf Z s) = compIdx d Z s ∧ compOff d Z (kapS d lf Z s) = compOff d Z s := by
  induction Z generalizing s with
  | nil => simp [shapeDim] at hs
  | cons c Z ih =>
    simp only [shapeDim, List.map_cons, List.sum_cons] at hs
    rw [kapS_cons]
    by_cases h : s < compDim d c
    · rw [ite_eq_left h]
      have := kapC_lt hlf h
      simp only [compIdx, compOff, ite_eq_left h, ite_eq_left this]
      exact ⟨trivial, trivial⟩
    · rw [ite_eq_right h]
      obtain ⟨h1, h2⟩ := ih (s := s - compDim d c) (by unfold shapeDim; omega)
      simp only [compIdx, compOff, ite_eq_right h, ite_eq_right (show ¬ compDim d c +
        kapS d lf Z (s - compDim d c) < compDim d c by omega), Nat.add_sub_cancel_left, h1, h2]
      exact ⟨trivial, trivial⟩

/-- **The grade label `θ` determines the summand**: `κ(s) = θ` iff `s` is in the summand of `θ`
with the local label `θ - offset`. -/
theorem kapS_eq_iff {lf : Factor → ℕ → ℕ} (hlf : LfLt d lf) {Z : TensorShape} {s θ : ℕ}
    (hs : s < shapeDim d Z) (hθ : θ < shapeDim d Z) :
    kapS d lf Z s = θ ↔ compIdx d Z s = compIdx d Z θ ∧
      kapC d lf (Z.getD (compIdx d Z θ) []) (s - compOff d Z θ) = θ - compOff d Z θ := by
  have hk := kapS_eq_off (lf := lf) hs
  constructor
  · intro he
    obtain ⟨h1, h2⟩ := comp_kapS hlf hs
    rw [he] at h1 h2
    refine ⟨h1.symm, ?_⟩
    rw [h1, h2]
    omega
  · rintro ⟨h1, h2⟩
    have ho : compOff d Z s = compOff d Z θ := by
      rw [compOff_eq_offOf hs, compOff_eq_offOf hθ, h1]
    rw [hk, h1, ho, h2]
    have := (compIdx_spec hθ).2.1
    omega

end Comp

/-! ### The computed summand -/

theorem compAtFold (D θ : ℕ) (dims : List ℕ) (Z : TensorShape)
    (hD : ∀ c ∈ Z, compDim (fun i => dims.getD i 0) c ≤ D) :
    ∀ i0 o a b, (FpA.shapeT Z).foldl (compAtStep D dims θ) (i0, o, a, b) =
      (i0 + Z.length, o + shapeDim (fun i => dims.getD i 0) Z,
        if o ≤ θ ∧ θ < o + shapeDim (fun i => dims.getD i 0) Z then
          i0 + compIdx (fun i => dims.getD i 0) Z (θ - o) else a,
        if o ≤ θ ∧ θ < o + shapeDim (fun i => dims.getD i 0) Z then
          o + compOff (fun i => dims.getD i 0) Z (θ - o) else b) := by
  induction Z with
  | nil =>
    intro i0 o a b
    simp only [FpA.shapeT, List.map_nil, List.foldl_nil, List.length_nil, add_zero, shapeDim,
      List.sum_nil]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> dsimp only <;> split_ifs <;> omega
  | cons c Z ih =>
    intro i0 o a b
    have hcap : FpA.capDim D dims (c.map FpA.toT) = compDim (fun i => dims.getD i 0) c := by
      rw [FpA.capDim_eq, min_eq_left ((hD c (List.mem_cons_self ..)).trans (Nat.le_succ D))]
    simp only [FpA.shapeT, List.map_cons, List.foldl_cons] at ih ⊢
    rw [compAtStep, hcap, ih (fun c' hc' => hD c' (List.mem_cons_of_mem _ hc'))]
    have hsd : shapeDim (fun i => dims.getD i 0) (c :: Z) = compDim (fun i => dims.getD i 0) c +
        shapeDim (fun i => dims.getD i 0) Z := by simp [shapeDim]
    rw [hsd]
    simp only [compIdx, compOff, List.length_cons, Nat.sub_sub]
    generalize compDim (fun i => dims.getD i 0) c = cd
    generalize shapeDim (fun i => dims.getD i 0) Z = sd
    refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (Prod.ext ?_ ?_)) <;>
      dsimp only <;> split_ifs <;> omega

variable {R : RootPar} {g : CallSt}

/-- **`compAt` computes the summand of a coordinate.** -/
theorem compAt_eq (hg : Pre g R) {θ : ℕ} (hθ : θ < g.1.D) :
    compAt g θ = (compIdx g.1.d g.1.shape θ, compOff g.1.d g.1.shape θ) := by
  have hx := x_length hg
  unfold compAt
  rw [compAtFold _ θ g.1.dims g.1.shape (fun c hc => hx ▸ FpA.compDim_le_shapeDim _ _ c hc)]
  simp only [zero_add, Nat.sub_zero, Nat.zero_le, true_and]
  have hθ' : θ < shapeDim (fun i => g.1.dims.getD i 0) g.1.shape := hθ
  rw [ite_eq_left hθ', ite_eq_left hθ']
  rfl

end GroupIso.Deg2.R1
