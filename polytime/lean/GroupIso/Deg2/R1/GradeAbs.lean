import GroupIso.Deg2.R1.Kap

/-!
# The coordinates of a grade

`transport:the-induced-flag`, `transport:from-factor-flags-filtration-z-q` (`transport:current-filtration`): the grade of label `θ` of a
tensor summand is the tensor product of the sections of its factors selected by the levels of
`θ`. In coordinates (`Deg2/R1/Kap.lean`): a new summand `c'` related to the old summand `c` by
`CompRel`, whose factor `t` selects (`sel`) exactly the coordinates of the old factor `t` with
label `τ_t`, has the source coordinates `srcC` (`Deg2/Alg3/Compress.lean`) of all its coordinates
in the grade `κ = tgtC`, and every coordinate of `c` with label `tgtC` is such a source
(`kapC_srcC`, `srcC_surj`).

* `digitsC`: the factor coordinates of a coordinate of a summand (first factor most
  significant), and the fold computing them (`digitFold`);
* `mixed_eq`: uniqueness of mixed-radix digits.
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3

theorem mixed_eq {N a b x y : ℕ} (hx : x < N) (hy : y < N) (h : a * N + x = b * N + y) :
    a = b ∧ x = y := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hx
  have h1 : (a * N + x) / N = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hx, zero_add]
  have h2 : (b * N + y) / N = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hy, zero_add]
  have h3 : (a * N + x) % N = x := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  have h4 : (b * N + y) % N = y := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  refine ⟨?_, ?_⟩
  · rw [← h1, ← h2, h]
  · rw [← h3, ← h4, h]

section Digits

variable (d : ℕ → ℕ)

/-- The factor coordinates of the coordinate `k` of a summand, first factor most significant. -/
def digitsC : Component → ℕ → List ℕ
  | [], _ => []
  | _ :: c, k => (k / compDim d c) :: digitsC c (k % compDim d c)

/-- The fold of `gDigits` computes the factor coordinates. -/
theorem digitFold (dims : List ℕ) (c : Component) (k : ℕ) (acc : List ℕ) :
    (c.map FpA.toT).reverse.foldl (fun st (f : ℕ × Bool × ℕ) =>
        (st.1 / dims.getD f.1 0, st.1 % dims.getD f.1 0 :: st.2)) (k, acc) =
      (k / compDim (fun i => dims.getD i 0) c,
        digitsC (fun i => dims.getD i 0) c (k % compDim (fun i => dims.getD i 0) c) ++ acc) := by
  induction c generalizing k acc with
  | nil => simp [digitsC, compDim]
  | cons f c ih =>
    rw [List.map_cons, List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    simp only [FpA.toT, compDim_cons, digitsC]
    refine Prod.ext ?_ ?_
    · show k / compDim _ c / dims.getD f.idx 0 = k / (dims.getD f.idx 0 * compDim _ c)
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    · show k / compDim _ c % dims.getD f.idx 0 :: (digitsC _ c (k % compDim _ c) ++ acc) =
        (k % (dims.getD f.idx 0 * compDim _ c) / compDim _ c ::
          digitsC _ c (k % (dims.getD f.idx 0 * compDim _ c) % compDim _ c)) ++ acc
      rw [Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod]
      rfl

theorem digitsC_lt {c : Component} {k : ℕ} (hk : k < compDim d c) :
    ∀ t < c.length, (digitsC d c k).getD t 0 < d (c.getD t ⟨0, false, 0⟩).idx := by
  induction c generalizing k with
  | nil => intro t ht; simp at ht
  | cons f c ih =>
    intro t ht
    rw [compDim_cons] at hk
    have hB : 0 < compDim d c := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk; simp at hk
    cases t with
    | zero =>
      simp only [digitsC, List.getD_cons_zero, List.getD_cons_zero]
      exact (Nat.div_lt_iff_lt_mul hB).2 hk
    | succ t =>
      simp only [digitsC, List.getD_cons_succ]
      exact ih (Nat.mod_lt k hB) t (by simpa using ht)

end Digits

section Grade

variable {d d' : ℕ → ℕ} {om : ℕ → ℕ} {sel : ℕ → ℕ → ℕ} {lf : Factor → ℕ → ℕ}
  (τ : Factor → Factor → ℕ)

/-- **The new factor `f'` selects the grade `τ f' f` of the old factor `f`**: its selected
coordinates are exactly the coordinates of label `τ f' f`. -/
structure SelGrade (d d' : ℕ → ℕ) (sel : ℕ → ℕ → ℕ) (lf : Factor → ℕ → ℕ)
    (τ : Factor → Factor → ℕ) (f' f : Factor) : Prop where
  lt : τ f' f < d f.idx
  lab : ∀ a < d' f'.idx, lf f (sel f'.idx a) = τ f' f
  surj : ∀ b < d f.idx, lf f b = τ f' f → ∃ a < d' f'.idx, sel f'.idx a = b

variable (d)

/-- The label of the grade of a new summand `c'` in the old summand `c`. -/
def tgtC : Component → Component → ℕ
  | f' :: c', f :: c => τ f' f * compDim d c + tgtC c' c
  | _, _ => 0

variable {d τ}

theorem tgtC_lt {c' c : Component} (h : List.Forall₂ (fun f' f => τ f' f < d f.idx) c' c) :
    tgtC d τ c' c < compDim d c := by
  induction h with
  | nil => simp [tgtC, compDim]
  | @cons f' f c' c hf _ ih =>
    rw [compDim_cons]
    simp only [tgtC]
    calc τ f' f * compDim d c + tgtC d τ c' c < (τ f' f + 1) * compDim d c := by
          rw [Nat.succ_mul]; omega
      _ ≤ d f.idx * compDim d c := Nat.mul_le_mul_right _ hf

/-- **The sources of the coordinates of the new summand are in the grade.** -/
theorem kapC_srcC (hs : SelLt d d' om sel) {c' c : Component} (hc : CompRel om c' c)
    (hg : List.Forall₂ (SelGrade d d' sel lf τ) c' c) {k : ℕ} (hk : k < compDim d' c') :
    kapC d lf c (srcC d d' sel c' c k) = tgtC d τ c' c := by
  induction hc generalizing k with
  | nil => rfl
  | @cons f' f c' c hf hc ih =>
    cases hg with
    | cons hg1 hg2 =>
      obtain ⟨hk1, hk2⟩ := srcC_cons_div (f := f) hs hc hk
      rw [compDim_cons] at hk
      have hB' : 0 < compDim d' c' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk; simp at hk
      have hq : k / compDim d' c' < d' f'.idx := (Nat.div_lt_iff_lt_mul hB').2 hk
      simp only [kapC]
      rw [hk1, hk2, ih hg2 (Nat.mod_lt k hB'), hg1.lab _ hq]
      rfl

/-- **Every coordinate of the grade is a source.** -/
theorem srcC_surj (hlf : LfLt d lf) {c' c : Component}
    (hc : CompRel om c' c) (hg : List.Forall₂ (SelGrade d d' sel lf τ) c' c) {s : ℕ}
    (hsc : s < compDim d c) (he : kapC d lf c s = tgtC d τ c' c) :
    ∃ k < compDim d' c', srcC d d' sel c' c k = s := by
  induction hc generalizing s with
  | nil => exact ⟨0, by simp [compDim], by simp [compDim] at hsc; simp [srcC]; omega⟩
  | @cons f' f c' c hf hc ih =>
    cases hg with
    | cons hg1 hg2 =>
      rw [compDim_cons] at hsc
      have hB : 0 < compDim d c := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hsc; simp at hsc
      have hq : s / compDim d c < d f.idx := (Nat.div_lt_iff_lt_mul hB).2 hsc
      have hlt1 := kapC_lt hlf (Nat.mod_lt s hB)
      have hlt2 := tgtC_lt (hg2.imp fun _ _ h => h.lt)
      simp only [kapC, tgtC] at he
      obtain ⟨h1, h2⟩ := mixed_eq hlt1 hlt2 he
      obtain ⟨k0, hk0, he0⟩ := ih hg2 (Nat.mod_lt s hB) h2
      obtain ⟨a, ha, hea⟩ := hg1.surj _ hq h1
      have hB' : 0 < compDim d' c' := lt_of_le_of_lt (Nat.zero_le _) hk0
      refine ⟨a * compDim d' c' + k0, ?_, ?_⟩
      · rw [compDim_cons]
        calc a * compDim d' c' + k0 < (a + 1) * compDim d' c' := by rw [Nat.succ_mul]; omega
          _ ≤ d' f'.idx * compDim d' c' := Nat.mul_le_mul_right _ ha
      · simp only [srcC]
        rw [Nat.add_comm (a * compDim d' c') k0, Nat.add_mul_div_right _ _ hB',
          Nat.div_eq_of_lt hk0, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk0, hea,
          he0]
        exact Nat.div_add_mod' s _

end Grade

end GroupIso.Deg2.R1
