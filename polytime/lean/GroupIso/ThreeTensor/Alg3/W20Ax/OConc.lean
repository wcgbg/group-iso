import GroupIso.ThreeTensor.Alg3.W20Ax.ORoot

/-!
# Concentration on three letters by root elements of `Ω`

`conc6`: let `Y` be a subspace of the orthogonal cube (standard coordinates of `GroupIso.W15Ax`,
`2 ≠ 0`, at least nine hyperbolic classes) invariant under `Ω = [O, O]`, and let `f ∈ Y` have a
nonzero value at three hyperbolic letters `a₁, a₂, a₃` of distinct classes. Then `Y` contains a
vector supported on the arrangements of three hyperbolic letters `e₁, e₂, e₃` of distinct
classes, with value `f(a₁, a₂, a₃)` at `(e₁, e₂, e₃)`.

Proof: the root element `xR c a = 1 + R c a` replaces the letter `a` by `c` and `c'` by `-a'`, so
`xR c a - 1` produces vectors vanishing at the triples without `c` and `a'` (`voff2_nop_self`).
Three such lowerings at fresh letters `c₁, c₂, c₃` give a vector supported on the triples with one
letter from each pair `{cᵢ, aᵢ'}`; it vanishes at the triples with a letter `eᵢ'` of a fresh class
(`vhas_of3`), so three more lowerings `xR eᵢ cᵢ` give a vector vanishing at the triples without
`eᵢ` (`voff_nop_vhas`). This replaces the long root elements of the symplectic case
(`GroupIso.W18Ax.lowerL3`), which do not exist in `Ω`, for the simple layers of the orthogonal cube
in characteristic three (`cubic:ternary-pure-powers`). All proved.
-/

namespace GroupIso.W20Ax

open GroupIso.W14Ax GroupIso.W15Ax GroupIso.W18Ax Matrix

section Gen

variable {K : Type*} [Field K] {L : Type*} [Fintype L] [DecidableEq L]

omit [Fintype L] [DecidableEq L] in
theorem voff2_of_voff {p : L} {g : I3 L → K} (h : VOff p g) : VOff2 p p g := fun ι h₁ _ => h ι h₁

omit [Fintype L] [DecidableEq L] in
theorem has_of_voff2 {p q : L} {g : I3 L → K} (h : VOff2 p q g) {ι : I3 L} (hι : g ι ≠ 0) :
    HasX p ι ∨ HasX q ι := by
  by_contra hc
  push Not at hc
  exact hι (h ι hc.1 hc.2)

omit [Fintype L] [DecidableEq L] in
/-- A vector vanishing off one letter of each of three disjoint pairs vanishes at the triples
containing a fifth letter. -/
theorem vhas_of3 {p₁ q₁ p₂ q₂ p₃ q₃ r : L} {g : I3 L → K}
    (a1 : p₁ ≠ p₂) (a2 : p₁ ≠ q₂) (a3 : q₁ ≠ p₂) (a4 : q₁ ≠ q₂)
    (b1 : p₁ ≠ p₃) (b2 : p₁ ≠ q₃) (b3 : q₁ ≠ p₃) (b4 : q₁ ≠ q₃)
    (c1 : p₂ ≠ p₃) (c2 : p₂ ≠ q₃) (c3 : q₂ ≠ p₃) (c4 : q₂ ≠ q₃)
    (r1 : r ≠ p₁) (r2 : r ≠ q₁) (r3 : r ≠ p₂) (r4 : r ≠ q₂) (r5 : r ≠ p₃) (r6 : r ≠ q₃)
    (h₁ : VOff2 p₁ q₁ g) (h₂ : VOff2 p₂ q₂ g) (h₃ : VOff2 p₃ q₃ g) : VHas r g := by
  intro ι hι
  by_contra hne
  rcases has_of_voff2 h₁ hne with e₁ | e₁ <;> rcases has_of_voff2 h₂ hne with e₂ | e₂ <;>
    rcases has_of_voff2 h₃ hne with e₃ | e₃
  · exact not_hasX_of3 a1 b1 c1 r1 r3 r5 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a1 b2 c2 r1 r3 r6 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a2 b1 c3 r1 r4 r5 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a2 b2 c4 r1 r4 r6 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a3 b3 c1 r2 r3 r5 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a3 b4 c2 r2 r3 r6 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a4 b3 c3 r2 r4 r5 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a4 b4 c4 r2 r4 r6 e₁ e₂ e₃ hι

end Gen

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

theorem voff2_nop_self (a b : Lt m) (f : I3 (OL m k) → K) :
    VOff2 (.inl a) (.inl (pt b)) (nop (xR d a b) f) :=
  voff2_nop (fun _ h h' => rowId_xR h h') f

theorem voff2_nop_xR {a b : Lt m} {p q : OL m k} (hp1 : p ≠ .inl b) (hp2 : p ≠ .inl (pt a))
    (hq1 : q ≠ .inl b) (hq2 : q ≠ .inl (pt a)) {h : I3 (OL m k) → K} (hh : VOff2 p q h) :
    VOff2 p q (nop (xR d a b) h) :=
  voff2_sub (voff2_kr (col_xR hp1 hp2) (col_xR hq1 hq2) hh) hh

theorem voff_nop_xR {a b : Lt m} {p : OL m k} (hp1 : p ≠ .inl b) (hp2 : p ≠ .inl (pt a))
    {h : I3 (OL m k) → K} (hh : VOff p h) : VOff p (nop (xR d a b) h) :=
  voff_sub (voff_kr (col_xR hp1 hp2) hh) hh

theorem voff_nop_vhas (a b : Lt m) {h : I3 (OL m k) → K} (hh : VHas (.inl (pt a)) h) :
    VOff (.inl a) (nop (xR d a b) h) :=
  kr_eq_of_vhas (rowvhas_xR a b) hh

/-- `nop (xR c a) f` at a triple with the letter `c` once, the other letters inactive. -/
theorem nop_xR_eval1 {c a : Lt m} (hca : c.1 ≠ a.1) {y z : OL m k} (hy1 : y ≠ .inl c)
    (hy2 : y ≠ .inl (pt a)) (hz1 : z ≠ .inl c) (hz2 : z ≠ .inl (pt a)) (f : I3 (OL m k) → K) :
    nop (xR d c a) f (.inl c, y, z) = f (.inl a, y, z) := by
  have h : (Sum.inl c : OL m k) ≠ .inl (pt a) := nL hca
  rw [nop, Pi.sub_apply, kr_eval1 (rowId_xR hy1 hy2) (rowId_xR hz1 hz2), sum_xR]
  simp [h]

theorem nop_xR_eval2 {c a : Lt m} (hca : c.1 ≠ a.1) {x z : OL m k} (hx1 : x ≠ .inl c)
    (hx2 : x ≠ .inl (pt a)) (hz1 : z ≠ .inl c) (hz2 : z ≠ .inl (pt a)) (f : I3 (OL m k) → K) :
    nop (xR d c a) f (x, .inl c, z) = f (x, .inl a, z) := by
  have h : (Sum.inl c : OL m k) ≠ .inl (pt a) := nL hca
  rw [nop, Pi.sub_apply, kr_eval2 (rowId_xR hx1 hx2) (rowId_xR hz1 hz2), sum_xR]
  simp [h]

theorem nop_xR_eval3 {c a : Lt m} (hca : c.1 ≠ a.1) {x y : OL m k} (hx1 : x ≠ .inl c)
    (hx2 : x ≠ .inl (pt a)) (hy1 : y ≠ .inl c) (hy2 : y ≠ .inl (pt a)) (f : I3 (OL m k) → K) :
    nop (xR d c a) f (x, y, .inl c) = f (x, y, .inl a) := by
  have h : (Sum.inl c : OL m k) ≠ .inl (pt a) := nL hca
  rw [nop, Pi.sub_apply, kr_eval3 (rowId_xR hx1 hx2) (rowId_xR hy1 hy2), sum_xR]
  simp [h]

/-- Distinct classes, as a tactic. -/
macro "cls_ne" : tactic =>
  `(tactic| first | assumption | exact Ne.symm (by assumption))

/-- **Concentration on three letters** (root elements of `Ω`, `2 ≠ 0`, nine hyperbolic
classes). -/
theorem conc6 (hd : ∀ z, d z ≠ 0) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y)
    (h2 : (2 : K) ≠ 0) (hm : 9 ≤ m) {f : I3 (OL m k) → K} (hf : f ∈ Y) {a₁ a₂ a₃ : Lt m}
    (h₁₂ : a₁.1 ≠ a₂.1) (h₁₃ : a₁.1 ≠ a₃.1) (h₂₃ : a₂.1 ≠ a₃.1) :
    ∃ e₁ e₂ e₃ : Lt m, e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₃.1 ∧ e₂.1 ≠ e₃.1 ∧ ∃ h ∈ Y,
      VOff (.inl e₁) h ∧ VOff (.inl e₂) h ∧ VOff (.inl e₃) h ∧
        h (.inl e₁, .inl e₂, .inl e₃) = f (.inl a₁, .inl a₂, .inl a₃) := by
  classical
  -- six fresh classes
  obtain ⟨j₁, hj₁⟩ := exists_fresh ([a₁.1, a₂.1, a₃.1].toFinset)
    (lt_of_le_of_lt (List.toFinset_card_le _) (by simp; omega))
  obtain ⟨j₂, hj₂⟩ := exists_fresh ([a₁.1, a₂.1, a₃.1, j₁].toFinset)
    (lt_of_le_of_lt (List.toFinset_card_le _) (by simp; omega))
  obtain ⟨j₃, hj₃⟩ := exists_fresh ([a₁.1, a₂.1, a₃.1, j₁, j₂].toFinset)
    (lt_of_le_of_lt (List.toFinset_card_le _) (by simp; omega))
  obtain ⟨j₄, hj₄⟩ := exists_fresh ([a₁.1, a₂.1, a₃.1, j₁, j₂, j₃].toFinset)
    (lt_of_le_of_lt (List.toFinset_card_le _) (by simp; omega))
  obtain ⟨j₅, hj₅⟩ := exists_fresh ([a₁.1, a₂.1, a₃.1, j₁, j₂, j₃, j₄].toFinset)
    (lt_of_le_of_lt (List.toFinset_card_le _) (by simp; omega))
  obtain ⟨j₆, hj₆⟩ := exists_fresh ([a₁.1, a₂.1, a₃.1, j₁, j₂, j₃, j₄, j₅].toFinset)
    (lt_of_le_of_lt (List.toFinset_card_le _) (by simp; omega))
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hj₁ hj₂ hj₃ hj₄ hj₅ hj₆
  obtain ⟨n11, n12, n13⟩ := hj₁
  obtain ⟨n21, n22, n23, n24⟩ := hj₂
  obtain ⟨n31, n32, n33, n34, n35⟩ := hj₃
  obtain ⟨n41, n42, n43, n44, n45, n46⟩ := hj₄
  obtain ⟨n51, n52, n53, n54, n55, n56, n57⟩ := hj₅
  obtain ⟨n61, n62, n63, n64, n65, n66, n67, n68⟩ := hj₆
  set c₁ : Lt m := (j₁, false)
  set c₂ : Lt m := (j₂, false)
  set c₃ : Lt m := (j₃, false)
  set e₁ : Lt m := (j₄, false)
  set e₂ : Lt m := (j₅, false)
  set e₃ : Lt m := (j₆, false)
  have q1 : c₁.1 = j₁ := rfl
  have q2 : c₂.1 = j₂ := rfl
  have q3 : c₃.1 = j₃ := rfl
  have q4 : e₁.1 = j₄ := rfl
  have q5 : e₂.1 = j₅ := rfl
  have q6 : e₃.1 = j₆ := rfl
  -- the six lowerings
  set g₁ := nop (xR d c₁ a₁) f with hg₁
  set g₂ := nop (xR d c₂ a₂) g₁ with hg₂
  set g₃ := nop (xR d c₃ a₃) g₂ with hg₃
  set g₄ := nop (xR d e₁ c₁) g₃ with hg₄
  set g₅ := nop (xR d e₂ c₂) g₄ with hg₅
  set g₆ := nop (xR d e₃ c₃) g₅ with hg₆
  have m₁ : g₁ ∈ Y := nop_mem (pres_xR hd hY h2 (by rw [q1]; cls_ne)) hf
  have m₂ : g₂ ∈ Y := nop_mem (pres_xR hd hY h2 (by rw [q2]; cls_ne)) m₁
  have m₃ : g₃ ∈ Y := nop_mem (pres_xR hd hY h2 (by rw [q3]; cls_ne)) m₂
  have m₄ : g₄ ∈ Y := nop_mem (pres_xR hd hY h2 (by rw [q4, q1]; cls_ne)) m₃
  have m₅ : g₅ ∈ Y := nop_mem (pres_xR hd hY h2 (by rw [q5, q2]; cls_ne)) m₄
  have m₆ : g₆ ∈ Y := nop_mem (pres_xR hd hY h2 (by rw [q6, q3]; cls_ne)) m₅
  -- supports after the first round
  have v1 : VOff2 (.inl c₁) (.inl (pt a₁)) g₃ := by
    refine voff2_nop_xR (nL ?_) (nL ?_) (nL ?_) (nL ?_)
      (voff2_nop_xR (nL ?_) (nL ?_) (nL ?_) (nL ?_) (voff2_nop_self _ _ _)) <;>
      simp only [pt_fst, q1, q2, q3] <;> cls_ne
  have v2 : VOff2 (.inl c₂) (.inl (pt a₂)) g₃ := by
    refine voff2_nop_xR (nL ?_) (nL ?_) (nL ?_) (nL ?_) (voff2_nop_self _ _ _) <;>
      simp only [pt_fst, q2, q3] <;> cls_ne
  have v3 : VOff2 (.inl c₃) (.inl (pt a₃)) g₃ := voff2_nop_self _ _ _
  have w1 : VHas (.inl (pt e₁)) g₃ := by
    refine vhas_of3 (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_)
      (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) v1 v2 v3 <;>
      simp only [pt_fst, q1, q2, q3, q4] <;> cls_ne
  -- the second round
  have u1 : VOff (.inl e₁) g₄ := voff_nop_vhas _ _ w1
  have v2' : VOff2 (.inl c₂) (.inl (pt a₂)) g₄ := by
    refine voff2_nop_xR (nL ?_) (nL ?_) (nL ?_) (nL ?_) v2 <;>
      simp only [pt_fst, q1, q2, q4] <;> cls_ne
  have v3' : VOff2 (.inl c₃) (.inl (pt a₃)) g₄ := by
    refine voff2_nop_xR (nL ?_) (nL ?_) (nL ?_) (nL ?_) v3 <;>
      simp only [pt_fst, q1, q3, q4] <;> cls_ne
  have w2 : VHas (.inl (pt e₂)) g₄ := by
    refine vhas_of3 (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_)
      (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_)
      (voff2_of_voff u1) v2' v3' <;>
      simp only [pt_fst, q2, q3, q4, q5] <;> cls_ne
  have u2 : VOff (.inl e₂) g₅ := voff_nop_vhas _ _ w2
  have u1' : VOff (.inl e₁) g₅ := by
    refine voff_nop_xR (nL ?_) (nL ?_) u1 <;> simp only [pt_fst, q2, q4, q5] <;> cls_ne
  have v3'' : VOff2 (.inl c₃) (.inl (pt a₃)) g₅ := by
    refine voff2_nop_xR (nL ?_) (nL ?_) (nL ?_) (nL ?_) v3' <;>
      simp only [pt_fst, q2, q3, q5] <;> cls_ne
  have w3 : VHas (.inl (pt e₃)) g₅ := by
    refine vhas_of3 (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_)
      (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_) (nL ?_)
      (voff2_of_voff u1') (voff2_of_voff u2) v3'' <;>
      simp only [pt_fst, q3, q4, q5, q6] <;> cls_ne
  have u3 : VOff (.inl e₃) g₆ := voff_nop_vhas _ _ w3
  have u1'' : VOff (.inl e₁) g₆ := by
    refine voff_nop_xR (nL ?_) (nL ?_) u1' <;> simp only [pt_fst, q3, q4, q6] <;> cls_ne
  have u2' : VOff (.inl e₂) g₆ := by
    refine voff_nop_xR (nL ?_) (nL ?_) u2 <;> simp only [pt_fst, q3, q5, q6] <;> cls_ne
  -- the value
  have val : g₆ (.inl e₁, .inl e₂, .inl e₃) = f (.inl a₁, .inl a₂, .inl a₃) := by
    rw [hg₆, nop_xR_eval3 (by rw [q6, q3]; cls_ne) (nL (by rw [q4, q6]; cls_ne))
      (nL (by simp only [pt_fst, q4, q3]; cls_ne)) (nL (by rw [q5, q6]; cls_ne))
      (nL (by simp only [pt_fst, q5, q3]; cls_ne))]
    rw [hg₅, nop_xR_eval2 (by rw [q5, q2]; cls_ne) (nL (by rw [q4, q5]; cls_ne))
      (nL (by simp only [pt_fst, q4, q2]; cls_ne)) (nL (by rw [q3, q5]; cls_ne))
      (nL (by simp only [pt_fst, q3, q2]; cls_ne))]
    rw [hg₄, nop_xR_eval1 (by rw [q4, q1]; cls_ne) (nL (by rw [q2, q4]; cls_ne))
      (nL (by simp only [pt_fst, q2, q1]; cls_ne)) (nL (by rw [q3, q4]; cls_ne))
      (nL (by simp only [pt_fst, q3, q1]; cls_ne))]
    rw [hg₃, nop_xR_eval3 (by rw [q3]; cls_ne) (nL (by rw [q1, q3]; cls_ne))
      (nL (by simp only [pt_fst, q1]; cls_ne)) (nL (by rw [q2, q3]; cls_ne))
      (nL (by simp only [pt_fst, q2]; cls_ne))]
    rw [hg₂, nop_xR_eval2 (by rw [q2]; cls_ne) (nL (by rw [q1, q2]; cls_ne))
      (nL (by simp only [pt_fst, q1]; cls_ne)) (nL (by rw [q2]; cls_ne))
      (nL (by simp only [pt_fst]; cls_ne))]
    rw [hg₁, nop_xR_eval1 (by rw [q1]; cls_ne) (nL (by rw [q1]; cls_ne))
      (nL (by simp only [pt_fst]; cls_ne)) (nL (by rw [q1]; cls_ne))
      (nL (by simp only [pt_fst]; cls_ne))]
  exact ⟨e₁, e₂, e₃, by rw [q4, q5]; cls_ne, by rw [q4, q6]; cls_ne, by rw [q5, q6]; cls_ne,
    g₆, m₆, u1'', u2', u3, val⟩

end GroupIso.W20Ax
