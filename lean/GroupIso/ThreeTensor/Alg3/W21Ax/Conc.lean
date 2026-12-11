import GroupIso.ThreeTensor.Alg3.W21Ax.Root

/-!
# Concentration on three letters by short root elements, characteristic two

`conc6S`: let `Y` be a subspace of the cube on the letters `Lt m` invariant under the root
elements `xG q c a` of `GroupIso.W21Ax.Root` (`GInv s q Y`, `q` vanishing off the class `s`), and
let `f ∈ Y` have a nonzero value at three letters `a₁, a₂, a₃` of distinct classes outside `s`.
Then `Y` contains a vector supported on the arrangements of three letters `e₁, e₂, e₃` of distinct
classes outside `s`, with value `f(a₁, a₂, a₃)` at `(e₁, e₂, e₃)`.

Proof (the argument of `GroupIso.W20Ax.conc6`, here with the short root elements
`xS c a = 1 + rv c a` of the classes outside `s`, which are root elements of `Ω`): `xS c a`
replaces the letter `a` by `c` and `c'` by `a'`, so `xS c a - 1` produces vectors vanishing at the
triples without `c` and `a'`. Three such lowerings at fresh letters `c₁, c₂, c₃` give a vector
vanishing at the triples with a letter `eᵢ'` of a fresh class, and three more lowerings `xS eᵢ cᵢ`
give a vector vanishing at the triples without `eᵢ`. This replaces the long root elements of the
symplectic case (`GroupIso.W18Ax.lowerL3`), which do not lie in `Ω`, for the simple layers of the
orthogonal cube in characteristic two (`cubic:binary-pure-powers`). All proved.
-/

namespace GroupIso.W21Ax

open GroupIso.W14Ax GroupIso.W18Ax GroupIso.W20Ax Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-! ## Supports (general letters) -/

section GenL

variable {L : Type*} [Fintype L] [DecidableEq L]

omit [Fintype L] [DecidableEq L] in
theorem voff2_of_voff' {p : L} {g : I3 L → K} (h : VOff p g) : VOff2 p p g := fun ι h₁ _ => h ι h₁

omit [Fintype L] [DecidableEq L] in
theorem has_of_voff2' {p q : L} {g : I3 L → K} (h : VOff2 p q g) {ι : I3 L} (hι : g ι ≠ 0) :
    HasX p ι ∨ HasX q ι := by
  by_contra hc
  push Not at hc
  exact hι (h ι hc.1 hc.2)

omit [Fintype L] [DecidableEq L] in
/-- A vector vanishing off one letter of each of three disjoint pairs vanishes at the triples
containing a fifth letter (as `GroupIso.W20Ax.vhas_of3`). -/
theorem vhas_of3' {p₁ q₁ p₂ q₂ p₃ q₃ r : L} {g : I3 L → K}
    (a1 : p₁ ≠ p₂) (a2 : p₁ ≠ q₂) (a3 : q₁ ≠ p₂) (a4 : q₁ ≠ q₂)
    (b1 : p₁ ≠ p₃) (b2 : p₁ ≠ q₃) (b3 : q₁ ≠ p₃) (b4 : q₁ ≠ q₃)
    (c1 : p₂ ≠ p₃) (c2 : p₂ ≠ q₃) (c3 : q₂ ≠ p₃) (c4 : q₂ ≠ q₃)
    (r1 : r ≠ p₁) (r2 : r ≠ q₁) (r3 : r ≠ p₂) (r4 : r ≠ q₂) (r5 : r ≠ p₃) (r6 : r ≠ q₃)
    (h₁ : VOff2 p₁ q₁ g) (h₂ : VOff2 p₂ q₂ g) (h₃ : VOff2 p₃ q₃ g) : VHas r g := by
  intro ι hι
  by_contra hne
  rcases has_of_voff2' h₁ hne with e₁ | e₁ <;> rcases has_of_voff2' h₂ hne with e₂ | e₂ <;>
    rcases has_of_voff2' h₃ hne with e₃ | e₃
  · exact not_hasX_of3 a1 b1 c1 r1 r3 r5 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a1 b2 c2 r1 r3 r6 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a2 b1 c3 r1 r4 r5 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a2 b2 c4 r1 r4 r6 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a3 b3 c1 r2 r3 r5 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a3 b4 c2 r2 r3 r6 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a4 b3 c3 r2 r4 r5 e₁ e₂ e₃ hι
  · exact not_hasX_of3 a4 b4 c4 r2 r4 r6 e₁ e₂ e₃ hι

end GenL

/-! ## Rows and columns of `xS` -/

theorem xS_apply' (c a x u : Lt m) :
    (xS c a : Matrix (Lt m) (Lt m) K) x u = (if x = u then 1 else 0) +
      ((if x = c ∧ u = a then 1 else 0) -
        sg c * sg a * (if x = pt a ∧ u = pt c then 1 else 0)) := by
  simp only [xS, Matrix.add_apply, Matrix.one_apply, rv_apply]
  have e1 : (c = x ∧ a = u) ↔ (x = c ∧ u = a) :=
    ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  have e2 : (pt a = x ∧ pt c = u) ↔ (x = pt a ∧ u = pt c) :=
    ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  simp only [e1, e2]

theorem rowId_xS {c a x : Lt m} (h1 : x ≠ c) (h3 : x ≠ pt a) :
    RowId (xS c a : Matrix (Lt m) (Lt m) K) x := fun u => by
  rw [xS_apply']; simp [h1, h3]

theorem col_xS {c a w : Lt m} (h1 : w ≠ a) (h3 : w ≠ pt c) :
    ∀ x, x ≠ w → (xS c a : Matrix (Lt m) (Lt m) K) x w = 0 := fun x hx => by
  rw [xS_apply']; simp [hx, h1, h3]

theorem rowvhas_xS (c a : Lt m) : ∀ x : Lt m, x ≠ c → ∀ u, u ≠ pt c →
    (xS c a : Matrix (Lt m) (Lt m) K) x u = if x = u then 1 else 0 := fun x hx u hu => by
  rw [xS_apply']; simp [hx, hu]

/-- `xS c a - 1` on the cube. -/
noncomputable def nopS (c a : Lt m) (f : I3 (Lt m) → K) : I3 (Lt m) → K :=
  kr (xS c a) (xS c a) (xS c a) *ᵥ f - f

theorem nopS_mem {Y : Submodule K (I3 (Lt m) → K)} {c a : Lt m}
    (hM : Pres Y (kr (xS c a) (xS c a) (xS c a))) {f : I3 (Lt m) → K} (hf : f ∈ Y) :
    nopS c a f ∈ Y := Y.sub_mem (hM f hf) hf

theorem voff2_nopS_self (c a : Lt m) (f : I3 (Lt m) → K) : VOff2 c (pt a) (nopS c a f) :=
  voff2_nop (fun _ h h' => rowId_xS h h') f

theorem voff2_nopS {c a p q : Lt m} (hp1 : p ≠ a) (hp2 : p ≠ pt c) (hq1 : q ≠ a) (hq2 : q ≠ pt c)
    {h : I3 (Lt m) → K} (hh : VOff2 p q h) : VOff2 p q (nopS c a h) :=
  voff2_sub (voff2_kr (col_xS hp1 hp2) (col_xS hq1 hq2) hh) hh

theorem voff_nopS {c a p : Lt m} (hp1 : p ≠ a) (hp2 : p ≠ pt c) {h : I3 (Lt m) → K}
    (hh : VOff p h) : VOff p (nopS c a h) :=
  voff_sub (voff_kr (col_xS hp1 hp2) hh) hh

theorem voff_nopS_vhas (c a : Lt m) {h : I3 (Lt m) → K} (hh : VHas (pt c) h) :
    VOff c (nopS c a h) :=
  kr_eq_of_vhas (rowvhas_xS c a) hh

theorem sum_xS_c {c a : Lt m} (hca : c.1 ≠ a.1) (F : Lt m → K) :
    ∑ u, (xS c a : Matrix (Lt m) (Lt m) K) c u * F u = F c + F a := by
  have h : c ≠ pt a := fun e => hca (by rw [e, pt_fst])
  rw [xS, sum_one_add_rv]
  simp [h]

theorem nopS_eval1 {c a : Lt m} (hca : c.1 ≠ a.1) {y z : Lt m} (hy1 : y ≠ c) (hy2 : y ≠ pt a)
    (hz1 : z ≠ c) (hz2 : z ≠ pt a) (f : I3 (Lt m) → K) :
    nopS c a f (c, y, z) = f (a, y, z) := by
  rw [nopS, Pi.sub_apply, kr_eval1 (rowId_xS hy1 hy2) (rowId_xS hz1 hz2), sum_xS_c hca]
  ring

theorem nopS_eval2 {c a : Lt m} (hca : c.1 ≠ a.1) {x z : Lt m} (hx1 : x ≠ c) (hx2 : x ≠ pt a)
    (hz1 : z ≠ c) (hz2 : z ≠ pt a) (f : I3 (Lt m) → K) :
    nopS c a f (x, c, z) = f (x, a, z) := by
  rw [nopS, Pi.sub_apply, kr_eval2 (rowId_xS hx1 hx2) (rowId_xS hz1 hz2), sum_xS_c hca]
  ring

theorem nopS_eval3 {c a : Lt m} (hca : c.1 ≠ a.1) {x y : Lt m} (hx1 : x ≠ c) (hx2 : x ≠ pt a)
    (hy1 : y ≠ c) (hy2 : y ≠ pt a) (f : I3 (Lt m) → K) :
    nopS c a f (x, y, c) = f (x, y, a) := by
  rw [nopS, Pi.sub_apply, kr_eval3 (rowId_xS hx1 hx2) (rowId_xS hy1 hy2), sum_xS_c hca]
  ring

theorem pres_xS {s : Fin m} {q : Lt m → K} (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0)
    {Y : Submodule K (I3 (Lt m) → K)} (hY : GInv s q Y) {c a : Lt m} (hca : c.1 ≠ a.1)
    (hc : c.1 ≠ s) (ha : a.1 ≠ s) : Pres Y (kr (xS c a) (xS c a) (xS c a)) := by
  have := hY c a hca ha
  rwa [xG_of_zero (hq c hc)] at this

/-- Distinct classes, as a tactic. -/
macro "cls_ne2" : tactic =>
  `(tactic| first | assumption | exact Ne.symm (by assumption))

/-- **Concentration on three letters** (short root elements of `Ω`, ten classes). -/
theorem conc6S {s : Fin m} {q : Lt m → K} (hq : ∀ x : Lt m, x.1 ≠ s → q x = 0)
    {Y : Submodule K (I3 (Lt m) → K)} (hY : GInv s q Y) (hm : 10 ≤ m) {f : I3 (Lt m) → K}
    (hf : f ∈ Y) {a₁ a₂ a₃ : Lt m} (h₁₂ : a₁.1 ≠ a₂.1) (h₁₃ : a₁.1 ≠ a₃.1) (h₂₃ : a₂.1 ≠ a₃.1)
    (s₁ : a₁.1 ≠ s) (s₂ : a₂.1 ≠ s) (s₃ : a₃.1 ≠ s) :
    ∃ e₁ e₂ e₃ : Lt m, e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₃.1 ∧ e₂.1 ≠ e₃.1 ∧ e₁.1 ≠ s ∧ e₂.1 ≠ s ∧
      e₃.1 ≠ s ∧ ∃ h ∈ Y, VOff e₁ h ∧ VOff e₂ h ∧ VOff e₃ h ∧
        h (e₁, e₂, e₃) = f (a₁, a₂, a₃) := by
  classical
  obtain ⟨j₁, hj₁⟩ := exists_fresh_cls [a₁.1, a₂.1, a₃.1, s] (by simp; omega)
  obtain ⟨j₂, hj₂⟩ := exists_fresh_cls [a₁.1, a₂.1, a₃.1, s, j₁] (by simp; omega)
  obtain ⟨j₃, hj₃⟩ := exists_fresh_cls [a₁.1, a₂.1, a₃.1, s, j₁, j₂] (by simp; omega)
  obtain ⟨j₄, hj₄⟩ := exists_fresh_cls [a₁.1, a₂.1, a₃.1, s, j₁, j₂, j₃] (by simp; omega)
  obtain ⟨j₅, hj₅⟩ := exists_fresh_cls [a₁.1, a₂.1, a₃.1, s, j₁, j₂, j₃, j₄] (by simp; omega)
  obtain ⟨j₆, hj₆⟩ := exists_fresh_cls [a₁.1, a₂.1, a₃.1, s, j₁, j₂, j₃, j₄, j₅]
    (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj₁ hj₂ hj₃ hj₄ hj₅ hj₆
  obtain ⟨n11, n12, n13, z1⟩ := hj₁
  obtain ⟨n21, n22, n23, z2, n24⟩ := hj₂
  obtain ⟨n31, n32, n33, z3, n34, n35⟩ := hj₃
  obtain ⟨n41, n42, n43, z4, n44, n45, n46⟩ := hj₄
  obtain ⟨n51, n52, n53, z5, n54, n55, n56, n57⟩ := hj₅
  obtain ⟨n61, n62, n63, z6, n64, n65, n66, n67, n68⟩ := hj₆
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
  set g₁ := nopS c₁ a₁ f with hg₁
  set g₂ := nopS c₂ a₂ g₁ with hg₂
  set g₃ := nopS c₃ a₃ g₂ with hg₃
  set g₄ := nopS e₁ c₁ g₃ with hg₄
  set g₅ := nopS e₂ c₂ g₄ with hg₅
  set g₆ := nopS e₃ c₃ g₅ with hg₆
  have m₁ : g₁ ∈ Y := nopS_mem (pres_xS hq hY (by rw [q1]; cls_ne2) z1 s₁) hf
  have m₂ : g₂ ∈ Y := nopS_mem (pres_xS hq hY (by rw [q2]; cls_ne2) z2 s₂) m₁
  have m₃ : g₃ ∈ Y := nopS_mem (pres_xS hq hY (by rw [q3]; cls_ne2) z3 s₃) m₂
  have m₄ : g₄ ∈ Y := nopS_mem (pres_xS hq hY (by rw [q4, q1]; cls_ne2) z4 z1) m₃
  have m₅ : g₅ ∈ Y := nopS_mem (pres_xS hq hY (by rw [q5, q2]; cls_ne2) z5 z2) m₄
  have m₆ : g₆ ∈ Y := nopS_mem (pres_xS hq hY (by rw [q6, q3]; cls_ne2) z6 z3) m₅
  -- supports after the first round
  have v1 : VOff2 c₁ (pt a₁) g₃ := by
    refine voff2_nopS (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
      (voff2_nopS (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
        (voff2_nopS_self _ _ _)) <;>
      simp only [pt_fst, q1, q2, q3] <;> cls_ne2
  have v2 : VOff2 c₂ (pt a₂) g₃ := by
    refine voff2_nopS (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
      (voff2_nopS_self _ _ _) <;>
      simp only [pt_fst, q2, q3] <;> cls_ne2
  have v3 : VOff2 c₃ (pt a₃) g₃ := voff2_nopS_self _ _ _
  have w1 : VHas (pt e₁) g₃ := by
    refine vhas_of3' (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
      (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
      (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
      (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) v1 v2 v3 <;>
      simp only [pt_fst, q1, q2, q3, q4] <;> cls_ne2
  -- the second round
  have u1 : VOff e₁ g₄ := voff_nopS_vhas _ _ w1
  have v2' : VOff2 c₂ (pt a₂) g₄ := by
    refine voff2_nopS (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) v2 <;>
      simp only [pt_fst, q1, q2, q4] <;> cls_ne2
  have v3' : VOff2 c₃ (pt a₃) g₄ := by
    refine voff2_nopS (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) v3 <;>
      simp only [pt_fst, q1, q3, q4] <;> cls_ne2
  have w2 : VHas (pt e₂) g₄ := by
    refine vhas_of3' (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
      (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
      (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
      (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
      (voff2_of_voff' u1) v2' v3' <;>
      simp only [pt_fst, q2, q3, q4, q5] <;> cls_ne2
  have u2 : VOff e₂ g₅ := voff_nopS_vhas _ _ w2
  have u1' : VOff e₁ g₅ := by
    refine voff_nopS (ne_of_cls ?_) (ne_of_cls ?_) u1 <;> simp only [pt_fst, q2, q4, q5] <;>
      cls_ne2
  have v3'' : VOff2 c₃ (pt a₃) g₅ := by
    refine voff2_nopS (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) v3' <;>
      simp only [pt_fst, q2, q3, q5] <;> cls_ne2
  have w3 : VHas (pt e₃) g₅ := by
    refine vhas_of3' (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
      (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
      (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
      (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_) (ne_of_cls ?_)
      (voff2_of_voff' u1') (voff2_of_voff' u2) v3'' <;>
      simp only [pt_fst, q3, q4, q5, q6] <;> cls_ne2
  have u3 : VOff e₃ g₆ := voff_nopS_vhas _ _ w3
  have u1'' : VOff e₁ g₆ := by
    refine voff_nopS (ne_of_cls ?_) (ne_of_cls ?_) u1' <;> simp only [pt_fst, q3, q4, q6] <;>
      cls_ne2
  have u2' : VOff e₂ g₆ := by
    refine voff_nopS (ne_of_cls ?_) (ne_of_cls ?_) u2 <;> simp only [pt_fst, q3, q5, q6] <;>
      cls_ne2
  -- the value
  have val : g₆ (e₁, e₂, e₃) = f (a₁, a₂, a₃) := by
    rw [hg₆, nopS_eval3 (by rw [q6, q3]; cls_ne2) (ne_of_cls (by rw [q4, q6]; cls_ne2))
      (ne_of_cls (by simp only [pt_fst, q4, q3]; cls_ne2)) (ne_of_cls (by rw [q5, q6]; cls_ne2))
      (ne_of_cls (by simp only [pt_fst, q5, q3]; cls_ne2))]
    rw [hg₅, nopS_eval2 (by rw [q5, q2]; cls_ne2) (ne_of_cls (by rw [q4, q5]; cls_ne2))
      (ne_of_cls (by simp only [pt_fst, q4, q2]; cls_ne2)) (ne_of_cls (by rw [q3, q5]; cls_ne2))
      (ne_of_cls (by simp only [pt_fst, q3, q2]; cls_ne2))]
    rw [hg₄, nopS_eval1 (by rw [q4, q1]; cls_ne2) (ne_of_cls (by rw [q2, q4]; cls_ne2))
      (ne_of_cls (by simp only [pt_fst, q2, q1]; cls_ne2)) (ne_of_cls (by rw [q3, q4]; cls_ne2))
      (ne_of_cls (by simp only [pt_fst, q3, q1]; cls_ne2))]
    rw [hg₃, nopS_eval3 (by rw [q3]; cls_ne2) (ne_of_cls (by rw [q1, q3]; cls_ne2))
      (ne_of_cls (by simp only [pt_fst, q1]; cls_ne2)) (ne_of_cls (by rw [q2, q3]; cls_ne2))
      (ne_of_cls (by simp only [pt_fst, q2]; cls_ne2))]
    rw [hg₂, nopS_eval2 (by rw [q2]; cls_ne2) (ne_of_cls (by rw [q1, q2]; cls_ne2))
      (ne_of_cls (by simp only [pt_fst, q1]; cls_ne2)) (ne_of_cls (by rw [q2]; cls_ne2))
      (ne_of_cls (by simp only [pt_fst]; cls_ne2))]
    rw [hg₁, nopS_eval1 (by rw [q1]; cls_ne2) (ne_of_cls (by rw [q1]; cls_ne2))
      (ne_of_cls (by simp only [pt_fst]; cls_ne2)) (ne_of_cls (by rw [q1]; cls_ne2))
      (ne_of_cls (by simp only [pt_fst]; cls_ne2))]
  exact ⟨e₁, e₂, e₃, by rw [q4, q5]; cls_ne2, by rw [q4, q6]; cls_ne2, by rw [q5, q6]; cls_ne2,
    z4, z5, z6, g₆, m₆, u1'', u2', u3, val⟩

end GroupIso.W21Ax
