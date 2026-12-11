import GroupIso.ThreeTensor.Alg3.W15Ax.OLayer

/-!
# Moving basis tensors between letters by root vectors

Let `U` be a subspace of the orthogonal cube stable under the derivations of the root vectors
`R a b` (`a`, `b` hyperbolic of different classes). Then `U` contains, with a basis tensor of three
hyperbolic letters without partners, every basis tensor of the same pattern (`111`, `112`, `121`,
`123`): one letter is replaced by `R x a` (`mv1`, `mv2`, `mv3`), a repeated letter by two or
three applications (`mv_cc`, `mv_cbc`, `mv_ccc`, with `2, 6 ≠ 0`), and fresh classes are used as
intermediate letters (`mv_abc`, `mv_aab`, `mv_aba`, `mv_aaa`).

This replaces the Weyl group elements of the symplectic case (`W14Ax/Weyl.lean`), which do not
all lie in `Ω(Q)`, in the highest-weight argument of `cubic:weight-multiplicities` ("the position action
of `S₃` ... the patterns `111`, `112`, `123`"). All proved.
-/

namespace GroupIso.W15Ax

open Matrix GroupIso.W14Ax

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

theorem exists_fresh (s : Finset (Fin m)) (h : s.card < m) : ∃ l : Fin m, l ∉ s := by
  by_contra hc
  push Not at hc
  have : (Finset.univ : Finset (Fin m)) ⊆ s := fun l _ => hc l
  have := Finset.card_le_card this
  simp at this; omega

theorem card6 (a b c x y z : Fin m) : ({a, b, c, x, y, z} : Finset (Fin m)).card ≤ 6 := by
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  simp

theorem fresh6 (hm : 8 ≤ m) (a b c x y z : Fin m) :
    ∃ l : Fin m, l ≠ a ∧ l ≠ b ∧ l ≠ c ∧ l ≠ x ∧ l ≠ y ∧ l ≠ z := by
  obtain ⟨l, hl⟩ := exists_fresh {a, b, c, x, y, z} ((card6 a b c x y z).trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact ⟨l, hl⟩

section Move

variable {U : Submodule K (I3 (OL m k) → K)}
  (hR : ∀ x y : Lt m, x.1 ≠ y.1 → Pres U (dv (R d (.inl x) (.inl y))))
include hR

theorem mv1 {a b c x : Lt m} (hxa : x.1 ≠ a.1) (hxb : x.1 ≠ b.1) (hxc : x.1 ≠ c.1) (hba : b ≠ a)
    (hca : c ≠ a) (h : bv (.inl a, .inl b, .inl c) ∈ U) : bv (.inl x, .inl b, .inl c) ∈ U := by
  have := hR x a hxa _ h
  rw [dvR_bv] at this
  have e1 : a ≠ pt x := ne_pt_of_fst_ne (Ne.symm hxa)
  have e2 : b ≠ pt x := ne_pt_of_fst_ne (Ne.symm hxb)
  have e3 : c ≠ pt x := ne_pt_of_fst_ne (Ne.symm hxc)
  simpa [e1, e2, e3, hba, hca] using this

theorem mv2 {a b c x : Lt m} (hxa : x.1 ≠ a.1) (hxb : x.1 ≠ b.1) (hxc : x.1 ≠ c.1) (hba : b ≠ a)
    (hca : c ≠ a) (h : bv (.inl b, .inl a, .inl c) ∈ U) : bv (.inl b, .inl x, .inl c) ∈ U := by
  have := hR x a hxa _ h
  rw [dvR_bv] at this
  have e1 : a ≠ pt x := ne_pt_of_fst_ne (Ne.symm hxa)
  have e2 : b ≠ pt x := ne_pt_of_fst_ne (Ne.symm hxb)
  have e3 : c ≠ pt x := ne_pt_of_fst_ne (Ne.symm hxc)
  simpa [e1, e2, e3, hba, hca] using this

theorem mv3 {a b c x : Lt m} (hxa : x.1 ≠ a.1) (hxb : x.1 ≠ b.1) (hxc : x.1 ≠ c.1) (hba : b ≠ a)
    (hca : c ≠ a) (h : bv (.inl b, .inl c, .inl a) ∈ U) : bv (.inl b, .inl c, .inl x) ∈ U := by
  have := hR x a hxa _ h
  rw [dvR_bv] at this
  have e1 : a ≠ pt x := ne_pt_of_fst_ne (Ne.symm hxa)
  have e2 : b ≠ pt x := ne_pt_of_fst_ne (Ne.symm hxb)
  have e3 : c ≠ pt x := ne_pt_of_fst_ne (Ne.symm hxc)
  simpa [e1, e2, e3, hba, hca] using this

omit hR in
theorem mem_of_smul_mem' {s : K} (hs : s ≠ 0) {v : I3 (OL m k) → K} (h : s • v ∈ U) : v ∈ U := by
  have := U.smul_mem s⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at this

theorem mv_cc (h2 : (2 : K) ≠ 0) {a b c : Lt m} (hca : c.1 ≠ a.1) (hcb : c.1 ≠ b.1)
    (hab : a.1 ≠ b.1) (h : bv (.inl a, .inl a, .inl b) ∈ U) : bv (.inl c, .inl c, .inl b) ∈ U := by
  have e1 : a ≠ pt c := ne_pt_of_fst_ne (Ne.symm hca)
  have e2 : b ≠ pt c := ne_pt_of_fst_ne (Ne.symm hcb)
  have e3 : b ≠ a := ne_of_fst_ne (Ne.symm hab)
  have e4 : c ≠ a := ne_of_fst_ne hca
  have e5 : c ≠ pt c := ne_pt c
  have s1 := hR c a hca _ h
  rw [dvR_bv] at s1
  simp [e1, e2, e3] at s1
  have s2 := hR c a hca _ s1
  rw [Matrix.mulVec_add, dvR_bv, dvR_bv] at s2
  simp [e1, e2, e3, e4, e5] at s2
  rw [← two_smul K] at s2
  exact mem_of_smul_mem' h2 s2

theorem mv_cbc (h2 : (2 : K) ≠ 0) {a b c : Lt m} (hca : c.1 ≠ a.1) (hcb : c.1 ≠ b.1)
    (hab : a.1 ≠ b.1) (h : bv (.inl a, .inl b, .inl a) ∈ U) : bv (.inl c, .inl b, .inl c) ∈ U := by
  have e1 : a ≠ pt c := ne_pt_of_fst_ne (Ne.symm hca)
  have e2 : b ≠ pt c := ne_pt_of_fst_ne (Ne.symm hcb)
  have e3 : b ≠ a := ne_of_fst_ne (Ne.symm hab)
  have e4 : c ≠ a := ne_of_fst_ne hca
  have e5 : c ≠ pt c := ne_pt c
  have s1 := hR c a hca _ h
  rw [dvR_bv] at s1
  simp [e1, e2, e3] at s1
  have s2 := hR c a hca _ s1
  rw [Matrix.mulVec_add, dvR_bv, dvR_bv] at s2
  simp [e1, e2, e3, e4, e5] at s2
  rw [← two_smul K] at s2
  exact mem_of_smul_mem' h2 s2

theorem mv_ccc (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {a c : Lt m} (hca : c.1 ≠ a.1)
    (h : bv (.inl a, .inl a, .inl a) ∈ U) : bv (.inl c, .inl c, .inl c) ∈ U := by
  have e1 : a ≠ pt c := ne_pt_of_fst_ne (Ne.symm hca)
  have e4 : c ≠ a := ne_of_fst_ne hca
  have e5 : c ≠ pt c := ne_pt c
  have s1 := hR c a hca _ h
  rw [dvR_bv] at s1
  simp [e1] at s1
  have s2 := hR c a hca _ s1
  rw [Matrix.mulVec_add, Matrix.mulVec_add, dvR_bv, dvR_bv, dvR_bv] at s2
  simp [e1, e4, e5] at s2
  have s3 := hR c a hca _ s2
  simp only [Matrix.mulVec_add, dvR_bv] at s3
  simp [e1, e4, e5] at s3
  have e : bv (.inl c, .inl c, .inl c) + bv (.inl c, .inl c, .inl c) +
      (bv (.inl c, .inl c, .inl c) + bv (.inl c, .inl c, .inl c)) +
      (bv (.inl c, .inl c, .inl c) + bv (.inl c, .inl c, .inl c)) =
      ((2 : K) * 3) • (bv (.inl c, .inl c, .inl c) : I3 (OL m k) → K) := by module
  rw [e] at s3
  exact mem_of_smul_mem' (mul_ne_zero h2 h3) s3

/-- **Patterns `123`**: all triples of distinct classes. -/
theorem mv_abc (hm : 8 ≤ m) {a b c x y z : Lt m} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (hbc : b.1 ≠ c.1) (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1)
    (h : bv (.inl a, .inl b, .inl c) ∈ U) : bv (.inl x, .inl y, .inl z) ∈ U := by
  obtain ⟨l1, h1a, h1b, h1c, h1x, h1y, h1z⟩ := fresh6 hm a.1 b.1 c.1 x.1 y.1 z.1
  set f1 : Lt m := (l1, false)
  have s1 : bv (.inl f1, .inl b, .inl c) ∈ U :=
    mv1 hR h1a h1b h1c (ne_of_fst_ne (Ne.symm hab)) (ne_of_fst_ne (Ne.symm hac)) h
  obtain ⟨l2, h2b, h2c, h2f, h2x, h2y, h2z⟩ := fresh6 hm b.1 c.1 l1 x.1 y.1 z.1
  set f2 : Lt m := (l2, false)
  have s2 : bv (.inl f1, .inl f2, .inl c) ∈ U :=
    mv2 hR h2b h2f h2c (ne_of_fst_ne h1b) (ne_of_fst_ne (Ne.symm hbc)) s1
  obtain ⟨l3, h3c, h3f, h3g, h3x, h3y, h3z⟩ := fresh6 hm c.1 l1 l2 x.1 y.1 z.1
  set f3 : Lt m := (l3, false)
  have s3 : bv (.inl f1, .inl f2, .inl f3) ∈ U :=
    mv3 hR h3c h3f h3g (ne_of_fst_ne h1c) (ne_of_fst_ne h2c) s2
  have s4 : bv (.inl x, .inl f2, .inl f3) ∈ U :=
    mv1 hR (fun e => h1x e.symm) (fun e => h2x e.symm) (fun e => h3x e.symm)
      (ne_of_fst_ne (fun e => h2f e)) (ne_of_fst_ne (fun e => h3f e)) s3
  have s5 : bv (.inl x, .inl y, .inl f3) ∈ U :=
    mv2 hR (fun e => h2y e.symm) hxy.symm (fun e => h3y e.symm)
      (ne_of_fst_ne (fun e => h2x e.symm)) (ne_of_fst_ne (fun e => h3g e)) s4
  exact mv3 hR (fun e => h3z e.symm) hxz.symm hyz.symm
    (ne_of_fst_ne (fun e => h3x e.symm)) (ne_of_fst_ne (fun e => h3y e.symm)) s5

/-- **Patterns `112`**. -/
theorem mv_aab (h2 : (2 : K) ≠ 0) (hm : 8 ≤ m) {a b c e : Lt m} (hab : a.1 ≠ b.1)
    (hce : c.1 ≠ e.1) (h : bv (.inl a, .inl a, .inl b) ∈ U) : bv (.inl c, .inl c, .inl e) ∈ U := by
  obtain ⟨l1, h1a, h1b, h1c, h1e, -, -⟩ := fresh6 hm a.1 b.1 c.1 e.1 e.1 e.1
  set f : Lt m := (l1, false)
  have s1 : bv (.inl a, .inl a, .inl f) ∈ U :=
    mv3 hR h1b h1a h1a (ne_of_fst_ne hab) (ne_of_fst_ne hab) h
  obtain ⟨l2, h2a, h2f, h2c, -, -, -⟩ := fresh6 hm a.1 l1 c.1 c.1 c.1 c.1
  set g : Lt m := (l2, false)
  have s2 : bv (.inl g, .inl g, .inl f) ∈ U :=
    mv_cc hR h2 h2a h2f (fun e => h1a e.symm) s1
  have s3 : bv (.inl c, .inl c, .inl f) ∈ U :=
    mv_cc hR h2 (fun e => h2c e.symm) (fun e => h1c e.symm) (fun e => h2f e) s2
  exact mv3 hR (fun e' => h1e e'.symm) hce.symm hce.symm (ne_of_fst_ne (fun e' => h1c e'.symm))
    (ne_of_fst_ne (fun e' => h1c e'.symm)) s3

/-- **Patterns `121`**. -/
theorem mv_aba (h2 : (2 : K) ≠ 0) (hm : 8 ≤ m) {a b c e : Lt m} (hab : a.1 ≠ b.1)
    (hce : c.1 ≠ e.1) (h : bv (.inl a, .inl b, .inl a) ∈ U) : bv (.inl c, .inl e, .inl c) ∈ U := by
  obtain ⟨l1, h1a, h1b, h1c, h1e, -, -⟩ := fresh6 hm a.1 b.1 c.1 e.1 e.1 e.1
  set f : Lt m := (l1, false)
  have s1 : bv (.inl a, .inl f, .inl a) ∈ U :=
    mv2 hR h1b h1a h1a (ne_of_fst_ne hab) (ne_of_fst_ne hab) h
  obtain ⟨l2, h2a, h2f, h2c, -, -, -⟩ := fresh6 hm a.1 l1 c.1 c.1 c.1 c.1
  set g : Lt m := (l2, false)
  have s2 : bv (.inl g, .inl f, .inl g) ∈ U :=
    mv_cbc hR h2 h2a h2f (fun e => h1a e.symm) s1
  have s3 : bv (.inl c, .inl f, .inl c) ∈ U :=
    mv_cbc hR h2 (fun e => h2c e.symm) (fun e => h1c e.symm) (fun e => h2f e) s2
  exact mv2 hR (fun e' => h1e e'.symm) hce.symm hce.symm (ne_of_fst_ne (fun e' => h1c e'.symm))
    (ne_of_fst_ne (fun e' => h1c e'.symm)) s3

/-- **Patterns `111`**. -/
theorem mv_aaa (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hm : 8 ≤ m) {a c : Lt m}
    (h : bv (.inl a, .inl a, .inl a) ∈ U) : bv (.inl c, .inl c, .inl c) ∈ U := by
  obtain ⟨l, hla, hlc, -, -, -, -⟩ := fresh6 hm a.1 c.1 c.1 c.1 c.1 c.1
  have s1 : bv (.inl (l, false), .inl (l, false), .inl (l, false)) ∈ U := mv_ccc hR h2 h3 hla h
  exact mv_ccc hR h2 h3 (fun e => hlc e.symm) s1

end Move

end GroupIso.W15Ax
