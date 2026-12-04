import GroupIso.Classical.P6bPrCubA.SpBasic

/-!
# The zero-one coordinate proof of `tensor:isotropic-trilinear`, for additive forms

`family:char2-invariant-tools`, `tensor:binary-insertion-support` ("The coordinate proof of Lemma tensor:isotropic-trilinear
uses only addition and coefficients zero and one, so the Frobenius twists do not alter it"), in
the namespace `GroupIso.Classical.P6bPrCubA`, characteristic 2.

Let `e` be a hyperbolic family (`B(e_p, e_q) = hypGram p q`) with at least four planes, and `F` a
function of three vectors, additive in each, vanishing on triples lying in three mutually
orthogonal hyperbolic planes (`PTForm`). Then on the family
`F(e_a, e_b, e_c) = ℓ₁(a) g(b, c) + ℓ₂(b) g(a, c) + ℓ₃(c) g(a, b)`, `g = hypGram` (`pt_coord`).
Every test triple of the coordinate proof is a zero-one combination of the `e_p` lying in three
explicit mutually orthogonal planes (`pt_*` configurations); repeated arguments are removed by
additive replacements with a spare plane.
-/

namespace GroupIso.Classical.P6bPrCubA

open GroupIso.Classical

section Coord

variable {K : Type} [Field K] [CharP K 2] {V : Type} [AddCommGroup V] [Module K V]

/-- An additive function of three vectors vanishing on triples in three mutually orthogonal
hyperbolic planes. -/
structure PTForm (B : V →ₗ[K] V →ₗ[K] K) (F : V → V → V → K) : Prop where
  add₁ : ∀ x x' y z, F (x + x') y z = F x y z + F x' y z
  add₂ : ∀ x y y' z, F x (y + y') z = F x y z + F x y' z
  add₃ : ∀ x y z z', F x y (z + z') = F x y z + F x y z'
  pt : ∀ x y z w₁ w₂ w₃, PlaneTriple B x y z w₁ w₂ w₃ → F x y z = 0

omit [CharP K 2] in
theorem planeTriple_rot {B : V →ₗ[K] V →ₗ[K] K} {x y z w₁ w₂ w₃ : V}
    (h : PlaneTriple B x y z w₁ w₂ w₃) : PlaneTriple B y z x w₂ w₃ w₁ := by
  obtain ⟨h1, h2, h3, h12, h13, h23⟩ := h
  exact ⟨h2, h3, h1, h23, fun a ha b hb => (h12 b hb a ha).symm,
    fun a ha b hb => (h13 b hb a ha).symm⟩

/-- Rotation of the arguments. -/
def frot (F : V → V → V → K) : V → V → V → K := fun x y z => F y z x

omit [CharP K 2] in
theorem PTForm.rot {B : V →ₗ[K] V →ₗ[K] K} {F : V → V → V → K} (hF : PTForm B F) :
    PTForm B (frot F) :=
  ⟨fun x x' y z => hF.add₃ y z x x', fun x y y' z => hF.add₁ y y' z x,
    fun x y z z' => hF.add₂ y z z' x,
    fun _ _ _ _ _ _ h => hF.pt _ _ _ _ _ _ (planeTriple_rot h)⟩

theorem hypGram_two {m : ℕ} (p q : Fin m × Bool) :
    (hypGram p q : K) = if p.1 = q.1 ∧ p.2 ≠ q.2 then 1 else 0 := by
  unfold hypGram; split_ifs <;> simp [CharTwo.neg_eq]

theorem add_self_K (a : K) : a + a = 0 := CharTwo.add_self_eq_zero a

variable {m : ℕ} {B : V →ₗ[K] V →ₗ[K] K} {e : Fin m × Bool → V}

/-- Planes indexed by `Fin m × Bool`, with the partner `hypPt`. -/
theorem hB_eq (hgram : ∀ p q, B (e p) (e q) = hypGram p q) (p q : Fin m × Bool) :
    B (e p) (e q) = if p.1 = q.1 ∧ p.2 ≠ q.2 then 1 else 0 := by
  rw [hgram, hypGram_two]

/-- Configuration: three basis vectors in three different planes. -/
theorem pt_basis (hgram : ∀ p q, B (e p) (e q) = hypGram p q) {a b c : Fin m × Bool}
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) :
    PlaneTriple B (e a) (e b) (e c) (e (hypPt a)) (e (hypPt b)) (e (hypPt c)) := by
  have hB := hB_eq hgram
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hB, hypPt]
  · simp [hB, hypPt]
  · simp [hB, hypPt]
  all_goals
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [hB, hypPt, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]

/-- Configuration of the pairing relation: `e_p, e_q + e_q', e_q̄ + e_q̄'`. -/
theorem pt_rel (hgram : ∀ p q, B (e p) (e q) = hypGram p q) {p q q' : Fin m × Bool}
    (hpq : p.1 ≠ q.1) (hpq' : p.1 ≠ q'.1) (hqq' : q.1 ≠ q'.1) :
    PlaneTriple B (e p) (e q + e q') (e (hypPt q) + e (hypPt q')) (e (hypPt p)) (e (hypPt q))
      (e q') := by
  have hB := hB_eq hgram
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hB, hypPt]
  · simp [hB, hypPt, Ne.symm hqq']
  · simp [hB, hypPt, hqq']
  all_goals
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [hB, hypPt, hpq, hpq', hqq', Ne.symm hpq, Ne.symm hpq', Ne.symm hqq', add_self_K]

/-- Configuration for a repeated argument: `e_a, e_a + e_s, e_c`. -/
theorem pt_rep (hgram : ∀ p q, B (e p) (e q) = hypGram p q) {a s c : Fin m × Bool}
    (has : a.1 ≠ s.1) (hac : a.1 ≠ c.1) (hsc : s.1 ≠ c.1) :
    PlaneTriple B (e a) (e a + e s) (e c) (e (hypPt a) + e (hypPt s)) (e (hypPt s))
      (e (hypPt c)) := by
  have hB := hB_eq hgram
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hB, hypPt, has]
  · simp [hB, hypPt, has]
  · simp [hB, hypPt]
  all_goals
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [hB, hypPt, has, hac, hsc, Ne.symm has, Ne.symm hac, Ne.symm hsc, add_self_K]

/-- Configuration for a triply repeated argument: `e_a, e_a + e_s, e_a + e_u`. -/
theorem pt_rep3 (hgram : ∀ p q, B (e p) (e q) = hypGram p q) {a s u : Fin m × Bool}
    (has : a.1 ≠ s.1) (hau : a.1 ≠ u.1) (hsu : s.1 ≠ u.1) :
    PlaneTriple B (e a) (e a + e s) (e a + e u) (e (hypPt a) + e (hypPt s) + e (hypPt u))
      (e (hypPt s)) (e (hypPt u)) := by
  have hB := hB_eq hgram
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hB, hypPt, has, hau]
  · simp [hB, hypPt, has]
  · simp [hB, hypPt, hau]
  all_goals
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [hB, hypPt, has, hau, hsu, Ne.symm has, Ne.symm hau, Ne.symm hsu, add_self_K]

/-- Configuration isolating the coefficient `(e_p, e_p, e_p̄)`:
`e_p + e_j, e_p + e_k, e_p̄ + e_j̄ + e_k̄`. -/
theorem pt_plane (hgram : ∀ p q, B (e p) (e q) = hypGram p q) {p j k : Fin m × Bool}
    (hpj : p.1 ≠ j.1) (hpk : p.1 ≠ k.1) (hjk : j.1 ≠ k.1) :
    PlaneTriple B (e p + e j) (e p + e k) (e (hypPt p) + e (hypPt j) + e (hypPt k))
      (e (hypPt j)) (e (hypPt k)) (e p) := by
  have hB := hB_eq hgram
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hB, hypPt, hpj]
  · simp [hB, hypPt, hpk]
  · simp [hB, hypPt, Ne.symm hpj, Ne.symm hpk]
  all_goals
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [hB, hypPt, hpj, hpk, hjk, Ne.symm hpj, Ne.symm hpk, Ne.symm hjk, add_self_K]

section Core

variable {F : V → V → V → K}

theorem eq_of_add_eq_zero' {a b : K} (h : a + b = 0) : a = b := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  linear_combination h - b * h2

theorem ptF_basis (hgram : ∀ p q, B (e p) (e q) = hypGram p q) (hF : PTForm B F)
    {a b c : Fin m × Bool} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) :
    F (e a) (e b) (e c) = 0 :=
  hF.pt _ _ _ _ _ _ (pt_basis hgram hab hac hbc)

theorem ptF_rel (hgram : ∀ p q, B (e p) (e q) = hypGram p q) (hF : PTForm B F)
    {p q q' : Fin m × Bool} (hpq : p.1 ≠ q.1) (hpq' : p.1 ≠ q'.1) (hqq' : q.1 ≠ q'.1) :
    F (e p) (e q) (e (hypPt q)) = F (e p) (e q') (e (hypPt q')) := by
  have h := hF.pt _ _ _ _ _ _ (pt_rel hgram hpq hpq' hqq')
  rw [hF.add₂, hF.add₃, hF.add₃,
    ptF_basis hgram hF (b := q) (c := hypPt q') hpq hpq' (show q.1 ≠ q'.1 from hqq'),
    ptF_basis hgram hF (b := q') (c := hypPt q) hpq' hpq (show q'.1 ≠ q.1 from Ne.symm hqq'),
    add_zero, zero_add] at h
  exact eq_of_add_eq_zero' h

/-- The pairing coefficient with free first position is independent of the pair's plane. -/
theorem ptF_pair (hm : 3 ≤ m) (hgram : ∀ p q, B (e p) (e q) = hypGram p q) (hF : PTForm B F) :
    ∃ L : Fin m × Bool → K, ∀ p q : Fin m × Bool, q.1 ≠ p.1 →
      F (e p) (e q) (e (hypPt q)) = L p := by
  choose k0 hk0 using fun p : Fin m × Bool => hyp_third_plane hm p.1 p.1
  refine ⟨fun p => F (e p) (e (k0 p, false)) (e (hypPt (k0 p, false))), fun p q hqp => ?_⟩
  by_cases hq : q.1 = k0 p
  · obtain ⟨r, hr1, hr2⟩ := hyp_third_plane hm p.1 (k0 p)
    have e1 := ptF_rel hgram hF (p := p) (q := q) (q' := (r, false)) (Ne.symm hqp)
      (Ne.symm hr1) (by simp [hq, Ne.symm hr2])
    have e2 := ptF_rel hgram hF (p := p) (q := (k0 p, false)) (q' := (r, false))
      (Ne.symm (hk0 p).1) (Ne.symm hr1) (by simp [Ne.symm hr2])
    simp only
    rw [e1, ← e2]
  · exact ptF_rel hgram hF (Ne.symm hqp) (Ne.symm (hk0 p).1) hq

theorem ptF_rep (hm : 4 ≤ m) (hgram : ∀ p q, B (e p) (e q) = hypGram p q) (hF : PTForm B F)
    {a c : Fin m × Bool} (hac : a.1 ≠ c.1) : F (e a) (e a) (e c) = 0 := by
  obtain ⟨s, hs1, hs2⟩ := hyp_third_plane (by omega) a.1 c.1
  have h := hF.pt _ _ _ _ _ _ (pt_rep hgram (s := (s, false)) (Ne.symm hs1) hac hs2)
  rw [hF.add₂, ptF_basis hgram hF (b := (s, false)) (c := c) (Ne.symm hs1) hac hs2,
    add_zero] at h
  exact h

theorem ptF_rep3 (hm : 4 ≤ m) (hgram : ∀ p q, B (e p) (e q) = hypGram p q) (hF : PTForm B F)
    (a : Fin m × Bool) : F (e a) (e a) (e a) = 0 := by
  obtain ⟨s, hs1, -⟩ := hyp_third_plane (by omega) a.1 a.1
  obtain ⟨u, hu1, hu2⟩ := hyp_third_plane (by omega) a.1 s
  have hsu : (s, false).1 ≠ (u, false).1 := Ne.symm hu2
  have h := hF.pt _ _ _ _ _ _ (pt_rep3 hgram (s := (s, false)) (u := (u, false)) (Ne.symm hs1)
    (Ne.symm hu1) hsu)
  rw [hF.add₂, hF.add₃, hF.add₃, ptF_rep hm hgram hF (c := (u, false)) (Ne.symm hu1),
    ptF_basis hgram hF (b := (s, false)) (c := (u, false)) (Ne.symm hs1) (Ne.symm hu1) hsu] at h
  have h2 : F (e a) (e (s, false)) (e a) = 0 := by
    have := ptF_rep hm hgram hF.rot (a := a) (c := (s, false)) (Ne.symm hs1)
    simpa [frot] using this
  rw [h2, add_zero, add_zero, add_zero] at h
  exact h

/-- The coefficient `(e_p, e_p, e_p̄)`. -/
theorem ptF_inplane (hm : 3 ≤ m) (hgram : ∀ p q, B (e p) (e q) = hypGram p q)
    (hF : PTForm B F) (L₁ L₂ : Fin m × Bool → K)
    (hL₁ : ∀ p q : Fin m × Bool, q.1 ≠ p.1 → F (e p) (e q) (e (hypPt q)) = L₁ p)
    (hL₂ : ∀ p q : Fin m × Bool, q.1 ≠ p.1 → F (e q) (e p) (e (hypPt q)) = L₂ p)
    (hrep : ∀ a c : Fin m × Bool, a.1 ≠ c.1 → F (e a) (e a) (e c) = 0) (p : Fin m × Bool) :
    F (e p) (e p) (e (hypPt p)) = L₁ p + L₂ p := by
  obtain ⟨j, hj, -⟩ := hyp_third_plane hm p.1 p.1
  obtain ⟨k, hk1, hk2⟩ := hyp_third_plane hm p.1 j
  set jj : Fin m × Bool := (j, false)
  set kk : Fin m × Bool := (k, false)
  have hpj : p.1 ≠ jj.1 := Ne.symm hj
  have hpk : p.1 ≠ kk.1 := Ne.symm hk1
  have hjk : jj.1 ≠ kk.1 := Ne.symm hk2
  have hpt : ∀ a : Fin m × Bool, (hypPt a).1 = a.1 := fun a => rfl
  have h := hF.pt _ _ _ _ _ _ (pt_plane hgram hpj hpk hjk)
  simp only [hF.add₁, hF.add₂, hF.add₃] at h
  rw [hrep p (hypPt jj) (by rw [hpt]; exact hpj), hrep p (hypPt kk) (by rw [hpt]; exact hpk),
    hL₂ kk p hpk,
    ptF_basis hgram hF (a := p) (b := kk) (c := hypPt jj) hpk (by rw [hpt]; exact hpj)
      (by rw [hpt]; exact Ne.symm hjk),
    hL₁ p kk (Ne.symm hpk), hL₁ jj p hpj, hL₂ p jj (Ne.symm hpj),
    ptF_basis hgram hF (a := jj) (b := p) (c := hypPt kk) (Ne.symm hpj)
      (by rw [hpt]; exact hjk) (by rw [hpt]; exact hpk),
    ptF_basis hgram hF (a := jj) (b := kk) (c := hypPt p) hjk
      (by rw [hpt]; exact Ne.symm hpj) (by rw [hpt]; exact Ne.symm hpk),
    hL₂ kk jj hjk, hL₁ jj kk (Ne.symm hjk)] at h
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  linear_combination h - (L₂ kk + L₁ jj + L₁ p + L₂ p) * h2

/-- **The zero-one coordinate proof of `tensor:isotropic-trilinear`** for an additive form
vanishing on triples in three mutually orthogonal hyperbolic planes, with at least four planes
(characteristic 2): on the hyperbolic family,
`F(e_a, e_b, e_c) = ℓ₁(a) g(b, c) + ℓ₂(b) g(a, c) + ℓ₃(c) g(a, b)`. -/
theorem pt_coord (hm : 4 ≤ m) (hgram : ∀ p q, B (e p) (e q) = hypGram p q) (hF : PTForm B F) :
    ∃ ℓ₁ ℓ₂ ℓ₃ : Fin m × Bool → K, ∀ a b c : Fin m × Bool,
      F (e a) (e b) (e c) = ℓ₁ a * hypGram b c + ℓ₂ b * hypGram a c + ℓ₃ c * hypGram a b := by
  have hm3 : 3 ≤ m := by omega
  obtain ⟨ℓ₁, h₁⟩ := ptF_pair hm3 hgram hF
  obtain ⟨ℓ₃, h₃⟩ := ptF_pair hm3 hgram hF.rot
  obtain ⟨ℓ₂, h₂'⟩ := ptF_pair hm3 hgram hF.rot.rot
  simp only [frot] at h₃ h₂'
  have h₂ : ∀ p q : Fin m × Bool, q.1 ≠ p.1 → F (e q) (e p) (e (hypPt q)) = ℓ₂ p := by
    intro p q h
    have := h₂' p (hypPt q) h
    rwa [hypPt_hypPt] at this
  have hrep₀ : ∀ a c : Fin m × Bool, a.1 ≠ c.1 → F (e a) (e a) (e c) = 0 :=
    fun a c h => ptF_rep hm hgram hF h
  have hrep₁ : ∀ a c : Fin m × Bool, a.1 ≠ c.1 → F (e a) (e c) (e a) = 0 :=
    fun a c h => ptF_rep hm hgram hF.rot h
  have hrep₂ : ∀ a c : Fin m × Bool, a.1 ≠ c.1 → F (e c) (e a) (e a) = 0 :=
    fun a c h => ptF_rep hm hgram hF.rot.rot h
  have ip₀ : ∀ p, F (e p) (e p) (e (hypPt p)) = ℓ₁ p + ℓ₂ p :=
    ptF_inplane hm3 hgram hF ℓ₁ ℓ₂ h₁ h₂ hrep₀
  have ip₁ : ∀ p, F (e p) (e (hypPt p)) (e p) = ℓ₃ p + ℓ₁ p := by
    intro p
    refine ptF_inplane hm3 hgram hF.rot ℓ₃ ℓ₁ h₃ (fun p q h => ?_) (fun a c h => hrep₁ a c h) p
    have := h₁ p (hypPt q) h
    rwa [hypPt_hypPt] at this
  have ip₂ : ∀ p, F (e (hypPt p)) (e p) (e p) = ℓ₂ p + ℓ₃ p := by
    intro p
    refine ptF_inplane hm3 hgram hF.rot.rot ℓ₂ ℓ₃ h₂' (fun p q h => ?_) (fun a c h => hrep₂ a c h)
      p
    have := h₃ p (hypPt q) h
    rwa [hypPt_hypPt] at this
  refine ⟨ℓ₁, ℓ₂, ℓ₃, fun a b c => ?_⟩
  simp only [hypGram_two]
  by_cases hab : a.1 = b.1 <;> by_cases hac : a.1 = c.1
  · rcases hyp_same_plane hab with rfl | rfl <;> rcases hyp_same_plane hac with rfl | rfl
    · simp [ptF_rep3 hm hgram hF]
    · rw [ip₀]; simp [hypPt]
    · rw [ip₁]; simp [hypPt]; ring
    · have := ip₂ (hypPt a)
      rw [hypPt_hypPt] at this
      rw [this]; simp [hypPt]
  · obtain h | h := hyp_same_plane hab <;> rw [h]
    · rw [hrep₀ a c hac]; simp [hac]
    · rw [h₃ c a hac]; simp [hypPt, hac]
  · obtain h | h := hyp_same_plane hac <;> rw [h]
    · rw [hrep₁ a b hab]; simp [hab, Ne.symm hab]
    · rw [h₂ b a hab]; simp [hypPt, hab, Ne.symm hab]
  · by_cases hbc : b.1 = c.1
    · obtain h | h := hyp_same_plane hbc <;> rw [h]
      · rw [hrep₂ b a (Ne.symm hab)]; simp [hab]
      · rw [h₁ a b (Ne.symm hab)]; simp [hypPt, hab]
    · simp [ptF_basis hgram hF hab hac hbc, hab, hac, hbc]

end Core

end Coord

end GroupIso.Classical.P6bPrCubA
