import GroupIso.Classical.W4PrA.OrthCoord

/-!
# Two positions in one factor: the zero-one coordinate argument for alternating forms

Helpers for `GroupIso.Classical.binary_two_factors_tri` (`tensor:binary-insertion-support`), in the namespace
`GroupIso.W4PrA`, characteristic 2: "The repeated-factor bilinear form must vanish on all
orthogonal pairs, hence be a multiple of the pairing".

* `PT2Form B G`: `G` is additive in both arguments and vanishes on pairs `y, z` lying in two
  mutually orthogonal hyperbolic planes (`PlanePair`).
* `pt2_coord`: on a hyperbolic basis, `G(e_a, e_b) = λ g(a, b)`, `g = hypGram`.
* `twist2`: if `G` is semilinear with twists `ψ₁, ψ₂` and `λ ≠ 0`, then `ψ₁ = ψ₂`
  (`G(y, y) = (ψ₁(s) + ψ₂(s)) λ` for `y = s e_j + f_j`, while `G(y, y) = G(y, y + w) - G(y, w)`
  with two plane pairs).
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA

section Pair2

variable {K : Type} [Field K] [CharP K 2] {V : Type} [AddCommGroup V] [Module K V] {m : ℕ}
  {B : V →ₗ[K] V →ₗ[K] K} {e : Fin m × Bool → V}

/-- `y, z` lie in two mutually orthogonal hyperbolic planes, spanned by `y, w₁` and `z, w₂`. -/
def PlanePair (B : V →ₗ[K] V →ₗ[K] K) (y z w₁ w₂ : V) : Prop :=
  B y w₁ = 1 ∧ B z w₂ = 1 ∧
    ∀ a ∈ ({y, w₁} : Set V), ∀ b ∈ ({z, w₂} : Set V), B a b = 0 ∧ B b a = 0

/-- An additive function of two vectors vanishing on plane pairs. -/
structure PT2Form (B : V →ₗ[K] V →ₗ[K] K) (G : V → V → K) : Prop where
  add₁ : ∀ y y' z, G (y + y') z = G y z + G y' z
  add₂ : ∀ y z z', G y (z + z') = G y z + G y z'
  pp : ∀ y z w₁ w₂, PlanePair B y z w₁ w₂ → G y z = 0

omit [CharP K 2] in
theorem planePair_of {y z w₁ w₂ : V}
    (h1 : B y w₁ = 1) (h2 : B z w₂ = 1) (hyz : B y z = 0) (hyw : B y w₂ = 0) (hwz : B w₁ z = 0)
    (hww : B w₁ w₂ = 0) (hsym : ∀ x x', B x x' = B x' x) : PlanePair B y z w₁ w₂ := by
  refine ⟨h1, h2, ?_⟩
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨hyz, by rw [hsym]; exact hyz⟩
  · exact ⟨hyw, by rw [hsym]; exact hyw⟩
  · exact ⟨hwz, by rw [hsym]; exact hwz⟩
  · exact ⟨hww, by rw [hsym]; exact hww⟩

theorem hB_sym (hgram : ∀ p q, B (e p) (e q) = hypGram p q) (p q : Fin m × Bool) :
    B (e p) (e q) = B (e q) (e p) := by
  rw [hB_eq hgram, hB_eq hgram]
  by_cases h : p.1 = q.1 ∧ p.2 ≠ q.2
  · have h' : q.1 = p.1 ∧ q.2 ≠ p.2 := ⟨h.1.symm, h.2.symm⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
  · have h' : ¬(q.1 = p.1 ∧ q.2 ≠ p.2) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]

/-- **The zero-one coordinate argument in two positions**: a `PT2Form` is a multiple of the
pairing on a hyperbolic basis with at least three planes. -/
theorem pt2_coord (hm : 3 ≤ m) (hgram : ∀ p q, B (e p) (e q) = hypGram p q)
    (hsym : ∀ x x', B x x' = B x' x) {G : V → V → K} (hG : PT2Form B G) :
    ∃ c : K, ∀ a b : Fin m × Bool, G (e a) (e b) = c * hypGram a b := by
  have hB := hB_eq hgram
  -- different planes
  have h0 : ∀ a b : Fin m × Bool, a.1 ≠ b.1 → G (e a) (e b) = 0 := by
    intro a b hab
    refine hG.pp _ _ (e (hypPt a)) (e (hypPt b)) (planePair_of ?_ ?_ ?_ ?_ ?_ ?_ hsym)
    all_goals simp [hB, hypPt, hab]
  -- equal vectors
  have hrep : ∀ a : Fin m × Bool, G (e a) (e a) = 0 := by
    intro a
    obtain ⟨s, hs, -⟩ := hyp_third_plane hm a.1 a.1
    have h := hG.pp (e a) (e a + e (s, false)) (e (hypPt a) + e (s, true)) (e (s, true))
      (planePair_of ?_ ?_ ?_ ?_ ?_ ?_ hsym)
    · rw [hG.add₂, h0 a (s, false) (Ne.symm hs), add_zero] at h
      exact h
    all_goals simp [hB, hypPt, hs, Ne.symm hs, add_self_K]
  -- the pairing coefficient is constant
  have hrel : ∀ a b : Fin m × Bool, a.1 ≠ b.1 →
      G (e a) (e (hypPt a)) = G (e b) (e (hypPt b)) := by
    intro a b hab
    have h := hG.pp (e a + e b) (e (hypPt a) + e (hypPt b)) (e (hypPt a)) (e b)
      (planePair_of ?_ ?_ ?_ ?_ ?_ ?_ hsym)
    · rw [hG.add₁, hG.add₂, hG.add₂, h0 a (hypPt b) hab, h0 b (hypPt a) (Ne.symm hab), add_zero,
        zero_add] at h
      exact eq_of_add_eq_zero' h
    all_goals simp [hB, hypPt, hab, Ne.symm hab, add_self_K]
  obtain ⟨k, -, -⟩ := hyp_third_plane hm (⟨0, by omega⟩ : Fin m) ⟨0, by omega⟩
  refine ⟨G (e (k, false)) (e (k, true)), fun a b => ?_⟩
  have hc : ∀ p : Fin m × Bool, G (e p) (e (hypPt p)) = G (e (k, false)) (e (k, true)) := by
    intro p
    by_cases hp : p.1 = k
    · obtain ⟨r, hr, -⟩ := hyp_third_plane hm k k
      rw [hrel p (r, false) (by rw [hp]; exact Ne.symm hr),
        hrel (r, false) (k, false) hr]
      rfl
    · exact hrel p (k, false) hp
  rw [hypGram_two]
  by_cases hab : a.1 = b.1
  · rcases hyp_same_plane hab with h | h
    · rw [h, hrep]; simp
    · rw [h, hc]; simp [hypPt]
  · rw [h0 a b hab]; simp [hab]

/-- **The eligible twists in two positions**: a nonzero pairing coefficient forces equal twists. -/
theorem twist2 (hm : 3 ≤ m) (hgram : ∀ p q, B (e p) (e q) = hypGram p q)
    (hsym : ∀ x x', B x x' = B x' x) {G : V → V → K} (hG : PT2Form B G) (ψ₁ ψ₂ : K →+* K)
    (hsm₁ : ∀ y z (s : K), G (s • y) z = ψ₁ s * G y z)
    (hsm₂ : ∀ y z (s : K), G y (s • z) = ψ₂ s * G y z) {c : K} (hc : c ≠ 0)
    (hcoord : ∀ a b : Fin m × Bool, G (e a) (e b) = c * hypGram a b) (s : K) : ψ₁ s = ψ₂ s := by
  have hB := hB_eq hgram
  obtain ⟨j, -, -⟩ := hyp_third_plane hm (⟨0, by omega⟩ : Fin m) ⟨0, by omega⟩
  obtain ⟨l, hlj, -⟩ := hyp_third_plane hm j j
  set y := s • e (j, false) + e (j, true)
  set w := e (l, false)
  have E1 : G y y = (ψ₁ s + ψ₂ s) * c := by
    simp only [y, hG.add₁, hG.add₂, hsm₁, hsm₂, hcoord, hypGram_two]
    simp
    ring
  have v1 : G y w = 0 := hG.pp y w (e (j, false)) (e (l, true))
    (planePair_of (by simp [y, hB]) (by simp [w, hB]) (by simp [y, w, hB, Ne.symm hlj])
      (by simp [y, hB, Ne.symm hlj]) (by simp [w, hB, Ne.symm hlj]) (by simp [hB, Ne.symm hlj])
      hsym)
  have v2 : G y (y + w) = 0 := hG.pp y (y + w) (e (j, false) + e (l, true)) (e (l, true))
    (planePair_of (by simp [y, hB, Ne.symm hlj]) (by simp [y, w, hB, Ne.symm hlj])
      (by simp [y, w, hB, Ne.symm hlj, add_self_K]) (by simp [y, hB, Ne.symm hlj])
      (by simp [y, w, hB, hlj, Ne.symm hlj, add_self_K]) (by simp [hB, Ne.symm hlj]) hsym)
  rw [hG.add₂, v1, add_zero, E1] at v2
  exact eq_of_add_eq_zero' ((mul_eq_zero.1 v2).resolve_right hc)

end Pair2

end GroupIso.W4PrA
