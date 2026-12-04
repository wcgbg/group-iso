import GroupIso.Classical.P6bPrCubA.SpCoordC

/-!
# The coordinate proof of `tensor:isotropic-trilinear` for additive forms, any characteristic

Helpers for the symplectic case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`. This is the zero-one coordinate argument
of `family:char2-invariant-tools` (`P6bPrCubA.pt_coord`, stated there in characteristic 2), redone with the
signs of a hyperbolic family, so that it holds in every characteristic.

Let `e` be a hyperbolic family (`B(e_p, e_q) = hypGram p q`, signs `±1`) with at least four planes,
and `F` a function of three vectors, additive in each argument, vanishing on triples in three
mutually orthogonal hyperbolic planes (`P6bPrCubA.PTForm`). Then
`F(e_a, e_b, e_c) = ℓ₁(a) g(b, c) + ℓ₂(b) g(a, c) + ℓ₃(c) g(a, b)`, `g = hypGram` (`pt_coord_any`).
Every test triple is a `0, ±1` combination of the `e_p` in three explicit mutually orthogonal
planes.
-/

namespace GroupIso.W5HomRange

open GroupIso.Classical GroupIso.Classical.P6bPrCubA

section PT

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

section Add

variable {B : V →ₗ[K] V →ₗ[K] K} {F : V → V → V → K}

theorem ptf_zero₃ (hF : PTForm B F) (x y : V) : F x y 0 = 0 := by
  have h := hF.add₃ x y 0 0
  rw [add_zero] at h
  linear_combination -h

theorem ptf_neg₃ (hF : PTForm B F) (x y z : V) : F x y (-z) = -F x y z := by
  have h := hF.add₃ x y z (-z)
  rw [add_neg_cancel, (ptf_zero₃ hF)] at h
  linear_combination -h

theorem ptf_sub₃ (hF : PTForm B F) (x y z z' : V) : F x y (z - z') = F x y z - F x y z' := by
  rw [sub_eq_add_neg, hF.add₃, (ptf_neg₃ hF), ← sub_eq_add_neg]

theorem ptf_sn₃ {m : ℕ} (hF : PTForm B F) (q : Fin m × Bool) (x y z : V) :
    F x y ((hypSn q : K) • z) = hypSn q * F x y z := by
  rcases q with ⟨q1, _ | _⟩ <;> simp [hypSn, (ptf_neg₃ hF)]

end Add

theorem hypSn_mul_self {m : ℕ} (q : Fin m × Bool) : (hypSn q : K) * hypSn q = 1 := by
  rcases q with ⟨q1, _ | _⟩ <;> simp [hypSn]

theorem hypSn_hypPt {m : ℕ} (q : Fin m × Bool) : (hypSn (hypPt q) : K) = -hypSn q := by
  rcases q with ⟨q1, _ | _⟩ <;> simp [hypSn, hypPt]

variable {m : ℕ} {B : V →ₗ[K] V →ₗ[K] K} {e : Fin m × Bool → V}

/-- Configuration of the pairing relation: `e_p, e_q + e_l, σ_q e_q̄ - e_l̄`. -/
theorem ptc_rel (hgram : ∀ p q, B (e p) (e q) = hypGram p q) {p q : Fin m × Bool} {l : Fin m}
    (hpq : p.1 ≠ q.1) (hpl : p.1 ≠ l) (hql : q.1 ≠ l) :
    PlaneTriple B (e p) (e q + e (l, false)) ((hypSn q : K) • e (hypPt q) - e (l, true))
      ((hypSn p : K) • e (hypPt p)) ((hypSn q : K) • e (hypPt q)) (e (l, false)) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at hpq hpl hql
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals
    cases p2 <;> cases q2 <;>
      simp [hgram, hypGram, hypPt, hypSn, hpq, hpl, hql, Ne.symm hpq, Ne.symm hpl, Ne.symm hql]

/-- Configuration for a repeated argument: `e_a, e_a + e_s, e_c`. -/
theorem ptc_rep (hgram : ∀ p q, B (e p) (e q) = hypGram p q) {a c : Fin m × Bool} {s : Fin m}
    (has : a.1 ≠ s) (hac : a.1 ≠ c.1) (hsc : s ≠ c.1) :
    PlaneTriple B (e a) (e a + e (s, false)) (e c)
      ((hypSn a : K) • e (hypPt a) - e (s, true)) (e (s, true)) ((hypSn c : K) • e (hypPt c)) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨c1, c2⟩ := c
  simp only at has hac hsc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals
    cases a2 <;> cases c2 <;>
      simp [hgram, hypGram, hypPt, hypSn, has, hac, hsc, Ne.symm has, Ne.symm hac, Ne.symm hsc]

/-- Configuration for a triply repeated argument: `e_a, e_a + e_s, e_a + e_u`. -/
theorem ptc_rep3 (hgram : ∀ p q, B (e p) (e q) = hypGram p q) {a : Fin m × Bool} {s u : Fin m}
    (has : a.1 ≠ s) (hau : a.1 ≠ u) (hsu : s ≠ u) :
    PlaneTriple B (e a) (e a + e (s, false)) (e a + e (u, false))
      ((hypSn a : K) • e (hypPt a) - e (s, true) - e (u, true)) (e (s, true)) (e (u, true)) := by
  obtain ⟨a1, a2⟩ := a
  simp only at has hau
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals
    cases a2 <;>
      simp [hgram, hypGram, hypPt, hypSn, has, hau, hsu, Ne.symm has, Ne.symm hau, Ne.symm hsu]

/-- Configuration isolating the coefficient `(e_p, e_p, e_p̄)`:
`e_p + e_j, e_p + e_k, σ_p e_p̄ - e_j̄ - e_k̄`. -/
theorem ptc_plane (hgram : ∀ p q, B (e p) (e q) = hypGram p q) {p : Fin m × Bool} {j k : Fin m}
    (hpj : p.1 ≠ j) (hpk : p.1 ≠ k) (hjk : j ≠ k) :
    PlaneTriple B (e p + e (j, false)) (e p + e (k, false))
      ((hypSn p : K) • e (hypPt p) - e (j, true) - e (k, true))
      (e (j, true)) (e (k, true)) (-e p) := by
  obtain ⟨p1, p2⟩ := p
  simp only at hpj hpk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals
    cases p2 <;>
      simp [hgram, hypGram, hypPt, hypSn, hpj, hpk, hjk, Ne.symm hpj, Ne.symm hpk, Ne.symm hjk]

section Core

variable {F : V → V → V → K}

theorem ptA_basis (hgram : ∀ p q, B (e p) (e q) = hypGram p q) (hF : PTForm B F)
    {a b c : Fin m × Bool} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) :
    F (e a) (e b) (e c) = 0 := by
  refine hF.pt _ _ _ ((hypSn a : K) • e (hypPt a)) ((hypSn b : K) • e (hypPt b))
    ((hypSn c : K) • e (hypPt c)) ?_
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  simp only at hab hac hbc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals
    cases a2 <;> cases b2 <;> cases c2 <;>
      simp [hgram, hypGram, hypPt, hypSn, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]

theorem ptA_rel (hgram : ∀ p q, B (e p) (e q) = hypGram p q) (hF : PTForm B F)
    {p q : Fin m × Bool} {l : Fin m} (hpq : p.1 ≠ q.1) (hpl : p.1 ≠ l) (hql : q.1 ≠ l) :
    hypSn q * F (e p) (e q) (e (hypPt q)) = F (e p) (e (l, false)) (e (l, true)) := by
  have h := hF.pt _ _ _ _ _ _ (ptc_rel hgram hpq hpl hql)
  rw [hF.add₂, (ptf_sub₃ hF), (ptf_sub₃ hF), (ptf_sn₃ hF), (ptf_sn₃ hF),
    ptA_basis hgram hF (b := q) (c := (l, true)) hpq hpl hql,
    ptA_basis hgram hF (b := (l, false)) (c := hypPt q) hpl hpq (Ne.symm hql)] at h
  linear_combination h

/-- The pairing coefficient with free first position is independent of the pair's plane. -/
theorem ptA_pair (hm : 3 ≤ m) (hgram : ∀ p q, B (e p) (e q) = hypGram p q) (hF : PTForm B F) :
    ∃ L : Fin m × Bool → K, ∀ p q : Fin m × Bool, q.1 ≠ p.1 →
      F (e p) (e q) (e (hypPt q)) = L p * hypSn q := by
  choose k0 hk0 using fun p : Fin m × Bool => hyp_third_plane hm p.1 p.1
  refine ⟨fun p => F (e p) (e (k0 p, false)) (e (k0 p, true)), fun p q hqp => ?_⟩
  suffices H : hypSn q * F (e p) (e q) (e (hypPt q)) = F (e p) (e (k0 p, false)) (e (k0 p, true)) by
    have hs := hypSn_mul_self (K := K) q
    simp only
    linear_combination hypSn q * H - F (e p) (e q) (e (hypPt q)) * hs
  by_cases hq : q.1 = k0 p
  · obtain ⟨r, hr1, hr2⟩ := hyp_third_plane hm p.1 (k0 p)
    have e1 := ptA_rel hgram hF (p := p) (q := q) (l := r) (Ne.symm hqp) (Ne.symm hr1)
      (by rw [hq]; exact Ne.symm hr2)
    have e2 := ptA_rel hgram hF (p := p) (q := (k0 p, false)) (l := r)
      (Ne.symm (hk0 p).1) (Ne.symm hr1) (Ne.symm hr2)
    simp only [hypSn, hypPt, Bool.not_false, Bool.false_eq_true, ↓reduceIte, one_mul] at e2
    rw [e1, e2]
  · exact ptA_rel hgram hF (Ne.symm hqp) (Ne.symm (hk0 p).1) hq

theorem ptA_rep (hm : 4 ≤ m) (hgram : ∀ p q, B (e p) (e q) = hypGram p q) (hF : PTForm B F)
    {a c : Fin m × Bool} (hac : a.1 ≠ c.1) : F (e a) (e a) (e c) = 0 := by
  obtain ⟨s, hs1, hs2⟩ := hyp_third_plane (by omega) a.1 c.1
  have h := hF.pt _ _ _ _ _ _ (ptc_rep hgram (s := s) (Ne.symm hs1) hac hs2)
  rw [hF.add₂, ptA_basis hgram hF (b := (s, false)) (c := c) (Ne.symm hs1) hac hs2,
    add_zero] at h
  exact h

theorem ptA_rep3 (hm : 4 ≤ m) (hgram : ∀ p q, B (e p) (e q) = hypGram p q) (hF : PTForm B F)
    (a : Fin m × Bool) : F (e a) (e a) (e a) = 0 := by
  obtain ⟨s, hs1, -⟩ := hyp_third_plane (by omega) a.1 a.1
  obtain ⟨u, hu1, hu2⟩ := hyp_third_plane (by omega) a.1 s
  have h := hF.pt _ _ _ _ _ _ (ptc_rep3 hgram (s := s) (u := u) (Ne.symm hs1) (Ne.symm hu1)
    (Ne.symm hu2))
  rw [hF.add₂, hF.add₃, hF.add₃, ptA_rep hm hgram hF (c := (u, false)) (Ne.symm hu1),
    ptA_basis hgram hF (b := (s, false)) (c := (u, false)) (Ne.symm hs1) (Ne.symm hu1)
      (Ne.symm hu2)] at h
  have h2 : F (e a) (e (s, false)) (e a) = 0 := by
    have := ptA_rep hm hgram hF.rot (a := a) (c := (s, false)) (Ne.symm hs1)
    simpa [frot] using this
  rw [h2, add_zero, add_zero, add_zero] at h
  exact h

/-- The coefficient `(e_p, e_p, e_p̄)`. -/
theorem ptA_inplane (hm : 3 ≤ m) (hgram : ∀ p q, B (e p) (e q) = hypGram p q)
    (hF : PTForm B F) (L₁ L₂ : Fin m × Bool → K)
    (hL₁ : ∀ p q : Fin m × Bool, q.1 ≠ p.1 → F (e p) (e q) (e (hypPt q)) = L₁ p * hypSn q)
    (hL₂ : ∀ p q : Fin m × Bool, q.1 ≠ p.1 → F (e q) (e p) (e (hypPt q)) = L₂ p * hypSn q)
    (hrep : ∀ a c : Fin m × Bool, a.1 ≠ c.1 → F (e a) (e a) (e c) = 0) (p : Fin m × Bool) :
    F (e p) (e p) (e (hypPt p)) = (L₁ p + L₂ p) * hypSn p := by
  obtain ⟨j, hj, -⟩ := hyp_third_plane hm p.1 p.1
  obtain ⟨k, hk1, hk2⟩ := hyp_third_plane hm p.1 j
  set jj : Fin m × Bool := (j, false)
  set kk : Fin m × Bool := (k, false)
  have hpj : p.1 ≠ jj.1 := Ne.symm hj
  have hpk : p.1 ≠ kk.1 := Ne.symm hk1
  have hjk : jj.1 ≠ kk.1 := Ne.symm hk2
  have hpt : ∀ a : Fin m × Bool, (hypPt a).1 = a.1 := fun a => rfl
  have hjt : hypPt jj = (j, true) := rfl
  have hkt : hypPt kk = (k, true) := rfl
  have hsj : (hypSn jj : K) = 1 := by simp [jj, hypSn]
  have hsk : (hypSn kk : K) = 1 := by simp [kk, hypSn]
  have h := hF.pt _ _ _ _ _ _ (ptc_plane hgram (p := p) hpj hpk hjk)
  rw [← hjt, ← hkt] at h
  simp only [hF.add₁, hF.add₂, (ptf_sub₃ hF), (ptf_sn₃ hF)] at h
  rw [hrep p (hypPt jj) (by rw [hpt]; exact hpj), hrep p (hypPt kk) (by rw [hpt]; exact hpk),
    hL₂ kk p hpk,
    ptA_basis hgram hF (a := p) (b := kk) (c := hypPt jj) hpk (by rw [hpt]; exact hpj)
      (by rw [hpt]; exact Ne.symm hjk),
    hL₁ p kk (Ne.symm hpk), hL₁ jj p hpj, hL₂ p jj (Ne.symm hpj),
    ptA_basis hgram hF (a := jj) (b := p) (c := hypPt kk) (Ne.symm hpj)
      (by rw [hpt]; exact hjk) (by rw [hpt]; exact hpk),
    ptA_basis hgram hF (a := jj) (b := kk) (c := hypPt p) hjk
      (by rw [hpt]; exact Ne.symm hpj) (by rw [hpt]; exact Ne.symm hpk),
    hL₂ kk jj hjk, hL₁ jj kk (Ne.symm hjk), hsj, hsk] at h
  have hs := hypSn_mul_self (K := K) p
  linear_combination hypSn p * h +
    (-F (e p) (e p) (e (hypPt p)) - hypSn p * (L₂ kk + L₁ jj)) * hs

/-- **The coordinate proof of `tensor:isotropic-trilinear`** for an additive form vanishing on
triples in three mutually orthogonal hyperbolic planes, with at least four planes, in any
characteristic: on the hyperbolic family,
`F(e_a, e_b, e_c) = ℓ₁(a) g(b, c) + ℓ₂(b) g(a, c) + ℓ₃(c) g(a, b)`. -/
theorem pt_coord_any (hm : 4 ≤ m) (hgram : ∀ p q, B (e p) (e q) = hypGram p q)
    (hF : PTForm B F) :
    ∃ ℓ₁ ℓ₂ ℓ₃ : Fin m × Bool → K, ∀ a b c : Fin m × Bool,
      F (e a) (e b) (e c) = ℓ₁ a * hypGram b c + ℓ₂ b * hypGram a c + ℓ₃ c * hypGram a b := by
  have hm3 : 3 ≤ m := by omega
  obtain ⟨ℓ₁, h₁⟩ := ptA_pair hm3 hgram hF
  obtain ⟨ℓ₃, h₃⟩ := ptA_pair hm3 hgram hF.rot
  obtain ⟨ℓ₂', h₂'⟩ := ptA_pair hm3 hgram hF.rot.rot
  simp only [frot] at h₃ h₂'
  have h₂ : ∀ p q : Fin m × Bool, q.1 ≠ p.1 → F (e q) (e p) (e (hypPt q)) = -ℓ₂' p * hypSn q := by
    intro p q h
    have := h₂' p (hypPt q) h
    rw [hypPt_hypPt, hypSn_hypPt] at this
    rw [this]; ring
  have hrep₀ : ∀ a c : Fin m × Bool, a.1 ≠ c.1 → F (e a) (e a) (e c) = 0 :=
    fun a c h => ptA_rep hm hgram hF h
  have hrep₁ : ∀ a c : Fin m × Bool, a.1 ≠ c.1 → F (e a) (e c) (e a) = 0 :=
    fun a c h => ptA_rep hm hgram hF.rot h
  have hrep₂ : ∀ a c : Fin m × Bool, a.1 ≠ c.1 → F (e c) (e a) (e a) = 0 :=
    fun a c h => ptA_rep hm hgram hF.rot.rot h
  have ip₀ : ∀ p, F (e p) (e p) (e (hypPt p)) = (ℓ₁ p + -ℓ₂' p) * hypSn p :=
    ptA_inplane hm3 hgram hF ℓ₁ (fun p => -ℓ₂' p) h₁ h₂ hrep₀
  have ip₁ : ∀ p, F (e p) (e (hypPt p)) (e p) = (ℓ₃ p + -ℓ₁ p) * hypSn p := by
    intro p
    refine ptA_inplane hm3 hgram hF.rot ℓ₃ (fun p => -ℓ₁ p) h₃ (fun p q h => ?_)
      (fun a c h => hrep₁ a c h) p
    have := h₁ p (hypPt q) h
    rw [hypPt_hypPt, hypSn_hypPt] at this
    simp only [frot]; rw [this]; ring
  have ip₂ : ∀ p, F (e (hypPt p)) (e p) (e p) = (-ℓ₂' p + ℓ₃ p) * -hypSn p := by
    intro p
    have := ptA_inplane hm3 hgram hF.rot.rot (fun p => ℓ₂' p) (fun p => -ℓ₃ p) h₂'
      (fun p q h => ?_) (fun a c h => hrep₂ a c h) p
    · simp only [frot] at this
      rw [this]; ring
    · have := h₃ p (hypPt q) h
      rw [hypPt_hypPt, hypSn_hypPt] at this
      simp only [frot]; rw [this]; ring
  refine ⟨ℓ₁, fun p => -ℓ₂' p, ℓ₃, fun a b c => ?_⟩
  by_cases hab : a.1 = b.1 <;> by_cases hac : a.1 = c.1
  · obtain ⟨a1, a2⟩ := a
    obtain hb | hb := hyp_same_plane hab <;> obtain hc | hc := hyp_same_plane hac <;>
      rw [hb, hc]
    · rw [ptA_rep3 hm hgram hF]; simp [hypGram]
    · rw [ip₀]; cases a2 <;> simp [hypGram, hypPt, hypSn]
      ring
    · rw [ip₁]; cases a2 <;> simp [hypGram, hypPt, hypSn]
      ring
    · have := ip₂ (hypPt (a1, a2))
      rw [hypPt_hypPt] at this
      rw [this]; cases a2 <;> simp [hypGram, hypPt, hypSn]
      ring
  · obtain h | h := hyp_same_plane hab <;> rw [h]
    · rw [hrep₀ a c hac]; simp [hypGram, hac]
    · rw [h₃ c a hac]; obtain ⟨a1, a2⟩ := a; obtain ⟨c1, c2⟩ := c
      simp only at hac
      cases a2 <;> simp [hypGram, hypPt, hypSn, hac]
  · obtain h | h := hyp_same_plane hac <;> rw [h]
    · rw [hrep₁ a b hab]; simp [hypGram, hab, Ne.symm hab]
    · rw [h₂ b a hab]; obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
      simp only at hab
      cases a2 <;> simp [hypGram, hypPt, hypSn, hab, Ne.symm hab]
  · by_cases hbc : b.1 = c.1
    · obtain h | h := hyp_same_plane hbc <;> rw [h]
      · rw [hrep₂ b a (Ne.symm hab)]; simp [hypGram, hab]
      · rw [h₁ a b (Ne.symm hab)]; obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
        simp only at hab
        cases b2 <;> simp [hypGram, hypPt, hypSn, hab]
    · simp [ptA_basis hgram hF hab hac hbc, hypGram, hab, hac, hbc]

end Core

end PT

end GroupIso.W5HomRange
