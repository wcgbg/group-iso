import GroupIso.Classical.CharTwo.DensityAux.Generation

/-!
# Radical curves: helpers for `wittCochar_radical_curves`

Helpers for the proof of `wittCochar_radical_curves` (`GroupIso/Classical/CharTwo/Density.lean`,
`family:orthogonal-density`).

* `line_isSieg`: an isometry `g` with `g w = w`, `(g - 1) V ≤ w^⊥` and `(g - 1) w^⊥ ≤ ⟨w⟩` (the
  unipotent radical of the stabilizer of a singular line `⟨w⟩`) is a Siegel transformation
  `ρ_{w,y}`, `y ∈ w^⊥` (any field).
* `siegAdd`: for a singular `w` and a group `G`, the `y ∈ w^⊥` with `ρ_{w,y} ∈ G` form an additive
  subgroup.
* `isSieg_mem_omegaG`: over a finite field of characteristic 2, in the stable range, every Siegel
  transformation lies in `Ω(Q)`: `ρ_{u,v} = r_v r_{v + Q(v) u}` for `Q(v) ≠ 0` (a product of two
  orthogonal reflections, so its Dickson invariant vanishes, and `Ω(Q) = ker Δ` by the cited
  `taylor92_omega_two`); otherwise `ρ_{u,v} = ρ_{u,v+a} ρ_{u,-a}` with `a ∈ ⟨u, v⟩^⊥`
  nonsingular.
* `exists_decomp3`: for totally singular `U`, `U'` of equal dimension in perfect polar duality,
  `K^n = U + U' + (U + U')^⊥`.

All proved.
-/

namespace GroupIso.Classical.P6bC2Dens

open Matrix Module QuadraticMap

section Line

variable {L : Type} [Field L] {n : ℕ} {Q : QuadraticForm L (Fin n → L)}

/-- **The radical of the stabilizer of a singular line consists of Siegel transformations.** -/
theorem line_isSieg {w w' : Fin n → L} (hw : Q w = 0) (h1 : polar Q w w' = 1) {g : GL (Fin n) L}
    (hg : g ∈ oG Q) (h1g : ∀ v, polar Q w ((g : Matrix (Fin n) (Fin n) L) *ᵥ v - v) = 0)
    (h2g : ∀ v, polar Q w v = 0 → ∃ s : L, (g : Matrix (Fin n) (Fin n) L) *ᵥ v - v = s • w)
    (h3g : (g : Matrix (Fin n) (Fin n) L) *ᵥ w = w) :
    ∃ y, polar Q w y = 0 ∧ IsSieg Q w y g := by
  set G := (g : Matrix (Fin n) (Fin n) L)
  have h1' : polar Q w' w = 1 := by rw [polar_comm, h1]
  have hww := polar_self_eq_zero hw
  set d := G *ᵥ w' - w'
  have hwd : polar Q w d = 0 := h1g w'
  have hdw : polar Q d w = 0 := by rw [polar_comm, hwd]
  set y := polar Q d w' • w - d
  have hy : polar Q w y = 0 := by
    simp only [y, polar_sub_right, polar_smul_right, hww, hwd, smul_zero, sub_zero]
  refine ⟨y, hy, ?_⟩
  -- the isometry condition at `w'`
  have hiso : Q d + polar Q w' d = 0 := by
    have := hg w'
    change Q (G *ᵥ w') = Q w' at this
    rw [show G *ᵥ w' = w' + d by simp [d], QuadraticMap.map_add Q] at this
    linear_combination this
  have hQy : Q y = Q d := by
    rw [show y = polar Q d w' • w + (-d) by simp [y, sub_eq_add_neg], QuadraticMap.map_add Q,
      QuadraticMap.map_smul, QuadraticMap.map_neg, hw, polar_smul_left, polar_neg_right, hwd]
    simp
  have hw'y : polar Q w' y = polar Q d w' - polar Q w' d := by
    simp only [y, polar_sub_right, polar_smul_right, h1', smul_eq_mul, mul_one]
  -- both maps agree on `w`, on `w'` and on `w^⊥`
  have hr : ∀ x, siegLin Q w y x = x + polar Q x y • w - polar Q x w • y - (Q y * polar Q x w) • w :=
    fun x => rfl
  have ew : G *ᵥ w = siegLin Q w y w := by
    rw [h3g, hr, hww, hy]; simp
  have ew' : G *ᵥ w' = siegLin Q w y w' := by
    rw [hr, h1', hw'y, hQy]
    have hpc : polar Q d w' = polar Q w' d := polar_comm _ _ _
    rw [hpc, sub_self, show G *ᵥ w' = w' + d by simp [d]]
    simp only [y, zero_smul, add_zero, one_smul, mul_one]
    rw [show Q d = -polar Q w' d by linear_combination hiso, hpc]
    module
  have eperp : ∀ z, polar Q w z = 0 → G *ᵥ z = siegLin Q w y z := by
    intro z hz
    obtain ⟨s, hs⟩ := h2g z hz
    have hzw : polar Q z w = 0 := by rw [polar_comm, hz]
    -- `s = -β(z, d)` by the isometry condition between `z` and `w'`
    have hpol := polar_mulVec_of_mem_oG hg z w'
    rw [show G *ᵥ z = z + s • w by rw [← hs]; abel, show G *ᵥ w' = w' + d by simp [d],
      polar_add_left, polar_add_right, polar_add_right, polar_smul_left, polar_smul_left, h1,
      hwd] at hpol
    have hs' : s = -polar Q z d := by simp at hpol; linear_combination hpol
    have hzy : polar Q z y = -polar Q z d := by
      simp only [y, polar_sub_right, polar_smul_right, hzw, smul_eq_mul, mul_zero, zero_sub]
    rw [show G *ᵥ z = z + s • w by rw [← hs]; abel, hr, hzw, hzy, hs']
    simp
  -- conclude by linearity
  intro x
  have hx : x = polar Q x w' • w + polar Q x w • w' +
      (x - polar Q x w' • w - polar Q x w • w') := by abel
  have hz : polar Q w (x - polar Q x w' • w - polar Q x w • w') = 0 := by
    simp only [polar_sub_right, polar_smul_right, hww, h1, smul_eq_mul, mul_one, mul_zero,
      sub_zero]
    rw [polar_comm, sub_self]
  rw [hx, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, map_add,
    map_add, map_smul, map_smul, ew, ew', eperp _ hz]

/-- The `y ∈ w^⊥` with `ρ_{w,y} ∈ G` form an additive subgroup. -/
def siegAdd (Q : QuadraticForm L (Fin n → L)) {w : Fin n → L} (hw : Q w = 0)
    (G : Subgroup (GL (Fin n) L)) : AddSubgroup (Fin n → L) where
  carrier := {y | polar Q w y = 0 ∧ ∀ g, IsSieg Q w y g → g ∈ G}
  zero_mem' := ⟨polar_zero_right _ _, fun g hg => by
    rw [isSieg_unique hg (isSieg_zero w)]; exact G.one_mem⟩
  add_mem' := by
    rintro y z ⟨hy, hyG⟩ ⟨hz, hzG⟩
    refine ⟨by rw [polar_add_right, hy, hz, add_zero], fun g hg => ?_⟩
    obtain ⟨a, ha⟩ := isSieg_exists hw hy
    obtain ⟨b, hb⟩ := isSieg_exists hw hz
    rw [isSieg_unique hg (ha.mul hb hw hy hz)]
    exact G.mul_mem (hyG a ha) (hzG b hb)
  neg_mem' := by
    rintro y ⟨hy, hyG⟩
    refine ⟨by rw [polar_neg_right, hy, neg_zero], fun g hg => ?_⟩
    obtain ⟨a, ha⟩ := isSieg_exists hw hy
    rw [isSieg_unique hg (ha.inv hw hy)]
    exact G.inv_mem (hyG a ha)

theorem mem_siegAdd {w : Fin n → L} (hw : Q w = 0) (G : Subgroup (GL (Fin n) L)) (y : Fin n → L) :
    y ∈ siegAdd Q hw G ↔ polar Q w y = 0 ∧ ∀ g, IsSieg Q w y g → g ∈ G := Iff.rfl

end Line

section Finite

variable {K : Type} [Field K] {n : ℕ} {Q : QuadraticForm K (Fin n → K)}

/-- `ρ_{u,v} = r_v r_{v + Q(v) u}` in characteristic 2, for `Q(v) ≠ 0`. -/
theorem isSieg_refl_mul [CharP K 2] {u v : Fin n → K} (hu : Q u = 0)
    (huv : polar Q u v = 0) (hv : Q v ≠ 0) :
    IsSieg Q u v (reflGL Q v * reflGL Q (v + Q v • u)) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hvu : polar Q v u = 0 := by rw [polar_comm, huv]
  have hvv : polar Q v v = 0 := by rw [polar_self, nsmul_eq_mul]; simp [h2]
  have hq : Q (v + Q v • u) = Q v := by
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, hu, polar_smul_right, hvu]; simp
  intro x
  rw [Units.val_mul, ← Matrix.mulVec_mulVec]
  change reflMat Q v *ᵥ (reflMat Q (v + Q v • u) *ᵥ x) = _
  have hv'v : polar Q (v + Q v • u) v = 0 := by
    rw [polar_add_left, polar_smul_left, hvv, huv]; simp
  have hp1 : polar Q x (v + Q v • u) = polar Q x v + Q v * polar Q x u := by
    rw [polar_add_right, polar_smul_right, smul_eq_mul]
  have hp2 : ∀ c : K, polar Q (x + c • (v + Q v • u)) v = polar Q x v := fun c => by
    rw [polar_add_left, polar_smul_left, hv'v, smul_zero, add_zero]
  rw [reflMat_mulVec, reflMat_mulVec, hq, hp2, hp1, siegLin_apply]
  have hinv : (Q v)⁻¹ * Q v = 1 := inv_mul_cancel₀ hv
  match_scalars
  · rfl
  · linear_combination polar Q x u * hinv + ((Q v)⁻¹ * polar Q x v + polar Q x u) * h2
  · linear_combination (polar Q x v + Q v * polar Q x u) * hinv + Q v * polar Q x u * h2

/-- **Siegel transformations lie in `Ω(Q)`** over a finite field of characteristic 2, in the
stable range (with the cited `taylor92_omega_two`, [Taylor92, Thms 11.43, 11.51]). -/
theorem isSieg_mem_omegaG [Fintype K] [CharP K 2] (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) {u v : Fin n → K} {g : GL (Fin n) K} (hu : Q u = 0)
    (huv : polar Q u v = 0) (hg : IsSieg Q u v g) : g ∈ omegaG Q := by
  have hker := GroupIso.Cited.taylor92_omega_two Q hV hS
  -- the nonsingular case
  have key : ∀ v g, polar Q u v = 0 → Q v ≠ 0 → IsSieg Q u v g → g ∈ omegaG Q := by
    intro v g huv hv hg
    have hv' : Q (v + Q v • u) ≠ 0 := by
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, hu, polar_smul_right,
        polar_comm, huv]; simpa using hv
    have hr1 := reflGL_mem Q v hv
    have hr2 := reflGL_mem Q _ hv'
    have he : dicksonEven (reflGL Q v * reflGL Q (v + Q v • u)) :=
      (GroupIso.Cited.taylor92_dickson_mul Q hV hS hr1 hr2).2
        (iff_of_false (reflGL_not_dicksonEven Q hV v hv) (reflGL_not_dicksonEven Q hV _ hv'))
    have hmem : reflGL Q v * reflGL Q (v + Q v • u) ∈ dicksonKer Q :=
      ⟨(oG Q).mul_mem hr1 hr2, he⟩
    rw [← hker] at hmem
    rwa [isSieg_unique hg (isSieg_refl_mul hu huv hv)]
  by_cases hv : Q v ≠ 0
  · exact key v g huv hv hg
  push Not at hv
  -- a nonsingular `a ∈ ⟨u, v⟩^⊥`
  have hQ : (pB Q).Nondegenerate := hV
  have hn : 64 ≤ n := hS.1
  obtain ⟨a, ha, hqa⟩ : ∃ a ∈ (pB Q).orthogonal (Submodule.span K {u, v}), Q a ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := two_mul_finrank_le hQ h
    have h2 := finrank_orth hQ (Submodule.span K {u, v})
    have h3 : finrank K (Submodule.span K ({u, v} : Set (Fin n → K))) ≤ 2 := by
      rw [Submodule.span_insert]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
        (Nat.add_le_add (finrank_span_singleton_le' u) (finrank_span_singleton_le' v))
    omega
  have hua : polar Q u a = 0 := ha u (Submodule.subset_span (by simp))
  have hva : polar Q v a = 0 := ha v (Submodule.subset_span (by simp))
  have hq1 : Q (v + a) ≠ 0 := by rw [QuadraticMap.map_add Q, hv, hva]; simpa using hqa
  have hq2 : Q (-a) ≠ 0 := by rwa [QuadraticMap.map_neg]
  have hp1 : polar Q u (v + a) = 0 := by rw [polar_add_right, huv, hua, add_zero]
  have hp2 : polar Q u (-a) = 0 := by rw [polar_neg_right, hua, neg_zero]
  obtain ⟨g1, hg1⟩ := isSieg_exists hu hp1
  obtain ⟨g2, hg2⟩ := isSieg_exists hu hp2
  have := hg1.mul hg2 hu hp1 hp2
  rw [add_neg_cancel_right] at this
  rw [isSieg_unique hg this]
  exact (omegaG Q).mul_mem (key _ _ hp1 hq1 hg1) (key _ _ hp2 hq2 hg2)

end Finite

section Decomp

variable {K : Type} [Field K] {n : ℕ} {Q : QuadraticForm K (Fin n → K)}
variable (hQ : (pB Q).Nondegenerate)
include hQ

/-- `K^n = U + U' + (U + U')^⊥` for totally singular `U`, `U'` of equal dimension in perfect polar
duality. -/
theorem exists_decomp3 {U U' : Submodule K (Fin n → K)} (hU : ∀ u ∈ U, Q u = 0)
    (hdim : finrank K U' = finrank K U)
    (hpair : ∀ u ∈ U, (∀ u' ∈ U', polar Q u u' = 0) → u = 0) (x : Fin n → K) :
    ∃ a ∈ U, ∃ b ∈ U', ∃ c ∈ (pB Q).orthogonal (U ⊔ U'), x = a + b + c := by
  have hpairL : ∀ w ∈ U, (∀ w' ∈ U', polar Q w' w = 0) → w = 0 :=
    fun w hw h => hpair w hw fun w' hw' => by rw [polar_comm]; exact h w' hw'
  have hpair' := pair_symm hQ hdim hpairL
  obtain ⟨b, hb, y1, hy1, rfl⟩ := exists_decomp hQ hdim hpair' x
  obtain ⟨a, ha, y2, hy2, rfl⟩ := exists_decomp hQ hdim.symm hpairL y1
  refine ⟨a, ha, b, hb, y2, fun z hz => ?_, by abel⟩
  obtain ⟨z1, hz1, z2, hz2, rfl⟩ := Submodule.mem_sup.1 hz
  have h1 : polar Q z1 (a + y2) = 0 := hy1 z1 hz1
  have h2 : polar Q z1 a = 0 := by
    simp [polar, hU _ (U.add_mem hz1 ha), hU _ hz1, hU _ ha]
  rw [polar_add_right, h2, zero_add] at h1
  have h3 : polar Q z2 y2 = 0 := hy2 z2 hz2
  change polar Q (z1 + z2) y2 = 0
  rw [polar_add_left, h1, h3, add_zero]

end Decomp

end GroupIso.Classical.P6bC2Dens
