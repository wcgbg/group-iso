import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Maximal totally singular subspaces over finite fields of characteristic two

Used by `family:orthogonal-h1` (`family:first-cohomology-characteristic-two`, `CharTwo.lean`) for the two quadratic signs:
a maximal totally singular subspace `U` of a nondegenerate quadratic space `V` over a finite
field of characteristic 2 has `dim V = 2 dim U` (split type, `V = E ⊕ E^*`) or
`dim V = 2 dim U + 2` (nonsplit type, `V = E ⊕ Z ⊕ E^*` with `Z` an anisotropic plane).

The proof is elementary: `U^⊥/U` carries an anisotropic quadratic form (maximality) whose polar
form is alternating and nondegenerate, so its dimension is not `1`; and a quadratic form on a
three-dimensional space over a finite field of characteristic 2 is isotropic, since the polar
form has a nonzero radical vector `r` and every element of the field is a square.
-/

namespace GroupIso.Classical

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem quad_add_eq (Q : QuadraticForm K V) (x y : V) :
    Q (x + y) = Q x + Q y + QuadraticMap.polar Q x y := by
  simp only [QuadraticMap.polar]; abel

theorem polar_self_charTwo [CharP K 2] (Q : QuadraticForm K V) (x : V) :
    QuadraticMap.polar Q x x = 0 := by
  rw [QuadraticMap.polar_self, two_nsmul, CharTwo.add_self_eq_zero]

/-- On a totally singular subspace the polar form vanishes. -/
theorem polar_eq_zero_of_totSing (Q : QuadraticForm K V) {U : Submodule K V}
    (hU : ∀ u ∈ U, Q u = 0) {u u' : V} (hu : u ∈ U) (hu' : u' ∈ U) :
    QuadraticMap.polar Q u u' = 0 := by
  simp [QuadraticMap.polar, hU _ (U.add_mem hu hu'), hU _ hu, hU _ hu']

/-- Maximality: a singular vector of `U^⊥` lies in `U`. -/
theorem mem_of_singular_of_maxTotSing (Q : QuadraticForm K V) {U : Submodule K V}
    (hU : ∀ u ∈ U, Q u = 0)
    (hmax : ∀ U' : Submodule K V, U ≤ U' → (∀ u ∈ U', Q u = 0) → U' = U)
    {x : V} (hx : x ∈ LinearMap.BilinForm.orthogonal (QuadraticMap.polarBilin Q) U) (hQx : Q x = 0) : x ∈ U := by
  have hTS : ∀ y ∈ U ⊔ K ∙ x, Q y = 0 := by
    intro y hy
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hux : QuadraticMap.polar Q u (c • x) = 0 := by
      rw [QuadraticMap.polar_smul_right]
      have : QuadraticMap.polar Q u x = 0 := hx u hu
      rw [this, smul_zero]
    rw [quad_add_eq, hU u hu, QuadraticMap.map_smul, hQx, smul_zero, hux, add_zero, add_zero]
  have := hmax _ le_sup_left hTS
  rw [← this]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

/-- A quadratic form on three vectors `s₁, s₂, s₃` over a finite field of characteristic 2 has a
nontrivial zero `Σ kᵢ sᵢ`. -/
theorem exists_isotropic_three [Fintype K] [CharP K 2] (Q : QuadraticForm K V) (s : Fin 3 → V) :
    ∃ k : Fin 3 → K, k ≠ 0 ∧ Q (∑ i, k i • s i) = 0 := by
  have hsq : ∀ a : K, IsSquare a :=
    FiniteField.isSquare_of_char_two (ringChar.eq K 2)
  have hB0 : ∀ x, QuadraticMap.polar Q x x = 0 := polar_self_charTwo Q
  obtain ⟨a, ha⟩ : ∃ a, QuadraticMap.polar Q (s 0) (s 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, QuadraticMap.polar Q (s 0) (s 2) = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, QuadraticMap.polar Q (s 1) (s 2) = c := ⟨_, rfl⟩
  have ha' : QuadraticMap.polar Q (s 1) (s 0) = a := by rw [QuadraticMap.polar_comm, ha]
  have hb' : QuadraticMap.polar Q (s 2) (s 0) = b := by rw [QuadraticMap.polar_comm, hb]
  have hc' : QuadraticMap.polar Q (s 2) (s 1) = c := by rw [QuadraticMap.polar_comm, hc]
  -- the radical vector `r = c s₀ + b s₁ + a s₂` of the polar form on `span s`
  set kr : Fin 3 → K := ![c, b, a] with hkr_def
  set r := ∑ i, kr i • s i with hr
  have hrexp : r = c • s 0 + b • s 1 + a • s 2 := by
    rw [hr, Fin.sum_univ_three]; rfl
  have h2 : ∀ z : K, z + z = 0 := CharTwo.add_self_eq_zero
  have hBr : ∀ i, QuadraticMap.polar Q (s i) r = 0 := by
    intro i
    rw [hrexp]
    simp only [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, smul_eq_mul]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [hB0, ha, hb]; linear_combination h2 (b * a)
    · simp only [Fin.mk_one, Fin.isValue]
      rw [hB0, ha', hc]; linear_combination h2 (c * a)
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [hB0, hb', hc']; linear_combination h2 (c * b)
  have hBspan : ∀ k : Fin 3 → K, QuadraticMap.polar Q (∑ i, k i • s i) r = 0 := by
    intro k
    simp only [Fin.sum_univ_three, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left]
    rw [hBr 0, hBr 1, hBr 2]; simp
  by_cases hkr : kr = 0
  · -- the polar form vanishes on `span s`
    have ha0 : a = 0 := by simpa [kr] using congrFun hkr 2
    by_cases hQ0 : Q (s 0) = 0
    · refine ⟨![1, 0, 0], fun h => by simpa using congrFun h 0, ?_⟩
      simp [Fin.sum_univ_three, hQ0]
    · obtain ⟨μ, hμ⟩ := hsq (Q (s 1) / Q (s 0))
      refine ⟨![μ, 1, 0], fun h => by simpa using congrFun h 1, ?_⟩
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_smul, zero_smul, add_zero]
      rw [quad_add_eq, QuadraticMap.map_smul, QuadraticMap.polar_smul_left, ha, ha0, smul_zero,
        add_zero, smul_eq_mul, ← hμ, div_mul_cancel₀ _ hQ0]
      exact h2 _
  -- pick `v = Σ kv i • s i` with `v + μ r` nontrivial for every `μ`
  have key : ∀ kv : Fin 3 → K, (∀ μ : K, kv + μ • kr ≠ 0) →
      ∃ k : Fin 3 → K, k ≠ 0 ∧ Q (∑ i, k i • s i) = 0 := by
    intro kv hkv
    by_cases hQr : Q r = 0
    · exact ⟨kr, hkr, hQr⟩
    · obtain ⟨μ, hμ⟩ := hsq (Q (∑ i, kv i • s i) / Q r)
      refine ⟨kv + μ • kr, hkv μ, ?_⟩
      have e : (∑ i, (kv + μ • kr) i • s i) = (∑ i, kv i • s i) + μ • r := by
        rw [hr, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [add_smul, smul_smul]
      rw [e, quad_add_eq, QuadraticMap.map_smul, QuadraticMap.polar_smul_right, hBspan kv,
        smul_zero, add_zero, smul_eq_mul, ← hμ, div_mul_cancel₀ _ hQr]
      exact h2 _
  by_cases hc0 : c = 0
  · refine key ![1, 0, 0] fun μ h => ?_
    have := congrFun h 0
    simp [kr, hc0] at this
  · refine key ![0, 1, 0] fun μ h => ?_
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [kr] at h0 h1
    rcases h0 with h0 | h0
    · subst h0; simp at h1
    · exact hc0 h0

/-- **The two quadratic signs.** A maximal totally singular subspace `U` of a nondegenerate
quadratic space `V` over a finite field of characteristic 2 has `dim V = 2 dim U` or
`dim V = 2 dim U + 2`. -/
theorem quad_maxTotSing_finrank [Fintype K] [CharP K 2] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (U : Submodule K V)
    (hU : ∀ u ∈ U, Q u = 0)
    (hmax : ∀ U' : Submodule K V, U ≤ U' → (∀ u ∈ U', Q u = 0) → U' = U) :
    2 * finrank K U = finrank K V ∨ 2 * finrank K U + 2 = finrank K V := by
  set B := QuadraticMap.polarBilin Q
  have hBapp : ∀ x y, B x y = QuadraticMap.polar Q x y := fun _ _ => rfl
  have hrefl : B.IsRefl := fun x y h => by
    rw [hBapp] at h ⊢; rw [QuadraticMap.polar_comm]; exact h
  set W := LinearMap.BilinForm.orthogonal B U with hWdef
  have hmemW : ∀ x, x ∈ W ↔ ∀ u ∈ U, QuadraticMap.polar Q u x = 0 := fun x => Iff.rfl
  have hUW : U ≤ W := fun u hu => (hmemW u).2 fun v hv => polar_eq_zero_of_totSing Q hU hv hu
  have hdimW : finrank K W = finrank K V - finrank K U :=
    LinearMap.BilinForm.finrank_orthogonal hQ U
  have hWW : LinearMap.BilinForm.orthogonal B W = U :=
    LinearMap.BilinForm.orthogonal_orthogonal hQ hrefl U
  have hUV : finrank K U ≤ finrank K V := Submodule.finrank_le U
  set f : W →ₗ[K] V ⧸ U := U.mkQ ∘ₗ W.subtype with hf
  have hfx : ∀ x : W, f x = 0 ↔ (x : V) ∈ U := fun x => by
    simp [hf, Submodule.Quotient.mk_eq_zero]
  have hker : finrank K (LinearMap.ker f) = finrank K U := by
    have : LinearMap.ker f = U.comap W.subtype := by
      ext x; simp [hfx]
    rw [this, (Submodule.comapSubtypeEquivOfLe hUW).finrank_eq]
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hd3 : finrank K (LinearMap.range f) < 3 := by
    by_contra h
    push Not at h
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := K) h
    have hpre : ∀ i, ∃ w : W, f w = v i := fun i => (v i).2
    choose w hw using hpre
    obtain ⟨k, hk0, hk⟩ := exists_isotropic_three Q (fun i => (w i : V))
    have htW : (∑ i, k i • (w i : V)) ∈ W :=
      W.sum_mem fun i _ => W.smul_mem _ (w i).2
    have htU := mem_of_singular_of_maxTotSing Q hU hmax htW hk
    apply hk0
    have hsum : ∑ i, k i • v i = 0 := by
      apply Subtype.ext
      have : f (∑ i, k i • w i) = 0 := (hfx _).2 (by simpa using htU)
      simpa [map_sum, hw] using this
    exact funext fun i => Fintype.linearIndependent_iff.1 hv k hsum i
  have hd1 : finrank K (LinearMap.range f) ≠ 1 := by
    intro h1
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 h1
    obtain ⟨x0, hx0⟩ := v.2
    have hxperp : (x0 : V) ∈ LinearMap.BilinForm.orthogonal B W := by
      intro y hy
      obtain ⟨c, hc⟩ := hv ⟨f ⟨y, hy⟩, LinearMap.mem_range_self f _⟩
      have hyu : y - c • (x0 : V) ∈ U := by
        have : f (⟨y, hy⟩ - c • x0) = 0 := by
          rw [map_sub, map_smul, hx0]
          have := congrArg Subtype.val hc
          simp only [SetLike.val_smul] at this
          rw [this, sub_self]
        simpa using (hfx _).1 this
      have e : y = (y - c • (x0 : V)) + c • (x0 : V) := by abel
      change QuadraticMap.polar Q y x0 = 0
      rw [e, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        polar_self_charTwo, smul_zero, add_zero]
      exact x0.2 _ hyu
    rw [hWW] at hxperp
    apply hv0
    apply Subtype.ext
    rw [← hx0]
    exact (hfx x0).2 hxperp
  omega

/-- The polar form vanishes on the span of vectors that are pairwise polar-orthogonal. -/
theorem polar_span_eq_zero (Q : QuadraticForm K V) {ι : Type*} (w : ι → V)
    (hw : ∀ j l, QuadraticMap.polar Q (w j) (w l) = 0) {x y : V}
    (hx : x ∈ Submodule.span K (Set.range w)) (hy : y ∈ Submodule.span K (Set.range w)) :
    QuadraticMap.polar Q x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨l, rfl⟩ := hy; exact hw j l
    | zero => exact QuadraticMap.polar_zero_right Q _
    | add y z _ _ hy hz => rw [QuadraticMap.polar_add_right, hy, hz, add_zero]
    | smul c y _ hy => rw [QuadraticMap.polar_smul_right, hy, smul_zero]
  | zero => exact QuadraticMap.polar_zero_left Q _
  | add x z _ _ hx hz => rw [QuadraticMap.polar_add_left, hx, hz, add_zero]
  | smul c x _ hx => rw [QuadraticMap.polar_smul_left, hx, smul_zero]

/-- `Q` vanishes on the span of singular vectors that are pairwise polar-orthogonal. -/
theorem quad_span_eq_zero (Q : QuadraticForm K V) {ι : Type*} (w : ι → V)
    (hQ : ∀ j, Q (w j) = 0) (hw : ∀ j l, QuadraticMap.polar Q (w j) (w l) = 0) {x : V}
    (hx : x ∈ Submodule.span K (Set.range w)) : Q x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hQ j
  | zero => exact map_zero Q
  | add x z hx' hz' hx hz =>
    rw [quad_add_eq, hx, hz, polar_span_eq_zero Q w hw hx' hz', add_zero, add_zero]
  | smul c x _ hx => rw [QuadraticMap.map_smul, hx, smul_zero]

theorem polar_sum_left (Q : QuadraticForm K V) {ι : Type*} (s : Finset ι) (f : ι → K)
    (v : ι → V) (y : V) :
    QuadraticMap.polar Q (∑ i ∈ s, f i • v i) y = ∑ i ∈ s, f i * QuadraticMap.polar Q (v i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticMap.polar_add_left,
      QuadraticMap.polar_smul_left, ih, smul_eq_mul]

theorem polar_sum_right (Q : QuadraticForm K V) {ι : Type*} (s : Finset ι) (f : ι → K)
    (v : ι → V) (x : V) :
    QuadraticMap.polar Q x (∑ i ∈ s, f i • v i) = ∑ i ∈ s, f i * QuadraticMap.polar Q x (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_right, ih, smul_eq_mul]

/-- **An opposite totally singular subspace and the Witt projections** (`family:orthogonal-density`). For a totally singular subspace `U` of a nondegenerate quadratic space over a field of
characteristic 2 there is a totally singular `U'` in perfect polar duality with `U`, and the
projections `p_U, p_{U'}, p_W` of `V = U ⊕ U' ⊕ W`, `W = (U + U')^⊥`. The construction is
explicit: a polar-dual family `w_j` of a basis `b_i` of `U`, corrected by `b`'s to be singular and
pairwise orthogonal; `p_U v = Σ_i b(v, w'_i) b_i`, `p_{U'} v = Σ_j b(v, b_j) w'_j`. -/
theorem exists_witt_projections [CharP K 2] [FiniteDimensional K V] (Q : QuadraticForm K V)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (U : Submodule K V)
    (hU : ∀ u ∈ U, Q u = 0) :
    ∃ (U' : Submodule K V) (pU pU' : V →ₗ[K] V),
      (∀ u ∈ U', Q u = 0) ∧ finrank K U' = finrank K U ∧
      (∀ u ∈ U, (∀ u' ∈ U', QuadraticMap.polar Q u u' = 0) → u = 0) ∧
      (∀ v, pU v ∈ U) ∧ (∀ v, pU' v ∈ U') ∧
      (∀ v, ∀ x ∈ U ⊔ U', QuadraticMap.polar Q x (v - pU v - pU' v) = 0) ∧
      (∀ u ∈ U, pU u = u ∧ pU' u = 0) ∧ (∀ u ∈ U', pU u = 0 ∧ pU' u = u) ∧
      (∀ w, (∀ x ∈ U ⊔ U', QuadraticMap.polar Q x w = 0) → pU w = 0 ∧ pU' w = 0) := by
  classical
  set r := finrank K U
  set bU := Module.finBasis K U
  set b : Fin r → V := fun i => (bU i : V)
  have hbU : ∀ i, b i ∈ U := fun i => (bU i).2
  have hpol0 : ∀ x ∈ U, ∀ y ∈ U, QuadraticMap.polar Q x y = 0 :=
    fun x hx y hy => polar_eq_zero_of_totSing Q hU hx hy
  have hcomm : ∀ x y, QuadraticMap.polar Q x y = QuadraticMap.polar Q y x :=
    QuadraticMap.polar_comm Q
  have h2 : ∀ z : K, z + z = 0 := CharTwo.add_self_eq_zero
  -- the dual family
  set φ : V →ₗ[K] (Fin r → K) := LinearMap.pi fun i => QuadraticMap.polarBilin Q (b i)
  have hφ : ∀ v i, φ v i = QuadraticMap.polar Q (b i) v := fun _ _ => rfl
  have hφsurj : Function.Surjective φ := by
    have hker : LinearMap.ker φ = LinearMap.BilinForm.orthogonal (QuadraticMap.polarBilin Q) U := by
      ext v
      rw [LinearMap.mem_ker]
      change φ v = 0 ↔ ∀ u ∈ U, QuadraticMap.polar Q u v = 0
      constructor
      · intro h u hu
        have hu' : u = ∑ i, bU.repr ⟨u, hu⟩ i • b i := by
          have := congrArg Subtype.val (bU.sum_repr ⟨u, hu⟩)
          push_cast at this
          exact this.symm
        rw [hu']
        rw [polar_sum_left]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← hφ, h]; simp
      · intro h; funext i; exact h _ (hbU i)
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker, LinearMap.BilinForm.finrank_orthogonal hQ] at this
    have hUV : r ≤ finrank K V := Submodule.finrank_le U
    have hr : finrank K (LinearMap.range φ) = finrank K (Fin r → K) := by
      rw [Module.finrank_fin_fun]; omega
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq hr
  choose w hw using fun j : Fin r => hφsurj (Pi.single j 1)
  have hbw : ∀ i j, QuadraticMap.polar Q (b i) (w j) = if i = j then 1 else 0 := by
    intro i j
    rw [← hφ, hw j, Pi.single_apply]
  -- the correction
  set c : Fin r → Fin r → K := fun j k =>
    if j = k then Q (w j) else if j < k then QuadraticMap.polar Q (w j) (w k) else 0
  set w' : Fin r → V := fun j => w j + ∑ k, c j k • b k
  have hsumU : ∀ j, (∑ k, c j k • b k) ∈ U := fun j => U.sum_mem fun k _ => U.smul_mem _ (hbU k)
  have hbw' : ∀ i j, QuadraticMap.polar Q (b i) (w' j) = if i = j then 1 else 0 := by
    intro i j
    simp only [w', QuadraticMap.polar_add_right]
    rw [hpol0 _ (hbU i) _ (hsumU j), add_zero, hbw]
  have hwb : ∀ j k, QuadraticMap.polar Q (w j) (b k) = if j = k then 1 else 0 := by
    intro j k; rw [hcomm, hbw]
    by_cases h : k = j
    · simp [h]
    · simp [h, Ne.symm h]
  have hpw_sum : ∀ j l, QuadraticMap.polar Q (w j) (∑ k, c l k • b k) = c l j := by
    intro j l
    rw [polar_sum_right]
    simp [hwb]
  have hQw' : ∀ j, Q (w' j) = 0 := by
    intro j
    simp only [w']
    rw [quad_add_eq, hU _ (hsumU j), add_zero, hpw_sum]
    simp only [c, ↓reduceIte]
    exact h2 _
  have hww' : ∀ j l, QuadraticMap.polar Q (w' j) (w' l) = 0 := by
    intro j l
    simp only [w', QuadraticMap.polar_add_left, QuadraticMap.polar_add_right]
    rw [hpw_sum, hcomm (∑ k, c j k • b k) (w l), hpw_sum,
      hpol0 _ (hsumU j) _ (hsumU l), add_zero]
    rcases lt_trichotomy j l with h | rfl | h
    · simp only [c, h.ne', not_lt.2 h.le, h.ne, h, ↓reduceIte]
      rw [add_zero, add_comm]; exact h2 _
    · rw [polar_self_charTwo, zero_add]; exact h2 _
    · simp only [c, h.ne', h, h.ne, not_lt.2 h.le, ↓reduceIte]
      rw [add_zero, hcomm]; exact h2 _
  set U' := Submodule.span K (Set.range w')
  have hw'U' : ∀ j, w' j ∈ U' := fun j => Submodule.subset_span ⟨j, rfl⟩
  have hU'TS : ∀ u ∈ U', Q u = 0 := fun u hu => quad_span_eq_zero Q w' hQw' hww' hu
  -- linear independence of `w'`
  have hli : LinearIndependent K w' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (QuadraticMap.polar Q (b i)) hg
    rw [QuadraticMap.polar_zero_right, polar_sum_right] at this
    simpa [hbw', Finset.sum_ite_eq] using this
  have hdim : finrank K U' = r := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  -- the projections
  set pU : V →ₗ[K] V := ∑ i, (LinearMap.toSpanSingleton K V (b i)).comp
    ((QuadraticMap.polarBilin Q).flip (w' i))
  set pU' : V →ₗ[K] V := ∑ j, (LinearMap.toSpanSingleton K V (w' j)).comp
    ((QuadraticMap.polarBilin Q).flip (b j))
  have hpU : ∀ v, pU v = ∑ i, QuadraticMap.polar Q v (w' i) • b i := fun v => by
    simp [pU]
  have hpU' : ∀ v, pU' v = ∑ j, QuadraticMap.polar Q v (b j) • w' j := fun v => by
    simp [pU']
  -- every `u ∈ U` is `Σ b(u, w'_i) b_i`
  have hrepU : ∀ u ∈ U, u = ∑ i, QuadraticMap.polar Q u (w' i) • b i := by
    intro u hu
    have hu' : u = ∑ i, bU.repr ⟨u, hu⟩ i • b i := by
      have := congrArg Subtype.val (bU.sum_repr ⟨u, hu⟩)
      push_cast at this
      exact this.symm
    have hc : ∀ i, QuadraticMap.polar Q u (w' i) = bU.repr ⟨u, hu⟩ i := by
      intro i
      conv_lhs => rw [hu']
      rw [polar_sum_left]
      simp [hbw', Finset.sum_ite_eq']
    simp_rw [hc]; exact hu'
  have hrepU' : ∀ u ∈ U', u = ∑ j, QuadraticMap.polar Q u (b j) • w' j := by
    intro u hu
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hu
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [polar_sum_left]
    simp [hcomm _ (b j), hbw', Finset.sum_ite_eq]
  have hpair : ∀ u ∈ U, (∀ u' ∈ U', QuadraticMap.polar Q u u' = 0) → u = 0 := by
    intro u hu h
    rw [hrepU u hu]
    exact Finset.sum_eq_zero fun i _ => by rw [h _ (hw'U' i), zero_smul]
  have hperpS : ∀ x, (∀ y ∈ U ⊔ U', QuadraticMap.polar Q y x = 0) →
      (∀ i, QuadraticMap.polar Q x (b i) = 0) ∧ (∀ i, QuadraticMap.polar Q x (w' i) = 0) :=
    fun x h => ⟨fun i => by rw [hcomm]; exact h _ (Submodule.mem_sup_left (hbU i)),
      fun i => by rw [hcomm]; exact h _ (Submodule.mem_sup_right (hw'U' i))⟩
  refine ⟨U', pU, pU', hU'TS, hdim, hpair, fun v => ?_, fun v => ?_, fun v x hx => ?_,
    fun u hu => ⟨?_, ?_⟩, fun u hu => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · rw [hpU]; exact U.sum_mem fun i _ => U.smul_mem _ (hbU i)
  · rw [hpU']; exact U'.sum_mem fun j _ => U'.smul_mem _ (hw'U' j)
  · -- `v - p_U v - p_{U'} v ⊥ U + U'`
    have hbi : ∀ i, QuadraticMap.polar Q (b i) (v - pU v - pU' v) = 0 := by
      intro i
      rw [QuadraticMap.polar_sub_right, QuadraticMap.polar_sub_right, hpU, hpU',
        polar_sum_right, polar_sum_right]
      simp only [hpol0 _ (hbU i) _ (hbU _), mul_zero, Finset.sum_const_zero, sub_zero, hbw',
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hcomm, sub_self]
    have hwi : ∀ i, QuadraticMap.polar Q (w' i) (v - pU v - pU' v) = 0 := by
      intro i
      rw [QuadraticMap.polar_sub_right, QuadraticMap.polar_sub_right, hpU, hpU',
        polar_sum_right, polar_sum_right]
      simp only [hww', mul_zero, Finset.sum_const_zero, sub_zero]
      simp only [hcomm (w' i) (b _), hbw', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [hcomm, sub_self]
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [QuadraticMap.polar_add_left, hrepU y hy, hrepU' z hz, polar_sum_left, polar_sum_left]
    simp only [hbi, hwi, mul_zero, Finset.sum_const_zero, add_zero]
  · rw [hpU]; exact (hrepU u hu).symm
  · rw [hpU']
    exact Finset.sum_eq_zero fun j _ => by rw [hpol0 _ hu _ (hbU j), zero_smul]
  · rw [hpU]
    exact Finset.sum_eq_zero fun i _ => by
      rw [polar_span_eq_zero Q w' hww' hu (hw'U' i), zero_smul]
  · rw [hpU']; exact (hrepU' u hu).symm
  · rw [hpU]
    exact Finset.sum_eq_zero fun i _ => by rw [(hperpS x hx).2 i, zero_smul]
  · rw [hpU']
    exact Finset.sum_eq_zero fun j _ => by rw [(hperpS x hx).1 j, zero_smul]

end GroupIso.Classical
