import GroupIso.Classical.DualityIdem
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Lifting the diagonal matrix units of `A / rad A` (wave F4, `Inj`)

The construction of `family:cogenerators`: "Lift the diagonal matrix units of `A/rad A`
successively. For a lift `x` with `x² - x ∈ J = rad A`, put `y = 3x² - 2x³`. … Iteration gives an
idempotent since `J` is nilpotent. After lifting `e`, lift the remaining units in the corner
`(1-e)A(1-e)`, taking the final complementary idempotent itself. The resulting `e_i` are orthogonal
and sum to `1`. Each is primitive: a splitting would split its primitive image or give a nonzero
idempotent in `J`, which nilpotence excludes."

`DualityIdem.lean` proves the identities and the iteration (`idem_lift_identities`,
`idem_lift_iterate`) and obtains a primitive decomposition by splitting idempotents. Here the
paper's construction itself is assembled:

* `corner_idemLiftStep`: the step `x ↦ 3x² - 2x³` preserves a corner `cRc`.
* `idem_lift_successive`: for a surjective ring map `f : R → S` with nil kernel, a complete family
  `ē_0, …, ē_n` of orthogonal idempotents of `S` lifts to a complete orthogonal family `e_i` of
  `R`, where for `i < n`, `e_i` is an iterate of `x ↦ 3x² - 2x³` started at `c_i x_i c_i`, with
  `c_i = 1 - Σ_{j<i} e_j` and `f x_i = ē_i`, and `e_n = 1 - Σ_{j<n} e_j` is the final complementary
  idempotent.
* `isPrimitiveIdem_of_lift`: an idempotent whose image is primitive is primitive (nil kernel).
* `diagUnit`, `diagUnit_complete`, `diagUnit_primitive`: the diagonal matrix units of a product of
  matrix rings over division rings form a complete family of orthogonal primitive idempotents.
* `primitive_decomposition_lifting`: for a finite-dimensional algebra `A`, with a Wedderburn–Artin
  isomorphism `A / rad A ≅ ∏_i Mat(d_i, D_i)` (Mathlib), the diagonal matrix units lift by
  `idem_lift_successive` to a complete family of orthogonal primitive idempotents of `A`.

All proved; no axioms beyond Lean's core (the Wedderburn–Artin theorem is Mathlib's).
-/

namespace GroupIso.Classical

section Corner

variable {R : Type*} [Ring R]

/-- **The lifting step preserves the corner `cRc`**: if `c x = x = x c` then
`c y = y = y c` for `y = 3x² - 2x³`. -/
theorem corner_idemLiftStep {c x : R} (hcx : c * x = x) (hxc : x * c = x) :
    c * idemLiftStep x = idemLiftStep x ∧ idemLiftStep x * c = idemLiftStep x := by
  have h2 : c * x ^ 2 = x ^ 2 := by rw [pow_two, ← mul_assoc, hcx]
  have h3 : c * x ^ 3 = x ^ 3 := by rw [pow_succ', ← mul_assoc, hcx]
  have h2' : x ^ 2 * c = x ^ 2 := by rw [pow_two, mul_assoc, hxc]
  have h3' : x ^ 3 * c = x ^ 3 := by rw [pow_succ, mul_assoc, hxc]
  unfold idemLiftStep
  constructor
  · rw [mul_sub, ← mul_assoc, ← mul_assoc, (Commute.ofNat_right c 3).eq,
      (Commute.ofNat_right c 2).eq, mul_assoc, mul_assoc, h2, h3]
  · rw [sub_mul, mul_assoc, mul_assoc, h2', h3']

theorem corner_iterate {c x : R} (hcx : c * x = x) (hxc : x * c = x) (k : ℕ) :
    c * idemLiftStep^[k] x = idemLiftStep^[k] x ∧ idemLiftStep^[k] x * c = idemLiftStep^[k] x := by
  induction k with
  | zero => exact ⟨hcx, hxc⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact corner_idemLiftStep ih.1 ih.2

end Corner

section Successive

variable {R S : Type*} [Ring R] [Ring S] (f : R →+* S)

/-- `Σ_{j < i} e_j`. -/
def partSum (e : ℕ → R) (i : ℕ) : R := ∑ j ∈ Finset.range i, e j

/-- Orthogonal idempotents on the indices below `m`. -/
def OrthBelow (e : ℕ → R) (m : ℕ) : Prop :=
  (∀ i < m, IsIdempotentElem (e i)) ∧ ∀ i < m, ∀ j < m, i ≠ j → e i * e j = 0

theorem OrthBelow.partSum_mul {e : ℕ → R} {m : ℕ} (h : OrthBelow e m) {i : ℕ} (hi : i < m) :
    partSum e m * e i = e i ∧ e i * partSum e m = e i := by
  classical
  unfold partSum
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_eq_single i, Finset.sum_eq_single i]
  · exact ⟨(h.1 i hi).eq, (h.1 i hi).eq⟩
  · intro j hj hji; exact h.2 i hi j (Finset.mem_range.1 hj) (Ne.symm hji)
  · intro hi'; exact absurd (Finset.mem_range.2 hi) hi'
  · intro j hj hji; exact h.2 j (Finset.mem_range.1 hj) i hi hji
  · intro hi'; exact absurd (Finset.mem_range.2 hi) hi'

theorem OrthBelow.partSum_idem {e : ℕ → R} {m : ℕ} (h : OrthBelow e m) :
    IsIdempotentElem (partSum e m) := by
  unfold IsIdempotentElem
  conv_lhs => rw [partSum, Finset.sum_mul]
  rw [partSum]
  refine Finset.sum_congr rfl fun i hi => (h.partSum_mul (Finset.mem_range.1 hi)).2

theorem OrthBelow.mono {e : ℕ → R} {m m' : ℕ} (h : OrthBelow e m) (hm : m' ≤ m) :
    OrthBelow e m' :=
  ⟨fun i hi => h.1 i (by omega), fun i hi j hj => h.2 i (by omega) j (by omega)⟩

/-- One step of the successive construction (`family:cogenerators`): given orthogonal idempotents
`e_0, …, e_{m-1}` and an idempotent `ē` of `S` orthogonal to their images, lift `ē` inside the
corner `cRc`, `c = 1 - Σ_{j<m} e_j`, by iterating `x ↦ 3x² - 2x³` from `c x c` with `f x = ē`. -/
theorem lift_step (hsurj : Function.Surjective f) (hnil : ∀ x ∈ RingHom.ker f, IsNilpotent x)
    {e : ℕ → R} {m : ℕ} (h : OrthBelow e m) {s : S} (hs : IsIdempotentElem s)
    (hso : ∀ i < m, s * f (e i) = 0 ∧ f (e i) * s = 0) :
    ∃ x k, f x = s ∧ IsIdempotentElem (idemLiftStep^[k] ((1 - partSum e m) * x * (1 - partSum e m))) ∧
      f (idemLiftStep^[k] ((1 - partSum e m) * x * (1 - partSum e m))) = s ∧
      ∀ i < m, idemLiftStep^[k] ((1 - partSum e m) * x * (1 - partSum e m)) * e i = 0 ∧
        e i * idemLiftStep^[k] ((1 - partSum e m) * x * (1 - partSum e m)) = 0 := by
  set c := 1 - partSum e m with hc
  have hcidem : IsIdempotentElem c := h.partSum_idem.one_sub
  obtain ⟨x, hx⟩ := hsurj s
  have hfc : s * f c = s ∧ f c * s = s := by
    have hsum : s * f (partSum e m) = 0 ∧ f (partSum e m) * s = 0 := by
      unfold partSum
      rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      exact ⟨Finset.sum_eq_zero fun i hi => (hso i (Finset.mem_range.1 hi)).1,
        Finset.sum_eq_zero fun i hi => (hso i (Finset.mem_range.1 hi)).2⟩
    rw [hc, map_sub, map_one, mul_sub, sub_mul, mul_one, one_mul, hsum.1, hsum.2, sub_zero]
    exact ⟨rfl, rfl⟩
  set x' := c * x * c
  have hfx' : f x' = s := by
    simp only [x', map_mul, hx, hfc.1, hfc.2]
  have hcx' : c * x' = x' := by simp only [x', ← mul_assoc, hcidem.eq]
  have hx'c : x' * c = x' := by simp only [x', mul_assoc, hcidem.eq]
  have hJ : x' ^ 2 - x' ∈ (RingHom.ker f : Submodule R R) := by
    show f (x' ^ 2 - x') = 0
    rw [map_sub, map_pow, hfx', pow_two, hs.eq, sub_self]
  obtain ⟨k, hk, hkx⟩ := idem_lift_iterate (RingHom.ker f : Submodule R R) hnil x' hJ
  have hcorner := corner_iterate hcx' hx'c k
  refine ⟨x, k, hx, hk, ?_, fun i hi => ?_⟩
  · have : f (idemLiftStep^[k] x' - x') = 0 := hkx
    rw [map_sub, sub_eq_zero, hfx'] at this
    exact this
  · have hce : c * e i = 0 ∧ e i * c = 0 := by
      obtain ⟨h1, h2⟩ := h.partSum_mul hi
      rw [hc, sub_mul, mul_sub, one_mul, mul_one, h1, h2, sub_self]
      exact ⟨rfl, rfl⟩
    constructor
    · rw [← hcorner.2, mul_assoc, hce.1, mul_zero]
    · rw [← hcorner.1, ← mul_assoc, hce.2, zero_mul]

/-- The successive lifts of `ē_0, …, ē_{m-1}` (`m ≤ n`), with the recorded construction. -/
theorem lift_upto (hsurj : Function.Surjective f) (hnil : ∀ x ∈ RingHom.ker f, IsNilpotent x)
    (ē : ℕ → S) (n : ℕ) (hidem : ∀ i ≤ n, IsIdempotentElem (ē i))
    (horth : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → ē i * ē j = 0) :
    ∀ m ≤ n, ∃ e : ℕ → R, OrthBelow e m ∧ (∀ i < m, f (e i) = ē i) ∧
      ∀ i < m, ∃ x k, f x = ē i ∧
        e i = idemLiftStep^[k] ((1 - partSum e i) * x * (1 - partSum e i)) := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨fun _ => 0, ⟨fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega)⟩, fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega)⟩
  | succ m ih =>
    intro hm
    obtain ⟨e, he, hfe, hcons⟩ := ih (by omega)
    obtain ⟨x, k, hx, hy, hfy, hyo⟩ := lift_step f hsurj hnil he (hidem m (by omega))
      (fun i hi => by
        rw [hfe i hi]
        exact ⟨horth m (by omega) i (by omega) (by omega),
          horth i (by omega) m (by omega) (by omega)⟩)
    set y := idemLiftStep^[k] ((1 - partSum e m) * x * (1 - partSum e m))
    let e' : ℕ → R := fun i => if i = m then y else e i
    have hpart : ∀ i ≤ m, partSum e' i = partSum e i := fun i hi =>
      Finset.sum_congr rfl fun j hj => by
        simp only [e', show j ≠ m by have := Finset.mem_range.1 hj; omega, ↓reduceIte]
    refine ⟨e', ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩, fun i hi => ?_, fun i hi => ?_⟩
    · by_cases him : i = m
      · simp only [e', him, ↓reduceIte]; exact hy
      · simp only [e', him, ↓reduceIte]; exact he.1 i (by omega)
    · by_cases him : i = m
      · have hjm : j ≠ m := by omega
        simp only [e', him, hjm, ↓reduceIte]
        exact (hyo j (by omega)).1
      · by_cases hjm : j = m
        · simp only [e', him, hjm, ↓reduceIte]
          exact (hyo i (by omega)).2
        · simp only [e', him, hjm, ↓reduceIte]
          exact he.2 i (by omega) j (by omega) hij
    · by_cases him : i = m
      · subst him; simp only [e', ↓reduceIte]; exact hfy
      · simp only [e', him, ↓reduceIte]; exact hfe i (by omega)
    · rw [hpart i (by omega)]
      by_cases him : i = m
      · subst him
        exact ⟨x, k, hx, by simp only [e', ↓reduceIte]; rfl⟩
      · simp only [e', him, ↓reduceIte]
        exact hcons i (by omega)

/-- **The successive lifting of `family:cogenerators`.** Let `f : R → S` be a surjective ring map
whose kernel consists of nilpotent elements (e.g. `A → A / rad A` for a finite-dimensional
algebra), and `ē_0, …, ē_n` a complete family of orthogonal idempotents of `S`. Then there is a
complete family `e_0, …, e_n` of orthogonal idempotents of `R` with `f e_i = ē_i`, built
successively: for `i < n`, `e_i` is an iterate of `x ↦ 3x² - 2x³` started at `c_i x_i c_i` in the
corner of `c_i = 1 - Σ_{j<i} e_j`, where `f x_i = ē_i`; and the last one is the final
complementary idempotent `e_n = 1 - Σ_{j<n} e_j`. -/
theorem idem_lift_successive (hsurj : Function.Surjective f)
    (hnil : ∀ x ∈ RingHom.ker f, IsNilpotent x) {n : ℕ} (ē : Fin (n + 1) → S)
    (hē : CompleteOrthogonalIdempotents ē) :
    ∃ e : Fin (n + 1) → R, CompleteOrthogonalIdempotents e ∧ (∀ i, f (e i) = ē i) ∧
      (∀ i : Fin (n + 1), (i : ℕ) < n → ∃ x k, f x = ē i ∧
        e i = idemLiftStep^[k] ((1 - ∑ j : Fin (n + 1) with j < i, e j) * x *
          (1 - ∑ j : Fin (n + 1) with j < i, e j))) ∧
      e (Fin.last n) = 1 - ∑ j : Fin (n + 1) with j < Fin.last n, e j := by
  classical
  let ē' : ℕ → S := fun i => if h : i < n + 1 then ē ⟨i, h⟩ else 0
  have hē' : ∀ i : Fin (n + 1), ē' i = ē i := fun i => by simp only [ē', i.2, ↓reduceDIte]
  obtain ⟨e, he, hfe, hcons⟩ := lift_upto f hsurj hnil ē' n
    (fun i hi => by simp only [ē', show i < n + 1 by omega, ↓reduceDIte]; exact hē.idem _)
    (fun i hi j hj hij => by
      simp only [ē', show i < n + 1 by omega, show j < n + 1 by omega, ↓reduceDIte]
      exact hē.ortho fun h => hij (congrArg Fin.val h)) n le_rfl
  -- the final complementary idempotent
  let E : ℕ → R := fun i => if i = n then 1 - partSum e n else e i
  have hpartE : ∀ i ≤ n, partSum E i = partSum e i := fun i hi =>
    Finset.sum_congr rfl fun j hj => by
      simp only [E, show j ≠ n by have := Finset.mem_range.1 hj; omega, ↓reduceIte]
  have hEo : OrthBelow E (n + 1) := by
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · by_cases hin : i = n
      · simp only [E, hin, ↓reduceIte]; exact he.partSum_idem.one_sub
      · simp only [E, hin, ↓reduceIte]; exact he.1 i (by omega)
    · by_cases hin : i = n
      · have hjn : j ≠ n := by omega
        simp only [E, hin, hjn, ↓reduceIte]
        rw [sub_mul, one_mul, (he.partSum_mul (by omega)).1, sub_self]
      · by_cases hjn : j = n
        · simp only [E, hin, hjn, ↓reduceIte]
          rw [mul_sub, mul_one, (he.partSum_mul (by omega)).2, sub_self]
        · simp only [E, hin, hjn, ↓reduceIte]
          exact he.2 i (by omega) j (by omega) hij
  have hsumFin : ∀ (g : ℕ → R) (i : Fin (n + 1)),
      ∑ j : Fin (n + 1) with j < i, g j = partSum g i := by
    intro g i
    unfold partSum
    rw [Finset.sum_filter]
    have h1 : ∀ j : Fin (n + 1), (if j < i then g j else 0) =
        (fun m : ℕ => if m < (i : ℕ) then g m else 0) j := fun j => by
      simp only [Fin.lt_def]
    rw [Finset.sum_congr rfl fun j _ => h1 j,
      Fin.sum_univ_eq_sum_range (fun m : ℕ => if m < (i : ℕ) then g m else 0), ← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨by have := i.2; omega, h⟩
  refine ⟨fun i => E i, ⟨⟨fun i => hEo.1 i i.2, fun i j hij => hEo.2 i i.2 j j.2
      (fun h => hij (Fin.ext h))⟩, ?_⟩, fun i => ?_, fun i hi => ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => E i), Finset.sum_range_succ]
    have : ∑ x ∈ Finset.range n, E x = partSum e n := hpartE n le_rfl
    rw [this]
    simp only [E, ↓reduceIte]
    abel
  · by_cases hin : (i : ℕ) = n
    · simp only [E, hin, ↓reduceIte]
      rw [map_sub, map_one]
      unfold partSum
      rw [map_sum, ← hē.complete,
        show ∑ j : Fin (n + 1), ē j = ∑ j : Fin (n + 1), ē' j from
          Finset.sum_congr rfl fun j _ => (hē' j).symm,
        Fin.sum_univ_eq_sum_range (fun j => ē' j) (n + 1), Finset.sum_range_succ,
        Finset.sum_congr rfl fun j hj => hfe j (Finset.mem_range.1 hj)]
      have : ē' n = ē i := by rw [← hē' i, hin]
      rw [this]; abel
    · simp only [E, hin, ↓reduceIte]
      rw [hfe i (by have := i.2; omega), hē']
  · rw [hsumFin E i, hpartE i (by omega)]
    have hin : (i : ℕ) ≠ n := by omega
    simp only [E, hin, ↓reduceIte]
    obtain ⟨x, k, hx, hxe⟩ := hcons i hi
    exact ⟨x, k, by rw [hx, hē'], hxe⟩
  · rw [hsumFin E (Fin.last n)]
    simp only [Fin.val_last, E, ↓reduceIte]
    rw [hpartE n le_rfl]

/-- **Lifts of primitive idempotents are primitive** (`family:cogenerators`): if the kernel of `f`
consists of nilpotent elements, `e` is idempotent and `f e` is primitive, then `e` is primitive. A
splitting `g` of `e` maps to `0` or `f e`; then `g` or `e - g` is an idempotent in the kernel,
hence `0`. -/
theorem isPrimitiveIdem_of_lift (hnil : ∀ x ∈ RingHom.ker f, IsNilpotent x) {e : R}
    (he : IsIdempotentElem e) (hp : IsPrimitiveIdem (f e)) : IsPrimitiveIdem e := by
  have hidem0 : ∀ g : R, IsIdempotentElem g → f g = 0 → g = 0 := fun g hg hfg => by
    obtain ⟨k, hk⟩ := hnil g hfg
    rcases k with - | k
    · have h1 : (1 : R) = 0 := by simpa using hk
      have := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    · rwa [hg.pow_succ_eq] at hk
  refine ⟨he, fun h0 => hp.2.1 (by rw [h0, map_zero]), fun g hg heg hge => ?_⟩
  rcases hp.2.2 (f g) (hg.map f) (by rw [← map_mul, heg]) (by rw [← map_mul, hge]) with h | h
  · exact Or.inl (hidem0 g hg h)
  · right
    have hd : IsIdempotentElem (e - g) := by
      unfold IsIdempotentElem
      rw [sub_mul, mul_sub, mul_sub, he.eq, heg, hge, hg.eq]; abel
    have := hidem0 (e - g) hd (by rw [map_sub, h, sub_self])
    exact (sub_eq_zero.1 this).symm

end Successive

/-! ## Diagonal matrix units -/

section MatrixUnits

variable {n : ℕ} {D : Fin n → Type*} [∀ i, DivisionRing (D i)] {d : Fin n → ℕ}

open Matrix

/-- The diagonal matrix unit `E^{(i)}_{jj}` of `∏_i Mat(d_i, D_i)`. -/
def diagUnit (k : Σ i, Fin (d i)) : (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) (D i) :=
  Pi.single k.1 (single k.2 k.2 1)

theorem diagUnit_mul_self (k : Σ i, Fin (d i)) :
    (diagUnit (D := D) k * diagUnit k : (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) (D i)) =
      diagUnit k := by
  classical
  funext i
  obtain ⟨a, b⟩ := k
  simp only [diagUnit, Pi.mul_apply]
  by_cases hia : i = a
  · subst hia; simp
  · simp [Pi.single_eq_of_ne hia]

theorem diagUnit_mul_ne {k l : Σ i, Fin (d i)} (hkl : k ≠ l) :
    (diagUnit (D := D) k * diagUnit l : (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) (D i)) =
      0 := by
  classical
  funext i
  obtain ⟨a, b⟩ := k
  obtain ⟨a', b'⟩ := l
  simp only [diagUnit, Pi.mul_apply, Pi.zero_apply]
  by_cases hia : i = a
  · subst hia
    by_cases hia' : i = a'
    · subst hia'
      have hb : b ≠ b' := fun h => hkl (by rw [h])
      simp only [Pi.single_eq_same]
      exact Matrix.single_mul_single_of_ne (1 : D i) b b b' hb 1
    · simp [Pi.single_eq_of_ne hia']
  · simp [Pi.single_eq_of_ne hia]

/-- **The diagonal matrix units form a complete family of orthogonal idempotents.** -/
theorem diagUnit_complete :
    CompleteOrthogonalIdempotents
      (diagUnit : (Σ i, Fin (d i)) → (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) (D i)) := by
  classical
  refine ⟨⟨fun k => ?_, fun k l hkl => ?_⟩, ?_⟩
  · exact diagUnit_mul_self k
  · exact diagUnit_mul_ne hkl
  · funext i
    rw [Finset.sum_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · ext a b
      simp only [diagUnit, Pi.single_eq_same, Pi.one_apply]
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab; simp [single_apply]
      · simp only [single_apply, Matrix.one_apply, hab]
        simp only [ite_false]
        rw [Finset.sum_eq_zero]
        intro x _
        by_cases hxa : x = a
        · subst hxa; simp [hab]
        · simp [hxa]
    · intro j _ hji
      exact Finset.sum_eq_zero fun b _ => by simp [diagUnit, Pi.single_eq_of_ne' hji]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- **The diagonal matrix units are primitive** idempotents of `∏_i Mat(d_i, D_i)`: an idempotent
`g` with `E g = g = g E` is `c E` with `c ∈ D_i` idempotent, so `c = 0` or `c = 1`. -/
theorem diagUnit_primitive (k : Σ i, Fin (d i)) :
    IsPrimitiveIdem (diagUnit (D := D) k) := by
  classical
  obtain ⟨a, b⟩ := k
  refine ⟨diagUnit_mul_self _, fun h => ?_,
    fun g hg heg hge => ?_⟩
  · have := congrFun (congrFun (congrFun h a) b) b
    simp [diagUnit] at this
  · -- `g` is concentrated at `(a, b, b)`
    have hga : ∀ i, i ≠ a → g i = 0 := fun i hi => by
      have := congrFun heg i
      rw [Pi.mul_apply] at this
      rw [← this]; simp [diagUnit, Pi.single_eq_of_ne hi]
    have hgab : g a = single b b (g a b b) := by
      have h1 := congrFun heg a
      have h2 := congrFun hge a
      rw [Pi.mul_apply] at h1 h2
      have : g a = single b b 1 * g a * single b b 1 := by
        conv_lhs => rw [← h2, ← h1]
        simp [diagUnit]
      rw [this, single_mul_mul_single, one_mul, mul_one, single_apply_same]
    have hc : g a b b * g a b b = g a b b := by
      have := congrFun (congrFun (congrFun hg a) b) b
      rw [Pi.mul_apply, hgab] at this
      simpa [single_mul_single_same] using this
    rcases eq_or_ne (g a b b) 0 with h0 | h0
    · left
      funext i
      by_cases hi : i = a
      · subst hi; rw [hgab, h0]; simp
      · rw [hga i hi]; rfl
    · right
      have h1 : g a b b = 1 := by
        have := congrArg (fun z => (g a b b)⁻¹ * z) hc
        simpa [← mul_assoc, inv_mul_cancel₀ h0] using this
      funext i
      by_cases hi : i = a
      · subst hi; rw [hgab, h1]; simp [diagUnit]
      · rw [hga i hi]; simp [diagUnit, Pi.single_eq_of_ne hi]

end MatrixUnits

/-! ## The primitive decomposition by lifting -/

section Decomposition

variable {F A : Type} [Field F] [Ring A] [Algebra F A]

theorem jacobson_nil [FiniteDimensional F A] :
    ∀ x ∈ RingHom.ker (Ideal.Quotient.mk (Ring.jacobson A)), IsNilpotent x := by
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  intro x hx
  rw [Ideal.mk_ker] at hx
  obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  refine ⟨k, ?_⟩
  have := Ideal.pow_mem_pow hx k
  rw [hk] at this
  exact (Submodule.mem_bot A).1 this

/-- **The primitive decomposition of `family:cogenerators`, by lifting the diagonal matrix units of
`A / rad A`.** For a finite-dimensional algebra `A` over a field, there is a Wedderburn–Artin
isomorphism `φ : A / rad A ≅ ∏_i Mat(d_i, D_i)` with division rings `D_i`, and a complete family of
orthogonal primitive idempotents `e_k` of `A`, indexed by the diagonal positions `k = (i, j)`, with
`φ(e_k mod rad A)` the diagonal matrix unit `E^{(i)}_{jj}`. The `e_k` are the successive lifts of
`idem_lift_successive` (iterates of `x ↦ 3x² - 2x³` in the corners `(1 - Σ_{l<k} e_l) A (…)`, the
last one complementary); they are primitive by `isPrimitiveIdem_of_lift`. -/
theorem primitive_decomposition_lifting [FiniteDimensional F A] :
    ∃ (n : ℕ) (D : Fin n → Type) (d : Fin n → ℕ) (_ : ∀ i, DivisionRing (D i))
      (φ : A ⧸ Ring.jacobson A ≃+* ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) (D i)))
      (e : (Σ i, Fin (d i)) → A),
      CompleteOrthogonalIdempotents e ∧ (∀ k, IsPrimitiveIdem (e k)) ∧
      ∀ k, φ (Ideal.Quotient.mk (Ring.jacobson A) (e k)) = diagUnit k := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  obtain ⟨n, D, d, hD, -, ⟨φ⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (A ⧸ Ring.jacobson A)
  let f : A →+* (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) (D i) :=
    φ.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson A))
  have hsurj : Function.Surjective f := φ.surjective.comp Ideal.Quotient.mk_surjective
  have hnil : ∀ x ∈ RingHom.ker f, IsNilpotent x := fun x hx => by
    refine jacobson_nil (F := F) x ?_
    have : φ (Ideal.Quotient.mk _ x) = 0 := hx
    rw [RingHom.mem_ker, ← map_zero φ.symm, ← this, RingEquiv.symm_apply_apply]
  -- enumerate the diagonal positions
  set N := Fintype.card (Σ i, Fin (d i))
  let σ := Fintype.equivFin (Σ i, Fin (d i))
  have hcomp : CompleteOrthogonalIdempotents (fun m : Fin N => diagUnit (D := D) (σ.symm m)) :=
    (CompleteOrthogonalIdempotents.equiv σ.symm).2 diagUnit_complete
  -- lift
  obtain ⟨e, he, hfe⟩ : ∃ e : Fin N → A, CompleteOrthogonalIdempotents e ∧
      ∀ m, f (e m) = diagUnit (σ.symm m) := by
    by_cases hN0 : N = 0
    · -- `A / rad A = 0`, hence `A = 0`
      have h1 : (1 : (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) (D i)) = 0 := by
        have hc := hcomp.complete
        have : IsEmpty (Fin N) := ⟨fun m => by have := m.2; omega⟩
        rw [Finset.univ_eq_empty, Finset.sum_empty] at hc
        exact hc.symm
      have hA : (1 : A) = 0 := by
        obtain ⟨k, hk⟩ := hnil 1 (by rw [RingHom.mem_ker, map_one, h1])
        simpa using hk
      have : Subsingleton A := subsingleton_of_zero_eq_one hA.symm
      refine ⟨fun _ => 0, CompleteOrthogonalIdempotents.of_subsingleton, fun m => ?_⟩
      exact absurd m.2 (by omega)
    · obtain ⟨N', hN⟩ := Nat.exists_eq_succ_of_ne_zero hN0
      have hcomp' : CompleteOrthogonalIdempotents
          (fun m : Fin (N' + 1) => diagUnit (D := D) (σ.symm (Fin.cast hN.symm m))) :=
        (CompleteOrthogonalIdempotents.equiv (finCongr hN.symm)).2 hcomp
      obtain ⟨e', he', hfe', -, -⟩ := idem_lift_successive f hsurj hnil _ hcomp'
      refine ⟨fun m => e' (Fin.cast hN m), (CompleteOrthogonalIdempotents.equiv (finCongr hN)).2 he',
        fun m => ?_⟩
      rw [hfe']
      simp
  refine ⟨n, D, d, hD, φ, fun k => e (σ k), (CompleteOrthogonalIdempotents.equiv σ).2 he,
    fun k => ?_, fun k => ?_⟩
  · refine isPrimitiveIdem_of_lift f hnil (he.idem _) ?_
    rw [hfe, Equiv.symm_apply_apply]
    exact diagUnit_primitive _
  · have := hfe (σ k)
    rw [Equiv.symm_apply_apply] at this
    exact this

end Decomposition

end GroupIso.Classical
