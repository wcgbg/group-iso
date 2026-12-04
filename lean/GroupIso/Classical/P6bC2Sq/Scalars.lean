import GroupIso.Classical.CharTwo.Common

/-!
# The full scalar field in the prime-field enveloping algebra of `U_n`

Helpers for `GroupIso.Classical.su_square_scalars` (`family:su-square`): a
central norm-one scalar `λ I ∈ U_n(K/K₀)` acts on `T = V ⊗ V` by `λ²`; the norm-one scalars have
at least `|K₀| + 1` elements; a subring of `K` with more than `|K₀|` elements is `K`, since
`|K| = |K₀|²` and a proper subfield `S` has `|S|² ≤ |K|`.

* `card_fixed_sq`: `|K₀|² = |K|` for the fixed field `K₀` of a nontrivial involution.
* `card_normOne_ge`: at least `|K₀| + 1` elements `λ` with `λ σ(λ) = 1` (the norm map
  `K^× → K₀^×` has kernel of order `|K^×| / |image| ≥ (|K₀|² - 1)/(|K₀| - 1)`).
* `mem_of_card_lt`: a subring of a finite field with more than `q` elements, where `q² = |K|`, is
  the whole field.
* `su_scalars`: the statement of `su_square_scalars`.
-/

namespace GroupIso.Classical.P6bC2Sq

open GroupIso.Classical Matrix

section Fixed

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
/-- A nontrivial involution moves some element. -/
theorem exists_moved (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K) : ∃ θ : K, σ θ ≠ θ := by
  by_contra h
  push Not at h
  exact hσ (RingEquiv.ext fun x => h x)

omit [Fintype K] in
/-- **`|K₀|² = |K|`** for the fixed field `K₀` of a nontrivial involution `σ`: with `σ θ ≠ θ`,
`(a, b) ↦ a + b θ` is a bijection `K₀ × K₀ → K`. -/
theorem card_fixed_sq (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K) (hinv : ∀ x, σ (σ x) = x) :
    Nat.card {x : K // σ x = x} ^ 2 = Nat.card K := by
  obtain ⟨θ, hθ⟩ := exists_moved σ hσ
  have hd : θ - σ θ ≠ 0 := sub_ne_zero.2 (Ne.symm hθ)
  let F : {x : K // σ x = x} × {x : K // σ x = x} → K := fun p => p.1.1 + p.2.1 * θ
  have hinj : Function.Injective F := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ h
    simp only [F] at h
    have h' : a + b * σ θ = a' + b' * σ θ := by
      have := congrArg σ h
      simpa [map_add, map_mul, ha, hb, ha', hb'] using this
    have hb : b = b' := by
      have : (b - b') * (θ - σ θ) = 0 := by linear_combination h - h'
      rcases mul_eq_zero.1 this with h0 | h0
      · exact sub_eq_zero.1 h0
      · exact absurd h0 hd
    subst hb
    have ha : a = a' := by linear_combination h
    subst ha
    rfl
  have hsurj : Function.Surjective F := by
    intro x
    set b := (x - σ x) / (θ - σ θ) with hb
    have hσb : σ b = b := by
      rw [hb, map_div₀, map_sub, map_sub, hinv, hinv]
      have hd' : σ θ - θ ≠ 0 := sub_ne_zero.2 hθ
      field_simp
      ring
    refine ⟨⟨⟨x - b * θ, ?_⟩, ⟨b, hσb⟩⟩, ?_⟩
    · rw [map_sub, map_mul, hσb]
      have : b * (θ - σ θ) = x - σ x := by rw [hb]; field_simp
      linear_combination this
    · simp [F]
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩), Nat.card_prod, sq]

/-- The norm map `u ↦ u σ(u)` on units. -/
noncomputable def normHom (σ : K ≃+* K) : Kˣ →* Kˣ :=
  MonoidHom.id Kˣ * Units.map (σ : K →* K)

omit [Fintype K] in
theorem normHom_apply (σ : K ≃+* K) (u : Kˣ) : ((normHom σ u : Kˣ) : K) = u * σ u := rfl

/-- **At least `|K₀| + 1` norm-one elements**: the norm map `K^× → K^×` lands in `K₀^×`, so its
kernel has order at least `(|K₀|² - 1)/(|K₀| - 1) = |K₀| + 1`. -/
theorem card_normOne_ge (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K) (hinv : ∀ x, σ (σ x) = x) :
    Nat.card {x : K // σ x = x} + 1 ≤ Nat.card {x : K // x * σ x = 1} := by
  classical
  set q := Nat.card {x : K // σ x = x} with hq
  have hsq := card_fixed_sq σ hσ hinv
  have hmul := Subgroup.card_ker_mul_card_range (normHom σ)
  -- the kernel injects into the norm-one elements
  have hker : Nat.card (normHom σ).ker ≤ Nat.card {x : K // x * σ x = 1} := by
    refine Nat.card_le_card_of_injective (fun u => ⟨((u : Kˣ) : K), ?_⟩) ?_
    · have := u.2
      rw [MonoidHom.mem_ker] at this
      have h := congrArg (fun v : Kˣ => (v : K)) this
      simpa [normHom_apply] using h
    · intro u v h
      apply Subtype.ext
      apply Units.ext
      simpa using congrArg Subtype.val h
  -- the range injects into the nonzero fixed elements
  have hrange : Nat.card (normHom σ).range + 1 ≤ q := by
    have hinj : Function.Injective (fun u : (normHom σ).range =>
        (some ⟨((u : Kˣ) : K), by
          obtain ⟨v, hv⟩ := u.2
          rw [← hv, normHom_apply, map_mul, hinv, mul_comm]⟩ : Option {x : K // σ x = x})) := by
      intro u v h
      simp only [Option.some.injEq, Subtype.mk.injEq] at h
      exact Subtype.ext (Units.ext h)
    have h1 : Nat.card (Option (normHom σ).range) ≤ q := by
      refine Nat.card_le_card_of_injective (fun o => match o with
        | none => ⟨0, by simp⟩
        | some u => ⟨((u : Kˣ) : K), by
            obtain ⟨v, hv⟩ := u.2
            rw [← hv, normHom_apply, map_mul, hinv, mul_comm]⟩) ?_
      rintro (_ | u) (_ | v) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (Units.ne_zero _)
      · exact absurd (congrArg Subtype.val h) (Units.ne_zero _)
      · have := congrArg Subtype.val h
        simp only at this
        rw [Subtype.ext (Units.ext this)]
    have _ := hinj
    rwa [Finite.card_option] at h1
  have hunits : Nat.card Kˣ + 1 = Nat.card K := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units,
      Nat.sub_add_cancel Fintype.card_pos]
  -- arithmetic: `k r = q² - 1`, `r ≤ q - 1` give `k ≥ q + 1`
  set k := Nat.card (normHom σ).ker
  set r := Nat.card (normHom σ).range
  have hq1 : 1 ≤ q := by omega
  have hkr : k * r + 1 = q ^ 2 := by rw [hmul, hunits, hsq]
  have hr0 : 0 < r := Nat.card_pos
  suffices q + 1 ≤ k from le_trans this hker
  by_contra hlt
  push Not at hlt
  have h1 : k * r ≤ q * (q - 1) := by
    calc k * r ≤ q * r := Nat.mul_le_mul_right _ (by omega)
      _ ≤ q * (q - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : q * (q - 1) + q = q ^ 2 := by
    obtain ⟨t, ht⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
    rw [ht, Nat.add_sub_cancel]
    ring
  omega

/-- **A subring with more than `q` elements is everything**, when `q² = |K|`: for `c ∉ S`,
`(a, b) ↦ a + b c` is injective on `S × S` (a finite subring of a field is closed under inverses),
so `|S|² ≤ |K| = q²`. -/
theorem mem_of_card_lt (S : Subring K) (q : ℕ) (hq : q ^ 2 = Nat.card K) (hS : q < Nat.card S)
    (c : K) : c ∈ S := by
  by_contra hc
  have hinv : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, _root_.inv_zero]; exact S.zero_mem
    · have h1 : x * x ^ (Fintype.card K - 2) = 1 := by
        rw [← pow_succ', show Fintype.card K - 2 + 1 = Fintype.card K - 1 by
          have := Fintype.one_lt_card (α := K); omega]
        exact FiniteField.pow_card_sub_one_eq_one x h0
      rw [inv_eq_of_mul_eq_one_right h1]
      exact S.pow_mem hx _
  have hinj : Function.Injective (fun p : S × S => (p.1 : K) + p.2 * c) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ h
    simp only at h
    by_cases hbb : b = b'
    · subst hbb
      have : a = a' := by linear_combination h
      subst this
      rfl
    · exfalso
      apply hc
      have hne : b - b' ≠ 0 := sub_ne_zero.2 hbb
      have : c = (a' - a) * (b - b')⁻¹ := by
        field_simp
        linear_combination h
      rw [this]
      exact S.mul_mem (S.sub_mem ha' ha) (hinv _ (S.sub_mem hb hb'))
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, ← hq] at this
  have : Nat.card S ≤ q := by nlinarith
  omega

end Fixed

/-- **The full scalar field** (`family:su-square`): for `c ∈ K`, `c · 1` lies in the prime-field
enveloping algebra of `U_n(K/K₀)` on `T = V ⊗ V`. The scalars `c` with `c · 1 ∈ Span_{F_2} ρ(U)`
form a subring `S` (`envFp_mul_mem`); `λ I ∈ U` acts by `λ²` when `λ σ(λ) = 1`, and squaring is
injective in characteristic 2, so `|S| ≥ |K₀| + 2 > |K₀|` (`card_normOne_ge`), hence `S = K`
(`mem_of_card_lt`, `card_fixed_sq`). -/
theorem su_scalars {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hV : (ClForm.unitary σ H).Valid) :
    ∀ c : K, c • (1 : Module.End K (Matrix (Fin n) (Fin n) K)) ∈ envFp (sqRep (uG σ H)) := by
  obtain ⟨hσ, hinv, -, -⟩ := hV
  set ρ := sqRep (uG σ H)
  let S : Subring K :=
    { carrier := {c | c • (1 : Module.End K (Matrix (Fin n) (Fin n) K)) ∈ envFp ρ}
      zero_mem' := by simp only [Set.mem_ofPred_eq, zero_smul]; exact AddSubgroup.zero_mem _
      one_mem' := by
        simp only [Set.mem_ofPred_eq, one_smul]
        exact AddSubgroup.subset_closure ⟨1, map_one ρ⟩
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, add_smul] at *
        exact AddSubgroup.add_mem _ ha hb
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        rw [show (-a) • (1 : Module.End K (Matrix (Fin n) (Fin n) K)) = -(a • 1) from
          neg_smul a (1 : Module.End K (Matrix (Fin n) (Fin n) K))]
        exact AddSubgroup.neg_mem _ ha
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *
        have : (a * b) • (1 : Module.End K (Matrix (Fin n) (Fin n) K)) =
            (a • (1 : Module.End K (Matrix (Fin n) (Fin n) K))) * (b • 1) := by
          rw [smul_mul_smul_comm, one_mul, mul_comm]
        rw [this]
        exact envFp_mul_mem ρ ha hb }
  -- norm-one scalars give squares in `S`
  have hsq : ∀ l : K, l * σ l = 1 → l ^ 2 ∈ S := by
    intro l hl
    have hl0 : l ≠ 0 := by rintro rfl; simp at hl
    let g : GL (Fin n) K := ⟨l • 1, l⁻¹ • 1, by
      rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hl0, one_smul], by
      rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hl0, one_smul]⟩
    have hg : g ∈ uG σ H := by
      show ((l • (1 : Matrix (Fin n) (Fin n) K)).map σ)ᵀ * H * (l • 1) = H
      have : (l • (1 : Matrix (Fin n) (Fin n) K)).map σ = σ l • 1 := by
        ext i j
        by_cases h : i = j <;> simp [h]
      rw [this]
      simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul]
      rw [hl, one_smul]
    have hρ : ρ ⟨g, hg⟩ = l ^ 2 • (1 : Module.End K (Matrix (Fin n) (Fin n) K)) := by
      ext X : 1
      show (l • (1 : Matrix (Fin n) (Fin n) K)) * X * (l • (1 : Matrix (Fin n) (Fin n) K))ᵀ =
        l ^ 2 • X
      simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
    show l ^ 2 • (1 : Module.End K (Matrix (Fin n) (Fin n) K)) ∈ envFp ρ
    rw [← hρ]
    exact AddSubgroup.subset_closure ⟨_, rfl⟩
  -- squaring is injective in characteristic 2
  have hsqinj : ∀ a b : K, a ^ 2 = b ^ 2 → a = b := by
    intro a b h
    have : (a + b) ^ 2 = 0 := by
      rw [add_pow_char, h, CharTwo.add_self_eq_zero]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact (CharTwo.add_eq_zero (R := K)).1 this
  -- counting
  have hcard : Nat.card {x : K // σ x = x} < Nat.card S := by
    have h1 := card_normOne_ge σ hσ hinv
    have h2 : Nat.card (Option {x : K // x * σ x = 1}) ≤ Nat.card S := by
      refine Nat.card_le_card_of_injective (fun o => match o with
        | none => ⟨0, S.zero_mem⟩
        | some l => ⟨l.1 ^ 2, hsq l.1 l.2⟩) ?_
      have hne : ∀ l : {x : K // x * σ x = 1}, l.1 ^ 2 ≠ 0 := by
        intro l h0
        have := l.2
        rw [pow_eq_zero_iff (by norm_num)] at h0
        rw [h0] at this
        simp at this
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (hne b)
      · exact absurd (congrArg Subtype.val h) (hne a)
      · have := congrArg Subtype.val h
        simp only at this
        rw [Subtype.ext (hsqinj _ _ this)]
    rw [Finite.card_option] at h2
    omega
  intro c
  exact mem_of_card_lt S _ (card_fixed_sq σ hσ hinv) hcard c

end GroupIso.Classical.P6bC2Sq
