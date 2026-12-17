import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Exist

/-!
# The greedy choice of the field values is a Frobenius twist of a compatible system

The Frobenius corrections of `tensor:compatible-field-quotients`, in the
form used by the list algorithm `W18FMaps.greedy`: values `xᵢ ∈ 𝕂` on the unit vectors `eᵢ` of `A₁`
such that every singleton quotient of `eᵢ` and every pair quotient of `(eₖ, eᵢ)` has an embedding
into `𝕂` extending `ε : 𝔽 → 𝕂` with these values are the values `τ^t(λ(eᵢ))` of a compatible
system `λ` twisted by one common power `τ^t` of the Frobenius fixing `ε(𝔽)`.

* `greedy_crt`: the exponents of the singleton embeddings agree modulo the `gcd`s of the periods
  (through the pair embeddings) and are divisible by the period of `ε(𝔽)`; the generalised Chinese
  remainder theorem (`ThreeTensor.exists_int_crt`) gives the common exponent.
* `sys_twist`: a compatible system twisted by a Frobenius power fixing `ε(𝔽)` is a compatible
  system.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Matrix Module GroupIso.W17FMaps
open GroupIso.W14T23 (annKer)

section Greedy

variable {p : ℕ} [Fact p.Prime] {n d0 : ℕ}
  {Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
  {O : (Fin d0 → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p)} {c : ℕ}
  {K : Type} [Field K] [Finite K] [Algebra (ZMod p) K]

/-- The unit vector `eᵢ` of `A₁ = F_p^{d₀}`. -/
abbrev eU (i : Fin d0) : Fin d0 → ZMod p := Pi.single i 1

theorem eU_ne_zero (i : Fin d0) : (eU i : Fin d0 → ZMod p) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

/-- A ring map on `𝓑_S` that extends `ε` and whose kernel annihilates at least `c` dimensions. -/
def Good (Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)))
    (O : (Fin d0 → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p)) (c : ℕ) (ε : Fd →+* K)
    (S : Fin 3 → Fin d0 → ZMod p) (ψ : bAlg Fd O S →+* K) : Prop :=
  (∀ (x : bAlg Fd O S) (hx : (x : Matrix (Fin n) (Fin n) (ZMod p)) ∈ Fd), ψ x = ε ⟨x, hx⟩) ∧
    c ≤ finrank (ZMod p) (annKer (bAlg Fd O S) ψ)

/-- A global compatible system with values in `K` over `ε`. -/
def GSys (Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)))
    (O : (Fin d0 → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p)) (c : ℕ) (ε : Fd →+* K)
    (lam : (Fin d0 → ZMod p) → K) : Prop :=
  ∀ S : Fin 3 → Fin d0 → ZMod p, (∃ i, S i ≠ 0) → ∃ ψ : bAlg Fd O S →+* K, Good Fd O c ε S ψ ∧
    ∀ (x : bAlg Fd O S) (i : Fin 3), (x : Matrix (Fin n) (Fin n) (ZMod p)) = O (S i) →
      ψ x = lam (S i)

/-- **A compatible system twisted by a Frobenius power fixing `ε(𝔽)` is a compatible system.** -/
theorem sys_twist {ε : Fd →+* K} {lam : (Fin d0 → ZMod p) → K} (h : GSys Fd O c ε lam) (t : ℕ)
    (hfix : ∀ x, (frobK (p := p) K ^ t) (ε x) = ε x) :
    GSys Fd O c ε fun v => (frobK (p := p) K ^ t) (lam v) := by
  intro S hS
  obtain ⟨ψ, ⟨hF, hA⟩, hO⟩ := h S hS
  refine ⟨(frobK (p := p) K ^ t).toRingEquiv.toRingHom.comp ψ, ⟨fun x hx => ?_, ?_⟩,
    fun x i hx => ?_⟩
  · show (frobK (p := p) K ^ t) (ψ x) = ε ⟨x, hx⟩
    rw [hF x hx, hfix]
  · rw [annKer_comp_inj _ _ (frobK (p := p) K ^ t).injective]; exact hA
  · show (frobK (p := p) K ^ t) (ψ x) = _
    rw [hO x i hx]

/-- **The greedy values are a Frobenius twist of the system** (`tensor:compatible-field-quotients`): if each
`xᵢ`, `i < m`, is the value at `O(eᵢ)` of a good ring map on the singleton algebra of `eᵢ`, and for
`k < i < m` some good ring map on the pair algebra of `(eₖ, eᵢ)` takes the values `xₖ`, `xᵢ`, then
`xᵢ = τ^t(λ(eᵢ))` for one power `τ^t` of the Frobenius fixing `ε(𝔽)`. -/
theorem greedy_crt (hc : n < 2 * c) {ε : Fd →+* K} {lam : (Fin d0 → ZMod p) → K}
    (h : GSys Fd O c ε lam) (xs : Fin d0 → K) (m : ℕ)
    (h0 : ∀ i : Fin d0, (i : ℕ) < m → ∃ ψ : bAlg Fd O (s1 (eU i)) →+* K,
      Good Fd O c ε _ ψ ∧ ψ ⟨O (eU i), op_mem_bAlg (O := O) (s1 (eU i)) 0⟩ = xs i)
    (hpair : ∀ k i : Fin d0, (k : ℕ) < i → (i : ℕ) < m →
      ∃ ψ : bAlg Fd O (s2 (eU k) (eU i)) →+* K, Good Fd O c ε _ ψ ∧
        ψ ⟨O (eU k), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 0⟩ = xs k ∧
        ψ ⟨O (eU i), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 1⟩ = xs i) :
    ∃ t : ℕ, (∀ i : Fin d0, (i : ℕ) < m → xs i = (frobK (p := p) K ^ t) (lam (eU i))) ∧
      ∀ x, (frobK (p := p) K ^ t) (ε x) = ε x := by
  classical
  set τ := frobK (p := p) K with hτ
  -- a good ring map is a Frobenius twist of the system's map
  have htw : ∀ S (hS : ∃ i, S i ≠ 0) (ψ : bAlg Fd O S →+* K), Good Fd O c ε S ψ →
      ∃ a : ℕ, (∀ x, (τ ^ a) (ε x) = ε x) ∧
        ∀ (x : bAlg Fd O S) (i : Fin 3), (x : Matrix (Fin n) (Fin n) (ZMod p)) = O (S i) →
          ψ x = (τ ^ a) (lam (S i)) := by
    intro S hS ψ ⟨hF, hA⟩
    obtain ⟨ψ1, ⟨hF1, hA1⟩, hO1⟩ := h S hS
    obtain ⟨a, ha⟩ := exists_frob_of_ker (p := p) ψ1 ψ (ker_eq_of_large ψ1 ψ hc hA1 hA)
    refine ⟨a, fun x => ?_, fun x i hx => ?_⟩
    · have hx : ((⟨x, fd_le_bAlg S x.2⟩ : bAlg Fd O S) : Matrix (Fin n) (Fin n) (ZMod p)) ∈ Fd :=
        x.2
      have e1 := hF ⟨x, fd_le_bAlg S x.2⟩ hx
      have e2 := hF1 ⟨x, fd_le_bAlg S x.2⟩ hx
      rw [ha, e2] at e1
      exact e1
    · rw [ha, hO1 x i hx]
  -- the singleton exponents
  have hsing : ∀ i : Fin d0, (i : ℕ) < m → ∃ a : ℕ, (∀ x, (τ ^ a) (ε x) = ε x) ∧
      xs i = (τ ^ a) (lam (eU i)) := by
    intro i hi
    obtain ⟨ψ, hg, hv⟩ := h0 i hi
    obtain ⟨a, hfa, ha⟩ := htw _ ⟨0, eU_ne_zero i⟩ ψ hg
    have ha0 : ψ ⟨O (eU i), op_mem_bAlg (O := O) (s1 (eU i)) 0⟩ = (τ ^ a) (lam (eU i)) :=
      ha _ 0 rfl
    exact ⟨a, hfa, by rw [← hv, ha0]⟩
  choose! a hfa ha using hsing
  -- the moduli
  have hmod : ∀ X : Set K, ∃ M : ℕ, ∀ z, z ∈ fixZ τ X ↔ (M : ℤ) ∣ z := fun X =>
    exists_nat_of_addSubgroup _
  obtain ⟨Mε, hMε⟩ := hmod (Set.range ε)
  choose M hM using fun i : Fin d0 => hmod {lam (eU i)}
  have hfixε : ∀ b : ℕ, (∀ x, (τ ^ b) (ε x) = ε x) → (b : ℤ) ∈ fixZ τ (Set.range ε) := by
    intro b hb y hy
    obtain ⟨x, rfl⟩ := hy
    rw [zpow_natCast, AlgEquiv.smul_def, hb]
  let Mo : Option (Fin d0) → ℕ := fun o => o.elim Mε M
  let bo : Option (Fin d0) → ℤ := fun o => o.elim 0 fun i => (a i : ℤ)
  let Sset : Finset (Option (Fin d0)) :=
    insert none ((Finset.univ.filter fun i : Fin d0 => (i : ℕ) < m).map Function.Embedding.some)
  -- compatibility of a pair of marks
  have hpk : ∀ k i : Fin d0, (k : ℕ) < i → (i : ℕ) < m →
      ((M k).gcd (M i) : ℤ) ∣ (a k : ℤ) - a i := by
    intro k i hki him
    obtain ⟨ψ, hg, hvk, hvi⟩ := hpair k i hki him
    obtain ⟨b, -, hb⟩ := htw _ ⟨0, eU_ne_zero k⟩ ψ hg
    have hb0 : ψ ⟨O (eU k), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 0⟩ =
        (τ ^ b) (lam (eU k)) := hb _ 0 rfl
    have hb1 : ψ ⟨O (eU i), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 1⟩ =
        (τ ^ b) (lam (eU i)) := hb _ 1 rfl
    have e1 : (τ ^ b) (lam (eU k)) = (τ ^ a k) (lam (eU k)) := by
      rw [← hb0, hvk, ha k (by omega)]
    have e2 : (τ ^ b) (lam (eU i)) = (τ ^ a i) (lam (eU i)) := by
      rw [← hb1, hvi, ha i him]
    have d1 := (hM k _).1 (sub_mem_fixZ τ {lam (eU k)} b (a k) fun x hx => by
      rw [Set.mem_singleton_iff.1 hx, zpow_natCast, zpow_natCast, AlgEquiv.smul_def,
        AlgEquiv.smul_def, e1])
    have d2 := (hM i _).1 (sub_mem_fixZ τ {lam (eU i)} b (a i) fun x hx => by
      rw [Set.mem_singleton_iff.1 hx, zpow_natCast, zpow_natCast, AlgEquiv.smul_def,
        AlgEquiv.smul_def, e2])
    have := dvd_sub ((Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right (M k) (M i))).trans d2)
      ((Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left (M k) (M i))).trans d1)
    have e : (b : ℤ) - a i - (b - a k) = a k - a i := by ring
    rw [e] at this
    exact this
  obtain ⟨c0, hc0⟩ := ThreeTensor.exists_int_crt Sset Mo bo (by
    intro o ho o' ho'
    simp only [Sset, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.some_apply] at ho ho'
    rcases ho with rfl | ⟨k, hk, rfl⟩ <;> rcases ho' with rfl | ⟨i, hi, rfl⟩
    · simp
    · have := (hMε _).1 (hfixε _ (hfa i hi))
      simp only [Mo, bo, Option.elim]
      exact (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)).trans (by simpa using this)
    · have := (hMε _).1 (hfixε _ (hfa k hk))
      simp only [Mo, bo, Option.elim]
      exact (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)).trans (by simpa using this)
    · simp only [Mo, bo, Option.elim]
      rcases lt_trichotomy (k : ℕ) i with hlt | heq | hgt
      · exact hpk k i hlt hi
      · rw [Fin.ext heq]; simp
      · have := hpk i k hgt hk
        rw [Nat.gcd_comm]
        have e : (a k : ℤ) - a i = -((a i : ℤ) - a k) := by ring
        rw [e]
        exact this.neg_right)
  -- reduce the exponent modulo the order of the Frobenius
  set N := orderOf τ with hN
  have hNpos : 0 < N := by
    rw [hN, hτ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    have : Module.Finite (ZMod p) K := Module.Finite.of_finite
    exact Module.finrank_pos
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hτc : τ ^ c0 = τ ^ (c0 % N).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg c0 hN'), hN, zpow_mod_orderOf]
  have hnone : none ∈ Sset := Finset.mem_insert_self _ _
  have hsome : ∀ i : Fin d0, (i : ℕ) < m → some i ∈ Sset := fun i hi =>
    Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨i, by simp [hi], rfl⟩)
  refine ⟨(c0 % N).toNat, fun i hi => ?_, fun x => ?_⟩
  · have hfix : c0 - a i ∈ fixZ τ {lam (eU i)} := (hM i _).2 (by simpa [Mo, bo] using hc0 _ (hsome i hi))
    have key := smul_eq_of_mem_fixZ τ _ _ _ hfix _ (Set.mem_singleton _)
    rw [zpow_natCast, AlgEquiv.smul_def, AlgEquiv.smul_def, hτc] at key
    rw [ha i hi, ← key]
  · have hfix : c0 ∈ fixZ τ (Set.range ε) := (hMε _).2 (by simpa [Mo, bo] using hc0 _ hnone)
    have key := hfix (ε x) ⟨x, rfl⟩
    rw [AlgEquiv.smul_def, hτc] at key
    exact key

end Greedy

end GroupIso.W18FMaps
