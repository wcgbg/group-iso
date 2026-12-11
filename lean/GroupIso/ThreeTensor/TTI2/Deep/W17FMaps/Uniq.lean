import GroupIso.ThreeTensor.TTI2.Deep.T.T23Defs
import GroupIso.ThreeTensor.FieldGluing

/-!
# Compatible field-value systems and their uniqueness up to a Frobenius power

The uniqueness part of `tensor:compatible-field-quotients` (`tensor:putting-field-values-one-field`: "unique up to a
common `𝔽`-Frobenius automorphism", `tensor:compatible-field-quotients`, proof of `tensor:compatible-field-quotients`) in the form used by
`tensor:ordinary-field-maps` (`tensor:T3-proof`).

Setting: `Fd ≤ Mat_n(F_p)` (the scalar field `𝔽`), operators `O v ∈ Mat_n(F_p)` indexed by the marks
`v` (the operators `O(v)` of Step T2), the algebras `𝓑_S = ⟨𝔽, O(v) : v ∈ S⟩` of triples `S`
(`bAlg`), and a field `K ≤ Mat_L(F_p)`.

* `CompSys Fd O c K ε lam`: a *compatible field-value system*: for every triple `S` with a nonzero
  entry, a ring map `ψ_S : 𝓑_S → K` extending the fixed embedding `ε : 𝔽 → K`, with
  `ψ_S(O(S i)) = lam (S i)`, whose kernel annihilates at least `c` prime-field dimensions. This is
  the field `𝕂` of `tensor:ordinary-field-maps` with the compatible embeddings of the singleton, pair and
  triple field quotients (the compatibility is automatic: `ψ_S` is determined by `ε` and `lam`).
* `ker_eq_of_large`: two field quotients with annihilators of more than half the dimension have the
  same kernel (`tensor:field-quotient-alternative`, `tensor:compatible-field-quotients`).
* `exists_frob_of_ker`: two ring maps to a finite field with the same kernel differ by a power of
  the Frobenius.
* `compSys_unique`: two compatible systems for the same operators differ by one common power of
  the Frobenius on all marks (`tensor:compatible-field-quotients`: the pair discrepancies, the generalised
  Chinese remainder theorem `ThreeTensor.exists_int_crt`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W17FMaps

open Matrix Module

/-! ### The algebras of triples -/

section Alg

variable {p : ℕ} {n : ℕ}

/-- **The algebra `𝓑_S = ⟨𝔽, O(v) : v ∈ S⟩`** of a triple `S` of marks (`tensor:T2`). -/
def bAlg (Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))) {V : Type*}
    (O : V → Matrix (Fin n) (Fin n) (ZMod p)) (S : Fin 3 → V) :
    Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)) :=
  Algebra.adjoin (ZMod p) ((Fd : Set (Matrix (Fin n) (Fin n) (ZMod p))) ∪ Set.range fun i => O (S i))

variable {Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))} {V : Type*}
  {O : V → Matrix (Fin n) (Fin n) (ZMod p)}

theorem fd_le_bAlg (S : Fin 3 → V) : Fd ≤ bAlg Fd O S := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem op_mem_bAlg (S : Fin 3 → V) (i : Fin 3) : O (S i) ∈ bAlg Fd O S :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem bAlg_mono {S S' : Fin 3 → V} (h : ∀ i, ∃ j, S i = S' j) : bAlg Fd O S ≤ bAlg Fd O S' :=
  Algebra.adjoin_mono (Set.union_subset_union_right _ (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := h i
    exact ⟨j, by simp only [hj]⟩))

/-- **A ring map on `𝓑_S` is determined by its values on `𝔽` and on the operators of `S`.** -/
theorem bAlg_ext {S : Fin 3 → V} {R : Type*} [Semiring R] (ψ₁ ψ₂ : bAlg Fd O S →+* R)
    (hF : ∀ x : bAlg Fd O S, (x : Matrix (Fin n) (Fin n) (ZMod p)) ∈ Fd → ψ₁ x = ψ₂ x)
    (hO : ∀ (x : bAlg Fd O S) (i : Fin 3), (x : Matrix (Fin n) (Fin n) (ZMod p)) = O (S i) →
      ψ₁ x = ψ₂ x) : ψ₁ = ψ₂ := by
  refine RingHom.ext fun ⟨x, hx⟩ => ?_
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨i, rfl⟩
    · exact hF _ hy
    · exact hO _ i rfl
  | algebraMap r => exact hF _ (Fd.algebraMap_mem r)
  | add y z hy hz ihy ihz =>
    have e : (⟨y + z, Subalgebra.add_mem _ hy hz⟩ : bAlg Fd O S) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
    rw [e, map_add, map_add, ihy, ihz]
  | mul y z hy hz ihy ihz =>
    have e : (⟨y * z, Subalgebra.mul_mem _ hy hz⟩ : bAlg Fd O S) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
    rw [e, map_mul, map_mul, ihy, ihz]

end Alg

/-! ### Compatible systems -/

variable {p : ℕ} {n L : ℕ}

/-- **A compatible field-value system** (`tensor:ordinary-field-maps` with `tensor:compatible-field-quotients`): for every triple `S` of marks with a nonzero entry, a ring map `ψ_S : 𝓑_S → K`
extending `ε : 𝔽 → K`, with `ψ_S(O(S i)) = lam (S i)` for each entry, whose kernel annihilates at
least `c` prime-field dimensions (the field quotient of `𝓑_S` with the large annihilator, embedded
in `K`). -/
def CompSys [Fact p.Prime] (Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))) {V : Type*} [Zero V]
    (O : V → Matrix (Fin n) (Fin n) (ZMod p)) (c : ℕ)
    (K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))) (ε : Fd →+* K)
    (lam : V → Matrix (Fin L) (Fin L) (ZMod p)) : Prop :=
  ∀ S : Fin 3 → V, (∃ i, S i ≠ 0) → ∃ ψ : bAlg Fd O S →+* K,
    (∀ (x : bAlg Fd O S) (hx : (x : Matrix (Fin n) (Fin n) (ZMod p)) ∈ Fd), ψ x = ε ⟨x, hx⟩) ∧
    (∀ (x : bAlg Fd O S) (i : Fin 3), (x : Matrix (Fin n) (Fin n) (ZMod p)) = O (S i) →
      ((ψ x : K) : Matrix (Fin L) (Fin L) (ZMod p)) = lam (S i)) ∧
    c ≤ finrank (ZMod p) (W14T23.annKer (bAlg Fd O S) ψ)

/-! ### Kernels of field quotients with large annihilators -/

section Ker

variable [Fact p.Prime]

/-- Two subspaces of more than half the dimension meet nontrivially. -/
theorem exists_ne_zero_mem_both (U U' : Submodule (ZMod p) (Fin n → ZMod p))
    (h : n < finrank (ZMod p) U + finrank (ZMod p) U') : ∃ v, v ∈ U ∧ v ∈ U' ∧ v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hbot : U ⊓ U' = ⊥ := eq_bot_iff.2 fun v hv =>
    (Submodule.mem_bot _).2 (hcon v (Submodule.mem_inf.1 hv).1 (Submodule.mem_inf.1 hv).2)
  have := Submodule.finrank_sup_add_finrank_inf_eq U U'
  rw [hbot, finrank_bot, add_zero] at this
  have hle := Submodule.finrank_le (U ⊔ U')
  rw [Module.finrank_fin_fun] at hle
  omega

/-- In a finite field, a nonzero value `ψ b` has an inverse `ψ (b^(q-2))` in the image. -/
theorem exists_inv_image {B : Type*} [Ring B] {K' : Type*} [Field K'] [Finite K'] (ψ : B →+* K')
    (b : B) (hb : ψ b ≠ 0) : ∃ y : B, ψ (y * b) = 1 := by
  have := Fintype.ofFinite K'
  refine ⟨b ^ (Fintype.card K' - 2), ?_⟩
  have h2 : 2 ≤ Fintype.card K' := Fintype.one_lt_card
  rw [map_mul, map_pow, ← pow_succ, show Fintype.card K' - 2 + 1 = Fintype.card K' - 1 by omega]
  exact FiniteField.pow_card_sub_one_eq_one _ hb

/-- **Two field quotients with annihilators of more than half the dimension have the same
kernel** (`tensor:field-quotient-alternative`, `tensor:compatible-field-quotients`): the annihilators meet in a nonzero vector, on which
a nonzero field value acts invertibly. -/
theorem ker_eq_of_large {B : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
    {K₁ K₂ : Type*} [Field K₁] [Field K₂] [Finite K₂] (ψ : B →+* K₁) (ψ' : B →+* K₂) {c : ℕ}
    (hc : n < 2 * c) (h1 : c ≤ finrank (ZMod p) (W14T23.annKer B ψ))
    (h2 : c ≤ finrank (ZMod p) (W14T23.annKer B ψ')) (b : B) (hb : ψ b = 0) : ψ' b = 0 := by
  by_contra hne
  obtain ⟨v, hv1, hv2, hv0⟩ := exists_ne_zero_mem_both _ _ (by omega : n <
    finrank (ZMod p) (W14T23.annKer B ψ) + finrank (ZMod p) (W14T23.annKer B ψ'))
  have hbv : (b : Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ v = 0 := hv1 b hb
  obtain ⟨y, hy⟩ := exists_inv_image ψ' b hne
  have h1y : ψ' (1 - y * b) = 0 := by rw [map_sub, map_one, hy, sub_self]
  have := hv2 _ h1y
  simp only [Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul, sub_mulVec, one_mulVec,
    ← mulVec_mulVec, hbv, mulVec_zero, sub_zero] at this
  exact hv0 this

end Ker

/-! ### Ring maps with the same kernel differ by a Frobenius power -/

section Frob

variable [Fact p.Prime]

/-- The Frobenius `x ↦ x^p` of a finite field of characteristic `p`. -/
noncomputable abbrev frobK (K' : Type*) [Field K'] [Finite K'] [Algebra (ZMod p) K'] :
    K' ≃ₐ[ZMod p] K' :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K'

/-- **Two ring maps to a finite field with the same kernel differ by a power of the Frobenius.** -/
theorem exists_frob_of_ker {B : Type*} [Ring B] {K' : Type*} [Field K'] [Finite K']
    [Algebra (ZMod p) K'] (ψ ψ' : B →+* K') (hker : ∀ b, ψ b = 0 → ψ' b = 0) :
    ∃ a : ℕ, ∀ b, ψ' b = (frobK (p := p) K' ^ a) (ψ b) := by
  classical
  let R := ψ.range
  have hs : Function.Surjective ψ.rangeRestrict := RingHom.rangeRestrict_surjective ψ
  let g : R →+* K' := ψ.rangeRestrict.liftOfSurjective hs ⟨ψ', fun b hb => by
    rw [RingHom.mem_ker] at hb ⊢
    exact hker b (by simpa using congrArg Subtype.val hb)⟩
  have hg : ∀ b, g (ψ.rangeRestrict b) = ψ' b := fun b =>
    RingHom.liftOfSurjective_comp_apply ψ.rangeRestrict hs _ b
  have : Finite R := Subtype.finite
  let _ : Field R := (Finite.isField_of_domain R).toField
  have hchar : CharP K' p := charP_of_injective_algebraMap (algebraMap (ZMod p) K').injective p
  have hcharR : CharP R p := by
    refine ⟨fun k => ?_⟩
    rw [← (CharP.cast_eq_zero_iff K' p k)]
    constructor
    · intro h; simpa using congrArg Subtype.val h
    · intro h; exact Subtype.ext (by simpa using h)
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  obtain ⟨a, ha⟩ := ThreeTensor.exists_frobenius_pow_comp p R.subtype g
  refine ⟨a, fun b => ?_⟩
  rw [← hg b, ha]
  rfl

end Frob

/-! ### Uniqueness of compatible systems -/

section Uniq

/-- Every additive subgroup of `ℤ` is `m ℤ`. -/
theorem exists_nat_of_addSubgroup (H : AddSubgroup ℤ) : ∃ m : ℕ, ∀ a, a ∈ H ↔ (m : ℤ) ∣ a := by
  obtain ⟨⟨g, hg⟩, hgen⟩ := (AddSubgroup.isAddCyclic H).exists_generator
  refine ⟨g.natAbs, fun a => ?_⟩
  rw [Int.natCast_natAbs, abs_dvd]
  constructor
  · intro ha
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen ⟨a, ha⟩)
    have := congrArg Subtype.val hk
    simp only [AddSubgroup.coe_zsmul] at this
    exact ⟨k, by rw [← this, smul_eq_mul, mul_comm]⟩
  · rintro ⟨k, rfl⟩
    have := H.zsmul_mem hg k
    rwa [smul_eq_mul, mul_comm] at this

/-- The integers `a` with `τ^a` fixing every element of `X`. -/
def fixZ {G α : Type*} [Group G] [MulAction G α] (τ : G) (X : Set α) : AddSubgroup ℤ where
  carrier := {a | ∀ x ∈ X, (τ ^ a) • x = x}
  add_mem' := fun {a b} ha hb x hx => by
    simp only [Set.mem_ofPred_eq] at *
    rw [_root_.zpow_add, mul_smul, hb x hx, ha x hx]
  zero_mem' := fun x _ => by simp
  neg_mem' := fun {a} ha x hx => by
    simp only [Set.mem_ofPred_eq] at *
    rw [_root_.zpow_neg, inv_smul_eq_iff, ha x hx]

theorem sub_mem_fixZ {G α : Type*} [Group G] [MulAction G α] (τ : G) (X : Set α) (a b : ℤ)
    (h : ∀ x ∈ X, (τ ^ a) • x = (τ ^ b) • x) : a - b ∈ fixZ τ X := fun x hx => by
  rw [sub_eq_neg_add, _root_.zpow_add, mul_smul, h x hx, _root_.zpow_neg, inv_smul_smul]

theorem smul_eq_of_mem_fixZ {G α : Type*} [Group G] [MulAction G α] (τ : G) (X : Set α) (a b : ℤ)
    (h : a - b ∈ fixZ τ X) (x : α) (hx : x ∈ X) : (τ ^ a) • x = (τ ^ b) • x := by
  rw [show a = b + (a - b) by ring, _root_.zpow_add, mul_smul, h x hx]

/-- The triple `(v, 0, 0)`. -/
def s1 {V : Type*} [Zero V] (v : V) : Fin 3 → V := ![v, 0, 0]

/-- The triple `(u, v, 0)`. -/
def s2 {V : Type*} [Zero V] (u v : V) : Fin 3 → V := ![u, v, 0]

theorem s1_ne {V : Type*} [Zero V] {v : V} (hv : v ≠ 0) : ∃ i, s1 v i ≠ 0 := ⟨0, hv⟩

theorem s2_ne {V : Type*} [Zero V] {u : V} (v : V) (hu : u ≠ 0) : ∃ i, s2 u v i ≠ 0 := ⟨0, hu⟩

theorem s1_sub_left {V : Type*} [Zero V] (u v : V) : ∀ i, ∃ j, s1 u i = s2 u v j := by
  intro i; fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨2, rfl⟩

theorem s1_sub_right {V : Type*} [Zero V] (u v : V) : ∀ i, ∃ j, s1 v i = s2 u v j := by
  intro i; fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨2, rfl⟩

variable [Fact p.Prime] {Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))} {V : Type*}
  [Zero V] {O : V → Matrix (Fin n) (Fin n) (ZMod p)} {c : ℕ}
  {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))}

omit [Zero V] in
/-- In a compatible system, the map of a larger triple restricts to the map of a smaller one. -/
theorem restrict_eq {ε : Fd →+* K} {lam : V → Matrix (Fin L) (Fin L) (ZMod p)} {S S' : Fin 3 → V}
    (hSS : ∀ i, ∃ j, S i = S' j) (ψ : bAlg Fd O S →+* K) (ψ' : bAlg Fd O S' →+* K)
    (hF : ∀ (x : bAlg Fd O S) (hx : (x : Matrix (Fin n) (Fin n) (ZMod p)) ∈ Fd), ψ x = ε ⟨x, hx⟩)
    (hO : ∀ (x : bAlg Fd O S) (i : Fin 3), (x : Matrix (Fin n) (Fin n) (ZMod p)) = O (S i) →
      ((ψ x : K) : Matrix (Fin L) (Fin L) (ZMod p)) = lam (S i))
    (hF' : ∀ (x : bAlg Fd O S') (hx : (x : Matrix (Fin n) (Fin n) (ZMod p)) ∈ Fd), ψ' x = ε ⟨x, hx⟩)
    (hO' : ∀ (x : bAlg Fd O S') (i : Fin 3), (x : Matrix (Fin n) (Fin n) (ZMod p)) = O (S' i) →
      ((ψ' x : K) : Matrix (Fin L) (Fin L) (ZMod p)) = lam (S' i)) :
    ψ'.comp (Subalgebra.inclusion (bAlg_mono hSS)).toRingHom = ψ := by
  refine bAlg_ext _ _ (fun x hx => ?_) fun x i hx => ?_
  · rw [hF x hx, RingHom.comp_apply]
    exact hF' _ hx
  · obtain ⟨j, hj⟩ := hSS i
    apply Subtype.ext
    rw [hO x i hx, RingHom.comp_apply, hO' _ j (by rw [← hj]; exact hx), hj]

/-- **Two compatible systems differ by one common Frobenius power** (`tensor:compatible-field-quotients`):
if `n < 2c`, then for two compatible field-value systems `lam`, `lam'` for the same operators (with
any embeddings of `𝔽`), there is `j < L²` with `lam' v = (lam v)^(p^j)` for every nonzero mark `v`.

Proof: for each triple the two field quotients have the same kernel (`ker_eq_of_large`), so the
maps differ by a Frobenius power `a_S` (`exists_frob_of_ker`); restricting the pair maps to the
singleton algebras makes `a_u ≡ a_v` modulo the `gcd` of the degrees of the singleton fields, and
the generalised Chinese remainder theorem gives one common exponent. -/
theorem compSys_unique [Fintype V] [DecidableEq V] (hc : n < 2 * c) (hK : IsField K)
    {ε ε' : Fd →+* K} {lam lam' : V → Matrix (Fin L) (Fin L) (ZMod p)}
    (h : CompSys Fd O c K ε lam) (h' : CompSys Fd O c K ε' lam') :
    ∃ j < L * L, ∀ v, v ≠ 0 → lam' v = lam v ^ (p ^ j) := by
  classical
  let _ : Field K := hK.toField
  have : Finite K := Subtype.finite
  choose ψ hF hO hcd using h
  choose ψ' hF' hO' hcd' using h'
  set τ := frobK (p := p) K with hτ
  -- the Frobenius exponent of each triple
  have hexp : ∀ S (hS : ∃ i, S i ≠ 0), ∃ a : ℕ, ∀ b, ψ' S hS b = (τ ^ a) (ψ S hS b) := by
    intro S hS
    exact exists_frob_of_ker (ψ S hS) (ψ' S hS)
      (ker_eq_of_large (ψ S hS) (ψ' S hS) hc (hcd S hS) (hcd' S hS))
  -- the moduli of the singleton fields
  have hmod : ∀ X : Set K, ∃ m : ℕ, ∀ a, a ∈ fixZ τ X ↔ (m : ℤ) ∣ a := fun X =>
    exists_nat_of_addSubgroup _
  let X : V → Set K := fun v => if hv : v ≠ 0 then Set.range (ψ (s1 v) (s1_ne hv)) else ∅
  choose m hm using fun v => hmod (X v)
  let a1 : V → ℕ := fun v => if hv : v ≠ 0 then (hexp (s1 v) (s1_ne hv)).choose else 0
  have ha1 : ∀ v (hv : v ≠ 0) b, ψ' (s1 v) (s1_ne hv) b = (τ ^ a1 v) (ψ (s1 v) (s1_ne hv) b) := by
    intro v hv b
    simp only [a1, dite_eq_left hv]
    exact (hexp (s1 v) (s1_ne hv)).choose_spec b
  -- compatibility of the singleton exponents through the pair maps
  have hpair : ∀ u (hu : u ≠ 0) v (hv : v ≠ 0) (a : ℕ),
      (∀ b, ψ' (s2 u v) (s2_ne v hu) b = (τ ^ a) (ψ (s2 u v) (s2_ne v hu) b)) →
      ((a : ℤ) - a1 u ∈ fixZ τ (X u)) ∧ ((a : ℤ) - a1 v ∈ fixZ τ (X v)) := by
    intro u hu v hv a ha
    have hr := restrict_eq (s1_sub_left u v) _ _ (hF _ (s1_ne hu)) (hO _ (s1_ne hu))
      (hF _ (s2_ne v hu)) (hO _ (s2_ne v hu))
    have hr' := restrict_eq (s1_sub_left u v) _ _ (hF' _ (s1_ne hu)) (hO' _ (s1_ne hu))
      (hF' _ (s2_ne v hu)) (hO' _ (s2_ne v hu))
    have hrv := restrict_eq (s1_sub_right u v) _ _ (hF _ (s1_ne hv)) (hO _ (s1_ne hv))
      (hF _ (s2_ne v hu)) (hO _ (s2_ne v hu))
    have hrv' := restrict_eq (s1_sub_right u v) _ _ (hF' _ (s1_ne hv)) (hO' _ (s1_ne hv))
      (hF' _ (s2_ne v hu)) (hO' _ (s2_ne v hu))
    constructor
    · refine sub_mem_fixZ τ _ _ _ fun x hx => ?_
      simp only [X, dite_eq_left hu] at hx
      obtain ⟨b, rfl⟩ := hx
      rw [zpow_natCast, zpow_natCast, AlgEquiv.smul_def, AlgEquiv.smul_def, ← ha1 u hu b,
        ← hr, ← hr', RingHom.comp_apply, RingHom.comp_apply, ha]
    · refine sub_mem_fixZ τ _ _ _ fun x hx => ?_
      simp only [X, dite_eq_left hv] at hx
      obtain ⟨b, rfl⟩ := hx
      rw [zpow_natCast, zpow_natCast, AlgEquiv.smul_def, AlgEquiv.smul_def, ← ha1 v hv b,
        ← hrv, ← hrv', RingHom.comp_apply, RingHom.comp_apply, ha]
  -- the common exponent
  obtain ⟨c0, hc0⟩ := ThreeTensor.exists_int_crt (Finset.univ.filter fun v : V => v ≠ 0) m
    (fun v => (a1 v : ℤ)) (by
      intro u hu v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      obtain ⟨a, ha⟩ := hexp (s2 u v) (s2_ne v hu)
      obtain ⟨h1, h2⟩ := hpair u hu v hv a ha
      have d1 := ((hm u _).1 h1)
      have d2 := ((hm v _).1 h2)
      have := dvd_sub ((Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right (m u) (m v))).trans d2)
        ((Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left (m u) (m v))).trans d1)
      have e : (a : ℤ) - a1 v - (a - a1 u) = a1 u - a1 v := by ring
      rw [e] at this
      simpa using this)
  -- reduce the exponent modulo the order of the Frobenius
  set N := orderOf τ with hN
  have hNpos : 0 < N := by
    rw [hN, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]; exact Module.finrank_pos
  have hNle : N ≤ L * L := by
    rw [hN, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
      ← Subalgebra.finrank_toSubmodule]
    exact (Submodule.finrank_le _).trans (by rw [Module.finrank_matrix]; simp)
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hNp : (0 : ℤ) < N := by exact_mod_cast hNpos
  refine ⟨(c0 % N).toNat, lt_of_lt_of_le ?_ hNle, fun v hv => ?_⟩
  · have h0 := Int.emod_nonneg c0 hN'
    have h1 := Int.emod_lt_of_pos c0 hNp
    omega
  have hτc : τ ^ c0 = τ ^ (c0 % N).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg c0 hN'),
      hN, zpow_mod_orderOf]
  have hvm : v ∈ Finset.univ.filter fun v : V => v ≠ 0 := by simp [hv]
  have hfix : c0 - a1 v ∈ fixZ τ (X v) := (hm v _).2 (hc0 v hvm)
  have hx : ψ (s1 v) (s1_ne hv) ⟨O v, op_mem_bAlg (s1 v) 0⟩ ∈ X v := by
    simp only [X, dite_eq_left hv]; exact ⟨_, rfl⟩
  have key := smul_eq_of_mem_fixZ τ _ _ _ hfix _ hx
  rw [zpow_natCast, AlgEquiv.smul_def, AlgEquiv.smul_def, ← ha1 v hv, hτc] at key
  have e1 : ((ψ' (s1 v) (s1_ne hv) ⟨O v, op_mem_bAlg (s1 v) 0⟩ : K) :
      Matrix (Fin L) (Fin L) (ZMod p)) = lam' v :=
    hO' (s1 v) (s1_ne hv) ⟨O v, op_mem_bAlg (s1 v) 0⟩ 0 rfl
  have e2 : ((ψ (s1 v) (s1_ne hv) ⟨O v, op_mem_bAlg (s1 v) 0⟩ : K) :
      Matrix (Fin L) (Fin L) (ZMod p)) = lam v :=
    hO (s1 v) (s1_ne hv) ⟨O v, op_mem_bAlg (s1 v) 0⟩ 0 rfl
  rw [← e1, ← key, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ZMod.card, Subalgebra.coe_pow, e2]

end Uniq

end GroupIso.W17FMaps
