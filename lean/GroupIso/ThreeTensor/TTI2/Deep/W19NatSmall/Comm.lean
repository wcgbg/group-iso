import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.TupAlg

/-!
# The stabilizer of the observations commutes with the tuple algebra

The step of the proof of `tensor:g7-centralizer-progress` (proof of `tensor:g7-centralizer-progress`)
that produces the subgroup `H_1`:

> On `H_0` the defining fields, forms, and projections are also fixed. An ordinary observation is
> then fixed as an operator. A projected observation has equations
> `h D_{j,v} h^{-1} = D_{j,v} + λ_{j,v}(h) P_v`, `λ_{j,v}(h) ∈ 𝕂`. Here both `𝕂` and `P_v` are
> fixed, so the simultaneous map `λ` to the additive group of these scalar coordinates is a
> homomorphism. Its kernel `H_1 ≤ H_0` centralizes every generator of `B`. (`tensor:g7-centralizer-progress`)

in the abstract setting of `TTI2/Deep/W17Bal/Math.lean` (`D` normal, the paired arguments `A`, `B`
irreducible under `D`, a nonzero invariant pairing `N₀`, `𝕂 = End_D(V_A)`), for a subgroup `K_h`
fixing the contractions `T(ξ_k)` of three marks modulo the invariant pairings `𝕂 N₀`
(`W18Bal.FixB`). Instead of the kernel of the multiplicity-bound homomorphism `β`, the proof uses
the derived series of `K_h`, which also lies in the old classical product modulo `p`-groups:

* `comm_conj`: `[G, G]` centralizes `𝕂` (`G` acts on the finite field `𝕂` through its Galois
  group, which is cyclic);
* `comm_le_stN`: the second derived subgroup fixes `N₀` (the multiplier `κ_h` of
  `A(h) N₀ B(h)ᵀ = κ_h N₀` is a homomorphism to `𝕂^×` on `[G, G]`);
* `comm_le_centOp`: the third derived subgroup of `K_h` centralizes the operators `M_k` with
  `M_k N₀ = T(ξ_k)` (the shift `λ_k(h)` of `A(h) M_k A(h)^{-1} = M_k + λ_k(h)` is additive);
* `derived_comm_tAlg`: hence it centralizes the tuple algebra `⟨𝕂, M_k⟩` (`W17Bal.tAlg`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W19NatSmall

open Matrix Module GroupIso.W17Bal GroupIso.W16Jz

section Comm

variable {K : Type} [Field K] {G : Type*} [Group G] {m a b : ℕ} (D : Subgroup G)
  (A : G →* Matrix (Fin a) (Fin a) K) (B : G →* Matrix (Fin b) (Fin b) K)
  (N₀ : Matrix (Fin a) (Fin b) K)

/-- The elements whose action commutes with `𝕂 = End_D(V_A)`. -/
def centK : Subgroup G where
  carrier := {h | ∀ μ ∈ commSub D A, A h * μ = μ * A h}
  mul_mem' := fun {x y} hx hy μ hμ => by
    rw [map_mul, Matrix.mul_assoc, hy μ hμ, ← Matrix.mul_assoc, hx μ hμ, Matrix.mul_assoc]
  one_mem' := fun μ _ => by rw [map_one, Matrix.one_mul, Matrix.mul_one]
  inv_mem' := fun {x} hx μ hμ => by
    show A x⁻¹ * μ = μ * A x⁻¹
    calc A x⁻¹ * μ = A x⁻¹ * μ * (A x * A x⁻¹) := by rw [mul_inv_hom, Matrix.mul_one]
      _ = A x⁻¹ * (A x * μ) * A x⁻¹ := by rw [hx μ hμ]; simp only [Matrix.mul_assoc]
      _ = μ * A x⁻¹ := by rw [← Matrix.mul_assoc, inv_mul_hom, Matrix.one_mul]

/-- The elements fixing the pairing `N₀`. -/
def stN : Subgroup G where
  carrier := {h | A h * N₀ * (B h)ᵀ = N₀}
  mul_mem' := fun {x y} hx hy => by
    show A (x * y) * N₀ * (B (x * y))ᵀ = N₀
    rw [map_mul, map_mul, Matrix.transpose_mul]
    calc A x * A y * N₀ * ((B y)ᵀ * (B x)ᵀ) = A x * (A y * N₀ * (B y)ᵀ) * (B x)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = N₀ := by rw [hy, hx]
  one_mem' := by
    show A 1 * N₀ * (B 1)ᵀ = N₀
    rw [map_one, map_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  inv_mem' := fun {x} hx => by
    show A x⁻¹ * N₀ * (B x⁻¹)ᵀ = N₀
    have hB : (B x)ᵀ * (B x⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, inv_mul_hom, Matrix.transpose_one]
    have hx' : A x * N₀ * (B x)ᵀ = N₀ := hx
    calc A x⁻¹ * N₀ * (B x⁻¹)ᵀ = A x⁻¹ * (A x * N₀ * (B x)ᵀ) * (B x⁻¹)ᵀ := by rw [hx']
      _ = (A x⁻¹ * A x) * N₀ * ((B x)ᵀ * (B x⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = N₀ := by rw [inv_mul_hom, hB, Matrix.one_mul, Matrix.mul_one]

/-- The elements whose action commutes with a set of matrices. -/
def centOp (X : Set (Matrix (Fin a) (Fin a) K)) : Subgroup G where
  carrier := {h | ∀ M ∈ X, A h * M = M * A h}
  mul_mem' := fun {x y} hx hy M hM => by
    rw [map_mul, Matrix.mul_assoc, hy M hM, ← Matrix.mul_assoc, hx M hM, Matrix.mul_assoc]
  one_mem' := fun M _ => by rw [map_one, Matrix.one_mul, Matrix.mul_one]
  inv_mem' := fun {x} hx M hM => by
    show A x⁻¹ * M = M * A x⁻¹
    calc A x⁻¹ * M = A x⁻¹ * M * (A x * A x⁻¹) := by rw [mul_inv_hom, Matrix.mul_one]
      _ = A x⁻¹ * (A x * M) * A x⁻¹ := by rw [hx M hM]; simp only [Matrix.mul_assoc]
      _ = M * A x⁻¹ := by rw [← Matrix.mul_assoc, inv_mul_hom, Matrix.one_mul]

omit [Group G] in
/-- `[H, H] ≤ H`. -/
theorem comm_le_self {G : Type*} [Group G] (H : Subgroup G) : ⁅H, H⁆ ≤ H :=
  (Subgroup.commutator_le).2 fun _ h₁ _ h₂ =>
    H.mul_mem (H.mul_mem (H.mul_mem h₁ h₂) (H.inv_mem h₁)) (H.inv_mem h₂)

variable {D A B N₀} [Finite K] (hS : Setting D A B N₀)
include hS

omit [Finite K] in
/-- The argument dimension is positive. -/
theorem pos_a : 0 < a := by
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · exfalso; subst h0; exact hS.ne (Matrix.ext fun r _ => r.elim0)
  · exact h0

/-- **`𝕂` is commutative** (a finite division ring, by Schur and Wedderburn). -/
theorem commSub_comm {μ ν : Matrix (Fin a) (Fin a) K} (hμ : μ ∈ commSub D A)
    (hν : ν ∈ commSub D A) : μ * ν = ν * μ := by
  have ha := pos_a hS
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nontrivial (commSub D A) := ⟨⟨0, 1, fun h => by
    have h1 := congrArg Subtype.val h
    exact (one_ne_zero (α := Matrix (Fin a) (Fin a) K)) (by simpa using h1.symm)⟩⟩
  let _ : DivisionRing (commSub D A) := DivisionRing.ofIsUnitOrEqZero fun x => by
    by_cases h : x = 0
    · exact Or.inr h
    · exact Or.inl (isUnit_of_mem_comm hS.irrA x h)
  have : Finite (Matrix (Fin a) (Fin a) K) := inferInstanceAs (Finite (Fin a → Fin a → K))
  let _ : Field (commSub D A) := littleWedderburn _
  have := mul_comm (⟨μ, hμ⟩ : commSub D A) ⟨ν, hν⟩
  exact congrArg Subtype.val this

/-- **`[G, G]` centralizes `𝕂`** (`tensor:g7-centralizer-progress`: "the defining fields [...] are also fixed"):
`G` acts on the finite field `𝕂` by conjugation, through its cyclic Galois group. -/
theorem comm_conj : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ centK D A := by
  classical
  have ha := pos_a hS
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  set F := commSub D A with hF
  have : Nontrivial F := ⟨⟨0, 1, fun h => by
    have h1 := congrArg Subtype.val h
    exact (one_ne_zero (α := Matrix (Fin a) (Fin a) K)) (by simpa using h1.symm)⟩⟩
  let _ : DivisionRing F := DivisionRing.ofIsUnitOrEqZero fun x => by
    by_cases h : x = 0
    · exact Or.inr h
    · exact Or.inl (isUnit_of_mem_comm hS.irrA x h)
  have : Finite (Matrix (Fin a) (Fin a) K) := inferInstanceAs (Finite (Fin a → Fin a → K))
  have : Finite F := Subtype.finite
  let _ : Field F := littleWedderburn _
  have hc : ∀ (h : G) (μ : F), A h * (μ : Matrix (Fin a) (Fin a) K) * A h⁻¹ ∈ F :=
    fun h μ => conj_mem_comm hS h μ.2
  let cA : G → (F ≃ₐ[K] F) := fun h =>
    { toFun := fun μ => ⟨A h * μ * A h⁻¹, hc h μ⟩
      invFun := fun μ => ⟨A h⁻¹ * μ * A h⁻¹⁻¹, hc h⁻¹ μ⟩
      left_inv := fun μ => by
        apply Subtype.ext
        show A h⁻¹ * (A h * (μ : Matrix (Fin a) (Fin a) K) * A h⁻¹) * A h⁻¹⁻¹ = μ
        rw [inv_inv]
        calc A h⁻¹ * (A h * (μ : Matrix (Fin a) (Fin a) K) * A h⁻¹) * A h
            = (A h⁻¹ * A h) * μ * (A h⁻¹ * A h) := by simp only [Matrix.mul_assoc]
          _ = μ := by rw [inv_mul_hom, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun μ => by
        apply Subtype.ext
        show A h * (A h⁻¹ * (μ : Matrix (Fin a) (Fin a) K) * A h⁻¹⁻¹) * A h⁻¹ = μ
        rw [inv_inv]
        calc A h * (A h⁻¹ * (μ : Matrix (Fin a) (Fin a) K) * A h) * A h⁻¹
            = (A h * A h⁻¹) * μ * (A h * A h⁻¹) := by simp only [Matrix.mul_assoc]
          _ = μ := by rw [mul_inv_hom, Matrix.one_mul, Matrix.mul_one]
      map_mul' := fun μ ν => by
        apply Subtype.ext
        show A h * ((μ : Matrix (Fin a) (Fin a) K) * ν) * A h⁻¹ =
          A h * (μ : Matrix (Fin a) (Fin a) K) * A h⁻¹ *
            (A h * (ν : Matrix (Fin a) (Fin a) K) * A h⁻¹)
        calc A h * ((μ : Matrix (Fin a) (Fin a) K) * ν) * A h⁻¹
            = A h * (μ : Matrix (Fin a) (Fin a) K) * (A h⁻¹ * A h) * ν * A h⁻¹ := by
              rw [inv_mul_hom, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      map_add' := fun μ ν => by
        apply Subtype.ext
        show A h * ((μ : Matrix (Fin a) (Fin a) K) + ν) * A h⁻¹ =
          A h * (μ : Matrix (Fin a) (Fin a) K) * A h⁻¹ +
            A h * (ν : Matrix (Fin a) (Fin a) K) * A h⁻¹
        rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun k => by
        apply Subtype.ext
        show A h * ((algebraMap K F k : F) : Matrix (Fin a) (Fin a) K) * A h⁻¹ =
          ((algebraMap K F k : F) : Matrix (Fin a) (Fin a) K)
        rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
          Matrix.mul_one, Matrix.smul_mul, mul_inv_hom] }
  have hcA : ∀ (h : G) (μ : F), ((cA h μ : F) : Matrix (Fin a) (Fin a) K) = A h * μ * A h⁻¹ :=
    fun _ _ => rfl
  let _ := IsCyclic.commGroup (α := F ≃ₐ[K] F)
  let φ : G →* (F ≃ₐ[K] F) :=
    { toFun := cA
      map_one' := by
        apply AlgEquiv.ext; intro μ; apply Subtype.ext
        rw [hcA, inv_one, map_one, Matrix.one_mul, Matrix.mul_one]; rfl
      map_mul' := fun x y => by
        apply AlgEquiv.ext; intro μ; apply Subtype.ext
        rw [AlgEquiv.mul_apply, hcA, hcA, hcA, _root_.mul_inv_rev, map_mul, map_mul]
        simp only [Matrix.mul_assoc] }
  have hker : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ φ.ker := by
    rw [Subgroup.commutator_le]
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  intro h hh μ hμ
  have h1 : φ h = 1 := hker hh
  have h2 : A h * μ * A h⁻¹ = μ := by
    have := congrArg (fun e : F ≃ₐ[K] F => ((e ⟨μ, hμ⟩ : F) : Matrix (Fin a) (Fin a) K)) h1
    simp only [AlgEquiv.one_apply] at this
    exact this
  calc A h * μ = A h * μ * (A h⁻¹ * A h) := by rw [inv_mul_hom, Matrix.mul_one]
    _ = (A h * μ * A h⁻¹) * A h := by simp only [Matrix.mul_assoc]
    _ = μ * A h := by rw [h2]

omit [Finite K] hS in
/-- The multiplier of a product. -/
theorem kappa_mul {h₁ h₂ : G} {κ₁ κ₂ : Matrix (Fin a) (Fin a) K}
    (e₁ : A h₁ * N₀ * (B h₁)ᵀ = κ₁ * N₀) (e₂ : A h₂ * N₀ * (B h₂)ᵀ = κ₂ * N₀)
    (hc : A h₁ * κ₂ = κ₂ * A h₁) :
    A (h₁ * h₂) * N₀ * (B (h₁ * h₂))ᵀ = κ₂ * κ₁ * N₀ := by
  rw [map_mul, map_mul, Matrix.transpose_mul]
  calc A h₁ * A h₂ * N₀ * ((B h₂)ᵀ * (B h₁)ᵀ) = A h₁ * (A h₂ * N₀ * (B h₂)ᵀ) * (B h₁)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = (A h₁ * κ₂) * N₀ * (B h₁)ᵀ := by rw [e₂]; simp only [Matrix.mul_assoc]
    _ = κ₂ * (A h₁ * N₀ * (B h₁)ᵀ) := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = κ₂ * κ₁ * N₀ := by rw [e₁, Matrix.mul_assoc]

/-- **The commutators of elements centralizing `𝕂` fix `N₀`** (the pairing multiplier, which
`K` may still move, `tensor:what-matching-contraction-operators-forces`; in the proof the forms are fixed on `H_0`, `tensor:g7-centralizer-progress`). -/
theorem comm_le_stN : ⁅centK D A, centK D A⁆ ≤ stN A B N₀ := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  have hxi := (centK D A).inv_mem hx
  have hyi := (centK D A).inv_mem hy
  obtain ⟨κx, hκx, ex⟩ := exists_kappa hS x
  obtain ⟨κy, hκy, ey⟩ := exists_kappa hS y
  obtain ⟨κx', hκx', ex'⟩ := exists_kappa hS x⁻¹
  obtain ⟨κy', hκy', ey'⟩ := exists_kappa hS y⁻¹
  -- `κ_{x⁻¹} κ_x = 1`
  have hinv : ∀ {z : G} {κ κ' : Matrix (Fin a) (Fin a) K}, z ∈ centK D A → κ ∈ commSub D A →
      κ' ∈ commSub D A → A z * N₀ * (B z)ᵀ = κ * N₀ → A z⁻¹ * N₀ * (B z⁻¹)ᵀ = κ' * N₀ →
      κ' * κ = 1 := by
    intro z κ κ' hz hκ hκ' e e'
    have := kappa_mul e e' (hz κ' hκ')
    rw [mul_inv_cancel, map_one, map_one, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one] at this
    exact op_unique hS (by rw [Matrix.one_mul]; exact this.symm)
  have hx1 := hinv hx hκx hκx' ex ex'
  have hy1 := hinv hy hκy hκy' ey ey'
  have e1 := kappa_mul ex ey (hx κy hκy)
  have e2 := kappa_mul e1 ex' ((centK D A).mul_mem hx hy κx' hκx')
  have e3 := kappa_mul e2 ey' ((centK D A).mul_mem ((centK D A).mul_mem hx hy) hxi κy' hκy')
  rw [commutatorElement_def]
  show A (x * y * x⁻¹ * y⁻¹) * N₀ * (B (x * y * x⁻¹ * y⁻¹))ᵀ = N₀
  rw [e3]
  have c1 := commSub_comm hS hκx' hκy
  have c2 := commSub_comm hS hκx' hκx
  calc κy' * (κx' * (κy * κx)) * N₀ = (κy' * κy) * (κx' * κx) * N₀ := by
        rw [← Matrix.mul_assoc κx', c1]; simp only [Matrix.mul_assoc]
    _ = N₀ := by rw [hy1, hx1, Matrix.one_mul, Matrix.one_mul]

omit [Finite K] in
/-- The shift of an operator under an element fixing `N₀` and the contraction modulo `𝕂 N₀`. -/
theorem op_shift {h : G} (hN : h ∈ stN A B N₀) {M : Matrix (Fin a) (Fin a) K}
    {Cm : Matrix (Fin a) (Fin b) K} (hM : M * N₀ = Cm)
    (hfix : A h * Cm * (B h)ᵀ - Cm ∈ pairSp D A B) :
    ∃ s ∈ commSub D A, A h * M = (M + s) * A h := by
  obtain ⟨s, hs, e⟩ := exists_scalar hS hfix
  refine ⟨s, hs, ?_⟩
  have hN' : A h * N₀ * (B h)ᵀ = N₀ := hN
  -- `A(h⁻¹) N₀ = N₀ B(h)ᵀ`
  have h1 : A h⁻¹ * N₀ = N₀ * (B h)ᵀ := by
    calc A h⁻¹ * N₀ = A h⁻¹ * (A h * N₀ * (B h)ᵀ) := by rw [hN']
      _ = (A h⁻¹ * A h) * N₀ * (B h)ᵀ := by simp only [Matrix.mul_assoc]
      _ = N₀ * (B h)ᵀ := by rw [inv_mul_hom, Matrix.one_mul]
  have h2 : A h * M * A h⁻¹ = M + s := by
    apply op_unique hS
    calc A h * M * A h⁻¹ * N₀ = A h * (M * N₀) * (B h)ᵀ := by
          rw [Matrix.mul_assoc, h1]; simp only [Matrix.mul_assoc]
      _ = Cm + s * N₀ := by rw [hM, ← e]; abel
      _ = (M + s) * N₀ := by rw [Matrix.add_mul, hM]
  calc A h * M = A h * M * (A h⁻¹ * A h) := by rw [inv_mul_hom, Matrix.mul_one]
    _ = (A h * M * A h⁻¹) * A h := by simp only [Matrix.mul_assoc]
    _ = (M + s) * A h := by rw [h2]

omit [Finite K] hS in
/-- Shifts add along products. -/
theorem shift_mul {P Q M s t : Matrix (Fin a) (Fin a) K} (hP : P * M = (M + s) * P)
    (hQ : Q * M = (M + t) * Q) (hc : P * t = t * P) : P * Q * M = (M + (s + t)) * (P * Q) := by
  calc P * Q * M = P * (Q * M) := Matrix.mul_assoc _ _ _
    _ = P * M * Q + P * t * Q := by
        rw [hQ, Matrix.add_mul, Matrix.mul_add]; simp only [Matrix.mul_assoc]
    _ = (M + s) * P * Q + t * P * Q := by rw [hP, hc]
    _ = (M + (s + t)) * (P * Q) := by
        simp only [Matrix.add_mul, Matrix.mul_assoc]; abel

variable {T : Ten K m a b} {S : Fin 3 → Fin m → K} {Kh : Subgroup G}
  (hfix : ∀ h ∈ Kh, ∀ k, A h * con T (S k) * (B h)ᵀ - con T (S k) ∈ pairSp D A B)
include hfix

omit [Finite K] in
/-- **The commutators of elements of `K_h` centralizing `𝕂` and fixing `N₀` centralize the
operators** (`tensor:g7-centralizer-progress`: `λ` is a homomorphism to an additive group). -/
theorem comm_le_centOp :
    ⁅Kh ⊓ centK D A ⊓ stN A B N₀, Kh ⊓ centK D A ⊓ stN A B N₀⁆ ≤ centOp A (opSet N₀ T S) := by
  set E := Kh ⊓ centK D A ⊓ stN A B N₀
  have hsh : ∀ z ∈ E, ∀ M ∈ opSet N₀ T S, ∃ s ∈ commSub D A, A z * M = (M + s) * A z := by
    rintro z hz M ⟨k, hk⟩
    exact op_shift hS hz.2 hk (hfix z hz.1.1 k)
  rw [Subgroup.commutator_le]
  intro x hx y hy M hM
  obtain ⟨s1, hs1, e1⟩ := hsh x hx M hM
  obtain ⟨s2, hs2, e2⟩ := hsh y hy M hM
  obtain ⟨s3, hs3, e3⟩ := hsh x⁻¹ (E.inv_mem hx) M hM
  obtain ⟨s4, hs4, e4⟩ := hsh y⁻¹ (E.inv_mem hy) M hM
  have cK : ∀ z ∈ E, ∀ μ ∈ commSub D A, A z * μ = μ * A z := fun z hz => hz.1.2
  -- `s₁ + s₃ = 0` and `s₂ + s₄ = 0`
  have hzero : ∀ {z : G} {s s' : Matrix (Fin a) (Fin a) K}, z ∈ E → s' ∈ commSub D A →
      A z * M = (M + s) * A z → A z⁻¹ * M = (M + s') * A z⁻¹ → s + s' = 0 := by
    intro z s s' hz hs' e e'
    have := shift_mul e e' (cK z hz s' hs')
    rw [mul_inv_hom, Matrix.one_mul, Matrix.mul_one] at this
    have : M + (s + s') = M + 0 := by rw [← this, add_zero]
    exact add_left_cancel this
  have z13 := hzero hx hs3 e1 e3
  have z24 := hzero hy hs4 e2 e4
  have f1 := shift_mul e1 e2 (cK x hx s2 hs2)
  have f2 := shift_mul f1 e3 (by
    rw [Matrix.mul_assoc, cK y hy s3 hs3, ← Matrix.mul_assoc, cK x hx s3 hs3, Matrix.mul_assoc])
  have f3 := shift_mul f2 e4 (by
    rw [Matrix.mul_assoc, cK x⁻¹ (E.inv_mem hx) s4 hs4, ← Matrix.mul_assoc, Matrix.mul_assoc (A x),
      cK y hy s4 hs4, ← Matrix.mul_assoc, cK x hx s4 hs4]; simp only [Matrix.mul_assoc])
  have hsum : s1 + s2 + s3 + s4 = 0 := by
    calc s1 + s2 + s3 + s4 = (s1 + s3) + (s2 + s4) := by abel
      _ = 0 := by rw [z13, z24, add_zero]
  rw [commutatorElement_def]
  show A (x * y * x⁻¹ * y⁻¹) * M = M * A (x * y * x⁻¹ * y⁻¹)
  rw [map_mul, map_mul, map_mul, f3, hsum, add_zero]

/-- **The third derived subgroup of `K_h` centralizes the tuple algebra** (`tensor:g7-centralizer-progress`:
"Its kernel `H_1 ≤ H_0` centralizes every generator of `B`"). -/
theorem derived_comm_tAlg :
    ∀ h ∈ ⁅⁅⁅Kh, Kh⁆, ⁅Kh, Kh⁆⁆, ⁅⁅Kh, Kh⁆, ⁅Kh, Kh⁆⁆⁆, ∀ X ∈ tAlg D A N₀ T S,
      A h * X = X * A h := by
  have h1 : ⁅Kh, Kh⁆ ≤ centK D A :=
    le_trans (Subgroup.commutator_mono le_top le_top) (comm_conj hS)
  have h1' : ⁅Kh, Kh⁆ ≤ Kh := comm_le_self _
  have h2 : ⁅⁅Kh, Kh⁆, ⁅Kh, Kh⁆⁆ ≤ Kh ⊓ centK D A ⊓ stN A B N₀ := by
    refine le_inf (le_inf ?_ ?_) ?_
    · exact le_trans (comm_le_self _) h1'
    · exact le_trans (comm_le_self _) h1
    · exact le_trans (Subgroup.commutator_mono h1 h1) (comm_le_stN hS)
  intro h hh X hX
  have hK : h ∈ centK D A := h2 (comm_le_self _ hh) |>.1.2
  have hO : h ∈ centOp A (opSet N₀ T S) :=
    comm_le_centOp hS hfix (Subgroup.commutator_mono h2 h2 hh)
  have hle : tAlg D A N₀ T S ≤ Subalgebra.centralizer K {A h} := by
    refine Algebra.adjoin_le ?_
    rintro M (hM | hM)
    · rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact hK M hM
    · rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact hO M hM
  have := hle hX
  rw [Subalgebra.mem_centralizer_iff] at this
  exact this _ rfl

end Comm

end GroupIso.W19NatSmall
