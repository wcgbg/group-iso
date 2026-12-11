import GroupIso.Classical.W4PrA.UnitPair

/-!
# One special unitary factor: vanishing on orthogonal triples

Helpers for `GroupIso.Classical.binary_same_unitary_tri` (`tensor:binary-insertion-support`), in the
namespace `GroupIso.W4PrA`, characteristic 2. `h(x, y) = σ(x) ⬝ H y` is the Hermitian form
(`P6bPrCubA.hf`).

* `uF … u x y z`: the form of a tensor `u` of three positions of a factor `SU(σ, H)` through the
  unitary slot functionals (`slotU`); additive, and `uψ`-semilinear in each argument.
* `HTriple x y z w₁ w₂ w₃`: `x, y, z` are mutually orthogonal and `w₁, w₂, w₃` is a dual triple
  for them (so `x, y, z` are independent, `HTriple.li`).
* `unit_witt_move`: Hermitian Witt extension (`hWitt`) moves an independent family to any
  independent family with the same Gram matrix.
* `unit_van`, `unit_van_conj`: an admissible triple of `SU` (or a conjugate by `U(σ, H)`) kills the
  form on vectors moved by it.
* `unit_triple`: if every admissible triple kills `P`, the form of `u ∈ P` vanishes on every
  `HTriple` ("Hermitian Witt extension moves independent mutually orthogonal triples into the
  blocks", `tensor:binary-insertion-support`): the triple is moved into three planes spanned by pairs of
  orthonormal vectors (each represents every Hermitian norm, by the trace, `tensor:binary-insertion-support`),
  whose transvection pairs lie in `SU`, have order three and move the whole plane; conjugated back
  they stay in `SU` (`SU` is normal in `U`), so no determinant correction is needed.
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section UF

variable {K : Type} [Field K] [CharP K 2] {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
  (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
  (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))

/-- The form of `u` through the unitary slot functionals. -/
noncomputable def uF (x y z : Fin n → K) : K :=
  ev3 (slotU σ H r₁ d₁ x) (slotU σ H r₂ d₂ y) (slotU σ H r₃ d₃ z) u

theorem uF_add₁ (x x' y z : Fin n → K) :
    uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u (x + x') y z =
      uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x y z + uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x' y z := by
  simp only [uF, slotU_add, ev3_add_left]

theorem uF_add₂ (x y y' z : Fin n → K) :
    uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x (y + y') z =
      uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x y z + uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x y' z := by
  simp only [uF, slotU_add, ev3_add_mid]

theorem uF_add₃ (x y z z' : Fin n → K) :
    uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x y (z + z') =
      uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x y z + uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x y z' := by
  simp only [uF, slotU_add, ev3_add_right]

theorem uF_smul₁ (s : K) (x y z : Fin n → K) :
    uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u (s • x) y z = uψ σ r₁ d₁ s * uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x y z := by
  simp only [uF, slotU_smul, ev3_smul_left]

theorem uF_smul₂ (s : K) (x y z : Fin n → K) :
    uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x (s • y) z = uψ σ r₂ d₂ s * uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x y z := by
  simp only [uF, slotU_smul, ev3_smul_mid]

theorem uF_smul₃ (s : K) (x y z : Fin n → K) :
    uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x y (s • z) = uψ σ r₃ d₃ s * uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x y z := by
  simp only [uF, slotU_smul, ev3_smul_right]

end UF

section HTriple

variable {K : Type} [Field K] {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)

/-- `x, y, z` are mutually orthogonal for `h`, with a dual triple `w₁, w₂, w₃`
(`h(w_l, x_j) = δ_jl`). -/
def HTriple (x y z w₁ w₂ w₃ : Fin n → K) : Prop :=
  (hf σ H w₁ x = 1 ∧ hf σ H w₁ y = 0 ∧ hf σ H w₁ z = 0) ∧
  (hf σ H w₂ x = 0 ∧ hf σ H w₂ y = 1 ∧ hf σ H w₂ z = 0) ∧
  (hf σ H w₃ x = 0 ∧ hf σ H w₃ y = 0 ∧ hf σ H w₃ z = 1) ∧
  (hf σ H x y = 0 ∧ hf σ H y x = 0) ∧ (hf σ H x z = 0 ∧ hf σ H z x = 0) ∧
  (hf σ H y z = 0 ∧ hf σ H z y = 0)

variable {σ H}

theorem HTriple.swap12 {x y z w₁ w₂ w₃ : Fin n → K} (h : HTriple σ H x y z w₁ w₂ w₃) :
    HTriple σ H y x z w₂ w₁ w₃ := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨o1, o1'⟩, ⟨o2, o2'⟩, ⟨o3, o3'⟩⟩ := h
  exact ⟨⟨b2, b1, b3⟩, ⟨a2, a1, a3⟩, ⟨c2, c1, c3⟩, ⟨o1', o1⟩, ⟨o3, o3'⟩, ⟨o2, o2'⟩⟩

theorem HTriple.swap23 {x y z w₁ w₂ w₃ : Fin n → K} (h : HTriple σ H x y z w₁ w₂ w₃) :
    HTriple σ H x z y w₁ w₃ w₂ := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨o1, o1'⟩, ⟨o2, o2'⟩, ⟨o3, o3'⟩⟩ := h
  exact ⟨⟨a1, a3, a2⟩, ⟨c1, c3, c2⟩, ⟨b1, b3, b2⟩, ⟨o2, o2'⟩, ⟨o1, o1'⟩, ⟨o3', o3⟩⟩

/-- The vectors of an `HTriple` are linearly independent. -/
theorem HTriple.li {x y z w₁ w₂ w₃ : Fin n → K} (h : HTriple σ H x y z w₁ w₂ w₃) :
    LinearIndependent K ![x, y, z] := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, -⟩ := h
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have key : ∀ w : Fin n → K, c 0 * hf σ H w x + c 1 * hf σ H w y + c 2 * hf σ H w z = 0 := by
    intro w
    have := congrArg (hf σ H w) hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hf_add_right, hf_smul_right] at this
    rw [this]
    simp [hf]
  have e1 := key w₁
  have e2 := key w₂
  have e3 := key w₃
  rw [a1, a2, a3] at e1
  rw [b1, b2, b3] at e2
  rw [c1, c2, c3] at e3
  fin_cases l
  · simpa using e1
  · simpa using e2
  · simpa using e3

end HTriple

section Witt

variable {K : Type} [Field K] {n : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

theorem hf_sum_sum {k : ℕ} (w : Fin k → Fin n → K) (c d : Fin k → K) :
    hf σ H (∑ j, c j • w j) (∑ l, d l • w l) =
      ∑ j, ∑ l, σ (c j) * d l * hf σ H (w j) (w l) := by
  have hL : ∀ (f : Fin k → Fin n → K) z, hf σ H (∑ a, f a) z = ∑ a, hf σ H (f a) z :=
    fun f z => map_sum (AddMonoidHom.mk' (fun y => hf σ H y z)
      (fun y y' => hf_add_left σ H y y' z)) f _
  have hR : ∀ (f : Fin k → Fin n → K) y, hf σ H y (∑ a, f a) = ∑ a, hf σ H y (f a) :=
    fun f y => map_sum (AddMonoidHom.mk' (fun z => hf σ H y z)
      (fun z z' => hf_add_right σ H y z z')) f _
  rw [hL]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hf_smul_left, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hf_smul_right]
  ring

/-- **Witt moves**: an independent family can be moved by `U(σ, H)` to any independent family
with the same Gram matrix. -/
theorem unit_witt_move
    (hWitt : ∀ (U : Submodule K (Fin n → K)) (φ : U →ₗ[K] (Fin n → K)),
      Function.Injective φ → (∀ y z : U, hf σ H (φ y) (φ z) = hf σ H y z) →
        ∃ g ∈ uG σ H, ∀ y : U, (g : Matrix (Fin n) (Fin n) K) *ᵥ (y : Fin n → K) = φ y)
    {k : ℕ} (x x' : Fin k → Fin n → K) (hli : LinearIndependent K x)
    (hli' : LinearIndependent K x') (hgram : ∀ j l, hf σ H (x' j) (x' l) = hf σ H (x j) (x l)) :
    ∃ g ∈ uG σ H, ∀ j, (g : Matrix (Fin n) (Fin n) K) *ᵥ x j = x' j := by
  set U := Submodule.span K (Set.range x)
  set bU := Module.Basis.span hli
  have hbU : ∀ j, (bU j : Fin n → K) = x j := fun j => by rw [Module.Basis.span_apply]
  set φ : U →ₗ[K] (Fin n → K) := bU.constr K x'
  have hφ : ∀ u : U, φ u = ∑ j, bU.repr u j • x' j := by
    intro u
    rw [Module.Basis.constr_apply, Finsupp.sum_fintype]
    intro j
    exact zero_smul K _
  have hcoe : ∀ u : U, (u : Fin n → K) = ∑ j, bU.repr u j • x j := by
    intro u
    conv_lhs => rw [← bU.sum_repr u]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hbU]
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [hφ] at hu
    have h0 := (Fintype.linearIndependent_iff.1 hli') _ hu
    apply bU.repr.injective
    ext j
    rw [h0 j, map_zero, Finsupp.zero_apply]
  have hpres : ∀ u w : U, hf σ H (φ u) (φ w) = hf σ H u w := by
    intro u w
    rw [hφ, hφ, hcoe u, hcoe w, hf_sum_sum, hf_sum_sum]
    simp only [hgram]
  obtain ⟨g, hg, hgx⟩ := hWitt U φ hinj hpres
  refine ⟨g, hg, fun j => ?_⟩
  have := hgx (bU j)
  rw [hbU, Module.Basis.constr_basis] at this
  exact this

end Witt

section Van

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- **Vanishing on admissible triples of `SU`** (`tensor:binary-insertion-support`). -/
theorem unit_van (i : Fin t) (σ : K ≃+* K) (H : Matrix (Fin (ns i)) (Fin (ns i)) K)
    (hH : Fm i = .unitary σ H) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P)
    (h : Fin 3 → GL (Fin (ns i)) K) (hmem : ∀ j, h j ∈ suG σ H) (h3 : ∀ j, h j ^ 3 = 1)
    (hX : ∀ j l, j ≠ l → ((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
      ((h l : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0)
    (x : Fin 3 → Fin (ns i) → K)
    (hx : ∀ j, (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ x j +
      (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ ((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
        x j) = x j) {u} (hu : u ∈ P) :
    uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u (x 0) (x 1) (x 2) = 0 := by
  have hmemD : ∀ j, h j ∈ (Fm i).derived := fun j => by rw [hH]; exact hmem j
  set gs : Fin 3 → (Fm i).derived := fun j => ⟨h j, hmemD j⟩
  have hA : Adm3 (fun j => (Pi.mulSingle i (gs j) : KProd K ns Fm)) := by
    refine adm3_single i gs (fun j => Subtype.ext ?_) hX
    show h j ^ 3 = 1
    exact h3 j
  have hk := hW _ hA u hu
  have hrep : ∀ (r : ℕ) (d : Bool) (j : Fin 3),
      sRep (Fm := Fm) 2 (i, r, d) (Pi.mulSingle i (gs j)) =
        Matrix.toLinAlgEquiv' (twistDualHom 2 (ns i) r d (h j) :
          Matrix (Fin (ns i)) (Fin (ns i)) K) := fun r d j =>
    basicRep_mulSingle_eq i r d (gs j)
  simp only [hrep] at hk
  have hU : ∀ j, h j ∈ uG σ H := fun j => (Subgroup.mem_inf.1 (hmem j)).1
  have e1 := slotU_comp_eP σ H r₁ d₁ (hU 0) (h3 0) (hx 0)
  have e2 := slotU_comp_eP σ H r₂ d₂ (hU 1) (h3 1) (hx 1)
  have e3 := slotU_comp_eP σ H r₃ d₃ (hU 2) (h3 2) (hx 2)
  unfold uF
  rw [← e1, ← e2, ← e3, ← ev3_map, hk, map_zero]

/-- **Vanishing on conjugated admissible triples**: for `g ∈ U(σ, H)` and elements `h_j ∈ SU` as
in `unit_van` for vectors `x_j`, the form vanishes on `(g⁻¹ x_0, g⁻¹ x_1, g⁻¹ x_2)`. -/
theorem unit_van_conj (i : Fin t) (σ : K ≃+* K) (H : Matrix (Fin (ns i)) (Fin (ns i)) K)
    (hH : Fm i = .unitary σ H) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P)
    {g : GL (Fin (ns i)) K} (hg : g ∈ uG σ H)
    (h : Fin 3 → GL (Fin (ns i)) K) (hmem : ∀ j, h j ∈ suG σ H) (h3 : ∀ j, h j ^ 3 = 1)
    (hX : ∀ j l, j ≠ l → ((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
      ((h l : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0)
    (x : Fin 3 → Fin (ns i) → K)
    (hx : ∀ j, (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ x j +
      (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ ((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
        x j) = x j) {u} (hu : u ∈ P) :
    uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u
      (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ x 0)
      (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ x 1)
      (((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ x 2) = 0 := by
  set G := (g : Matrix (Fin (ns i)) (Fin (ns i)) K)
  set G' := ((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K)
  have hGG' : G * G' = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hG'G : G' * G = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  set h' : Fin 3 → GL (Fin (ns i)) K := fun j => g⁻¹ * h j * g⁻¹⁻¹
  have hcoe : ∀ j, (h' j : Matrix (Fin (ns i)) (Fin (ns i)) K) =
      G' * (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) * G := fun j => by
    simp only [h', inv_inv, Units.val_mul, G, G']
  refine unit_van i σ H hH r₁ d₁ r₂ d₂ r₃ d₃ P hW h' (fun j => ?_) (fun j => ?_)
    (fun j l hjl => ?_) (fun j => G' *ᵥ x j) (fun j => ?_) hu
  · exact conj_mem_suG hg (hmem j)
  · simp only [h']
    rw [conj_pow, h3 j, mul_one, mul_inv_cancel]
  · rw [hcoe, hcoe]
    have e : ∀ M : Matrix (Fin (ns i)) (Fin (ns i)) K, G' * M * G - 1 = G' * (M - 1) * G :=
      fun M => by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hG'G]
    rw [e, e]
    calc G' * ((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) * G *
          (G' * ((h l : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) * G)
        = G' * (((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) * (G * G') *
          ((h l : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1)) * G := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hGG', Matrix.mul_one, hX j l hjl, Matrix.mul_zero, Matrix.zero_mul]
  · rw [hcoe]
    simp only [Matrix.mulVec_mulVec]
    rw [show G' * (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) * G * G' =
        G' * (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) by
          rw [Matrix.mul_assoc _ G, hGG', Matrix.mul_one],
      show G' * (h j : Matrix (Fin (ns i)) (Fin (ns i)) K) * G *
          (G' * (h j : Matrix (Fin (ns i)) (Fin (ns i)) K)) =
        G' * ((h j : Matrix (Fin (ns i)) (Fin (ns i)) K) *
          (h j : Matrix (Fin (ns i)) (Fin (ns i)) K)) by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc G, hGG', Matrix.one_mul]]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
      ← Matrix.mulVec_mulVec, hx j]

end Van

section Blocks

/-- The first index of block `j`. -/
def bA {n : ℕ} (hn : 6 ≤ n) (j : Fin 3) : Fin n := ⟨2 * j.val, by omega⟩

/-- The second index of block `j`. -/
def bB {n : ℕ} (hn : 6 ≤ n) (j : Fin 3) : Fin n := ⟨2 * j.val + 1, by omega⟩

variable {n : ℕ} (hn : 6 ≤ n)

@[simp] theorem bA_inj {j l : Fin 3} : bA hn j = bA hn l ↔ j = l := by
  simp only [bA, Fin.ext_iff]; omega

@[simp] theorem bB_inj {j l : Fin 3} : bB hn j = bB hn l ↔ j = l := by
  simp only [bB, Fin.ext_iff]; omega

@[simp] theorem bA_ne_bB {j l : Fin 3} : bA hn j = bB hn l ↔ False := by
  simp only [bA, bB, Fin.ext_iff, iff_false]; omega

@[simp] theorem bB_ne_bA {j l : Fin 3} : bB hn j = bA hn l ↔ False := by
  simp only [bA, bB, Fin.ext_iff, iff_false]; omega

end Blocks

section Triple

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- **Vanishing on orthogonal triples** (`tensor:binary-insertion-support`): if every admissible triple kills
`P`, the form of `u ∈ P` on one special unitary factor vanishes on every `HTriple`. -/
theorem unit_triple (hF : KProd.InRange Fm 36 12) (i : Fin t) (σ : K ≃+* K)
    (H : Matrix (Fin (ns i)) (Fin (ns i)) K) (hH : Fm i = .unitary σ H)
    (hWitt : ∀ (U : Submodule K (Fin (ns i) → K)) (φ : U →ₗ[K] (Fin (ns i) → K)),
      Function.Injective φ → (∀ y z : U, hf σ H (φ y) (φ z) = hf σ H y z) →
        ∃ g ∈ uG σ H, ∀ y : U, (g : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ (y : Fin (ns i) → K) =
          φ y)
    (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P)
    {x y z w₁ w₂ w₃ : Fin (ns i) → K} (hT : HTriple σ H x y z w₁ w₂ w₃) {u} (hu : u ∈ P) :
    uF σ H r₁ d₁ r₂ d₂ r₃ d₃ u x y z = 0 := by
  have hV : (ClForm.unitary σ H : ClForm K (ns i)).Valid := by
    have h := (hF i).1
    rw [hH] at h
    exact h
  obtain ⟨hσ1, hσ, hHs, hHu⟩ := hV
  have hV' : (ClForm.unitary σ H : ClForm K (ns i)).Valid := ⟨hσ1, hσ, hHs, hHu⟩
  have hn : 6 ≤ ns i := by have := (hF i).2.1; omega
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hswap : ∀ a b : Fin (ns i) → K, hf σ H b a = σ (hf σ H a b) := hf_swap σ H hσ hHs
  -- an orthonormal family
  obtain ⟨Pm, hPm⟩ := P6bDerTr.unit_frame σ H hV'
  set p : Fin (ns i) → Fin (ns i) → K := fun a => (Pm : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ ee a
  have hpp : ∀ a b, hf σ H (p a) (p b) = if a = b then 1 else 0 := by
    intro a b
    have hσp : (fun j => σ (p a j)) = (Pm : Matrix (Fin (ns i)) (Fin (ns i)) K).map σ *ᵥ ee a := by
      funext j
      simp only [p, ee, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply]
    rw [hf, hσp, dot_mulVec_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPm,
      Matrix.one_mulVec, ee_dot]
  -- the target vectors in three blocks
  obtain ⟨a₀, ha₀⟩ := exists_trace_eq σ hσ1 hσ (μ := 1) (map_one σ)
  set xs : Fin 3 → Fin (ns i) → K := ![x, y, z]
  have hxx : ∀ j, σ (hf σ H (xs j) (xs j)) = hf σ H (xs j) (xs j) := fun j => by rw [← hswap]
  choose tt htt using fun j => exists_trace_eq σ hσ1 hσ (hxx j)
  set eB : Fin 3 → Fin (ns i) → K := fun j => p (bA hn j) + p (bB hn j)
  set fB : Fin 3 → Fin (ns i) → K := fun j => a₀ • p (bA hn j) + (1 + a₀) • p (bB hn j)
  set xs' : Fin 3 → Fin (ns i) → K := fun j => eB j + tt j • fB j
  have hee : ∀ j, hf σ H (eB j) (eB j) = 0 := fun j => by
    simp only [eB, hf_add_left, hf_add_right, hpp, bA_ne_bB, bB_ne_bA, ite_true, ite_false,
      add_zero, zero_add]
    exact CharTwo.add_self_eq_zero 1
  have hff : ∀ j, hf σ H (fB j) (fB j) = 0 := fun j => by
    simp only [fB, hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hpp, bA_ne_bB,
      bB_ne_bA, ite_true, ite_false, mul_zero, add_zero, zero_add, mul_one, map_add, map_one]
    linear_combination ha₀ + (1 + a₀ * σ a₀) * h2
  have hef : ∀ j, hf σ H (eB j) (fB j) = 1 := fun j => by
    simp only [eB, fB, hf_add_left, hf_add_right, hf_smul_right, hpp, bA_ne_bB, bB_ne_bA,
      ite_true, ite_false, add_zero, zero_add, mul_one]
    linear_combination a₀ * h2
  have hfe : ∀ j, hf σ H (fB j) (eB j) = 1 := fun j => by rw [hswap, hef, map_one]
  -- cross-block orthogonality
  have hcr : ∀ j l, j ≠ l → ∀ α β γ δ : K,
      hf σ H (α • p (bA hn j) + β • p (bB hn j)) (γ • p (bA hn l) + δ • p (bB hn l)) = 0 := by
    intro j l hjl α β γ δ
    simp [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hpp, hjl]
  have heq : ∀ j, eB j = (1 : K) • p (bA hn j) + (1 : K) • p (bB hn j) := fun j => by
    simp [eB]
  have hxeq : ∀ j, xs' j = (1 + tt j * a₀) • p (bA hn j) + (1 + tt j * (1 + a₀)) • p (bB hn j) :=
    fun j => by
      simp only [xs', eB, fB, smul_add, smul_smul, add_smul, one_smul, mul_add, mul_one]
      abel
  have hfeq : ∀ j, fB j = a₀ • p (bA hn j) + (1 + a₀) • p (bB hn j) := fun j => rfl
  have hval : ∀ j, hf σ H (xs' j) (xs' j) = hf σ H (xs j) (xs j) := fun j => by
    simp only [xs', hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hee, hff, hef, hfe]
    rw [← htt j]
    ring
  -- Gram matrices and independence
  have horth : ∀ j l, j ≠ l → hf σ H (xs j) (xs l) = 0 := by
    obtain ⟨-, -, -, ⟨o1, o1'⟩, ⟨o2, o2'⟩, ⟨o3, o3'⟩⟩ := hT
    intro j l hjl
    fin_cases j <;> fin_cases l <;> first | exact absurd rfl hjl | simpa [xs]
  have hgram : ∀ j l, hf σ H (xs' j) (xs' l) = hf σ H (xs j) (xs l) := by
    intro j l
    by_cases hjl : j = l
    · subst hjl; exact hval j
    · rw [horth j l hjl, hxeq, hxeq]; exact hcr j l hjl _ _ _ _
  have hli : LinearIndependent K xs := hT.li
  have hdual : ∀ l j, hf σ H (fB l) (xs' j) = if j = l then 1 else 0 := by
    intro l j
    by_cases hjl : j = l
    · subst hjl
      simp only [xs', hf_add_right, hf_smul_right, hfe, hff, mul_zero, add_zero, ite_true]
    · rw [show (if j = l then (1 : K) else 0) = 0 from by simp [hjl], hfeq, hxeq]
      exact hcr l j (Ne.symm hjl) _ _ _ _
  have hli' : LinearIndependent K xs' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc l
    have := congrArg (hf σ H (fB l)) hc
    simp only [Fin.sum_univ_three, hf_add_right, hf_smul_right, hdual] at this
    have h0 : hf σ H (fB l) 0 = 0 := by simp [hf]
    rw [h0] at this
    fin_cases l <;> simpa using this
  obtain ⟨g, hg, hgx⟩ := unit_witt_move hWitt xs xs' hli hli' hgram
  have hback : ∀ j, xs j = ((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
      xs' j := by
    intro j
    rw [← hgx, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  -- the block elements
  have hTQ : ∀ j, ∃ hT : TQ (eB j) (fB j) (σv σ (eB j) ᵥ* H) (σv σ (fB j) ᵥ* H),
      tpairGL hT ∈ suG σ H := fun j => unit_tq hV' (hee j) (hff j) (hef j)
  choose hT hk using hTQ
  have hdot : ∀ a b : Fin (ns i) → K, (σv σ a ᵥ* H) ⬝ᵥ b = hf σ H a b := fun a b => by
    unfold σv; exact hf_dot σ H a b
  have hX : ∀ j l, j ≠ l → ((tpairGL (hT j) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
      ((tpairGL (hT l) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0 := by
    intro j l hjl
    rw [tpairGL_coe, tpairGL_coe]
    refine tpair_sub_mul ?_ ?_ ?_ ?_ <;> rw [hdot]
    · rw [heq j, heq l]; exact hcr j l hjl _ _ _ _
    · rw [heq j, hfeq l]; exact hcr j l hjl _ _ _ _
    · rw [hfeq j, heq l]; exact hcr j l hjl _ _ _ _
    · rw [hfeq j, hfeq l]; exact hcr j l hjl _ _ _ _
  have hmv : ∀ j, (tpairGL (hT j) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ xs' j +
      (tpairGL (hT j) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
        ((tpairGL (hT j) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ xs' j) = xs' j := by
    intro j
    rw [tpairGL_coe, show xs' j = (1 : K) • eB j + tt j • fB j by rw [one_smul]]
    exact unit_moved (hT j) 1 (tt j)
  have := unit_van_conj i σ H hH r₁ d₁ r₂ d₂ r₃ d₃ P hW hg (fun j => tpairGL (hT j)) hk
    (fun j => tpairGL_pow_three (hT j)) hX xs' hmv hu
  rw [← hback 0, ← hback 1, ← hback 2] at this
  simpa [xs] using this

end Triple

end GroupIso.W4PrA
