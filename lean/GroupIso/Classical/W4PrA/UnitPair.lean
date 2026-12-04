import GroupIso.Classical.W4PrA.UnitBasic
import GroupIso.Classical.W4PrA.LinAssembly
import GroupIso.Classical.P6bDerTr.UnitFrame

/-!
# Two positions in one special unitary factor: the two-position statement

`pair_inv_unit` (`tensor:binary-insertion-support`), in the namespace `GroupIso.W4PrA`,
characteristic 2. For a tensor `v` of two positions of a factor `SU(σ, H)` killed by the
admissible pairs, the form `G(y, z) = ev2 (slotU y) (slotU z) v`:

* vanishes on every independent pair with `h(y, z) = 0`: Witt extension (`hWitt`)
  moves the pair into two hyperbolic planes spanned by orthonormal vectors (each plane represents
  every Hermitian norm, by the trace), whose transvection pairs lie in `SU` and are conjugated
  back (`SU` is normal in `U`);
* is therefore `c` times the identity in an orthonormal basis (repeated isotropic arguments by
  additive replacement), with `ψ_A = ψ_B ∘ σ` when `c ≠ 0` (the vanishing on
  `(p₀ + s p₁, p₀ + σ(s)⁻¹ p₁)`), so `G(y, z) = c ψ_B(h(y, z))`;
* hence `v` is invariant under `U(σ, H)`, since `G` determines `v`.
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section ConjMat

variable {K : Type} [Field K] {n : ℕ}

/-- Matrix identities for conjugates `g⁻¹ h g`. -/
theorem conj_mat (g : GL (Fin n) K) {h h' : GL (Fin n) K} (h3 : h ^ 3 = 1)
    (hX : ((h : Matrix (Fin n) (Fin n) K) - 1) * ((h' : Matrix (Fin n) (Fin n) K) - 1) = 0)
    {x : Fin n → K}
    (hx : (h : Matrix (Fin n) (Fin n) K) *ᵥ x +
      (h : Matrix (Fin n) (Fin n) K) *ᵥ ((h : Matrix (Fin n) (Fin n) K) *ᵥ x) = x) :
    (g⁻¹ * h * g⁻¹⁻¹) ^ 3 = 1 ∧
      (((g⁻¹ * h * g⁻¹⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1) *
        (((g⁻¹ * h' * g⁻¹⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1) = 0 ∧
      ((g⁻¹ * h * g⁻¹⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
          (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x) +
        ((g⁻¹ * h * g⁻¹⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
          (((g⁻¹ * h * g⁻¹⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
            (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x)) =
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x := by
  set G := (g : Matrix (Fin n) (Fin n) K)
  set G' := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hGG' : G * G' = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hG'G : G' * G = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hcoe : ∀ k : GL (Fin n) K, ((g⁻¹ * k * g⁻¹⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      G' * (k : Matrix (Fin n) (Fin n) K) * G := fun k => by
    simp only [inv_inv, Units.val_mul, G, G']
  refine ⟨?_, ?_, ?_⟩
  · rw [conj_pow, h3, mul_one, mul_inv_cancel]
  · rw [hcoe, hcoe]
    have e : ∀ M : Matrix (Fin n) (Fin n) K, G' * M * G - 1 = G' * (M - 1) * G :=
      fun M => by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hG'G]
    rw [e, e]
    calc G' * ((h : Matrix (Fin n) (Fin n) K) - 1) * G *
          (G' * ((h' : Matrix (Fin n) (Fin n) K) - 1) * G)
        = G' * (((h : Matrix (Fin n) (Fin n) K) - 1) * (G * G') *
          ((h' : Matrix (Fin n) (Fin n) K) - 1)) * G := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hGG', Matrix.mul_one, hX, Matrix.mul_zero, Matrix.zero_mul]
  · rw [hcoe]
    simp only [Matrix.mulVec_mulVec]
    rw [show G' * (h : Matrix (Fin n) (Fin n) K) * G * G' = G' * (h : Matrix (Fin n) (Fin n) K) by
          rw [Matrix.mul_assoc _ G, hGG', Matrix.mul_one],
      show G' * (h : Matrix (Fin n) (Fin n) K) * G * (G' * (h : Matrix (Fin n) (Fin n) K)) =
        G' * ((h : Matrix (Fin n) (Fin n) K) * (h : Matrix (Fin n) (Fin n) K)) by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc G, hGG', Matrix.one_mul]]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
      ← Matrix.mulVec_mulVec, hx]

end ConjMat

section UnitPair

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

omit [Fintype K] [CharP K 2] in
theorem conj_mem_suG {n : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K} {g h : GL (Fin n) K}
    (hg : g ∈ uG σ H) (hh : h ∈ suG σ H) : g⁻¹ * h * g⁻¹⁻¹ ∈ suG σ H := by
  obtain ⟨hU, hS⟩ := Subgroup.mem_inf.1 hh
  refine Subgroup.mem_inf.2 ⟨(uG σ H).mul_mem ((uG σ H).mul_mem ((uG σ H).inv_mem hg) hU)
    ((uG σ H).inv_mem ((uG σ H).inv_mem hg)), ?_⟩
  show _ ∈ (Matrix.GeneralLinearGroup.det).ker
  rw [MonoidHom.mem_ker]
  simp only [map_mul, map_inv, (MonoidHom.mem_ker).1 hS, mul_one, inv_inv]
  exact inv_mul_cancel _

omit [Fintype K] [CharP K 2] in
theorem hf_uG {n : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K} {g : GL (Fin n) K}
    (hg : g ∈ uG σ H) (y z : Fin n → K) :
    hf σ H ((g : Matrix (Fin n) (Fin n) K) *ᵥ y) ((g : Matrix (Fin n) (Fin n) K) *ᵥ z) =
      hf σ H y z := by
  have hu : ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * g = H := by
    have := hg
    simpa [uG, formStab] using this
  have hσ : (fun i => σ (((g : Matrix (Fin n) (Fin n) K) *ᵥ y) i)) =
      (g : Matrix (Fin n) (Fin n) K).map σ *ᵥ fun i => σ (y i) := by
    funext i; exact RingHom.map_mulVec (σ : K →+* K) _ y i
  rw [hf, hf, hσ, dot_mulVec_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hu]

omit [Fintype K] in
/-- The coordinate functionals are unitary slot functionals. -/
theorem slotU_coord {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hHu : IsUnit H.det)
    (r : ℕ) (d : Bool) (a : Fin n) :
    ∃ y, slotU σ H r d y = (Pi.basisFun K (Fin n)).coord a := by
  have hfx : frobV r (ee a : Fin n → K) = ee a := frobV_single r a
  have hcoord : dotL (ee a : Fin n → K) = (Pi.basisFun K (Fin n)).coord a := by
    refine LinearMap.ext fun x => ?_
    simp [dotL, ee, Module.Basis.coord_apply, dotProduct_single]
  cases d
  · refine ⟨σv σ.symm (ee a ᵥ* H⁻¹), ?_⟩
    have e : σv σ (σv σ.symm (ee a ᵥ* H⁻¹)) ᵥ* H = ee a := by
      have : σv σ (σv σ.symm (ee a ᵥ* H⁻¹)) = ee a ᵥ* H⁻¹ := by
        funext i; simp [σv]
      rw [this, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hHu, Matrix.vecMul_one]
    simp only [slotU, Bool.false_eq_true, ↓reduceIte, e, hfx, hcoord]
  · exact ⟨ee a, by simp only [slotU, ↓reduceIte, hfx, hcoord]⟩

/-- **The two-position statement for a special unitary factor**. -/
theorem pair_inv_unit (hF : KProd.InRange Fm 36 12) (i : Fin t) (σ : K ≃+* K)
    (H : Matrix (Fin (ns i)) (Fin (ns i)) K) (hH : Fm i = .unitary σ H)
    (hWitt : ∀ (U : Submodule K (Fin (ns i) → K)) (φ : U →ₗ[K] (Fin (ns i) → K)),
      Function.Injective φ → (∀ y z : U, hf σ H (φ y) (φ z) = hf σ H y z) →
        ∃ g ∈ uG σ H, ∀ y : U, (g : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ (y : Fin (ns i) → K) =
          φ y)
    (rA : ℕ) (dA : Bool) (rB : ℕ) (dB : Bool) : PairInvStmt (Fm := Fm) i rA dA rB dB := by
  intro S _ hSkill v hv
  have hV : (ClForm.unitary σ H : ClForm K (ns i)).Valid := by
    have h := (hF i).1
    rw [hH] at h
    exact h
  obtain ⟨hσ1, hσ, hHs, hHu⟩ := hV
  have hn : 36 ≤ ns i := (hF i).2.1
  set G : (Fin (ns i) → K) → (Fin (ns i) → K) → K := fun y z =>
    ev2 (slotU σ H rA dA y) (slotU σ H rB dB z) v
  set ψA := uψ σ rA dA
  set ψB := uψ σ rB dB
  have Gadd₁ : ∀ y y' z, G (y + y') z = G y z + G y' z := fun y y' z => by
    show ev2 _ _ v = ev2 _ _ v + ev2 _ _ v
    rw [slotU_add, ev2_add_left]
  have Gadd₂ : ∀ y z z', G y (z + z') = G y z + G y z' := fun y z z' => by
    show ev2 _ _ v = ev2 _ _ v + ev2 _ _ v
    rw [slotU_add, ev2_add_right]
  have Gsm₁ : ∀ (s : K) y z, G (s • y) z = ψA s * G y z := fun s y z => by
    show ev2 _ _ v = _ * ev2 _ _ v
    rw [slotU_smul, ev2_smul_left]
  have Gsm₂ : ∀ (s : K) y z, G y (s • z) = ψB s * G y z := fun s y z => by
    show ev2 _ _ v = _ * ev2 _ _ v
    rw [slotU_smul, ev2_smul_right]
  have hswap : ∀ x y : Fin (ns i) → K, hf σ H y x = σ (hf σ H x y) := hf_swap σ H hσ hHs
  -- (1) vanishing on vectors moved by admissible pairs of `SU`
  have hr : ∀ (r : ℕ) (d : Bool) (g : (Fm i).derived),
      sRep (Fm := Fm) 2 (i, r, d) (Pi.mulSingle i g) =
        Matrix.toLinAlgEquiv' (twistDualHom 2 (ns i) r d (g : GL (Fin (ns i)) K) :
          Matrix (Fin (ns i)) (Fin (ns i)) K) := fun r d g => basicRep_mulSingle_eq i r d g
  have hD : ∀ g : GL (Fin (ns i)) K, g ∈ suG σ H → g ∈ (Fm i).derived := fun g hg => by
    rw [hH]; exact hg
  have Gvan : ∀ (k₀ k₁ : GL (Fin (ns i)) K) (m₀ : k₀ ∈ suG σ H) (m₁ : k₁ ∈ suG σ H),
      k₀ ^ 3 = 1 → k₁ ^ 3 = 1 →
      ((k₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
        ((k₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0 →
      ((k₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
        ((k₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0 →
      ∀ y z : Fin (ns i) → K, (k₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ y +
        (k₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
          ((k₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ y) = y →
      (k₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ z +
        (k₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
          ((k₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ z) = z → G y z = 0 := by
    intro k₀ k₁ m₀ m₁ h0 h1 h01 h10 y z hy hz
    have hk := hSkill v hv ⟨k₀, hD _ m₀⟩ ⟨k₁, hD _ m₁⟩ (Subtype.ext h0) (Subtype.ext h1) h01 h10
    rw [hr, hr] at hk
    have e₀ := slotU_comp_eP σ H rA dA (Subgroup.mem_inf.1 m₀).1 h0 hy
    have e₁ := slotU_comp_eP σ H rB dB (Subgroup.mem_inf.1 m₁).1 h1 hz
    show ev2 (slotU σ H rA dA y) (slotU σ H rB dB z) v = 0
    rw [← e₀, ← e₁, ← ev2_map, hk, map_zero]
  -- (2) an orthonormal basis
  obtain ⟨Pm, hPm⟩ := P6bDerTr.unit_frame σ H ⟨hσ1, hσ, hHs, hHu⟩
  set p : Fin (ns i) → Fin (ns i) → K := fun a => (Pm : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ ee a
  have hpp : ∀ a b, hf σ H (p a) (p b) = kd a b := by
    intro a b
    have hσp : (fun j => σ (p a j)) = (Pm : Matrix (Fin (ns i)) (Fin (ns i)) K).map σ *ᵥ ee a := by
      funext j
      simp only [p, ee, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply]
    rw [hf, hσp, dot_mulVec_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPm,
      Matrix.one_mulVec, ee_dot]
    rfl
  have hn4 : 4 ≤ ns i := by omega
  set i0 : Fin (ns i) := ⟨0, by omega⟩
  set i1 : Fin (ns i) := ⟨1, by omega⟩
  set i2 : Fin (ns i) := ⟨2, by omega⟩
  set i3 : Fin (ns i) := ⟨3, by omega⟩
  have d01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have d02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have d03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
  have d12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have d13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
  have d23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  -- the right-linear functional `h(w, -)`
  let hR : (Fin (ns i) → K) → (Fin (ns i) → K) →ₗ[K] K := fun w =>
    ⟨⟨hf σ H w, hf_add_right σ H w⟩, fun a x => hf_smul_right σ H a w x⟩
  have li2 : ∀ x₀ x₁ w₀ w₁ : Fin (ns i) → K, hf σ H w₀ x₀ = 1 → hf σ H w₀ x₁ = 0 →
      hf σ H w₁ x₀ = 0 → hf σ H w₁ x₁ = 1 → LinearIndependent K ![x₀, x₁] := by
    intro x₀ x₁ w₀ w₁ h00 h01 h10 h11
    rw [Fintype.linearIndependent_iff]
    intro c hc l
    have e0 := congrArg (hR w₀) hc
    have e1 := congrArg (hR w₁) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_smul, map_zero, smul_eq_mul] at e0 e1
    change c 0 * hf σ H w₀ x₀ + c 1 * hf σ H w₀ x₁ = 0 at e0
    change c 0 * hf σ H w₁ x₀ + c 1 * hf σ H w₁ x₁ = 0 at e1
    rw [h00, h01] at e0
    rw [h10, h11] at e1
    fin_cases l
    · simpa using e0
    · simpa using e1
  -- (3) hyperbolic pairs in the planes of two orthonormal vectors
  obtain ⟨a₀, ha₀⟩ := exists_trace_eq σ hσ1 hσ (μ := 1) (map_one σ)
  let eB : Fin (ns i) → Fin (ns i) → Fin (ns i) → K := fun x y => p x + p y
  let fB : Fin (ns i) → Fin (ns i) → Fin (ns i) → K := fun x y => a₀ • p x + (1 + a₀) • p y
  have hpp' : ∀ a b, hf σ H (p a) (p b) = if a = b then 1 else 0 := hpp
  have hee : ∀ x y, x ≠ y → hf σ H (eB x y) (eB x y) = 0 := fun x y hxy => by
    simp only [eB, hf_add_left, hf_add_right, hpp', hxy, Ne.symm hxy, ite_true, ite_false,
      add_zero, zero_add]
    exact CharTwo.add_self_eq_zero 1
  have hff : ∀ x y, x ≠ y → hf σ H (fB x y) (fB x y) = 0 := fun x y hxy => by
    simp only [fB, hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hpp', hxy,
      Ne.symm hxy, ite_true, ite_false, mul_zero, add_zero, zero_add, mul_one, map_add, map_one]
    linear_combination ha₀ + (1 + a₀ * σ a₀) * h2
  have hef : ∀ x y, x ≠ y → hf σ H (eB x y) (fB x y) = 1 := fun x y hxy => by
    simp only [eB, fB, hf_add_left, hf_add_right, hf_smul_right, hpp', hxy, Ne.symm hxy,
      ite_true, ite_false, add_zero, zero_add, mul_one]
    linear_combination a₀ * h2
  -- cross-block values
  have hcross : ∀ {x y x' y' : Fin (ns i)}, x ≠ x' → x ≠ y' → y ≠ x' → y ≠ y' →
      ∀ u w : Fin (ns i) → K, u ∈ Submodule.span K {p x, p y} →
        w ∈ Submodule.span K {p x', p y'} → hf σ H u w = 0 := by
    intro x y x' y' h1 h2 h3 h4 u w hu hw
    have key : ∀ g ∈ ({p x, p y} : Set (Fin (ns i) → K)), ∀ w ∈ Submodule.span K {p x', p y'},
        hf σ H g w = 0 := by
      intro g hg w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg hw
        rcases hg with rfl | rfl <;> rcases hw with rfl | rfl <;> simp [hpp', h1, h2, h3, h4]
      | zero => simp [hf]
      | add a b _ _ ha hb => rw [hf_add_right, ha, hb, add_zero]
      | smul c a _ ha => rw [hf_smul_right, ha, mul_zero]
    induction hu using Submodule.span_induction with
    | mem u hu => exact key u hu w hw
    | zero => exact hf_zero_left σ H w
    | add a b _ _ ha hb => rw [hf_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [hf_smul_left, ha, mul_zero]
  have hmemE : ∀ x y, eB x y ∈ Submodule.span K {p x, p y} := fun x y =>
    Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  have hmemF : ∀ x y, fB x y ∈ Submodule.span K {p x, p y} := fun x y =>
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hc01 : ∀ u w, u ∈ Submodule.span K {p i0, p i1} → w ∈ Submodule.span K {p i2, p i3} →
      hf σ H u w = 0 := fun u w => hcross d02 d03 d12 d13 u w
  have hc10 : ∀ u w, u ∈ Submodule.span K {p i2, p i3} → w ∈ Submodule.span K {p i0, p i1} →
      hf σ H u w = 0 := fun u w => hcross d02.symm d12.symm d03.symm d13.symm u w
  have hfe : ∀ x y, x ≠ y → hf σ H (fB x y) (eB x y) = 1 := fun x y hxy => by
    rw [hswap, hef x y hxy, map_one]
  -- (4) vanishing on orthogonal independent pairs
  have hV' : (ClForm.unitary σ H : ClForm K (ns i)).Valid := ⟨hσ1, hσ, hHs, hHu⟩
  have orthVan : ∀ y z : Fin (ns i) → K, LinearIndependent K ![y, z] → hf σ H y z = 0 →
      G y z = 0 := by
    intro y z hli hyz
    have hzy : hf σ H z y = 0 := by rw [hswap, hyz, map_zero]
    obtain ⟨t₀, ht₀⟩ := exists_trace_eq σ hσ1 hσ (μ := hf σ H y y) (by rw [← hswap])
    obtain ⟨t₁, ht₁⟩ := exists_trace_eq σ hσ1 hσ (μ := hf σ H z z) (by rw [← hswap])
    set y' := eB i0 i1 + t₀ • fB i0 i1
    set z' := eB i2 i3 + t₁ • fB i2 i3
    have hmy : y' ∈ Submodule.span K {p i0, p i1} :=
      Submodule.add_mem _ (hmemE _ _) (Submodule.smul_mem _ _ (hmemF _ _))
    have hmz : z' ∈ Submodule.span K {p i2, p i3} :=
      Submodule.add_mem _ (hmemE _ _) (Submodule.smul_mem _ _ (hmemF _ _))
    have hval : ∀ (x w : Fin (ns i)) (tt : K), x ≠ w →
        hf σ H (eB x w + tt • fB x w) (eB x w + tt • fB x w) = tt + σ tt := by
      intro x w tt hxw
      simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hee x w hxw,
        hff x w hxw, hef x w hxw, hfe x w hxw]
      ring
    have hy'y' : hf σ H y' y' = hf σ H y y := by rw [hval i0 i1 t₀ d01, ht₀]
    have hz'z' : hf σ H z' z' = hf σ H z z := by rw [hval i2 i3 t₁ d23, ht₁]
    have hy'z' : hf σ H y' z' = 0 := hc01 _ _ hmy hmz
    have hz'y' : hf σ H z' y' = 0 := hc10 _ _ hmz hmy
    have hli' : LinearIndependent K ![y', z'] := by
      refine li2 _ _ (fB i0 i1) (fB i2 i3) ?_ (hc01 _ _ (hmemF _ _) hmz)
        (hc10 _ _ (hmemF _ _) hmy) ?_
      · simp only [y', hf_add_right, hf_smul_right, hfe i0 i1 d01, hff i0 i1 d01, mul_zero,
          add_zero]
      · simp only [z', hf_add_right, hf_smul_right, hfe i2 i3 d23, hff i2 i3 d23, mul_zero,
          add_zero]
    -- the isometry of the spans, and Witt extension
    set x : Fin 2 → Fin (ns i) → K := ![y, z]
    set x' : Fin 2 → Fin (ns i) → K := ![y', z']
    set U := Submodule.span K (Set.range x)
    set bU := Module.Basis.span hli
    have hbU : ∀ j, (bU j : Fin (ns i) → K) = x j := fun j => by rw [Module.Basis.span_apply]
    set φ : U →ₗ[K] (Fin (ns i) → K) := bU.constr K x'
    have hφ : ∀ u : U, φ u = ∑ j, bU.repr u j • x' j := by
      intro u
      rw [Module.Basis.constr_apply, Finsupp.sum_fintype]
      intro j
      exact zero_smul K _
    have hcoe : ∀ u : U, (u : Fin (ns i) → K) = ∑ j, bU.repr u j • x j := by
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
    have hsq : ∀ (w : Fin 2 → Fin (ns i) → K) (c d : Fin 2 → K),
        hf σ H (∑ j, c j • w j) (∑ j, d j • w j) =
          σ (c 0) * d 0 * hf σ H (w 0) (w 0) + σ (c 0) * d 1 * hf σ H (w 0) (w 1) +
            σ (c 1) * d 0 * hf σ H (w 1) (w 0) + σ (c 1) * d 1 * hf σ H (w 1) (w 1) := by
      intro w c d
      simp only [Fin.sum_univ_two, hf_add_left, hf_add_right, hf_smul_left, hf_smul_right]
      ring
    have hpres : ∀ u w : U, hf σ H (φ u) (φ w) = hf σ H u w := by
      intro u w
      rw [hφ, hφ, hcoe u, hcoe w, hsq, hsq]
      simp only [x, x', Matrix.cons_val_zero, Matrix.cons_val_one, hy'y',
        hz'z', hy'z', hz'y', hyz, hzy]
    obtain ⟨g, hg, hgx⟩ := hWitt U φ hinj hpres
    have hgx' : ∀ j, (g : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ x j = x' j := by
      intro j
      have := hgx (bU j)
      rw [hbU, Module.Basis.constr_basis] at this
      exact this
    have hback : ∀ j, x j = ((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
        x' j := by
      intro j
      rw [← hgx', Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mulVec]
    -- the block elements
    obtain ⟨hT₀, hk₀⟩ := unit_tq hV' (hee i0 i1 d01) (hff i0 i1 d01) (hef i0 i1 d01)
    obtain ⟨hT₁, hk₁⟩ := unit_tq hV' (hee i2 i3 d23) (hff i2 i3 d23) (hef i2 i3 d23)
    have hdot : ∀ u w : Fin (ns i) → K, (σv σ u ᵥ* H) ⬝ᵥ w = hf σ H u w := fun u w => by
      unfold σv; exact hf_dot σ H u w
    have hX01 : ((tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
        ((tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0 := by
      rw [tpairGL_coe, tpairGL_coe]
      refine tpair_sub_mul ?_ ?_ ?_ ?_ <;> rw [hdot] <;>
        exact hc01 _ _ (by first | exact hmemE _ _ | exact hmemF _ _)
          (by first | exact hmemE _ _ | exact hmemF _ _)
    have hX10 : ((tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
        ((tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0 := by
      rw [tpairGL_coe, tpairGL_coe]
      refine tpair_sub_mul ?_ ?_ ?_ ?_ <;> rw [hdot] <;>
        exact hc10 _ _ (by first | exact hmemE _ _ | exact hmemF _ _)
          (by first | exact hmemE _ _ | exact hmemF _ _)
    have hmv₀ : (tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ y' +
        (tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
          ((tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ y') = y' := by
      rw [tpairGL_coe, show y' = (1 : K) • eB i0 i1 + t₀ • fB i0 i1 by rw [one_smul]]
      exact unit_moved hT₀ 1 t₀
    have hmv₁ : (tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ z' +
        (tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
          ((tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ z') = z' := by
      rw [tpairGL_coe, show z' = (1 : K) • eB i2 i3 + t₁ • fB i2 i3 by rw [one_smul]]
      exact unit_moved hT₁ 1 t₁
    obtain ⟨c3₀, x01, mv₀⟩ := conj_mat g (tpairGL_pow_three hT₀) hX01 hmv₀
    obtain ⟨c3₁, x10, mv₁⟩ := conj_mat g (tpairGL_pow_three hT₁) hX10 hmv₁
    have := Gvan _ _ (conj_mem_suG hg hk₀) (conj_mem_suG hg hk₁) c3₀ c3₁ x01 x10 _ _ mv₀ mv₁
    have hb0 : y = ((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ y' :=
      hback 0
    have hb1 : z = ((g⁻¹ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ z' :=
      hback 1
    rw [← hb0, ← hb1] at this
    exact this
  -- (5) coordinates in the orthonormal basis
  have hp_ne : ∀ a b, a ≠ b → G (p a) (p b) = 0 := by
    intro a b hab
    refine orthVan _ _ (li2 _ _ (p a) (p b) ?_ ?_ ?_ ?_) ?_ <;> simp [hpp', hab, Ne.symm hab]
  have hrep : ∀ a b, a ≠ b → G (p a) (p a) = G (p b) (p b) := by
    intro a b hab
    obtain ⟨d, hda, hdb⟩ := hyp_third_plane (by omega : 3 ≤ ns i) a b
    set y := p a + p b
    have hyy : hf σ H y y = 0 := by
      simp only [y, hf_add_left, hf_add_right, hpp', hab, Ne.symm hab, ite_true, ite_false,
        add_zero, zero_add]
      exact CharTwo.add_self_eq_zero 1
    have hyd : hf σ H y (p d) = 0 := by
      simp [y, hf_add_left, hpp', Ne.symm hda, Ne.symm hdb]
    have v1 : G y (p d) = 0 := orthVan _ _ (li2 _ _ (p a) (p d)
      (by simp [y, hf_add_right, hpp', hab]) (by simp [hpp', hda.symm])
      (by simp [y, hf_add_right, hpp', hda, hdb]) (by simp [hpp'])) hyd
    have v2 : G y (y + p d) = 0 := orthVan _ _ (li2 _ _ (p a + p d) (p d)
      (by simp [y, hf_add_left, hf_add_right, hpp', hab, hda, hdb])
      (by
        simp only [y, hf_add_left, hf_add_right, hpp', hab, hda, Ne.symm hda, hdb, 
          ite_true, ite_false, add_zero, zero_add]
        exact CharTwo.add_self_eq_zero 1)
      (by simp [y, hf_add_right, hpp', hda, hdb])
      (by simp [y, hf_add_right, hpp', hda, hdb]))
      (by rw [hf_add_right, hyy, hyd, add_zero])
    rw [Gadd₂, v1, add_zero] at v2
    simp only [y, Gadd₁, Gadd₂, hp_ne a b hab, hp_ne b a (Ne.symm hab), add_zero, zero_add] at v2
    exact eq_of_add_eq_zero2 v2
  set c := G (p i0) (p i0)
  have hG : ∀ a b, G (p a) (p b) = c * kd a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = i0
      · subst ha; simp [kd, c]
      · rw [hrep a i0 ha]; simp [kd, c]
    · rw [hp_ne a b hab]; simp [kd, hab]
  -- (6) the twist condition
  have tw : c ≠ 0 → ∀ s : K, ψA s = ψB (σ s) := by
    intro hc s
    by_cases hs : s = 0
    · simp [hs]
    have hss : σ s ≠ 0 := (map_ne_zero σ).2 hs
    set u := (σ s)⁻¹
    set y := p i0 + s • p i1
    set z := p i0 + u • p i1
    have hyz : hf σ H y z = 0 := by
      simp only [y, z, hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hpp', d01,
        Ne.symm d01, ite_true, ite_false, mul_zero, add_zero, zero_add, mul_one]
      rw [show u * σ s = 1 from inv_mul_cancel₀ hss]
      exact CharTwo.add_self_eq_zero 1
    have hy2 : hf σ H y (p i2) = 0 := by
      simp [y, hf_add_left, hf_smul_left, hpp', d02, d12]
    have v1 : G y (p i2) = 0 := orthVan _ _ (li2 _ _ (p i0) (p i2)
      (by simp [y, hf_add_right, hf_smul_right, hpp', d01])
      (by simp [hpp', d02]) (by simp [y, hf_add_right, hf_smul_right, hpp', d02.symm, d12.symm])
      (by simp [hpp'])) hy2
    have v2 : G y (z + p i2) = 0 := orthVan _ _ (li2 _ _ (p i0 + p i2) (p i2)
      (by simp [y, hf_add_left, hf_add_right, hf_smul_right, hpp', d01, d02.symm, d12.symm])
      (by
        simp only [z, hf_add_left, hf_add_right, hf_smul_right, hpp', d01, d02, Ne.symm d02,
          Ne.symm d12, ite_true, ite_false, mul_zero, add_zero, zero_add]
        exact CharTwo.add_self_eq_zero 1)
      (by simp [y, hf_add_right, hf_smul_right, hpp', d02.symm, d12.symm])
      (by simp [z, hf_add_right, hf_smul_right, hpp', d02.symm, d12.symm]))
      (by rw [hf_add_right, hyz, hy2, add_zero])
    rw [Gadd₂, v1, add_zero] at v2
    simp only [y, z, Gadd₁, Gadd₂, Gsm₁, Gsm₂, hG, kd, d01, Ne.symm d01, ite_true, ite_false,
      mul_one, mul_zero, add_zero, zero_add] at v2
    have h1 : c * (1 + ψA s * ψB u) = 0 := by linear_combination v2
    have h3 : ψA s * ψB u = 1 := by
      have := (mul_eq_zero.1 h1).resolve_left hc
      linear_combination this - h2
    have hu : ψB u * ψB (σ s) = 1 := by
      rw [← map_mul, show u * σ s = 1 from inv_mul_cancel₀ hss, map_one]
    calc ψA s = ψA s * (ψB u * ψB (σ s)) := by rw [hu, mul_one]
      _ = ψB (σ s) := by rw [← mul_assoc, h3, one_mul]
  -- (7) the global formula `G(y, z) = c ψ_B(h(y, z))`
  set Pi' := (((Pm⁻¹ : GL (Fin (ns i)) K)) : Matrix (Fin (ns i)) (Fin (ns i)) K)
  have hexp : ∀ y : Fin (ns i) → K, y = ∑ a, (Pi' *ᵥ y) a • p a := by
    intro y
    have e : ∑ a, (Pi' *ᵥ y) a • p a =
        (Pm : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ (Pi' *ᵥ y) := by
      simp only [p, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
      rw [sum_single_eq]
    rw [e, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  have GsumL : ∀ (f : Fin (ns i) → Fin (ns i) → K) z, G (∑ a, f a) z = ∑ a, G (f a) z :=
    fun f z => map_sum (AddMonoidHom.mk' (fun y => G y z) (fun y y' => Gadd₁ y y' z)) f _
  have GsumR : ∀ (f : Fin (ns i) → Fin (ns i) → K) y, G y (∑ a, f a) = ∑ a, G y (f a) :=
    fun f y => map_sum (AddMonoidHom.mk' (fun z => G y z) (fun z z' => Gadd₂ y z z')) f _
  have hsumL : ∀ (f : Fin (ns i) → Fin (ns i) → K) z, hf σ H (∑ a, f a) z = ∑ a, hf σ H (f a) z :=
    fun f z => map_sum (AddMonoidHom.mk' (fun y => hf σ H y z) (fun y y' => hf_add_left σ H y y' z))
      f _
  have hsumR : ∀ (f : Fin (ns i) → Fin (ns i) → K) y, hf σ H y (∑ a, f a) = ∑ a, hf σ H y (f a) :=
    fun f y => map_sum (AddMonoidHom.mk' (fun z => hf σ H y z)
      (fun z z' => hf_add_right σ H y z z'))
      f _
  have formula : ∀ y z : Fin (ns i) → K, G y z = c * ψB (hf σ H y z) := by
    intro y z
    have hGexp : G y z = ∑ a, ψA ((Pi' *ᵥ y) a) * (ψB ((Pi' *ᵥ z) a) * c) := by
      conv_lhs => rw [hexp y, hexp z]
      rw [GsumL]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Gsm₁, GsumR]
      congr 1
      simp only [Gsm₂, hG, kd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    have hfexp : hf σ H y z = ∑ a, σ ((Pi' *ᵥ y) a) * (Pi' *ᵥ z) a := by
      conv_lhs => rw [hexp y, hexp z]
      rw [hsumL]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hf_smul_left, hsumR]
      congr 1
      simp only [hf_smul_right, hpp', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    rw [hGexp, hfexp, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hc : c = 0
    · simp [hc]
    rw [tw hc, map_mul]
    ring
  -- (8) invariance
  refine (Representation.mem_invariants _ _).2 fun x => ?_
  have hgU : ((x i : (Fm i).derived) : GL (Fin (ns i)) K) ∈ uG σ H := by
    have h := (x i).2
    have hsub : ∀ g : GL (Fin (ns i)) K, g ∈ (Fm i).derived → g ∈ uG σ H := fun g hg => by
      rw [hH] at hg; exact (Subgroup.mem_inf.1 hg).1
    exact hsub _ h
  rw [← sub_eq_zero]
  apply sep_coord2 (Pi.basisFun K (Fin (ns i))) (Pi.basisFun K (Fin (ns i)))
  intro b b'
  obtain ⟨yb, hyb⟩ := slotU_coord σ H hHu rA dA b
  obtain ⟨yb', hyb'⟩ := slotU_coord σ H hHu rB dB b'
  rw [← hyb, ← hyb', map_sub, sub_eq_zero, Representation.tprod_apply, ev2_map]
  simp only [sRep, basicRep_apply_eq]
  rw [slotU_comp σ H rA dA hgU, slotU_comp σ H rB dB hgU]
  change G _ _ = G _ _
  rw [formula, formula, hf_uG ((uG σ H).inv_mem hgU)]

end UnitPair

end GroupIso.W4PrA
