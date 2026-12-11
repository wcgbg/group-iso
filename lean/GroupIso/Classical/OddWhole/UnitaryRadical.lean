import GroupIso.Classical.OddWhole.UnitaryRadNat
import GroupIso.Classical.OddWhole.UnitaryLeviAux

/-!
# `family:odd-whole-hom`, special unitary factors: cocycles on the radical

The two radical calculations of the proof of `family:odd-whole-hom` for special unitary factors,
in the coordinates `E ⊕ Z ⊕ E^∨` of `UnitaryStd.lean` (namespace `GroupIso.Classical.P6Unit`). A
cocycle on the parabolic `P₀ = ⟨ℓ(A), u(X, B)⟩` that vanishes on the Levi `{ℓ(A) : det A ∈ K₀}`:

* `unitary_radical_center` (`family:odd-whole-hom`): agrees on the center `u(0, B)` of the
  radical with the coboundary of a Levi-fixed vector (the first-half projector);
* `unitary_radical_odd` (`family:odd-whole-hom`): if it also vanishes on the center, it
  agrees on the elements `u(X, 0)` with the coboundary of a vector fixed by the Levi and the
  center (the constant matrix `D₀` supported on `Z`, or `v₀ ∈ Z` for a natural coefficient).

Both are proved. The modules without dual factors are treated in `UnitaryRadNat.lean`; the
others reduce to them "by the form identifications" (`family:odd-whole-hom`): on `SU(σ, J)`,
`(g^{[r]})^{-t} = (Jᵀ)^{[r]} g^{[r+f]} ((J⁻¹)ᵀ)^{[r]}` with `σ = Frob^f` (`tdI_true_conj`), and the
two properties pass along isomorphisms of modules of the parabolic (`radCenterProp_of_equiv`,
`radOddProp_of_equiv`).
-/

namespace GroupIso.Classical.P6Unit

open Matrix GroupIso.Classical

variable {K : Type} [Field K] {m k : ℕ}

/-! ## Transfer along isomorphisms of modules of the parabolic -/

section Transfer

variable {σ : K ≃+* K} {HZ : Matrix (Fin k) (Fin k) K} {W W' : Type*} [AddCommGroup W]
  [Module K W] [AddCommGroup W'] [Module K W'] {ρ : Representation K (GL (Idx m k) K) W}
  {ρ' : Representation K (GL (Idx m k) K) W'}

theorem centerSet_subset_parab : centerSet σ ⊆ (parab m k σ HZ : Set (GL (Idx m k) K)) :=
  fun _ hg => radSet_subset_parab σ HZ (centerSet_subset_radSet σ HZ hg)

theorem radXSet_subset_parab : radXSet σ HZ ⊆ (parab m k σ HZ : Set (GL (Idx m k) K)) :=
  fun _ hg => radSet_subset_parab σ HZ (radXSet_subset_radSet σ HZ hg)

theorem cocOn_equiv (e : W ≃+ W') (he : ∀ g ∈ parab m k σ HZ, ∀ w, e (ρ g w) = ρ' g (e w))
    {c : GL (Idx m k) K → W} (hc : CocOn ρ (parab m k σ HZ) c) :
    CocOn ρ' (parab m k σ HZ) (fun g => e (c g)) := fun g hg g' hg' => by
  simp only [hc g hg g' hg', map_add, he g hg]

/-- The center property passes along an additive isomorphism equivariant on `P₀`. -/
theorem radCenterProp_of_equiv (e : W ≃+ W')
    (he : ∀ g ∈ parab m k σ HZ, ∀ w, e (ρ g w) = ρ' g (e w)) (h : RadCenterProp ρ' σ HZ) :
    RadCenterProp ρ σ HZ := by
  intro c hc hL
  obtain ⟨b, hbL, hbC⟩ := h (fun g => e (c g)) (cocOn_equiv e he hc)
    (fun g hg => by simp [hL g hg])
  refine ⟨e.symm b, fun g hg => e.injective ?_, fun g hg => e.injective ?_⟩
  · rw [he g (leviSub_le_parab σ HZ hg), AddEquiv.apply_symm_apply, hbL g hg]
  · rw [hbC g hg, map_sub, he g (centerSet_subset_parab hg), AddEquiv.apply_symm_apply]

/-- The odd property passes along an additive isomorphism equivariant on `P₀`. -/
theorem radOddProp_of_equiv (e : W ≃+ W')
    (he : ∀ g ∈ parab m k σ HZ, ∀ w, e (ρ g w) = ρ' g (e w)) (h : RadOddProp ρ' σ HZ) :
    RadOddProp ρ σ HZ := by
  intro c hc hL hC
  obtain ⟨D, hDL, hDC, hDX⟩ := h (fun g => e (c g)) (cocOn_equiv e he hc)
    (fun g hg => by simp [hL g hg]) (fun g hg => by simp [hC g hg])
  refine ⟨e.symm D, fun g hg => e.injective ?_, fun g hg => e.injective ?_,
    fun g hg => e.injective ?_⟩
  · rw [he g (leviSub_le_parab σ HZ hg), AddEquiv.apply_symm_apply, hDL g hg]
  · rw [he g (centerSet_subset_parab hg), AddEquiv.apply_symm_apply, hDC g hg]
  · rw [hDX g hg, map_sub, he g (radXSet_subset_parab hg), AddEquiv.apply_symm_apply]

end Transfer

/-! ## The form identifications -/

section Form

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Y ↦ M₁' Y M₂'ᵀ`, an additive isomorphism of matrices. -/
def sandEquiv {M₁ M₁' M₂ M₂' : Matrix ι ι K} (h₁ : M₁ * M₁' = 1) (h₁' : M₁' * M₁ = 1)
    (h₂ : M₂ * M₂' = 1) (h₂' : M₂' * M₂ = 1) : Matrix ι ι K ≃+ Matrix ι ι K where
  toFun Y := M₁' * Y * M₂'ᵀ
  invFun Y := M₁ * Y * M₂ᵀ
  left_inv Y := by
    simp only [← Matrix.mul_assoc, h₁, Matrix.one_mul]
    rw [Matrix.mul_assoc, ← Matrix.transpose_mul, h₂, Matrix.transpose_one, Matrix.mul_one]
  right_inv Y := by
    simp only [← Matrix.mul_assoc, h₁', Matrix.one_mul]
    rw [Matrix.mul_assoc, ← Matrix.transpose_mul, h₂', Matrix.transpose_one, Matrix.mul_one]
  map_add' Y Y' := by simp [Matrix.mul_add, Matrix.add_mul]

/-- `v ↦ M' v`, an additive isomorphism of vectors. -/
def mulVecEquiv {M M' : Matrix ι ι K} (h : M * M' = 1) (h' : M' * M = 1) :
    (ι → K) ≃+ (ι → K) where
  toFun v := M' *ᵥ v
  invFun v := M *ᵥ v
  left_inv v := by simp only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  right_inv v := by simp only [Matrix.mulVec_mulVec, h', Matrix.one_mulVec]
  map_add' v w := Matrix.mulVec_add _ _ _

theorem sandwich_conj {M₁ M₁' M₂ M₂' : Matrix ι ι K} (h₁' : M₁' * M₁ = 1) (h₂' : M₂' * M₂ = 1)
    (T₁ T₂ Y : Matrix ι ι K) :
    M₁' * ((M₁ * T₁ * M₁') * Y * (M₂ * T₂ * M₂')ᵀ) * M₂'ᵀ = T₁ * (M₁' * Y * M₂'ᵀ) * T₂ᵀ := by
  have h2t : M₂ᵀ * M₂'ᵀ = 1 := by rw [← Matrix.transpose_mul, h₂', Matrix.transpose_one]
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [← Matrix.mul_assoc, h₁', Matrix.one_mul]
  rw [Matrix.mul_assoc _ M₂ᵀ M₂'ᵀ, h2t, Matrix.mul_one]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **The form identification** (`family:odd-whole-hom`, "Duals follow by the form identifications").
On `SU(σ, J)`, `σ = Frob^f`, `J J' = J' J = 1`, the contragredient twist is a conjugate of a
natural twist: `(g^{[r]})^{-t} = (Jᵀ)^{[r]} g^{[r+f]} (J'ᵀ)^{[r]}`. -/
theorem tdI_true_conj {f : ℕ} (σ : K ≃+* K) (hf : ∀ x, σ x = iterateFrobenius K p f x)
    {J J' : Matrix ι ι K} (hJ'J : J' * J = 1) (r : ℕ) {g : GL ι K} (hg : g ∈ suI σ J) :
    ((tdI p r true g : GL ι K) : Matrix ι ι K) =
      Jᵀ.map (iterateFrobenius K p r) * ((tdI p (r + f) false g : GL ι K) : Matrix ι ι K) *
        J'ᵀ.map (iterateFrobenius K p r) := by
  have h1 : (J' * cT σ (g : Matrix ι ι K) * J) * (g : Matrix ι ι K) = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (cT σ _), hg.1, hJ'J]
  have hinv : ((g⁻¹ : GL ι K) : Matrix ι ι K) = J' * cT σ (g : Matrix ι ι K) * J := by
    rw [Matrix.coe_units_inv]
    exact Matrix.inv_eq_left_inv h1
  rw [tdI_true_val, tdI_false_val, hinv, ← Matrix.transpose_map, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc]
  congr 2
  ext a b
  simp only [Matrix.map_apply, Matrix.transpose_apply, cT_apply, hf]
  rw [iterateFrobenius_comp_apply, add_comm]

/-- `V^{[r]}_d` restricted to `SU(σ, J)` is a conjugate of a natural twist `V^{[r']}`. -/
theorem tdI_conj_nat {f : ℕ} (σ : K ≃+* K) (hf : ∀ x, σ x = iterateFrobenius K p f x)
    {J J' : Matrix ι ι K} (hJJ' : J * J' = 1) (hJ'J : J' * J = 1) (r : ℕ) (d : Bool) :
    ∃ (r' : ℕ) (M M' : Matrix ι ι K), M * M' = 1 ∧ M' * M = 1 ∧ ∀ g ∈ suI σ J,
      ((tdI p r d g : GL ι K) : Matrix ι ι K) =
        M * ((tdI p r' false g : GL ι K) : Matrix ι ι K) * M' := by
  cases d
  · exact ⟨r, 1, 1, by simp, by simp, fun g _ => by simp⟩
  · refine ⟨r + f, Jᵀ.map (iterateFrobenius K p r), J'ᵀ.map (iterateFrobenius K p r), ?_, ?_,
      fun g hg => tdI_true_conj σ hf hJ'J r hg⟩
    · rw [← Matrix.map_mul, ← Matrix.transpose_mul, hJ'J, Matrix.transpose_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, ← Matrix.transpose_mul, hJJ', Matrix.transpose_one,
        Matrix.map_one _ (map_zero _) (map_one _)]

end Form

theorem stdJ_mul_inv (HZ : Matrix (Fin k) (Fin k) K) (hdet : IsUnit HZ.det) :
    stdJ (m := m) HZ * blk3 0 0 1 0 HZ⁻¹ 0 1 0 0 = 1 := by
  rw [stdJ, blk3_mul, blk3_one]
  refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_nonsing_inv _ hdet]

theorem inv_mul_stdJ (HZ : Matrix (Fin k) (Fin k) K) (hdet : IsUnit HZ.det) :
    blk3 0 0 1 0 HZ⁻¹ 0 1 0 0 * stdJ (m := m) HZ = 1 := by
  rw [stdJ, blk3_mul, blk3_one]
  refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [Matrix.nonsing_inv_mul _ hdet]

variable [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Step of `family:odd-whole-hom`: the matching calculation on the center of the unitary
radical** (`family:odd-whole-hom`, "Normalize a cocycle on the Levi. Its first radical grade is an
additive equivariant map from the parameter module; Lemma family:parabolic-hom leaves only the top
map `Z ↦ aZ^{[i]}` when the two twists match, and none otherwise. This value is the coboundary of
the first-half projector. ... For even unitary groups the parameter is antihermitian and its
prime-field components are `E^{[s]} ⊗_K E^{[s+f]}`; the identical matching calculation gives the
same conclusion"; `family:odd-whole-hom`, "The center `u(0, B)` belongs to the normalized even group"). In
the coordinates `E ⊕ Z ⊕ E^∨` with Gram matrix `stdJ HZ`, `m ≥ 32`: for every module
`V^{[r₁]}_{d₁} ⊗ V^{[r₂]}_{d₂}` and `V^{[r]}_d`, a cocycle on `P₀` vanishing on the Levi
`{ℓ(A) : det A ∈ K₀}` agrees on the center `u(0, B)` (`Bᴴ = -B`, the antihermitian parameter
module) with the coboundary of a Levi-fixed vector.

Proved. The dual factors are moved to natural ones through the form (`tdI_conj_nat`); for natural
factors (`radCenter_pair_nat`, `radCenter_vec_nat`) the central element `ℓ(-I)` kills the blocks
joining `Z` with `E ⊕ E^∨`, and the remaining blocks are additive equivariant maps from
`Antiherm_m(K)`, whose prime-field components are `E^{[s]} ⊗ E^{[s+f]}` (`antiherm_components`):
the targets with a dual factor and the trivial targets receive none (`antiherm_dual_zero`,
`antiherm_triv_zero`), and the block `(E, E)` receives only `B ↦ κ B^{[r₁]}`, when
`r₂ ≡ r₁ + f` (`antiherm_nat`), the coboundary of `κ` times the identity in the block `(E^∨, E)`.
Only `m ≥ 6` is used; the anisotropy of `H_Z` is not. -/
theorem unitary_radical_center (hp : p ≠ 2) (hm : 32 ≤ m) (σ : K ≃+* K)
    (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K) (HZ : Matrix (Fin k) (Fin k) K)
    (hHZ : cT σ HZ = HZ) (hdet : IsUnit HZ.det)
    (haniso : ∀ z : Fin k → K, z ≠ 0 → (fun a => σ (z a)) ⬝ᵥ HZ *ᵥ z ≠ 0) :
    (∀ (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool), RadCenterProp (m := m) (pairRepI p r₁ d₁ r₂ d₂) σ HZ) ∧
      ∀ (r : ℕ) (d : Bool), RadCenterProp (m := m) (vecRepI p r d) σ HZ := by
  let _ := haniso
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hp
  obtain ⟨f, hf⟩ := exists_frob_eq (p := p) σ
  have hJJ' := stdJ_mul_inv (m := m) HZ hdet
  have hJ'J := inv_mul_stdJ (m := m) HZ hdet
  have hP : ∀ g ∈ parab m k σ HZ, g ∈ suI σ (stdJ HZ) :=
    fun g hg => parab_le_suI σ hσ HZ hHZ hdet h2 hg
  refine ⟨fun r₁ d₁ r₂ d₂ => ?_, fun r d => ?_⟩
  · obtain ⟨r₁', M₁, M₁', h₁, h₁', hT₁⟩ := tdI_conj_nat (p := p) σ hf hJJ' hJ'J r₁ d₁
    obtain ⟨r₂', M₂, M₂', h₂, h₂', hT₂⟩ := tdI_conj_nat (p := p) σ hf hJJ' hJ'J r₂ d₂
    refine radCenterProp_of_equiv (ρ' := pairRepI p r₁' false r₂' false)
      (sandEquiv h₁ h₁' h₂ h₂') (fun g hg Y => ?_)
      (radCenter_pair_nat hp (by omega) σ hσ hσ1 hf HZ r₁' r₂')
    show M₁' * (((tdI p r₁ d₁ g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) * Y *
        ((tdI p r₂ d₂ g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K)ᵀ) * M₂'ᵀ =
      ((tdI p r₁' false g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) * (M₁' * Y * M₂'ᵀ) *
        ((tdI p r₂' false g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K)ᵀ
    rw [hT₁ g (hP g hg), hT₂ g (hP g hg), sandwich_conj h₁' h₂']
  · obtain ⟨r', M, M', h, h', hT⟩ := tdI_conj_nat (p := p) σ hf hJJ' hJ'J r d
    refine radCenterProp_of_equiv (ρ' := vecRepI p r' false) (mulVecEquiv h h')
      (fun g hg v => ?_) (radCenter_vec_nat hp (by omega) σ hσ hσ1 hf HZ r')
    show M' *ᵥ (((tdI p r d g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) *ᵥ v) =
      ((tdI p r' false g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) *ᵥ (M' *ᵥ v)
    rw [hT g (hP g hg), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h', Matrix.one_mul]

/-- **Step of `family:odd-whole-hom`: the radical calculation of the odd-dimensional unitary
case** (`family:odd-whole-hom`). In the coordinates `E ⊕ Z ⊕ E^∨` with Gram matrix
`stdJ HZ`, `m ≥ 32`: for every module `V^{[r₁]}_{d₁} ⊗ V^{[r₂]}_{d₂}` and `V^{[r]}_d`, a cocycle on
`P₀` vanishing on the Levi and on the center `u(0, B)` agrees on the elements `u(X, 0)`,
`X ∈ Hom_K(Z, E)`, with the coboundary of a vector fixed by the Levi and the center.

The paper's argument (`family:odd-whole-hom`): the commuting identities with the center force the
blocks `(Z, E), (E^∨, Z), (E^∨, E)` (the paper's `(2,1), (2,3), (3,1)` in the order
`E, E^∨, Z`) to zero; the remaining diagonal blocks are additive in `X` and vanish by the central
sign `ℓ(-I)` (which sends `X` to `-X`), since `p` is odd; natural intertwiner matching leaves
`X^{[j]} D₀` and `D₁ (X^{[i]})ᴴ` in the blocks `(E, Z)` and `(Z, E^∨)`; comparing the two
multiplication orders forces `D₁ = D₀ (H_Z^{[i]})⁻¹`, and the remaining top block is then the
coboundary of the constant matrix `D₀` supported on `Z`. For a natural coefficient the same
equations leave `X^{[i]} v₀`, the coboundary of `v₀ ∈ Z^{[i]}` (`family:odd-whole-hom`); duals follow by
the form identifications.

Proved, following that argument: the dual factors are moved to natural ones through the form
(`tdI_conj_nat`, `family:odd-whole-hom`), and for natural factors `radOdd_pair_nat` and
`radOdd_vec_nat` carry out the block calculation (in the module `X ↦ T₁ X T₂ᵀ` the vanishing
blocks are `(E^∨, E^∨)`, `(E^∨, Z)`, `(Z, E^∨)`, and the two multiplication orders give `P = D`
for the blocks `X^{[r₁]} D` and `P (X^{[r₂]})ᵀ`). Only `m ≥ 4` is used; the anisotropy of `H_Z` is
not. -/
theorem unitary_radical_odd (hp : p ≠ 2) (hm : 32 ≤ m) (σ : K ≃+* K)
    (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K) (HZ : Matrix (Fin k) (Fin k) K)
    (hHZ : cT σ HZ = HZ) (hdet : IsUnit HZ.det)
    (haniso : ∀ z : Fin k → K, z ≠ 0 → (fun a => σ (z a)) ⬝ᵥ HZ *ᵥ z ≠ 0) :
    (∀ (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool), RadOddProp (m := m) (pairRepI p r₁ d₁ r₂ d₂) σ HZ) ∧
      ∀ (r : ℕ) (d : Bool), RadOddProp (m := m) (vecRepI p r d) σ HZ := by
  let _ := haniso
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_odd hp
  obtain ⟨f, hf⟩ := exists_frob_eq (p := p) σ
  have hJJ' := stdJ_mul_inv (m := m) HZ hdet
  have hJ'J := inv_mul_stdJ (m := m) HZ hdet
  have hP : ∀ g ∈ parab m k σ HZ, g ∈ suI σ (stdJ HZ) :=
    fun g hg => parab_le_suI σ hσ HZ hHZ hdet h2 hg
  refine ⟨fun r₁ d₁ r₂ d₂ => ?_, fun r d => ?_⟩
  · obtain ⟨r₁', M₁, M₁', h₁, h₁', hT₁⟩ := tdI_conj_nat (p := p) σ hf hJJ' hJ'J r₁ d₁
    obtain ⟨r₂', M₂, M₂', h₂, h₂', hT₂⟩ := tdI_conj_nat (p := p) σ hf hJJ' hJ'J r₂ d₂
    refine radOddProp_of_equiv (ρ' := pairRepI p r₁' false r₂' false)
      (sandEquiv h₁ h₁' h₂ h₂') (fun g hg Y => ?_)
      (radOdd_pair_nat hp (by omega) σ hσ hσ1 HZ hHZ hdet r₁' r₂')
    show M₁' * (((tdI p r₁ d₁ g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) * Y *
        ((tdI p r₂ d₂ g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K)ᵀ) * M₂'ᵀ =
      ((tdI p r₁' false g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) * (M₁' * Y * M₂'ᵀ) *
        ((tdI p r₂' false g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K)ᵀ
    rw [hT₁ g (hP g hg), hT₂ g (hP g hg), sandwich_conj h₁' h₂']
  · obtain ⟨r', M, M', h, h', hT⟩ := tdI_conj_nat (p := p) σ hf hJJ' hJ'J r d
    refine radOddProp_of_equiv (ρ' := vecRepI p r' false) (mulVecEquiv h h')
      (fun g hg v => ?_) (radOdd_vec_nat hp (by omega) σ hσ hσ1 HZ hHZ hdet r')
    show M' *ᵥ (((tdI p r d g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) *ᵥ v) =
      ((tdI p r' false g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) *ᵥ (M' *ᵥ v)
    rw [hT g (hP g hg), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h', Matrix.one_mul]

end GroupIso.Classical.P6Unit
