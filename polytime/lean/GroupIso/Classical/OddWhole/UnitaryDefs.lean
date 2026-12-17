import GroupIso.Classical.OddWhole.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# `family:odd-whole-hom`, special unitary factors: matrix groups on a general index type

Helpers for `GroupIso.Classical.odd_whole_hom_unitary` (`family:odd-whole-hom`), in the namespace
`GroupIso.Classical.P6Unit`.

* The `σ`-conjugate transpose `cT σ A = (A^σ)ᵀ`, the special unitary group `suI σ J` of a Gram
  matrix `J` on a finite index type `ι`, and the modules of `FactorH1` on that index type: the
  Frobenius twists `frobI`, the contragredient `dualI`, the tensor products `pairRepI` of two
  basic modules and the basic modules `vecRepI`. `AllH1 p Γ` says that a subgroup `Γ ≤ GL(ι, K)`
  has no first cohomology on any of them.
* `factorH1_of_allH1`: `FactorH1` of a unitary factor is `AllH1` of `suI σ H = suG σ H`.
* `allH1_conj`: `AllH1` is invariant under a change of basis `Q`, `Qᴴ H₁ Q = H₂`, possibly to
  another index type.
* `h1Zero_of_finiteIndex`: restriction to a subgroup of index invertible in `K` is injective on
  `H^1` (the averaging argument of `group:restriction-average`, `group:cohomology-proof`, for
  representations over `K`).
* `h1Zero_comp_iff`: `H^1(S, W) = 0` for `S ≤ GL(ι, K)` in terms of functions on `GL(ι, K)` that
  are cocycles on `S` (`CocOn`).
-/

namespace GroupIso.Classical.P6Unit

open Matrix GroupIso.Classical

/-! ## The `σ`-conjugate transpose -/

section CT

variable {K : Type} [Field K]

/-- The `σ`-conjugate transpose `Aᴴ = (A^σ)ᵀ`. -/
def cT (σ : K ≃+* K) {α β : Type*} (A : Matrix α β K) : Matrix β α K := (A.map σ)ᵀ

@[simp] theorem cT_apply (σ : K ≃+* K) {α β : Type*} (A : Matrix α β K) (i : β) (j : α) :
    cT σ A i j = σ (A j i) := rfl

theorem cT_mul (σ : K ≃+* K) {α β γ : Type*} [Fintype β] (A : Matrix α β K) (B : Matrix β γ K) :
    cT σ (A * B) = cT σ B * cT σ A := by
  ext i j
  simp [Matrix.mul_apply, map_sum, mul_comm]

@[simp] theorem cT_one (σ : K ≃+* K) {α : Type*} [DecidableEq α] :
    cT σ (1 : Matrix α α K) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]

@[simp] theorem cT_zero (σ : K ≃+* K) {α β : Type*} : cT σ (0 : Matrix α β K) = 0 := by
  ext i j
  simp

theorem cT_add (σ : K ≃+* K) {α β : Type*} (A B : Matrix α β K) :
    cT σ (A + B) = cT σ A + cT σ B := by
  ext i j
  simp

theorem cT_neg (σ : K ≃+* K) {α β : Type*} (A : Matrix α β K) : cT σ (-A) = -cT σ A := by
  ext i j
  simp

theorem cT_sub (σ : K ≃+* K) {α β : Type*} (A B : Matrix α β K) :
    cT σ (A - B) = cT σ A - cT σ B := by
  ext i j
  simp

theorem cT_smul (σ : K ≃+* K) {α β : Type*} (c : K) (A : Matrix α β K) :
    cT σ (c • A) = σ c • cT σ A := by
  ext i j
  simp

theorem cT_cT {σ : K ≃+* K} (hσ : ∀ x, σ (σ x) = x) {α β : Type*} (A : Matrix α β K) :
    cT σ (cT σ A) = A := by
  ext i j
  simp [hσ]

end CT

/-! ## Special unitary groups on a general index type -/

section SU

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `SU(σ, J) = {g : gᴴ J g = J, det g = 1}` on `K^ι`. -/
def suI (σ : K ≃+* K) (J : Matrix ι ι K) : Subgroup (GL ι K) where
  carrier := {g | cT σ (g : Matrix ι ι K) * J * g = J ∧ (g : Matrix ι ι K).det = 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, cT_mul]
      calc cT σ (h : Matrix ι ι K) * cT σ (g : Matrix ι ι K) * J * ((g : Matrix ι ι K) * h)
          = cT σ (h : Matrix ι ι K) * (cT σ (g : Matrix ι ι K) * J * g) * h := by
            simp only [Matrix.mul_assoc]
        _ = J := by rw [hg.1, hh.1]
    · rw [Units.val_mul, det_mul, hg.2, hh.2, one_mul]
  inv_mem' {g} hg := by
    have e1 : (g : Matrix ι ι K) * ((g⁻¹ : GL ι K) : Matrix ι ι K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have e2 : cT σ ((g⁻¹ : GL ι K) : Matrix ι ι K) * cT σ (g : Matrix ι ι K) = 1 := by
      rw [← cT_mul, e1, cT_one]
    refine ⟨?_, ?_⟩
    · calc cT σ ((g⁻¹ : GL ι K) : Matrix ι ι K) * J * ((g⁻¹ : GL ι K) : Matrix ι ι K)
          = cT σ ((g⁻¹ : GL ι K) : Matrix ι ι K) * (cT σ (g : Matrix ι ι K) * J * g) *
              ((g⁻¹ : GL ι K) : Matrix ι ι K) := by rw [hg.1]
        _ = J := by
          simp only [← Matrix.mul_assoc]
          rw [e2, Matrix.one_mul, Matrix.mul_assoc, e1, Matrix.mul_one]
    · have := congrArg Matrix.det e1
      rw [det_mul, hg.2, one_mul, det_one] at this
      exact this

theorem mem_suI {σ : K ≃+* K} {J : Matrix ι ι K} {g : GL ι K} :
    g ∈ suI σ J ↔ cT σ (g : Matrix ι ι K) * J * g = J ∧ (g : Matrix ι ι K).det = 1 := Iff.rfl

end SU

/-! ## The modules of `FactorH1` on a general index type -/

section Reps

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The Frobenius twist `g ↦ g^{[r]}` (entrywise `p^r`-th power). -/
noncomputable def frobI (r : ℕ) : GL ι K →* GL ι K :=
  Matrix.GeneralLinearGroup.map (iterateFrobenius K p r)

@[simp] theorem frobI_val (r : ℕ) (g : GL ι K) :
    ((frobI p r g : GL ι K) : Matrix ι ι K) = (g : Matrix ι ι K).map (iterateFrobenius K p r) :=
  rfl

variable (ι) in
/-- The contragredient `g ↦ g^{-t}`. -/
noncomputable def dualI : GL ι K →* GL ι K where
  toFun g := ⟨((g⁻¹ : GL ι K) : Matrix ι ι K)ᵀ, (g : Matrix ι ι K)ᵀ,
    by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel]; simp,
    by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel]; simp⟩
  map_one' := by ext i j; simp [Matrix.one_apply, eq_comm]
  map_mul' g h := by
    ext i j
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

@[simp] theorem dualI_val (g : GL ι K) :
    ((dualI ι g : GL ι K) : Matrix ι ι K) = ((g⁻¹ : GL ι K) : Matrix ι ι K)ᵀ := rfl

/-- A basic factor action: `V^{[r]}` (`d = false`) or its dual (`d = true`). -/
noncomputable def tdI (r : ℕ) (d : Bool) : GL ι K →* GL ι K :=
  if d then (dualI ι).comp (frobI p r) else frobI p r

@[simp] theorem tdI_false_val (r : ℕ) (g : GL ι K) :
    ((tdI p r false g : GL ι K) : Matrix ι ι K) = (g : Matrix ι ι K).map (iterateFrobenius K p r) :=
  rfl

@[simp] theorem tdI_true_val (r : ℕ) (g : GL ι K) :
    ((tdI p r true g : GL ι K) : Matrix ι ι K) =
      (((g⁻¹ : GL ι K) : Matrix ι ι K).map (iterateFrobenius K p r))ᵀ := by
  show (((frobI p r g)⁻¹ : GL ι K) : Matrix ι ι K)ᵀ = _
  rw [← map_inv]
  rfl

/-- The tensor product `V_A ⊗ V_B` in its tensor basis: `X ↦ A(g) X B(g)ᵀ`. -/
noncomputable def mpRep {G : Type*} [Group G] (A B : G →* GL ι K) :
    Representation K G (Matrix ι ι K) where
  toFun g :=
    { toFun := fun X => ((A g : GL ι K) : Matrix ι ι K) * X * ((B g : GL ι K) : Matrix ι ι K)ᵀ
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  map_one' := by ext X : 1; simp
  map_mul' g h := by ext X : 1; simp [Matrix.mul_assoc, Matrix.transpose_mul]

@[simp] theorem mpRep_apply {G : Type*} [Group G] (A B : G →* GL ι K) (g : G)
    (X : Matrix ι ι K) :
    mpRep A B g X = ((A g : GL ι K) : Matrix ι ι K) * X * ((B g : GL ι K) : Matrix ι ι K)ᵀ := rfl

/-- `V^{[r₁]}_{d₁} ⊗ V^{[r₂]}_{d₂}` as a representation of `GL(ι, K)`. -/
noncomputable def pairRepI (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) :
    Representation K (GL ι K) (Matrix ι ι K) :=
  mpRep (tdI p r₁ d₁) (tdI p r₂ d₂)

/-- The basic module `V^{[r]}_d` as a representation of `GL(ι, K)`. -/
noncomputable def vecRepI (r : ℕ) (d : Bool) : Representation K (GL ι K) (ι → K) :=
  (Matrix.toLinAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp ((Units.coeHom _).comp (tdI p r d))

@[simp] theorem vecRepI_apply (r : ℕ) (d : Bool) (g : GL ι K) (v : ι → K) :
    vecRepI p r d g v = ((tdI p r d g : GL ι K) : Matrix ι ι K) *ᵥ v := rfl

/-- `H^1(Γ, M) = 0` for every module `M` of `FactorH1`, restricted to `Γ ≤ GL(ι, K)`. -/
def AllH1 (Γ : Subgroup (GL ι K)) : Prop :=
  (∀ (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool),
      H1Zero ((pairRepI p r₁ d₁ r₂ d₂).comp Γ.subtype)) ∧
    ∀ (r : ℕ) (d : Bool), H1Zero ((vecRepI p r d).comp Γ.subtype)

end Reps

/-! ## Cohomology lemmas -/

section Cohom

variable {K : Type} [Field K]

/-- Transport of `H^1 = 0` along a group isomorphism and an equivariant additive isomorphism. -/
theorem h1Zero_of_equiv {k G₁ G₂ W₁ W₂ : Type*} [CommRing k] [Group G₁] [Group G₂]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    (ρ₁ : Representation k G₁ W₁) (ρ₂ : Representation k G₂ W₂) (φ : G₁ ≃* G₂) (e : W₁ ≃+ W₂)
    (he : ∀ g w, e (ρ₁ g w) = ρ₂ (φ g) (e w)) (h : H1Zero ρ₂) : H1Zero ρ₁ := by
  rw [h1Zero_iff] at h ⊢
  intro c hc
  obtain ⟨b, hb⟩ := h (fun g => e (c (φ.symm g))) fun g h' => by
    show e (c (φ.symm (g * h'))) = e (c (φ.symm g)) + ρ₂ g (e (c (φ.symm h')))
    rw [map_mul, hc (φ.symm g) (φ.symm h'), map_add, he, MulEquiv.apply_symm_apply]
  refine ⟨e.symm b, fun g => e.injective ?_⟩
  have := hb (φ g)
  simp only [MulEquiv.symm_apply_apply] at this
  rw [this, map_sub, he, AddEquiv.apply_symm_apply]

/-- **Restriction to a subgroup of finite index invertible in `K` is injective on `H^1`**: if
the restriction of a cocycle to `S` is a coboundary, so is the cocycle. The averaging argument of
`group:restriction-average` (`group:cohomology-proof`). -/
theorem h1Zero_of_finiteIndex {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
    (ρ : Representation K G W) (S : Subgroup G) [S.FiniteIndex] (hS : (S.index : K) ≠ 0)
    (h : H1Zero (ρ.comp S.subtype)) : H1Zero ρ := by
  classical
  rw [h1Zero_iff] at h ⊢
  intro c hc
  obtain ⟨b, hb⟩ := h (fun s => c s) fun s t => hc s t
  set c' : G → W := fun g => c g - (ρ g b - b) with hc'
  have hc'coc : AffCocycle ρ c' := by
    intro g h
    simp only [hc', hc g h, map_mul, mul_apply_eq_comp, map_sub]
    abel
  have hc'S : ∀ s ∈ S, c' s = 0 := fun s hs => by
    have := hb ⟨s, hs⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at this
    show c s - (ρ s b - b) = 0
    rw [this, sub_self]
  have hconst : ∀ x y : G, (QuotientGroup.mk x : G ⧸ S) = QuotientGroup.mk y → c' x = c' y := by
    intro x y hxy
    have hmem : x⁻¹ * y ∈ S := QuotientGroup.eq.1 hxy
    have : y = x * (x⁻¹ * y) := by group
    rw [this, hc'coc, hc'S _ hmem, map_zero, add_zero]
  have : Fintype (G ⧸ S) := Fintype.ofFinite _
  set n : K := (Fintype.card (G ⧸ S) : K) with hn
  have hn0 : n ≠ 0 := by
    rwa [hn, ← Nat.card_eq_fintype_card, ← Subgroup.index]
  set a : W := ∑ q : G ⧸ S, c' q.out with ha
  have hga : ∀ g, ρ g a = a - n • c' g := by
    intro g
    have e1 : ∀ q : G ⧸ S, ρ g (c' q.out) = c' (g • q).out - c' g := by
      intro q
      have hq : c' (g • q).out = c' (g * q.out) := by
        refine hconst _ _ ?_
        rw [QuotientGroup.out_eq']
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        rfl
      rw [hq, hc'coc]
      abel
    calc ρ g a = ∑ q : G ⧸ S, (c' (g • q).out - c' g) := by
          rw [ha, map_sum]; exact Finset.sum_congr rfl fun q _ => e1 q
      _ = a - n • c' g := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hn,
            Nat.cast_smul_eq_nsmul]
          congr 1
          exact Equiv.sum_comp (MulAction.toPerm g) (fun q : G ⧸ S => c' q.out)
  refine ⟨b - n⁻¹ • a, fun g => ?_⟩
  have e2 : c' g = n⁻¹ • (a - ρ g a) := by
    rw [hga, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have e3 : c g = c' g + (ρ g b - b) := by simp [hc']
  rw [e3, e2, map_sub, map_smul]
  simp only [smul_sub]
  abel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A function on `GL(ι, K)` that is a `1`-cocycle on the subgroup `S`. -/
def CocOn {W : Type*} [AddCommGroup W] [Module K W] (ρ : Representation K (GL ι K) W)
    (S : Subgroup (GL ι K)) (c : GL ι K → W) : Prop :=
  ∀ g ∈ S, ∀ h ∈ S, c (g * h) = c g + ρ g (c h)

/-- `H^1(S, W) = 0` in terms of functions on `GL(ι, K)` that are cocycles on `S`. -/
theorem h1Zero_comp_iff {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : Representation K (GL ι K) W) (S : Subgroup (GL ι K)) :
    H1Zero (ρ.comp S.subtype) ↔ ∀ c, CocOn ρ S c → ∃ b, ∀ g ∈ S, c g = ρ g b - b := by
  classical
  rw [h1Zero_iff]
  constructor
  · intro H c hc
    obtain ⟨b, hb⟩ := H (fun s => c s) fun s t => hc s s.2 t t.2
    exact ⟨b, fun g hg => hb ⟨g, hg⟩⟩
  · intro H c hc
    obtain ⟨b, hb⟩ := H (fun g => if hg : g ∈ S then c ⟨g, hg⟩ else 0) fun g hg h hh => by
      simp only [hg, hh, S.mul_mem hg hh, ↓reduceDIte]
      exact hc ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨b, fun g => ?_⟩
    have := hb g g.2
    simp only [Subtype.coe_eta, g.2, ↓reduceDIte] at this
    exact this

/-- A function that is a cocycle on `S` and vanishes on a generating set vanishes on `S`. -/
theorem cocOn_eq_zero_of_closure {W : Type*} [AddCommGroup W] [Module K W]
    {ρ : Representation K (GL ι K) W} {T : Set (GL ι K)} {c : GL ι K → W}
    (hc : CocOn ρ (Subgroup.closure T) c) (h0 : ∀ g ∈ T, c g = 0) :
    ∀ g ∈ Subgroup.closure T, c g = 0 := by
  have h1 : c 1 = 0 := by
    have := hc 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [mul_one, map_one, one_apply_eq_self, left_eq_add] at this
    exact this
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact h0 x hx
  | one => exact h1
  | mul x y hx hy ihx ihy => rw [hc x hx y hy, ihx, ihy, map_zero, add_zero]
  | inv x hx ihx =>
    have := hc x hx x⁻¹ (Subgroup.inv_mem _ hx)
    rw [mul_inv_cancel, h1, ihx, zero_add] at this
    have h2 := congrArg (ρ x⁻¹) this
    rw [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self] at h2
    exact h2.symm

end Cohom

end GroupIso.Classical.P6Unit
