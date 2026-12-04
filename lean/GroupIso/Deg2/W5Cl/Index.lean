import GroupIso.Deg2.W5Cl.WMat
import GroupIso.Classical.Tools

/-!
# The index of `D` in the ambient group `gInv`, odd characteristic

The proof of `W5Cl.gInv_index` (`family:derived-filter-construction`: "Its image has size `p^{O(d)}`: the
determinant groups have order at most the product of the original field sizes, and each orthogonal
factor adds at most four character values"), for the ambient group `gInv` of the fixed-shift
branches (the elements of `∏_i GL(V_i)` preserving every bilinear form on `W⁺` preserved by `D`).

The classical witness of a valid instance of `family:representation-reduction`
(`ReprRedInst.ClassicalWitness`) presents `D` as `∏_i Cl(n_i, K_i)` acting on `V_i` through
`F_p`-linear identifications `ψ_i : K_i^{n_i} ≅ V_i`. Among the `D`-invariant forms on `W⁺` are
(`family:projected-equation-construction`):

* on the block `V_i × V_i^*`, the field multiplications `ψ_i ∘ (λ ·) ∘ ψ_i⁻¹` (`mulHom`,
  `dInv_mul`); a matrix preserving it commutes with them (`pres_comm_iff`), so an element of
  `gInv` acts `K_i`-linearly on `K_i^{n_i}` (`tAct_smul`);
* on the block `V_i^* × V_i^*`, the `F_p`-coordinates `ℓ ∘ β_i ∘ (ψ_i⁻¹ × ψ_i⁻¹)` of the defining
  form `β_i` (`bform`: `0`, alternating, Hermitian, or the polar form; `formHom`, `dInv_form`), for
  every additive `ℓ : K_i → F_p`; these separate the points of `K_i`, so an element of `gInv`
  preserves `β_i` (`tAct_bform`).

In odd characteristic a quadratic form is determined by its polar form (`family:projected-equation-construction`), so
an element of `gInv` acts on each `K_i^{n_i}` by an element of the full classical group
(`exists_full`). The derived group has index at most `2 |K_i|` in it (`index_derived_full_odd`,
the odd-characteristic case of `family:classical-characters`), and
`2 |K_i| ≤ |K_i|^{n_i} = p^{d_i}` (`two_card_le`), so the index of `D` in `gInv` is at most
`p^{Σ d_i} ≤ budget` (`gInv_index_of_valid`).
-/

namespace GroupIso.W5Cl

open Matrix GroupIso.Classical

noncomputable section

/-! ### Additive maps on `F_p^d` as matrices -/

section Fp

variable {p : ℕ} {d : ℕ}

/-- The matrix of an additive endomorphism of `F_p^d`. -/
def addMat (f : (Fin d → ZMod p) →+ (Fin d → ZMod p)) : Matrix (Fin d) (Fin d) (ZMod p) :=
  LinearMap.toMatrix' (f.toZModLinearMap p)

theorem addMat_mulVec (f : (Fin d → ZMod p) →+ (Fin d → ZMod p)) (u : Fin d → ZMod p) :
    addMat f *ᵥ u = f u := by
  rw [addMat, LinearMap.toMatrix'_mulVec]
  rfl

/-- A biadditive form on `F_p^d` as a bilinear map. -/
def addBil (f : (Fin d → ZMod p) →+ (Fin d → ZMod p) →+ ZMod p) :
    (Fin d → ZMod p) →ₗ[ZMod p] (Fin d → ZMod p) →ₗ[ZMod p] ZMod p :=
  AddMonoidHom.toZModLinearMap p
    { toFun := fun u => (f u).toZModLinearMap p
      map_zero' := by ext v; simp
      map_add' := fun u v => by ext w; simp }

/-- The Gram matrix of a biadditive form on `F_p^d`. -/
def addGram (f : (Fin d → ZMod p) →+ (Fin d → ZMod p) →+ ZMod p) :
    Matrix (Fin d) (Fin d) (ZMod p) :=
  LinearMap.toMatrix₂' (ZMod p) (addBil f)

theorem addGram_apply (f : (Fin d → ZMod p) →+ (Fin d → ZMod p) →+ ZMod p)
    (u v : Fin d → ZMod p) : u ⬝ᵥ addGram f *ᵥ v = f u v := by
  rw [← Matrix.toLinearMap₂'_apply', addGram, Matrix.toLinearMap₂'_toMatrix']
  rfl

end Fp

section Gen

variable {S : Type*} [CommRing S] {n : ℕ}

theorem matrix_eq_of_form {A B : Matrix (Fin n) (Fin n) S}
    (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext a b
  have := h (Pi.single a 1) (Pi.single b 1)
  simpa [mulVec_single, single_dotProduct] using this

theorem matrix_eq_of_mulVec {A B : Matrix (Fin n) (Fin n) S} (h : ∀ u, A *ᵥ u = B *ᵥ u) :
    A = B := by
  ext r c
  have := congrFun (h (Pi.single c 1)) r
  simpa [mulVec_single] using this

theorem mulVec_dotProduct' (G : Matrix (Fin n) (Fin n) S) (u X : Fin n → S) :
    (G *ᵥ u) ⬝ᵥ X = u ⬝ᵥ (Gᵀ *ᵥ X) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

theorem form_mulVec (G B : Matrix (Fin n) (Fin n) S) (u v : Fin n → S) :
    (G *ᵥ u) ⬝ᵥ B *ᵥ (G *ᵥ v) = u ⬝ᵥ (Gᵀ * B * G) *ᵥ v := by
  rw [mulVec_dotProduct', mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

end Gen

/-! ### Forms supported on one block of `W⁺` -/

section Blocks

variable (R : ReprRedInst)

theorem single_injective (s₁ s₂ : Option (Fin R.t × Bool)) :
    Function.Injective (single R s₁ s₂) := fun M N h => by
  ext a b
  rw [← single_apply R s₁ s₂ M, h, single_apply]

theorem pres_single_iff (g : R.Amb) (s₁ s₂ : Option (Fin R.t × Bool))
    (M : Matrix (Fin (dimL R s₁)) (Fin (dimL R s₂)) (ZMod R.p)) :
    Pres R g (single R s₁ s₂ M) ↔ blkL R g s₁ * M * (blkL R g s₂)ᵀ = M := by
  rw [Pres, gamM_single]
  exact (single_injective R s₁ s₂).eq_iff

/-- A matrix on the block `V_i × V_i^*` is preserved by `g` exactly when it commutes with `g_i`
(`family:projected-equation-construction`: the field-multiplication maps). -/
theorem pres_comm_iff (g : R.Amb) (i : Fin R.t)
    (C : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) :
    Pres R g (single R (some (i, false)) (some (i, true)) C) ↔
      ((g i : GL _ _) : Matrix _ _ (ZMod R.p)) * C = C * ((g i : GL _ _) : Matrix _ _ _) := by
  rw [pres_single_iff]
  simp only [blkL, dualHomR, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk, transpose_transpose]
  have h1 : (((g i)⁻¹ : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *
      ((g i : GL _ _) : Matrix _ _ _) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : ((g i : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *
      (((g i)⁻¹ : GL _ _) : Matrix _ _ _) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  constructor
  · intro h
    calc _ = ((g i : GL _ _) : Matrix _ _ _) * C * (((g i)⁻¹ : GL _ _) : Matrix _ _ _) *
          ((g i : GL _ _) : Matrix _ _ _) := by rw [Matrix.mul_assoc _ _ (((g i : GL _ _) :
            Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))), h1, Matrix.mul_one]
      _ = _ := by rw [h]
  · intro h
    rw [h, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- A matrix on the block `V_i^* × V_i^*` is preserved by `g` exactly when the bilinear form it
defines on `V_i` is preserved by `g_i`. -/
theorem pres_form_iff (g : R.Amb) (i : Fin R.t)
    (B : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) :
    Pres R g (single R (some (i, true)) (some (i, true)) B) ↔
      ∀ u v, (((g i : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *ᵥ u) ⬝ᵥ B *ᵥ
        (((g i : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *ᵥ v) =
          u ⬝ᵥ B *ᵥ v := by
  rw [pres_single_iff]
  simp only [blkL, dualHomR, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk, transpose_transpose,
    form_mulVec]
  set G : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p) := ((g i : GL _ _) :
    Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) with hG
  set H : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p) := (((g i)⁻¹ : GL _ _) :
    Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) with hH
  have h1 : H * G = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : G * H = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  constructor
  · intro h u v
    congr 2
    calc Gᵀ * B * G = Gᵀ * (Hᵀ * B * H) * G := by rw [h]
      _ = (H * G)ᵀ * B * (H * G) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = B := by rw [h1, transpose_one, Matrix.one_mul, Matrix.mul_one]
  · intro h
    have hB : Gᵀ * B * G = B := matrix_eq_of_form h
    calc Hᵀ * B * H = Hᵀ * (Gᵀ * B * G) * H := by rw [hB]
      _ = (G * H)ᵀ * B * (G * H) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = B := by rw [h2, transpose_one, Matrix.one_mul, Matrix.mul_one]

end Blocks

/-! ### The defining forms of the classical groups -/

section ClSide

variable {K : Type} [Field K] {n : ℕ}

/-- The biadditive form attached to a classical form datum: `0` (linear), `uᵀ J v`
(symplectic), `σ(u)ᵀ H v` (unitary), the polar form `b_Q` (orthogonal). -/
def bform : ClForm K n → (Fin n → K) → (Fin n → K) → K
  | .linear => fun _ _ => 0
  | .symplectic J => fun u v => u ⬝ᵥ J *ᵥ v
  | .unitary σ H => fun u v => (fun a => σ (u a)) ⬝ᵥ H *ᵥ v
  | .orthogonal Q => fun u v => QuadraticMap.polar Q u v

theorem bform_add_left (F : ClForm K n) (u u' v : Fin n → K) :
    bform F (u + u') v = bform F u v + bform F u' v := by
  cases F with
  | linear => simp [bform]
  | symplectic J => simp [bform, add_dotProduct]
  | unitary σ H =>
    simp only [bform, Pi.add_apply, map_add]
    rw [show (fun a => σ (u a) + σ (u' a)) = (fun a => σ (u a)) + (fun a => σ (u' a)) from rfl,
      add_dotProduct]
  | orthogonal Q => simp [bform, QuadraticMap.polar_add_left]

theorem bform_add_right (F : ClForm K n) (u v v' : Fin n → K) :
    bform F u (v + v') = bform F u v + bform F u v' := by
  cases F with
  | linear => simp [bform]
  | symplectic J => simp [bform, mulVec_add, dotProduct_add]
  | unitary σ H => simp [bform, mulVec_add, dotProduct_add]
  | orthogonal Q => simp [bform, QuadraticMap.polar_add_right]

/-- Elements of the full classical group preserve the form. -/
theorem bform_full {F : ClForm K n} {g : GL (Fin n) K} (hg : g ∈ F.full) (u v : Fin n → K) :
    bform F ((g : Matrix _ _ K) *ᵥ u) ((g : Matrix _ _ K) *ᵥ v) = bform F u v := by
  cases F with
  | linear => rfl
  | symplectic J =>
    have h : ((g : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J * g = J := hg
    rw [show (g : Matrix (Fin n) (Fin n) K).map (RingHom.id K) = g from rfl] at h
    simp only [bform]
    rw [form_mulVec, h]
  | unitary σ H =>
    have h : ((g : Matrix (Fin n) (Fin n) K).map (σ : K →+* K))ᵀ * H * g = H := hg
    simp only [bform]
    have hσ : (fun a => σ (((g : Matrix _ _ K) *ᵥ u) a)) =
        ((g : Matrix (Fin n) (Fin n) K).map (σ : K →+* K)) *ᵥ (fun a => σ (u a)) := by
      funext a
      exact RingHom.map_mulVec (σ : K →+* K) _ u a
    rw [hσ, mulVec_dotProduct', mulVec_mulVec, mulVec_mulVec, h]
  | orthogonal Q =>
    have h : ∀ v, Q ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) = Q v := hg
    simp only [bform, QuadraticMap.polar, ← mulVec_add, h]

/-- A matrix preserving the form lies in the full classical group (odd characteristic for the
orthogonal groups: a quadratic form is determined by its polar form, `family:projected-equation-construction`). -/
theorem mem_full_of_bform (h2 : (2 : K) ≠ 0) {F : ClForm K n} {g : GL (Fin n) K}
    (hg : ∀ u v, bform F ((g : Matrix _ _ K) *ᵥ u) ((g : Matrix _ _ K) *ᵥ v) = bform F u v) :
    g ∈ F.full := by
  cases F with
  | linear => exact Subgroup.mem_top _
  | symplectic J =>
    show ((g : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J * g = J
    rw [show (g : Matrix (Fin n) (Fin n) K).map (RingHom.id K) = g from rfl]
    refine matrix_eq_of_form fun u v => ?_
    rw [← form_mulVec]
    exact hg u v
  | unitary σ H =>
    show ((g : Matrix (Fin n) (Fin n) K).map (σ : K →+* K))ᵀ * H * g = H
    refine matrix_eq_of_form fun u v => ?_
    have h := hg (fun a => σ.symm (u a)) v
    simp only [bform, RingEquiv.apply_symm_apply] at h
    have hσ : (fun a => σ (((g : Matrix _ _ K) *ᵥ fun a => σ.symm (u a)) a)) =
        ((g : Matrix (Fin n) (Fin n) K).map (σ : K →+* K)) *ᵥ u := by
      funext a
      have := RingHom.map_mulVec (σ : K →+* K) (g : Matrix (Fin n) (Fin n) K)
        (fun a => σ.symm (u a)) a
      simpa [Function.comp_def] using this
    rw [hσ, mulVec_dotProduct', mulVec_mulVec, mulVec_mulVec] at h
    exact h
  | orthogonal Q =>
    intro v
    have h := hg v v
    simp only [bform, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat] at h
    exact mul_left_cancel₀ h2 h

end ClSide

/-! ### The index of the derived group in the full group, odd characteristic -/

section IndexOdd

/-- A subgroup has index at most `|X|` if some `χ : G → X` has `χ g = χ h → g⁻¹ h ∈ H`. -/
theorem index_le_of_fun' {G X : Type*} [Group G] [Finite X] (H : Subgroup G) (χ : G → X)
    (hχ : ∀ g h, χ g = χ h → g⁻¹ * h ∈ H) : H.index ≤ Nat.card X := by
  have hinj : Function.Injective (fun q : G ⧸ H => χ (Quotient.out q)) := by
    intro q q' hq
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact QuotientGroup.eq.2 (hχ _ _ hq)
  exact Nat.card_le_card_of_injective _ hinj

/-- **The index bound of `family:classical-characters` in odd characteristic** (`family:classical-characters`): in the stable range the derived group has index at most `2 |K|` in the full classical
group. The argument of `Classical.family_classical_characters`, restricted to odd `p` (so that only
the odd-characteristic description `Ω(Q) = ker(det, sp)` of [Taylor92] is used). -/
theorem index_derived_full_odd {K : Type} [Field K] [Fintype K] {p : ℕ} [CharP K p]
    (hp : p ≠ 2) {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) :
    (F.derived.subgroupOf F.full).index ≤ 2 * Fintype.card K := by
  have hK : 1 ≤ Fintype.card K := Fintype.card_pos
  have hunits : Nat.card Kˣ ≤ Fintype.card K := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective _ Units.val_injective
  cases F with
  | linear =>
    refine (index_le_of_fun' _ (fun g : (ClForm.linear : ClForm K n).full =>
      Matrix.GeneralLinearGroup.det (g : GL (Fin n) K)) fun g h hgh => ?_).trans (by omega)
    rw [Subgroup.mem_subgroupOf]
    simp only [ClForm.derived, slG, MonoidHom.mem_ker, Subgroup.coe_mul, Subgroup.coe_inv,
      map_mul, map_inv] at hgh ⊢
    rw [hgh, inv_mul_cancel]
  | symplectic J =>
    refine (index_le_of_fun' _ (fun _ : (ClForm.symplectic J : ClForm K n).full => ())
      fun g h _ => ?_).trans (by simp; omega)
    rw [Subgroup.mem_subgroupOf]
    exact (g⁻¹ * h).2
  | unitary σ H =>
    refine (index_le_of_fun' _ (fun g : (ClForm.unitary σ H : ClForm K n).full =>
      Matrix.GeneralLinearGroup.det (g : GL (Fin n) K)) fun g h hgh => ?_).trans (by omega)
    rw [Subgroup.mem_subgroupOf]
    refine ⟨(g⁻¹ * h).2, ?_⟩
    change Matrix.GeneralLinearGroup.det ((g : GL (Fin n) K)⁻¹ * (h : GL (Fin n) K)) = 1
    rw [map_mul, map_inv, hgh, inv_mul_cancel]
  | orthogonal Q =>
    classical
    have hset := Cited.taylor92_omega_odd hp Q hV hS
    have hinv : ∀ g ∈ oG Q, IsSquare (wallDet Q g⁻¹) ↔ IsSquare (wallDet Q g) := by
      intro g hg
      have := Cited.taylor92_spinor_mul hp Q hV hS ((oG Q).inv_mem hg) hg
      rw [inv_mul_cancel] at this
      have hone : IsSquare (wallDet Q (1 : GL (Fin n) K)) := by
        refine ⟨1, ?_⟩
        rw [mul_one]
        simp only [wallDet]
        have h0 : Module.finrank K (LinearMap.range (Matrix.toLin'
            (1 - ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)))) = 0 := by
          simp
        have : IsEmpty (Fin (Module.finrank K (LinearMap.range (Matrix.toLin'
            (1 - ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)))))) := by
          rw [h0]; infer_instance
        exact Matrix.det_isEmpty
      tauto
    refine (index_le_of_fun' _ (fun g : (ClForm.orthogonal Q : ClForm K n).full =>
      (Matrix.GeneralLinearGroup.det (g : GL (Fin n) K),
        decide (IsSquare (wallDet Q (g : GL (Fin n) K))))) fun g h hgh => ?_).trans ?_
    · rw [Subgroup.mem_subgroupOf]
      have hg : (g : GL (Fin n) K) ∈ oG Q := g.2
      have hh : (h : GL (Fin n) K) ∈ oG Q := h.2
      simp only [Prod.mk.injEq, decide_eq_decide] at hgh
      have hm : ((g⁻¹ * h : (ClForm.orthogonal Q : ClForm K n).full) : GL (Fin n) K) ∈
          detSpinKer Q := by
        refine ⟨(g⁻¹ * h).2, ?_, ?_⟩
        · simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hgh.1,
            inv_mul_cancel]
        · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          rw [Cited.taylor92_spinor_mul hp Q hV hS ((oG Q).inv_mem hg) hh, hinv _ hg]
          exact hgh.2
      rw [← hset] at hm
      exact hm
    · rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
      nlinarith

/-- Additive functionals `K → F_p` separate the points of a field of characteristic `p`. -/
theorem eq_zero_of_forall_addHom {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (x : K) (h : ∀ ℓ : K →+ ZMod p, ℓ x = 0) : x = 0 := by
  let : Algebra (ZMod p) K := ZMod.algebra K p
  exact (Module.forall_dual_apply_eq_zero_iff (ZMod p) x).1 fun φ => h φ.toAddMonoidHom

end IndexOdd

/-! ### The ambient group lies in the product of the full classical groups -/

section Main

variable {R : ReprRedInst} {Fs : Fin R.t → ClFactor R.p}
  (ψ : ∀ i : Fin R.t, (Fin (Fs i).n → (Fs i).K) ≃+ (Fin (R.d i) → ZMod R.p))

/-- The action of `g ∈ ∏_i GL(V_i)` on `K_i^{n_i}`, through the identification `ψ_i`. -/
def tAct (g : R.Amb) (i : Fin R.t) (v : Fin (Fs i).n → (Fs i).K) : Fin (Fs i).n → (Fs i).K :=
  (ψ i).symm (((g i : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *ᵥ ψ i v)

theorem tAct_add (g : R.Amb) (i : Fin R.t) (u v : Fin (Fs i).n → (Fs i).K) :
    tAct ψ g i (u + v) = tAct ψ g i u + tAct ψ g i v := by
  simp [tAct, mulVec_add]

theorem tAct_mul (g h : R.Amb) (i : Fin R.t) (v : Fin (Fs i).n → (Fs i).K) :
    tAct ψ (g * h) i v = tAct ψ g i (tAct ψ h i v) := by
  simp [tAct, Pi.mul_apply, Units.val_mul, ← mulVec_mulVec]

theorem tAct_one (i : Fin R.t) (v : Fin (Fs i).n → (Fs i).K) : tAct ψ 1 i v = v := by
  simp [tAct]

/-- The intertwining promise of `ReprRedInst.ClassicalWitness`. -/
def Inter (Φ : ClProd Fs →* R.grp) : Prop :=
  ∀ g i v, ((((Φ g : R.Amb) i : GL _ _) : Matrix _ _ (ZMod R.p))).mulVec (ψ i v) =
    ψ i (((ClProd.nat Fs i g : GL _ _) : Matrix _ _ (Fs i).K).mulVec v)

variable {ψ} {Φ : ClProd Fs →* R.grp}

theorem act_of_mem (hsurj : Function.Surjective Φ) (hψ : Inter ψ Φ) {h : R.Amb} (hh : h ∈ R.grp) :
    ∃ c : ClProd Fs, ∀ (i : Fin R.t) w, ((h i : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *ᵥ
      ψ i w = ψ i (((c i : GL (Fin (Fs i).n) (Fs i).K) : Matrix _ _ (Fs i).K) *ᵥ w) := by
  obtain ⟨c, hc⟩ := hsurj ⟨h, hh⟩
  refine ⟨c, fun i w => ?_⟩
  have := hψ c i w
  rw [hc] at this
  exact this

variable (ψ)

/-- Multiplication by `λ ∈ K_i` on `V_i`, through `ψ_i`. -/
def mulHom (i : Fin R.t) (c : (Fs i).K) :
    (Fin (R.d i) → ZMod R.p) →+ (Fin (R.d i) → ZMod R.p) :=
  AddMonoidHom.mk' (fun u => ψ i (c • (ψ i).symm u)) (fun u v => by simp [smul_add])

/-- The `F_p`-form `ℓ(β(ψ_i⁻¹ u, ψ_i⁻¹ v))` on `V_i`, `β` the defining form of the factor. -/
def formHom (i : Fin R.t) (ℓ : (Fs i).K →+ ZMod R.p) :
    (Fin (R.d i) → ZMod R.p) →+ (Fin (R.d i) → ZMod R.p) →+ ZMod R.p :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk'
    (fun v => ℓ (bform (Fs i).form ((ψ i).symm u) ((ψ i).symm v)))
    (fun v v' => by simp [bform_add_right])) (fun u u' => by ext v; simp [bform_add_left])

variable {ψ}

theorem dInv_mul (hsurj : Function.Surjective Φ) (hψ : Inter ψ Φ) (i : Fin R.t) (c : (Fs i).K) :
    DInv R (single R (some (i, false)) (some (i, true)) (addMat (mulHom ψ i c))) := by
  intro h hh
  obtain ⟨x, hx⟩ := act_of_mem hsurj hψ hh
  rw [pres_comm_iff]
  refine matrix_eq_of_mulVec fun u => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, addMat_mulVec, addMat_mulVec]
  obtain ⟨w, rfl⟩ := (ψ i).surjective u
  simp only [mulHom, AddMonoidHom.mk'_apply, AddEquiv.symm_apply_apply, hx, mulVec_smul]

theorem dInv_form (hsurj : Function.Surjective Φ) (hψ : Inter ψ Φ) (i : Fin R.t)
    (ℓ : (Fs i).K →+ ZMod R.p) :
    DInv R (single R (some (i, true)) (some (i, true)) (addGram (formHom ψ i ℓ))) := by
  intro h hh
  obtain ⟨x, hx⟩ := act_of_mem hsurj hψ hh
  rw [pres_form_iff]
  intro u v
  rw [addGram_apply, addGram_apply]
  obtain ⟨u, rfl⟩ := (ψ i).surjective u
  obtain ⟨v, rfl⟩ := (ψ i).surjective v
  simp only [formHom, AddMonoidHom.mk'_apply, AddEquiv.symm_apply_apply, hx,
    bform_full ((Fs i).form.derived_le_full (x i).2)]

theorem tAct_smul (hsurj : Function.Surjective Φ) (hψ : Inter ψ Φ) {g : R.Amb} (hg : g ∈ gInv R)
    (i : Fin R.t) (c : (Fs i).K) (v : Fin (Fs i).n → (Fs i).K) :
    tAct ψ g i (c • v) = c • tAct ψ g i v := by
  have h1 := (pres_comm_iff R g i _).1 (hg _ (dInv_mul hsurj hψ i c))
  have h2 := congrArg (· *ᵥ ψ i v) h1
  simp only [← mulVec_mulVec, addMat_mulVec, mulHom, AddMonoidHom.mk'_apply,
    AddEquiv.symm_apply_apply] at h2
  simp only [tAct, h2, AddEquiv.symm_apply_apply]

theorem tAct_bform [Fact R.p.Prime] (hsurj : Function.Surjective Φ) (hψ : Inter ψ Φ) {g : R.Amb}
    (hg : g ∈ gInv R) (i : Fin R.t) (u v : Fin (Fs i).n → (Fs i).K) :
    bform (Fs i).form (tAct ψ g i u) (tAct ψ g i v) = bform (Fs i).form u v := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_addHom (p := R.p) _ fun ℓ => ?_
  have h := (pres_form_iff R g i _).1 (hg _ (dInv_form hsurj hψ i ℓ)) (ψ i u) (ψ i v)
  rw [addGram_apply, addGram_apply] at h
  simp only [formHom, AddMonoidHom.mk'_apply, AddEquiv.symm_apply_apply] at h
  rw [map_sub, sub_eq_zero]
  exact h

theorem two_ne_zero_of_charP {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K p] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h')

/-- **An element of `gInv` acts on `K_i^{n_i}` by an element of the full classical group**
(`family:projected-equation-construction`): it commutes with the field multiplications, so it is
`K_i`-linear, and it preserves the defining form, recovered from its `F_p`-coordinates. -/
theorem exists_full [Fact R.p.Prime] (hp : R.p ≠ 2) (hsurj : Function.Surjective Φ)
    (hψ : Inter ψ Φ) {g : R.Amb} (hg : g ∈ gInv R) (i : Fin R.t) :
    ∃ m : (Fs i).form.full, ∀ v,
      ((m : GL (Fin (Fs i).n) (Fs i).K) : Matrix _ _ (Fs i).K) *ᵥ v = tAct ψ g i v := by
  let L : (Fin (Fs i).n → (Fs i).K) →ₗ[(Fs i).K] (Fin (Fs i).n → (Fs i).K) :=
    { toFun := tAct ψ g i, map_add' := tAct_add ψ g i,
      map_smul' := fun c v => tAct_smul hsurj hψ hg i c v }
  let L' : (Fin (Fs i).n → (Fs i).K) →ₗ[(Fs i).K] (Fin (Fs i).n → (Fs i).K) :=
    { toFun := tAct ψ g⁻¹ i, map_add' := tAct_add ψ g⁻¹ i,
      map_smul' := fun c v => tAct_smul hsurj hψ ((gInv R).inv_mem hg) i c v }
  have h1 : L ∘ₗ L' = LinearMap.id := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, L, L',
      ← tAct_mul, mul_inv_cancel, tAct_one]
  have h2 : L' ∘ₗ L = LinearMap.id := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, L, L',
      ← tAct_mul, inv_mul_cancel, tAct_one]
  let m : GL (Fin (Fs i).n) (Fs i).K :=
    ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' L',
      by rw [← LinearMap.toMatrix'_comp, h1, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, h2, LinearMap.toMatrix'_id]⟩
  have hm : ∀ v, (m : Matrix _ _ (Fs i).K) *ᵥ v = tAct ψ g i v := fun v =>
    LinearMap.toMatrix'_mulVec L v
  refine ⟨⟨m, mem_full_of_bform (two_ne_zero_of_charP hp) fun u v => ?_⟩, hm⟩
  rw [hm, hm]
  exact tAct_bform hsurj hψ hg i u v

end Main

/-! ### The index bound -/

/-- `2 |K| ≤ p^{d}` for a factor whose natural module `K^n` (`n ≥ 2`) has `F_p`-dimension `d`. -/
theorem two_card_le {K : Type} [Field K] [Fintype K] {p n d : ℕ} (hn : 2 ≤ n)
    (ψ : (Fin n → K) ≃+ (Fin d → ZMod p)) [NeZero p] : 2 * Fintype.card K ≤ p ^ d := by
  have hc : Fintype.card K ^ n = p ^ d := by
    have := Fintype.card_congr ψ.toEquiv
    simpa [Fintype.card_fun, ZMod.card] using this
  have hK : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [← hc]
  calc 2 * Fintype.card K ≤ Fintype.card K * Fintype.card K := Nat.mul_le_mul_right _ hK
    _ = Fintype.card K ^ 2 := (sq _).symm
    _ ≤ Fintype.card K ^ n := Nat.pow_le_pow_right (by omega) hn

/-- **The index of `D` in the ambient group, odd characteristic** (`family:derived-filter-construction`, with
`family:classical-characters`, and `family:projected-equation-construction`): for a valid instance of
`family:representation-reduction` in odd characteristic, `D` has index at most the budget in
`gInv`. Through the classical witness `D ≅ ∏_i Cl(n_i, K_i)` and the identifications `ψ_i`, each
element of `gInv` acts on `K_i^{n_i}` by an element of the full classical group (`exists_full`),
and the index of the derived group there is at most `2 |K_i| ≤ p^{d_i}`
(`index_derived_full_odd`, `two_card_le`). -/
theorem gInv_index_of_valid (R : ReprRedInst) (hR : R.Valid) (hp : R.p ≠ 2) :
    (R.grp.subgroupOf (gInv R)).index ≤ R.budget := by
  have : Fact R.p.Prime := ⟨hR.prime⟩
  obtain ⟨Fs, Φ, hStab, -, hsurj, ψ, hψ⟩ := hR.classical
  have hψ' : Inter ψ Φ := hψ
  have key : ∀ (g : gInv R) (i : Fin R.t), ∃ m : (Fs i).form.full, ∀ v,
      ((m : GL (Fin (Fs i).n) (Fs i).K) : Matrix _ _ (Fs i).K) *ᵥ v = tAct ψ g i v :=
    fun g i => exists_full hp hsurj hψ' g.2 i
  choose mOf hmOf using key
  classical
  refine (index_le_of_fun' _ (fun (g : gInv R) (i : Fin R.t) =>
    (QuotientGroup.mk (mOf g i) :
      (Fs i).form.full ⧸ ((Fs i).form.derived.subgroupOf (Fs i).form.full))) ?_).trans ?_
  · intro g h hgh
    rw [Subgroup.mem_subgroupOf]
    have hi : ∀ i, (((mOf g i)⁻¹ * mOf h i : (Fs i).form.full) : GL (Fin (Fs i).n) (Fs i).K) ∈
        (Fs i).form.derived := fun i =>
      Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (congrFun hgh i))
    let c : ClProd Fs := fun i => ⟨_, hi i⟩
    have hc : ((Φ c : R.grp) : R.Amb) = ((g⁻¹ * h : gInv R) : R.Amb) := by
      funext i
      apply Units.ext
      refine matrix_eq_of_mulVec fun u => ?_
      obtain ⟨v, rfl⟩ := (ψ i).surjective u
      rw [hψ c i v]
      have e1 : ((mOf g i : GL (Fin (Fs i).n) (Fs i).K) :
          Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ tAct ψ ((g : R.Amb)⁻¹ * h) i v =
            ((mOf h i : GL (Fin (Fs i).n) (Fs i).K) :
              Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ v := by
        rw [hmOf, hmOf, ← tAct_mul, mul_inv_cancel_left]
      have e2 : ((ClProd.nat Fs i c : GL _ _) : Matrix _ _ (Fs i).K) *ᵥ v =
          tAct ψ ((g : R.Amb)⁻¹ * h) i v := by
        change ((((mOf g i)⁻¹ * mOf h i : (Fs i).form.full) : GL (Fin (Fs i).n) (Fs i).K) :
          Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ v = _
        rw [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, ← mulVec_mulVec, ← e1,
          mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
      rw [e2, tAct, AddEquiv.apply_symm_apply]
      rfl
    rw [← hc]
    exact (Φ c).2
  · rw [Nat.card_pi]
    calc ∏ i : Fin R.t, Nat.card ((Fs i).form.full ⧸
          ((Fs i).form.derived.subgroupOf (Fs i).form.full))
        ≤ ∏ i : Fin R.t, R.p ^ R.d i := by
          refine Finset.prod_le_prod fun i _ => ?_
          exact (index_derived_full_odd (p := R.p) hp (Fs i).form (hStab i).1 (hStab i).2).trans
            (two_card_le (by have := (hStab i).2.1; omega) (ψ i))
      _ = R.p ^ R.dims.sum := by
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          rw [← Fin.sum_univ_getElem]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [ReprRedInst.d]
      _ ≤ R.budget := hR.budget

end

end GroupIso.W5Cl
