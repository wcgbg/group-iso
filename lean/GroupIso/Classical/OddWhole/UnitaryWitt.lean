import GroupIso.Classical.OddWhole.UnitaryStd
import GroupIso.MatrixGroup.Nonalt.Witt

/-!
# `family:odd-whole-hom`, special unitary factors: a Witt basis

`unitary_witt_basis` (`family:odd-whole-hom`): coordinates `V = E ⊕ Z ⊕ E^∨` in which the Hermitian
form has Gram matrix `stdJ HZ`, with `E` a maximal totally isotropic subspace (so `H_Z` is
anisotropic) of dimension at least `32`. Namespace `GroupIso.Classical.P6Unit`.

Construction: `E` is a totally isotropic subspace of maximal dimension `m ≥ 32` (`hS`), with basis
the columns of `Em`; a dual family `G` (`h(e_i, g_j) = δ_ij`, `GroupIso.Deg2.R2b.exists_dual`) is
made totally isotropic, `F = G - ½ E (Gᴴ H G)`; `Z` is the common kernel of `x ↦ Emᴴ H x` and
`x ↦ Fᴴ H x`, of dimension `k = n - 2m`, and `H_Z = Zmᴴ H Zm`. An isotropic vector of `Z` would
extend `E`, so `H_Z` is anisotropic, hence nondegenerate. Then `Q = (Em | Zm | F)` satisfies
`Qᴴ H Q = stdJ HZ`, and `Q' = stdJ(HZ)⁻¹ Qᴴ H` is its inverse.
-/

namespace GroupIso.Classical.P6Unit

open Matrix GroupIso.Classical

section Helpers

variable {K : Type} [Field K] {n : ℕ}

/-- The Hermitian form `h(x, y) = σ(x)ᵀ H y`. -/
def hform (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) : K :=
  (fun i => σ (x i)) ⬝ᵥ H *ᵥ y

theorem cT_mulVec_left (σ : K ≃+* K) {α : Type} [Fintype α] (A : Matrix (Fin n) α K)
    (x : α → K) (u : Fin n → K) :
    (fun r => σ ((A *ᵥ x) r)) ⬝ᵥ u = (fun a => σ (x a)) ⬝ᵥ (cT σ A *ᵥ u) := by
  simp only [dotProduct, mulVec, cT_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by ring

theorem hform_mulVec (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) {α : Type} [Fintype α]
    (A : Matrix (Fin n) α K) (x : α → K) (w : Fin n → K) :
    hform σ H (A *ᵥ x) w = (fun a => σ (x a)) ⬝ᵥ (cT σ A * H) *ᵥ w := by
  rw [hform, cT_mulVec_left, Matrix.mulVec_mulVec]

theorem cTmul_apply (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) {α β : Type} [Fintype α]
    (A : Matrix (Fin n) α K) (B : Matrix (Fin n) β K) (i : α) (j : β) :
    (cT σ A * H * B) i j = hform σ H (fun r => A r i) (fun r => B r j) := by
  simp only [hform, Matrix.mul_apply, dotProduct, mulVec, cT_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

theorem hform_symm (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x) {H : Matrix (Fin n) (Fin n) K}
    (hH : cT σ H = H) (x y : Fin n → K) : hform σ H y x = σ (hform σ H x y) := by
  have hH' : ∀ r s, H s r = σ (H r s) := fun r s => by
    have := congrFun (congrFun hH s) r
    rw [cT_apply] at this
    exact this.symm
  simp only [hform, dotProduct, mulVec, map_sum, map_mul, hσ, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [hH' r s]; ring

theorem hform_add_right (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (x y z : Fin n → K) :
    hform σ H x (y + z) = hform σ H x y + hform σ H x z := by
  simp [hform, Matrix.mulVec_add, dotProduct_add]

theorem hform_smul_right (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) (c : K) :
    hform σ H x (c • y) = c * hform σ H x y := by
  simp [hform, Matrix.mulVec_smul, dotProduct_smul]

theorem hform_add_left (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (x y z : Fin n → K) :
    hform σ H (x + y) z = hform σ H x z + hform σ H y z := by
  have : (fun i => σ ((x + y) i)) = (fun i => σ (x i)) + fun i => σ (y i) := by
    funext i; simp
  rw [hform, hform, hform, this, add_dotProduct]

theorem hform_smul_left (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) (c : K) :
    hform σ H (c • x) y = σ c * hform σ H x y := by
  have : (fun i => σ ((c • x) i)) = σ c • fun i => σ (x i) := by
    funext i; simp
  rw [hform, hform, this, smul_dotProduct, smul_eq_mul]

theorem cT_fromCols (σ : K ≃+* K) {α β γ : Type} (A : Matrix α β K) (B : Matrix α γ K) :
    cT σ (fromCols A B) = fromRows (cT σ A) (cT σ B) := by
  ext x y
  rcases x with x | x <;> simp

end Helpers

variable {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Step of `family:odd-whole-hom`: the decomposition `V = E ⊕ E^∨ ⊕ Z`** (`family:odd-whole-hom`:
"write `V = E ⊕ E^∨ ⊕ Z` ... Choose the hyperbolic pairing blocks to be identity matrices, and let
`H_Z = H_Z^†` be the matrix of the restricted form on `Z`"). For a valid unitary form in the
stable range there are `m ≥ 32`, `k`, an anisotropic nondegenerate Hermitian `H_Z` on `K^k` and an
invertible `Q : K^{E ⊕ Z ⊕ E^∨} → K^n` (inverse `Q'`) with `Qᴴ H Q = stdJ HZ`. Here `E` is a
totally isotropic subspace of maximal dimension (rather than the paper's even `m`), so `H_Z` is
anisotropic. Proved (elementary). -/
theorem unitary_witt_basis (hp : p ≠ 2) {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable) :
    ∃ (m k : ℕ) (HZ : Matrix (Fin k) (Fin k) K) (Q : Matrix (Fin n) (Idx m k) K)
      (Q' : Matrix (Idx m k) (Fin n) K), 32 ≤ m ∧ cT σ HZ = HZ ∧ IsUnit HZ.det ∧
      (∀ z : Fin k → K, z ≠ 0 → (fun a => σ (z a)) ⬝ᵥ HZ *ᵥ z ≠ 0) ∧ Q' * Q = 1 ∧ Q * Q' = 1 ∧
      cT σ Q * H * Q = stdJ HZ := by
  classical
  obtain ⟨-, hσ, hH, hdetH⟩ := hV
  have hH : cT σ H = H := hH
  obtain ⟨hn, U₀, hU₀, hU₀iso⟩ := hS
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K p] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h')
  -- totally isotropic subspaces
  let TI : Submodule K (Fin n → K) → Prop := fun U => ∀ u ∈ U, ∀ v ∈ U, hform σ H u v = 0
  let P : ℕ → Prop := fun d => ∃ U : Submodule K (Fin n → K), Module.finrank K U = d ∧ TI U
  have hP32 : P 32 := ⟨U₀, hU₀, hU₀iso⟩
  have h32n : 32 ≤ n := by
    rw [← hU₀]
    exact (Submodule.finrank_le U₀).trans (by simp)
  set m := Nat.findGreatest P n with hmdef
  have hm32 : 32 ≤ m := Nat.le_findGreatest h32n hP32
  obtain ⟨E₀, hE₀, hE₀iso⟩ : P m := Nat.findGreatest_spec h32n hP32
  have hmax : ∀ U : Submodule K (Fin n → K), TI U → Module.finrank K U ≤ m := fun U hU =>
    Nat.le_findGreatest ((Submodule.finrank_le U).trans (by simp)) ⟨U, rfl, hU⟩
  -- a basis of `E₀`, as columns of `Em`
  let be := Module.finBasisOfFinrankEq K E₀ hE₀
  let ev : Fin m → Fin n → K := fun i => (be i : Fin n → K)
  have hev : LinearIndependent K ev :=
    be.linearIndependent.map' E₀.subtype (Submodule.ker_subtype E₀)
  let Em : Matrix (Fin n) (Fin m) K := Matrix.of fun r i => ev i r
  have hEm_col : ∀ i, (fun r => Em r i) = ev i := fun i => rfl
  have hEE : cT σ Em * H * Em = 0 := by
    ext i j
    rw [cTmul_apply, hEm_col, hEm_col]
    exact hE₀iso _ (be i).2 _ (be j).2
  -- a dual family, made totally isotropic
  obtain ⟨gv, hgv⟩ := GroupIso.Deg2.R2b.exists_dual (σ := (σ : K →+* K)) (G := H) hσ hdetH hev
  let Gm : Matrix (Fin n) (Fin m) K := Matrix.of fun r j => gv j r
  have hEG : cT σ Em * H * Gm = 1 := by
    ext i j
    rw [cTmul_apply, hEm_col]
    exact hgv i j
  have hGE : cT σ Gm * H * Em = 1 := by
    have := congrArg (cT σ) hEG
    rwa [cT_mul, cT_mul, cT_cT hσ, hH, cT_one, ← Matrix.mul_assoc] at this
  set M := cT σ Gm * H * Gm with hMdef
  have hM : cT σ M = M := by
    rw [hMdef, cT_mul, cT_mul, cT_cT hσ, hH, Matrix.mul_assoc]
  let Fm : Matrix (Fin n) (Fin m) K := Gm - (2 : K)⁻¹ • (Em * M)
  have hσ2 : σ (2 : K)⁻¹ = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  have hcTF : cT σ Fm = cT σ Gm - (2 : K)⁻¹ • (M * cT σ Em) := by
    simp only [Fm, cT_sub, cT_smul, cT_mul, hM, hσ2]
  have hEF : cT σ Em * H * Fm = 1 := by
    simp only [Fm, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hEG, hEE,
      Matrix.zero_mul, smul_zero, sub_zero]
  have hMEE : M * cT σ Em * H * Em = 0 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cT σ Em) H Em, hEE, Matrix.mul_zero]
  have hMEG : M * cT σ Em * H * Gm = M := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cT σ Em) H Gm, hEG, Matrix.mul_one]
  have hFE : cT σ Fm * H * Em = 1 := by
    rw [hcTF, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, hGE, hMEE,
      smul_zero, sub_zero]
  have hFF : cT σ Fm * H * Fm = 0 := by
    have e1 : cT σ Fm * H * Fm = cT σ Fm * H * Gm - (2 : K)⁻¹ • (cT σ Fm * H * Em * M) := by
      simp only [Fm, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
    rw [e1, hFE, Matrix.one_mul, hcTF, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.smul_mul, ← hMdef, hMEG]
    have h12 : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ h2]
    rw [sub_sub, ← add_smul, h12, one_smul, sub_self]
  -- the complement `Z`
  let N : Matrix (Fin m) (Fin n) K := cT σ Em * H
  let N' : Matrix (Fin m) (Fin n) K := cT σ Fm * H
  let φ : (Fin n → K) →ₗ[K] (Fin m → K) × (Fin m → K) := N.mulVecLin.prod N'.mulVecLin
  have hφsurj : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ab => ⟨Fm *ᵥ ab.1 + Em *ᵥ ab.2, Prod.ext ?_ ?_⟩
    · show (cT σ Em * H) *ᵥ (Fm *ᵥ ab.1 + Em *ᵥ ab.2) = ab.1
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hEF, hEE,
        Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    · show (cT σ Fm * H) *ᵥ (Fm *ᵥ ab.1 + Em *ᵥ ab.2) = ab.2
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hFF, hFE,
        Matrix.one_mulVec, Matrix.zero_mulVec, zero_add]
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφsurj, finrank_top, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    at hrank
  set Z := LinearMap.ker φ with hZdef
  set k := n - (m + m) with hkdef
  have hZk : Module.finrank K Z = k := by omega
  have hnk : m + k + m = n := by omega
  let bz := Module.finBasisOfFinrankEq K Z hZk
  let zv : Fin k → Fin n → K := fun a => (bz a : Fin n → K)
  have hzv : LinearIndependent K zv :=
    bz.linearIndependent.map' Z.subtype (Submodule.ker_subtype Z)
  let Zm : Matrix (Fin n) (Fin k) K := Matrix.of fun r a => zv a r
  have hZker : ∀ a, N *ᵥ zv a = 0 ∧ N' *ᵥ zv a = 0 := fun a => by
    have h' : φ (zv a) = 0 := LinearMap.mem_ker.1 (bz a).2
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  have hEZ : cT σ Em * H * Zm = 0 := by
    ext i a
    have := congrFun (hZker a).1 i
    simpa [N, Zm, Matrix.mul_apply, mulVec, dotProduct, Matrix.mul_assoc] using this
  have hFZ : cT σ Fm * H * Zm = 0 := by
    ext i a
    have := congrFun (hZker a).2 i
    simpa [N', Zm, Matrix.mul_apply, mulVec, dotProduct, Matrix.mul_assoc] using this
  have hZE : cT σ Zm * H * Em = 0 := by
    have := congrArg (cT σ) hEZ
    rwa [cT_mul, cT_mul, cT_cT hσ, hH, cT_zero, ← Matrix.mul_assoc] at this
  have hZF : cT σ Zm * H * Fm = 0 := by
    have := congrArg (cT σ) hFZ
    rwa [cT_mul, cT_mul, cT_cT hσ, hH, cT_zero, ← Matrix.mul_assoc] at this
  set HZ := cT σ Zm * H * Zm with hHZdef
  have hHZ : cT σ HZ = HZ := by
    rw [hHZdef, cT_mul, cT_mul, cT_cT hσ, hH, Matrix.mul_assoc]
  -- coordinates of a vector of `E₀`
  have hcoord : ∀ x ∈ E₀, ∃ c : Fin m → K, Em *ᵥ c = x := by
    intro x hx
    refine ⟨be.repr ⟨x, hx⟩, ?_⟩
    have := be.sum_repr ⟨x, hx⟩
    funext r
    have := congrArg (fun y : E₀ => (y : Fin n → K) r) this
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    simpa [Em, mulVec, dotProduct, mul_comm, ev] using this
  -- `H_Z` is anisotropic, by maximality of `E₀`
  have haniso : ∀ z : Fin k → K, z ≠ 0 → (fun a => σ (z a)) ⬝ᵥ HZ *ᵥ z ≠ 0 := by
    intro z hz hzero
    set v := Zm *ᵥ z with hvdef
    have hv0 : v ≠ 0 := by
      intro h0
      apply hz
      have : ∑ a, z a • zv a = 0 := by
        funext r
        have := congrFun h0 r
        simpa [hvdef, Zm, mulVec, dotProduct, mul_comm] using this
      exact funext (Fintype.linearIndependent_iff.1 hzv z this)
    have hvv : hform σ H v v = 0 := by
      rw [hvdef, hform_mulVec, Matrix.mulVec_mulVec, ← hHZdef]
      exact hzero
    -- `h(x, v) = 0` for `x ∈ E₀`
    have hEv : ∀ x ∈ E₀, hform σ H x v = 0 := by
      intro x hx
      obtain ⟨c, hc⟩ := hcoord x hx
      rw [← hc, hform_mulVec, hvdef, Matrix.mulVec_mulVec, hEZ]
      simp
    have hvE : v ∉ E₀ := by
      intro hv
      obtain ⟨c, hc⟩ := hcoord v hv
      have e1 : N' *ᵥ v = c := by
        rw [← hc, Matrix.mulVec_mulVec]
        show (cT σ Fm * H * Em) *ᵥ c = c
        rw [hFE, Matrix.one_mulVec]
      have e2 : N' *ᵥ v = 0 := by
        rw [hvdef, Matrix.mulVec_mulVec]
        show (cT σ Fm * H * Zm) *ᵥ z = 0
        rw [hFZ, Matrix.zero_mulVec]
      apply hv0
      rw [← hc, ← e1, e2, Matrix.mulVec_zero]
    -- `E₀ + Kv` is totally isotropic of dimension `m + 1`
    have hTI : TI (E₀ ⊔ K ∙ v) := by
      intro x hx y hy
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 hx₂
      obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hy₂
      rw [hform_add_left, hform_add_right, hform_add_right, hform_smul_right, hform_smul_left,
        hform_smul_left, hform_smul_right, hE₀iso _ hx₁ _ hy₁, hEv _ hx₁, hvv,
        hform_symm σ hσ hH, hEv _ hy₁]
      simp
    have hdim : Module.finrank K ↥(E₀ ⊔ K ∙ v) = m + 1 := by
      have hinf : E₀ ⊓ K ∙ v = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
        obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 hx₂
        by_cases hα : α = 0
        · simp [hα]
        · exact absurd ((Submodule.smul_mem_iff E₀ hα).1 hx₁) hvE
      have := Submodule.finrank_sup_add_finrank_inf_eq E₀ (K ∙ v)
      rw [hinf, finrank_bot, add_zero, hE₀, finrank_span_singleton hv0] at this
      exact this
    have := hmax _ hTI
    omega
  have hHZdet : IsUnit HZ.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    by_contra hne
    have hsub : HZ *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    apply haniso (x - y) (sub_ne_zero.2 hne)
    rw [hsub, dotProduct_zero]
  -- the change of basis
  let Q : Matrix (Fin n) (Idx m k) K := fromCols (fromCols Em Zm) Fm
  have hQH : cT σ Q * H = fromRows (fromRows (cT σ Em * H) (cT σ Zm * H)) (cT σ Fm * H) := by
    show cT σ (fromCols (fromCols Em Zm) Fm) * H = _
    rw [cT_fromCols, cT_fromCols, fromRows_mul, fromRows_mul]
  have hQ : cT σ Q * H * Q = stdJ HZ := by
    rw [hQH]
    show fromRows (fromRows (cT σ Em * H) (cT σ Zm * H)) (cT σ Fm * H) *
      fromCols (fromCols Em Zm) Fm = _
    rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromRows_mul, mul_fromCols, stdJ, blk3]
    rw [hEE, hEZ, hEF, hZE, hZF, hFE, hFZ, hFF]
  let Jinv : Matrix (Idx m k) (Idx m k) K := blk3 0 0 1 0 HZ⁻¹ 0 1 0 0
  have hJ : Jinv * stdJ HZ = 1 := by
    rw [stdJ, blk3_mul, blk3_one]
    refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [Matrix.nonsing_inv_mul _ hHZdet]
  let Q' : Matrix (Idx m k) (Fin n) K := Jinv * cT σ Q * H
  have hQ'Q : Q' * Q = 1 := by
    show Jinv * cT σ Q * H * Q = 1
    rw [Matrix.mul_assoc Jinv, Matrix.mul_assoc Jinv, hQ, hJ]
  have hcard : Fintype.card (Idx m k) = Fintype.card (Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    exact hnk
  have hQQ' : Q * Q' = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Idx m k) (Fin n) K hcard).1 hQ'Q
  exact ⟨m, k, HZ, Q, Q', hm32, hHZ, hHZdet, haniso, hQ'Q, hQQ', hQ⟩

end GroupIso.Classical.P6Unit
