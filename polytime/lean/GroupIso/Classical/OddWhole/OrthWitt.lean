import GroupIso.Classical.OddWhole.OrthStd
import GroupIso.MatrixGroup.Nonalt.Omega

/-!
# Orthogonal factors: standard coordinates

`orth_exists_std` (`family:odd-whole-hom`): a valid stable quadratic form becomes, after a change of
basis, a form with polar Gram matrix `[[0, I, 0], [I, 0, 0], [0, 0, H]]`, `dim E = 32`, `H`
symmetric invertible. A totally singular subspace of dimension `32` (stability) has a dual family
of singular, pairwise orthogonal vectors (`GroupIso.Deg2.R2b.omega_family`, proved for wave 2);
`Z` is the orthogonal complement of the resulting hyperbolic space, of dimension `n - 64` by
rank–nullity, and the restricted form on `Z` is nondegenerate. Proved.
-/

namespace GroupIso.Classical.P6Orth

open Matrix GroupIso.Classical

variable {K : Type} [Field K] {n : ℕ}

/-- The polar Gram matrix is symmetric. -/
theorem polarMat_transpose (Q : QuadraticForm K (Fin n → K)) : (polarMat Q)ᵀ = polarMat Q := by
  ext i j
  simp [polarMat, QuadraticMap.polar_comm]

/-- The polar Gram matrix after a change of basis. -/
theorem polarMat_compGL (Q : QuadraticForm K (Fin n → K)) (g₀ : GL (Fin n) K) :
    polarMat (compGL Q g₀) =
      ((g₀ : Matrix (Fin n) (Fin n) K))ᵀ * polarMat Q * (g₀ : Matrix (Fin n) (Fin n) K) := by
  ext i j
  have h : ∀ x y, QuadraticMap.polar (compGL Q g₀) x y =
      QuadraticMap.polar Q ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ x)
        ((g₀ : Matrix (Fin n) (Fin n) K) *ᵥ y) := fun x y => by
    simp [QuadraticMap.polar, Matrix.mulVec_add]
  change QuadraticMap.polar (compGL Q g₀) (Pi.single i 1) (Pi.single j 1) = _
  rw [h, polar_eq_dot, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  simp [Matrix.mulVec_single, single_dotProduct]

/-- `(Mᵀ B M)_{ij} = col_i(M) ⬝ B col_j(M)`. -/
theorem transpose_mul_mul_apply {B M : Matrix (Fin n) (Fin n) K} (i j : Fin n) :
    (Mᵀ * B * M) i j = (fun r => M r i) ⬝ᵥ B *ᵥ (fun s => M s j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

/-- **Standard coordinates from a hyperbolic family.** If `e_i, f_i` (`i < m`) satisfy
`β(e_i, e_j) = β(f_i, f_j) = 0` and `β(e_i, f_j) = δ_ij` for the form `β(x, y) = xᵀ B y`, with
`B` symmetric invertible, then the matrix with columns `e_i`, `f_i` and a basis `z_l` of the
orthogonal complement `Z` is invertible and transforms `B` into `stdB σ H`, `H` the Gram matrix of
`β` on `Z`. -/
theorem std_of_families {m : ℕ} (B : Matrix (Fin n) (Fin n) K) (hBt : Bᵀ = B) (hBu : IsUnit B.det)
    (e f : Fin m → Fin n → K) (hee : ∀ i j, e i ⬝ᵥ B *ᵥ e j = 0)
    (hff : ∀ i j, f i ⬝ᵥ B *ᵥ f j = 0) (hef : ∀ i j, e i ⬝ᵥ B *ᵥ f j = if i = j then 1 else 0) :
    ∃ (k : ℕ) (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n) (H : Matrix (Fin k) (Fin k) K)
      (M₀ : Matrix (Fin n) (Fin n) K), IsUnit M₀.det ∧ Hᵀ = H ∧ IsUnit H.det ∧
        M₀ᵀ * B * M₀ = stdB σ H := by
  classical
  set β : (Fin n → K) → (Fin n → K) → K := fun x y => x ⬝ᵥ B *ᵥ y with hβ
  have hβsymm : ∀ x y, β x y = β y x := fun x y => by
    simp only [hβ]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBt, dotProduct_comm]
  have hfe : ∀ i j, β (f i) (e j) = if i = j then 1 else 0 := fun i j => by
    rw [hβsymm]; simp only [hβ, hef]; simp [eq_comm]
  replace hee : ∀ i j, β (e i) (e j) = 0 := hee
  replace hff : ∀ i j, β (f i) (f j) = 0 := hff
  replace hef : ∀ i j, β (e i) (f j) = if i = j then 1 else 0 := hef
  have hβadd : ∀ x y y', β x (y + y') = β x y + β x y' := fun x y y' => by
    simp [hβ, Matrix.mulVec_add, dotProduct_add]
  have hβsmul : ∀ x (c : K) y, β x (c • y) = c * β x y := fun x c y => by
    simp [hβ, Matrix.mulVec_smul, dotProduct_smul]
  have hβsum : ∀ {ι : Type} (s : Finset ι) x (y : ι → Fin n → K),
      β x (∑ i ∈ s, y i) = ∑ i ∈ s, β x (y i) := fun s x y => by
    simp [hβ, Matrix.mulVec_sum, dotProduct_sum]
  -- `R x = (β(f_i, x), β(e_i, x))`, `Z = ker R`
  let R : Matrix (Fin m ⊕ Fin m) (Fin n) K := Matrix.of fun t c => match t with
    | .inl i => (f i ᵥ* B) c
    | .inr i => (e i ᵥ* B) c
  have hR : ∀ x t, (R *ᵥ x) t = match t with
      | .inl i => β (f i) x
      | .inr i => β (e i) x := fun x t => by
    cases t <;> simp [R, hβ, Matrix.mulVec, Matrix.dotProduct_mulVec]
  set Z := LinearMap.ker R.mulVecLin with hZ
  have hsurj : Function.Surjective R.mulVecLin := by
    intro t
    refine ⟨∑ i, t (.inl i) • e i + ∑ i, t (.inr i) • f i, ?_⟩
    funext s
    rw [Matrix.mulVecLin_apply, hR]
    cases s with
    | inl j =>
      simp only [hβadd, hβsum, hβsmul, hfe, hff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]
    | inr j =>
      simp only [hβadd, hβsum, hβsmul, hee, hef, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Finset.sum_const_zero, zero_add]
  set k := Module.finrank K Z with hk
  have hdim : k + (m + m) = n := by
    have := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin] at this
    rw [hk, hZ]
    omega
  let zb := Module.finBasis K Z
  let z : Fin k → Fin n → K := fun l => (zb l : Fin n → K)
  have hzR : ∀ l, R *ᵥ z l = 0 := fun l => (zb l).2
  have hfz : ∀ i l, β (f i) (z l) = 0 := fun i l => by
    have := congrFun (hzR l) (.inl i); rw [hR] at this; exact this
  have hez : ∀ i l, β (e i) (z l) = 0 := fun i l => by
    have := congrFun (hzR l) (.inr i); rw [hR] at this; exact this
  have hzf : ∀ i l, β (z l) (f i) = 0 := fun i l => by rw [hβsymm]; exact hfz i l
  have hze : ∀ i l, β (z l) (e i) = 0 := fun i l => by rw [hβsymm]; exact hez i l
  set H : Matrix (Fin k) (Fin k) K := Matrix.of fun l l' => β (z l) (z l')
  have hHt : Hᵀ = H := by
    ext l l'
    rw [Matrix.transpose_apply]
    exact hβsymm _ _
  -- the coordinates
  have hcard : Fintype.card (Σ A : Blk, Fin (bd m k A)) = Fintype.card (Fin n) := by
    rw [Fintype.card_sigma, Blk.sum_eq, Fintype.card_fin]
    simp [bd]
    omega
  let σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n := Fintype.equivOfCardEq hcard
  let col : (Σ A : Blk, Fin (bd m k A)) → Fin n → K := fun x => match x with
    | ⟨.E, i⟩ => e i
    | ⟨.F, i⟩ => f i
    | ⟨.Z, l⟩ => z l
  let M₀ : Matrix (Fin n) (Fin n) K := Matrix.of fun r c => col (σ.symm c) r
  have hM₀col : ∀ x, (fun r => M₀ r (σ x)) = col x := fun x => by
    funext r; simp [M₀]
  have hgram : M₀ᵀ * B * M₀ = stdB σ H := by
    refine mat_ext σ fun A A' => ?_
    ext a b
    have hl : blk σ A A' (M₀ᵀ * B * M₀) a b = β (col ⟨A, a⟩) (col ⟨A', b⟩) := by
      rw [blk_apply, transpose_mul_mul_apply, hM₀col, hM₀col]
    rw [hl]
    cases A <;> cases A'
    · change β (e a) (e b) = blk σ .E .E (stdB σ H) a b
      rw [stdB, blk_mk9_EE, hee]; rfl
    · change β (e a) (f b) = blk σ .E .F (stdB σ H) a b
      rw [stdB, blk_mk9_EF, hef, Matrix.one_apply]
    · change β (e a) (z b) = blk σ .E .Z (stdB σ H) a b
      rw [stdB, blk_mk9_EZ, hez]; rfl
    · change β (f a) (e b) = blk σ .F .E (stdB σ H) a b
      rw [stdB, blk_mk9_FE, hfe, Matrix.one_apply]
    · change β (f a) (f b) = blk σ .F .F (stdB σ H) a b
      rw [stdB, blk_mk9_FF, hff]; rfl
    · change β (f a) (z b) = blk σ .F .Z (stdB σ H) a b
      rw [stdB, blk_mk9_FZ, hfz]; rfl
    · change β (z a) (e b) = blk σ .Z .E (stdB σ H) a b
      rw [stdB, blk_mk9_ZE, hze]; rfl
    · change β (z a) (f b) = blk σ .Z .F (stdB σ H) a b
      rw [stdB, blk_mk9_ZF, hzf]; rfl
    · change β (z a) (z b) = blk σ .Z .Z (stdB σ H) a b
      rw [stdB, blk_mk9_ZZ]; rfl
  -- `M₀` is injective
  have hM₀v : ∀ c : Fin n → K, M₀ *ᵥ c = ∑ i, c (σ ⟨.E, i⟩) • e i + ∑ i, c (σ ⟨.F, i⟩) • f i +
      ∑ l, c (σ ⟨.Z, l⟩) • z l := fun c => by
    funext r
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [sum_fin_n σ, Fintype.sum_sigma, Blk.sum_eq]
    simp [M₀, col, mul_comm]
  have hM₀inj : ∀ c, M₀ *ᵥ c = 0 → c = 0 := by
    intro c hc
    rw [hM₀v] at hc
    have hE : ∀ j, c (σ ⟨.E, j⟩) = 0 := fun j => by
      have := congrArg (β (f j)) hc
      simp only [hβadd, hβsum, hβsmul, hfe, hff, hfz, mul_ite, mul_one, mul_zero,
        Finset.sum_const_zero, add_zero] at this
      simpa [hβ] using this
    have hF : ∀ j, c (σ ⟨.F, j⟩) = 0 := fun j => by
      have := congrArg (β (e j)) hc
      simp only [hβadd, hβsum, hβsmul, hee, hef, hez, mul_ite, mul_one, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero] at this
      simpa [hβ] using this
    simp only [hE, hF, zero_smul, Finset.sum_const_zero, zero_add] at hc
    have hZ0 : ∀ l, c (σ ⟨.Z, l⟩) = 0 := by
      have hli := zb.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      refine hli _ (Subtype.ext ?_)
      simpa [z] using hc
    funext r
    obtain ⟨⟨A, a⟩, rfl⟩ := σ.surjective r
    cases A
    · exact hE a
    · exact hF a
    · exact hZ0 a
  have hM₀u : IsUnit M₀.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hv (hM₀inj v hMv)
  -- `H` is invertible
  have hSu : IsUnit (stdB σ H).det := by
    rw [← hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hM₀u.mul hBu).mul hM₀u
  have hHu : IsUnit H.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hHv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hz0 : mk3 σ (0 : Fin m → K) 0 (0 : Fin k → K) = 0 := by
      refine vec_ext σ fun A => ?_
      cases A <;> simp
    have h1 : stdB σ H *ᵥ mk3 σ 0 0 v = 0 := by
      rw [stdB, mk9_mulVec]
      simp only [Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, hHv]
      exact hz0
    have hinj : Function.Injective (stdB σ H).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hSu)
    have : mk3 σ (0 : Fin m → K) 0 v = mk3 σ 0 0 0 := by
      apply hinj
      rw [h1, hz0, Matrix.mulVec_zero]
    exact hv (mk3_inj.1 this).2.2
  exact ⟨k, σ, H, M₀, hM₀u, hHt, hHu, hgram⟩

/-- **Standard coordinates** (`family:odd-whole-hom`: "choose the largest even integer `m` not
exceeding the Witt index and write `V = E ⊕ E^∨ ⊕ Z` ... Choose the hyperbolic pairing blocks to be
identity matrices"). A valid stable quadratic form becomes, after a change of basis `g₀`, a form
with polar Gram matrix `[[0, I, 0], [I, 0, 0], [0, 0, H]]` with `dim E = 32` (a totally singular
subspace of dimension `32` exists by stability) and `H` symmetric invertible. The paper takes `m`
as large as possible, so that `dim Z ≤ 4`; the argument here does not need this. -/
theorem orth_exists_std [Fintype K] (h2 : (2 : K) ≠ 0) (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) :
    ∃ (k : ℕ) (σ : (Σ A : Blk, Fin (bd 32 k A)) ≃ Fin n) (H : Matrix (Fin k) (Fin k) K)
      (g₀ : GL (Fin n) K), Hᵀ = H ∧ IsUnit H.det ∧ polarMat (compGL Q g₀) = stdB σ H := by
  obtain ⟨hn, U, hU, hQU⟩ := hS
  set B := polarMat Q with hBdef
  have hBt : Bᵀ = B := polarMat_transpose Q
  have hBu : IsUnit B.det := isUnit_polarMat_det Q hV
  set β : (Fin n → K) → (Fin n → K) → K := fun x y => x ⬝ᵥ B *ᵥ y with hβ
  have hβsymm : ∀ x y, β x y = β y x := fun x y => by
    simp only [hβ]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBt, dotProduct_comm]
  -- the matrix form of `Q`
  set Qm : Matrix (Fin n) (Fin n) K := (2 : K)⁻¹ • B with hQm
  have hQmB : Qm + Qmᵀ = B := by
    rw [hQm, Matrix.transpose_smul, hBt, ← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
  have hquad : ∀ x, GroupIso.MatrixGroup.quadForm Qm x = Q x := fun x => by
    have hp : (2 : K) * Q x = β x x := by
      simp only [hβ]
      rw [hBdef, ← polar_eq_dot, QuadraticMap.polar_self, two_smul, two_mul]
    simp only [GroupIso.MatrixGroup.quadForm, hQm, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    rw [show x ⬝ᵥ B *ᵥ x = β x x from rfl, ← hp, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  obtain ⟨e₀, f₀, he₀, hf₀, hd₀, -, -⟩ := GroupIso.Deg2.R2b.omega_family Qm
    (by rw [hQmB]; exact hBu) U (fun x hx => by rw [hquad]; exact hQU x hx)
  have hconv : ∀ x y, GroupIso.Deg2.R2b.hf (RingHom.id K) (Qm + Qmᵀ) x y = β x y := fun x y => by
    rw [hQmB]; rfl
  -- the hyperbolic families, indexed by `Fin 32`
  set e : Fin 32 → Fin n → K := fun i => e₀ (Fin.cast hU.symm i)
  set f : Fin 32 → Fin n → K := fun i => f₀ (Fin.cast hU.symm i)
  have hee : ∀ i j, β (e i) (e j) = 0 := fun i j => by rw [← hconv]; exact he₀ _ _
  have hff : ∀ i j, β (f i) (f j) = 0 := fun i j => by rw [← hconv]; exact hf₀ _ _
  have hef : ∀ i j, β (e i) (f j) = if i = j then 1 else 0 := fun i j => by
    rw [← hconv]
    have := hd₀ (Fin.cast hU.symm i) (Fin.cast hU.symm j)
    rw [this]
    simp [Fin.cast_inj]
  obtain ⟨k, σ, H, M₀, hM₀, hHt, hHu, hgram⟩ := std_of_families B hBt hBu e f hee hff hef
  refine ⟨k, σ, H, Matrix.GeneralLinearGroup.mk'' M₀ hM₀, hHt, hHu, ?_⟩
  rw [polarMat_compGL]
  exact hgram

end GroupIso.Classical.P6Orth
