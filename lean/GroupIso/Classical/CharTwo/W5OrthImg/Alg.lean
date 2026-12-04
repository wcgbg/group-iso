import GroupIso.Classical.CharTwo.P6bC2Img.OrthPair

/-!
# Siegel coefficient operators on the orthogonal tensor square

Helpers (wave 5, key `OrthImg`) for `GroupIso.Classical.orthAlg_subset_envAlg_odd` and
`GroupIso.Classical.orthAlg_subset_envAlg_even` (`family:orthogonal-image`).

Over a field `L` of characteristic 2, with a polar Gram matrix `J` and a representative `X` of the
quadratic class (`OD J X`), write `b(v, w) = vᵀ J w` (`bf`) and `q(v) = ⟨X, v vᵀ⟩` (`qf`, the
quadratic form, `f_Q(v ⊗ v) = Q(v)`). For `c` singular and `d ⊥ c` the Siegel transformation
`ρ_{c, t d} = 1 + t E + t² q(d) F` (`E = c (J d)ᵀ + d (J c)ᵀ`, `F = c (J c)ᵀ`) acts on
`T = Mat(n, L)` by `Y ↦ g Y gᵀ = Y + t L₁ Y + t² L₂ Y + t³ L₃ Y + t⁴ L₄ Y` (`Lop1` … `Lop4`).

* `Lop4_eq`: `L₄ = q(d)² r_{c cᵀ, c cᵀ}`;
* `Lop2_eq`: for `q(d) = 0`, `L₂ = r_{c cᵀ, d dᵀ} + r_{d dᵀ, c cᵀ} + s_{c dᵀ, c dᵀ}`;
* `genR`, `genS` (the generation steps): a subspace of `T` stable under all `L₁, L₂, L₄`
  containing `e eᵀ` contains `Γ ∩ X^⊥`, and one containing `Γ ∩ X^⊥` and `e e'ᵀ` contains `ω^⊥`,
  for a frame of three mutually orthogonal hyperbolic pairs (`HypFrame`).
-/

namespace GroupIso.W5OrthImg

open GroupIso.Classical GroupIso.Classical.P6bC2Img Matrix

variable {L : Type} [Field L] {n : ℕ}

local notation "Mt" => Matrix (Fin n) (Fin n) L

/-- The polar form `b(v, w) = vᵀ J w`. -/
def bf (J : Mt) (v w : Fin n → L) : L := v ⬝ᵥ J *ᵥ w

/-- The quadratic form `q(v) = ⟨X, v vᵀ⟩`. -/
def qf (J X : Mt) (v : Fin n → L) : L := pp J X (vecMulVec v v)

/-- `Y ↦ P Y Rᵀ`. -/
def lr (P R : Mt) : Module.End L Mt where
  toFun Y := P * Y * Rᵀ
  map_add' Y Y' := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Y := by simp

theorem lr_apply (P R Y : Mt) : lr P R Y = P * Y * Rᵀ := rfl

theorem lr_add_left (P P' R : Mt) : lr (P + P') R = lr P R + lr P' R :=
  LinearMap.ext fun Y => by simp [lr_apply, Matrix.add_mul]

theorem lr_add_right (P R R' : Mt) : lr P (R + R') = lr P R + lr P R' :=
  LinearMap.ext fun Y => by simp [lr_apply, Matrix.mul_add, Matrix.transpose_add]

theorem lr_vmv (P R : Mt) (y y' : Fin n → L) :
    lr P R (vecMulVec y y') = vecMulVec (P *ᵥ y) (R *ᵥ y') := by
  rw [lr_apply, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- `E = c (J d)ᵀ + d (J c)ᵀ`. -/
def Emat (J : Mt) (c d : Fin n → L) : Mt := vecMulVec c (J *ᵥ d) + vecMulVec d (J *ᵥ c)

/-- `F = c (J c)ᵀ`. -/
def Fmat (J : Mt) (c : Fin n → L) : Mt := vecMulVec c (J *ᵥ c)

/-- The linear coefficient `L₁ Y = E Y + Y Eᵀ`. -/
def Lop1 (J : Mt) (c d : Fin n → L) : Module.End L Mt := lr (Emat J c d) 1 + lr 1 (Emat J c d)

/-- The quadratic coefficient `L₂ Y = E Y Eᵀ + q(d) (F Y + Y Fᵀ)`. -/
def Lop2 (J X : Mt) (c d : Fin n → L) : Module.End L Mt :=
  lr (Emat J c d) (Emat J c d) + qf J X d • (lr (Fmat J c) 1 + lr 1 (Fmat J c))

/-- The cubic coefficient `L₃ Y = q(d) (E Y Fᵀ + F Y Eᵀ)`. -/
def Lop3 (J X : Mt) (c d : Fin n → L) : Module.End L Mt :=
  qf J X d • (lr (Emat J c d) (Fmat J c) + lr (Fmat J c) (Emat J c d))

/-- The quartic coefficient `L₄ Y = q(d)² F Y Fᵀ`. -/
def Lop4 (J X : Mt) (c d : Fin n → L) : Module.End L Mt := (qf J X d) ^ 2 • lr (Fmat J c) (Fmat J c)

section Basic

variable {J X : Matrix (Fin n) (Fin n) L}

theorem dot_J (h : OD J X) (v w : Fin n → L) : (J *ᵥ v) ⬝ᵥ w = bf J v w := by
  calc (J *ᵥ v) ⬝ᵥ w = w ⬝ᵥ J *ᵥ v := dotProduct_comm _ _
    _ = (w ᵥ* J) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = (J *ᵥ w) ⬝ᵥ v := by rw [← vecMul_transpose, h.symm]
    _ = bf J v w := by rw [bf, dotProduct_comm]

theorem bf_symm (h : OD J X) (v w : Fin n → L) : bf J v w = bf J w v := by
  rw [← dot_J h, bf, dotProduct_comm]

theorem bf_add_left (J : Mt) (u v w : Fin n → L) : bf J (u + v) w = bf J u w + bf J v w := by
  simp [bf, add_dotProduct]

theorem bf_add_right (J : Mt) (u v w : Fin n → L) : bf J u (v + w) = bf J u v + bf J u w := by
  simp [bf, Matrix.mulVec_add, dotProduct_add]

theorem bf_sub_right (J : Mt) (u v w : Fin n → L) : bf J u (v - w) = bf J u v - bf J u w := by
  simp [bf, Matrix.mulVec_sub, dotProduct_sub]

theorem bf_smul_left (J : Mt) (a : L) (v w : Fin n → L) : bf J (a • v) w = a * bf J v w := by
  simp [bf]

theorem bf_smul_right (J : Mt) (a : L) (v w : Fin n → L) : bf J v (a • w) = a * bf J v w := by
  simp [bf, Matrix.mulVec_smul]

theorem bf_zero_right (J : Mt) (v : Fin n → L) : bf J v 0 = 0 := by simp [bf]

theorem bf_self [CharP L 2] (h : OD J X) (v : Fin n → L) : bf J v v = 0 := by
  simp only [bf, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [sum_sum_eq_diag_add_upper]
  refine (add_eq_zero_iff_eq_neg.2 ?_)
  rw [Finset.sum_eq_zero fun i _ => by simp [h.diag], Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun j _ => ?_, neg_zero]
  split_ifs
  · have hJ : J j i = J i j := by
      have := congrFun (congrFun h.symm i) j; simpa [Matrix.transpose_apply] using this
    rw [hJ, show v i * (J i j * v j) + v j * (J i j * v i) = 2 * (v i * J i j * v j) by ring,
      CharTwo.two_eq_zero, zero_mul]
  · rfl

/-- `⟨Y, p rᵀ⟩ = (J p) · Y (J r)`. -/
theorem pp_vmv (Y : Mt) (p r : Fin n → L) :
    pp J Y (vecMulVec p r) = (J *ᵥ p) ⬝ᵥ (Y *ᵥ (J *ᵥ r)) := by
  rw [pp_eq_sum, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  simp only [vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring_nf

theorem pp_vmv_vmv (h : OD J X) (a a' p r : Fin n → L) :
    pp J (vecMulVec a a') (vecMulVec p r) = bf J p a * bf J a' r := by
  rw [pp_vmv, vecMulVec_mulVec, op_smul_eq_smul, dot_J h, bf_smul_right, mul_comm]
  rfl

theorem pp_vmv_omega (h : OD J X) (v w : Fin n → L) :
    pp J (vecMulVec v w) (omegaMat J) = bf J v w := by
  rw [pp_comm h, pp_vmv, Matrix.mulVec_mulVec, omegaMat, Matrix.nonsing_inv_mul _ h.unit,
    Matrix.one_mulVec, dot_J h, bf_symm h]

theorem sqX_vmv (v w : Fin n → L) : sqX (vecMulVec v w) = vecMulVec v w + vecMulVec w v := by
  change vecMulVec v w + (vecMulVec v w)ᵀ = _
  rw [transpose_vecMulVec]

theorem pp_X_sqX (h : OD J X) (Z : Mt) : pp J X (sqX Z) = pp J Z (omegaMat J) := by
  rw [← pp_sqX h, h.sqX_X, pp_comm h]

theorem qf_add (h : OD J X) (v w : Fin n → L) :
    qf J X (v + w) = qf J X v + qf J X w + bf J v w := by
  have e : vecMulVec (v + w) (v + w) = vecMulVec v v + vecMulVec w w + sqX (vecMulVec v w) := by
    rw [sqX_vmv]; simp only [add_vecMulVec, vecMulVec_add]; abel
  rw [qf, e, map_add, map_add, pp_X_sqX h, pp_vmv_omega h]; rfl

theorem qf_smul (a : L) (v : Fin n → L) : qf J X (a • v) = a ^ 2 * qf J X v := by
  rw [qf, smul_vecMulVec, vecMulVec_smul, smul_smul, map_smul, smul_eq_mul, qf]; ring

theorem vmv_mem_sym [CharP L 2] (v : Fin n → L) :
    sqX (vecMulVec v v) = 0 := by
  rw [sqX_vmv]; ext i j; exact CharTwo.add_self_eq_zero _

theorem Emat_mulVec (h : OD J X) (c d y : Fin n → L) :
    Emat J c d *ᵥ y = bf J d y • c + bf J c y • d := by
  simp only [Emat, Matrix.add_mulVec, vecMulVec_mulVec, dot_J h, op_smul_eq_smul]

theorem Fmat_mulVec (h : OD J X) (c y : Fin n → L) : Fmat J c *ᵥ y = bf J c y • c := by
  simp only [Fmat, vecMulVec_mulVec, dot_J h, op_smul_eq_smul]

theorem Lop1_vmv (h : OD J X) (c d y y' : Fin n → L) :
    Lop1 J c d (vecMulVec y y') = vecMulVec (bf J d y • c + bf J c y • d) y' +
      vecMulVec y (bf J d y' • c + bf J c y' • d) := by
  simp only [Lop1, LinearMap.add_apply, lr_vmv, Emat_mulVec h, Matrix.one_mulVec]

theorem Lop2_vmv (h : OD J X) (c d y y' : Fin n → L) :
    Lop2 J X c d (vecMulVec y y') = vecMulVec (bf J d y • c + bf J c y • d)
      (bf J d y' • c + bf J c y' • d) + qf J X d • (vecMulVec (bf J c y • c) y' +
        vecMulVec y (bf J c y' • c)) := by
  simp only [Lop2, LinearMap.add_apply, LinearMap.smul_apply, lr_vmv, Emat_mulVec h,
    Fmat_mulVec h, Matrix.one_mulVec]

theorem Lop4_vmv (h : OD J X) (c d y y' : Fin n → L) :
    Lop4 J X c d (vecMulVec y y') = (qf J X d) ^ 2 • vecMulVec (bf J c y • c) (bf J c y' • c) := by
  simp only [Lop4, LinearMap.smul_apply, lr_vmv, Fmat_mulVec h]

theorem lr_vmv_vmv (a a' p p' : Fin n → L) (Y : Mt) :
    lr (vecMulVec a (J *ᵥ a')) (vecMulVec p (J *ᵥ p')) Y = pp J Y (vecMulVec a' p') • vecMulVec a p := by
  rw [lr_apply, transpose_vecMulVec, vecMulVec_mul, vecMulVec_mul_vecMulVec, pp_vmv,
    ← Matrix.dotProduct_mulVec, vecMulVec_smul]

theorem Lop4_eq (c d : Fin n → L) :
    Lop4 J X c d = (qf J X d) ^ 2 • rk J (vecMulVec c c) (vecMulVec c c) :=
  LinearMap.ext fun Y => by
    simp only [Lop4, Fmat, LinearMap.smul_apply, lr_vmv_vmv, rk_apply]

theorem Lop2_eq [CharP L 2] (c d : Fin n → L) (hd : qf J X d = 0) :
    Lop2 J X c d = rk J (vecMulVec c c) (vecMulVec d d) + rk J (vecMulVec d d) (vecMulVec c c) +
      sk J (vecMulVec c d) (vecMulVec c d) :=
  LinearMap.ext fun Y => by
    simp only [Lop2, hd, zero_smul, add_zero, Emat, lr_add_left, lr_add_right,
      LinearMap.add_apply, lr_vmv_vmv, rk_apply, sk_apply, sqX_vmv, map_add, smul_add,
      add_smul]
    have h2 : ∀ Z : Mt, Z + Z = 0 := fun Z => by ext i j; exact CharTwo.add_self_eq_zero _
    rw [add_add_add_comm (pp J Y (vecMulVec c d) • vecMulVec c d) _
      (pp J Y (vecMulVec c d) • vecMulVec c d), h2, zero_add]
    abel

end Basic


/-! ## A frame of three hyperbolic pairs and the generation steps -/

section Gen

variable {J X : Matrix (Fin n) (Fin n) L}

/-- Three mutually orthogonal hyperbolic pairs `(e, f)`, `(e₁, f₁)`, `(e₂, f₂)` of singular
vectors (`b(e, f) = 1`). -/
structure HypFrame (J X : Matrix (Fin n) (Fin n) L) where
  od : OD J X
  e : Fin n → L
  f : Fin n → L
  e₁ : Fin n → L
  f₁ : Fin n → L
  e₂ : Fin n → L
  f₂ : Fin n → L
  q_e : qf J X e = 0
  q_f : qf J X f = 0
  q_e₁ : qf J X e₁ = 0
  q_f₁ : qf J X f₁ = 0
  q_e₂ : qf J X e₂ = 0
  q_f₂ : qf J X f₂ = 0
  b_ef : bf J e f = 1
  b_e₁f₁ : bf J e₁ f₁ = 1
  b_e₂f₂ : bf J e₂ f₂ = 1
  b_ee₁ : bf J e e₁ = 0
  b_ef₁ : bf J e f₁ = 0
  b_fe₁ : bf J f e₁ = 0
  b_ff₁ : bf J f f₁ = 0
  b_ee₂ : bf J e e₂ = 0
  b_ef₂ : bf J e f₂ = 0
  b_fe₂ : bf J f e₂ = 0
  b_ff₂ : bf J f f₂ = 0
  b_e₁e₂ : bf J e₁ e₂ = 0
  b_e₁f₂ : bf J e₁ f₂ = 0
  b_f₁e₂ : bf J f₁ e₂ = 0
  b_f₁f₂ : bf J f₁ f₂ = 0

attribute [simp] HypFrame.q_e HypFrame.q_f HypFrame.q_e₁ HypFrame.q_f₁ HypFrame.q_e₂
  HypFrame.q_f₂ HypFrame.b_ef HypFrame.b_e₁f₁ HypFrame.b_e₂f₂ HypFrame.b_ee₁ HypFrame.b_ef₁
  HypFrame.b_fe₁ HypFrame.b_ff₁ HypFrame.b_ee₂ HypFrame.b_ef₂ HypFrame.b_fe₂ HypFrame.b_ff₂
  HypFrame.b_e₁e₂ HypFrame.b_e₁f₂ HypFrame.b_f₁e₂ HypFrame.b_f₁f₂

namespace HypFrame

variable (H : HypFrame J X)

@[simp] theorem b_fe : bf J H.f H.e = 1 := by rw [bf_symm H.od]; exact H.b_ef

@[simp] theorem b_f₁e₁ : bf J H.f₁ H.e₁ = 1 := by rw [bf_symm H.od]; exact H.b_e₁f₁

@[simp] theorem b_f₂e₂ : bf J H.f₂ H.e₂ = 1 := by rw [bf_symm H.od]; exact H.b_e₂f₂

@[simp] theorem b_e₁e : bf J H.e₁ H.e = 0 := by rw [bf_symm H.od]; exact H.b_ee₁

@[simp] theorem b_f₁e : bf J H.f₁ H.e = 0 := by rw [bf_symm H.od]; exact H.b_ef₁

@[simp] theorem b_e₁f : bf J H.e₁ H.f = 0 := by rw [bf_symm H.od]; exact H.b_fe₁

@[simp] theorem b_f₁f : bf J H.f₁ H.f = 0 := by rw [bf_symm H.od]; exact H.b_ff₁

@[simp] theorem b_e₂e : bf J H.e₂ H.e = 0 := by rw [bf_symm H.od]; exact H.b_ee₂

@[simp] theorem b_f₂e : bf J H.f₂ H.e = 0 := by rw [bf_symm H.od]; exact H.b_ef₂

@[simp] theorem b_e₂f : bf J H.e₂ H.f = 0 := by rw [bf_symm H.od]; exact H.b_fe₂

@[simp] theorem b_f₂f : bf J H.f₂ H.f = 0 := by rw [bf_symm H.od]; exact H.b_ff₂

@[simp] theorem b_e₂e₁ : bf J H.e₂ H.e₁ = 0 := by rw [bf_symm H.od]; exact H.b_e₁e₂

@[simp] theorem b_f₂e₁ : bf J H.f₂ H.e₁ = 0 := by rw [bf_symm H.od]; exact H.b_e₁f₂

@[simp] theorem b_e₂f₁ : bf J H.e₂ H.f₁ = 0 := by rw [bf_symm H.od]; exact H.b_f₁e₂

@[simp] theorem b_f₂f₁ : bf J H.f₂ H.f₁ = 0 := by rw [bf_symm H.od]; exact H.b_f₁f₂

@[simp] theorem b_ee [CharP L 2] : bf J H.e H.e = 0 := bf_self H.od _

@[simp] theorem b_ff [CharP L 2] : bf J H.f H.f = 0 := bf_self H.od _

@[simp] theorem b_e₁e₁ [CharP L 2] : bf J H.e₁ H.e₁ = 0 := bf_self H.od _

@[simp] theorem b_f₁f₁ [CharP L 2] : bf J H.f₁ H.f₁ = 0 := bf_self H.od _

@[simp] theorem b_e₂e₂ [CharP L 2] : bf J H.e₂ H.e₂ = 0 := bf_self H.od _

@[simp] theorem b_f₂f₂ [CharP L 2] : bf J H.f₂ H.f₂ = 0 := bf_self H.od _

end HypFrame

/-- The subspace is stable under the Siegel coefficient operators `L₁, L₂, L₄`. -/
def Moves (J X : Matrix (Fin n) (Fin n) L) (N : Submodule L (Matrix (Fin n) (Fin n) L)) : Prop :=
  ∀ c d, qf J X c = 0 → bf J c d = 0 → ∀ Y ∈ N,
    Lop1 J c d Y ∈ N ∧ Lop2 J X c d Y ∈ N ∧ Lop4 J X c d Y ∈ N

theorem two_mat [CharP L 2] (Z : Matrix (Fin n) (Fin n) L) : Z + Z = 0 := by
  ext i j; exact CharTwo.add_self_eq_zero _

/-- The projection onto `⟨e, f⟩^⊥`. -/
def HypFrame.pi (H : HypFrame J X) (v : Fin n → L) : Fin n → L :=
  v - bf J H.f v • H.e - bf J H.e v • H.f

theorem HypFrame.decomp (H : HypFrame J X) (v : Fin n → L) :
    v = bf J H.f v • H.e + bf J H.e v • H.f + H.pi v := by
  simp only [HypFrame.pi]; abel

theorem HypFrame.pi_e [CharP L 2] (H : HypFrame J X) (v : Fin n → L) : bf J H.e (H.pi v) = 0 := by
  simp [HypFrame.pi, bf_sub_right, bf_smul_right]

theorem HypFrame.pi_f [CharP L 2] (H : HypFrame J X) (v : Fin n → L) : bf J H.f (H.pi v) = 0 := by
  simp [HypFrame.pi, bf_sub_right, bf_smul_right]

theorem qf_e₁f₁ (H : HypFrame J X) : qf J X (H.e₁ + H.f₁) = 1 := by
  rw [qf_add H.od]; simp

theorem qf_e₂f₂ (H : HypFrame J X) : qf J X (H.e₂ + H.f₂) = 1 := by
  rw [qf_add H.od]; simp

/-- `C(v, w) = v wᵀ + w vᵀ + b(v, w) γ`, `γ = e fᵀ + f eᵀ`. -/
def Cb (H : HypFrame J X) : (Fin n → L) →ₗ[L] (Fin n → L) →ₗ[L] Matrix (Fin n) (Fin n) L :=
  LinearMap.mk₂ L (fun v w => vecMulVec v w + vecMulVec w v +
      bf J v w • (vecMulVec H.e H.f + vecMulVec H.f H.e))
    (fun v v' w => by simp only [add_vecMulVec, vecMulVec_add, bf_add_left, add_smul]; abel)
    (fun a v w => by
      simp only [smul_vecMulVec, vecMulVec_smul, bf_smul_left, smul_add, mul_smul])
    (fun v w w' => by simp only [add_vecMulVec, vecMulVec_add, bf_add_right, add_smul]; abel)
    (fun a v w => by
      simp only [smul_vecMulVec, vecMulVec_smul, bf_smul_right, smul_add, mul_smul])

theorem Cb_apply (H : HypFrame J X) (v w : Fin n → L) : Cb H v w = vecMulVec v w + vecMulVec w v +
    bf J v w • (vecMulVec H.e H.f + vecMulVec H.f H.e) := rfl

/-- `C'(v, w) = v wᵀ + b(v, w) e fᵀ`. -/
def Cs (H : HypFrame J X) : (Fin n → L) →ₗ[L] (Fin n → L) →ₗ[L] Matrix (Fin n) (Fin n) L :=
  LinearMap.mk₂ L (fun v w => vecMulVec v w + bf J v w • vecMulVec H.e H.f)
    (fun v v' w => by simp only [add_vecMulVec, bf_add_left, add_smul]; abel)
    (fun a v w => by simp only [smul_vecMulVec, bf_smul_left, smul_add, mul_smul])
    (fun v w w' => by simp only [vecMulVec_add, bf_add_right, add_smul]; abel)
    (fun a v w => by simp only [vecMulVec_smul, bf_smul_right, smul_add, mul_smul])

theorem Cs_apply (H : HypFrame J X) (v w : Fin n → L) :
    Cs H v w = vecMulVec v w + bf J v w • vecMulVec H.e H.f := rfl

/-- Membership of a bilinear expression for all vectors, from the frame decomposition. -/
theorem bilin_mem [CharP L 2] (H : HypFrame J X) (B : (Fin n → L) →ₗ[L] (Fin n → L) →ₗ[L] Matrix (Fin n) (Fin n) L)
    (N : Submodule L (Matrix (Fin n) (Fin n) L))
    (hP : ∀ v, (v = H.e ∨ v = H.f ∨ (bf J H.e v = 0 ∧ bf J H.f v = 0)) →
      ∀ w, (w = H.e ∨ w = H.f ∨ (bf J H.e w = 0 ∧ bf J H.f w = 0)) → B v w ∈ N) :
    ∀ v w, B v w ∈ N := by
  have hR : ∀ v, (v = H.e ∨ v = H.f ∨ (bf J H.e v = 0 ∧ bf J H.f v = 0)) → ∀ w, B v w ∈ N := by
    intro v hv w
    rw [H.decomp w]
    simp only [map_add, map_smul]
    exact N.add_mem (N.add_mem (N.smul_mem _ (hP v hv _ (Or.inl rfl)))
      (N.smul_mem _ (hP v hv _ (Or.inr (Or.inl rfl)))))
      (hP v hv _ (Or.inr (Or.inr ⟨H.pi_e w, H.pi_f w⟩)))
  intro v w
  rw [H.decomp v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  exact N.add_mem (N.add_mem (N.smul_mem _ (hR _ (Or.inl rfl) w))
    (N.smul_mem _ (hR _ (Or.inr (Or.inl rfl)) w))) (hR _ (Or.inr (Or.inr ⟨H.pi_e v, H.pi_f v⟩)) w)

/-- Every matrix is a combination of the rank-one matrices `δ_i δ_jᵀ`. -/
theorem mem_of_vmv (N : Submodule L (Matrix (Fin n) (Fin n) L))
    (Φ : Matrix (Fin n) (Fin n) L →ₗ[L] Matrix (Fin n) (Fin n) L)
    (hΦ : ∀ i j, Φ (vecMulVec (Pi.single i 1) (Pi.single j 1)) ∈ N) (Z : Matrix (Fin n) (Fin n) L) :
    Φ Z ∈ N := by
  rw [Matrix.matrix_eq_sum_single Z]
  simp only [map_sum]
  refine N.sum_mem fun i _ => N.sum_mem fun j _ => ?_
  rw [show Matrix.single i j (Z i j) = Z i j • Matrix.single i j (1 : L) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, single_eq_single_vecMulVec_single]
  exact N.smul_mem _ (hΦ i j)

/-- **Generation of `Γ ∩ X^⊥`** (`family:orthogonal-image`; this replaces the root argument). A
subspace stable under the Siegel coefficient operators and containing `e eᵀ` contains every
`Y ∈ Γ` with `⟨X, Y⟩ = 0`. -/
theorem genR [CharP L 2] (H : HypFrame J X) (N : Submodule L (Matrix (Fin n) (Fin n) L)) (hmv : Moves J X N)
    (he : vecMulVec H.e H.e ∈ N) (Y : Matrix (Fin n) (Fin n) L) (hY : sqX Y = 0)
    (hX : pp J X Y = 0) : Y ∈ N := by
  have h := H.od
  set γ := vecMulVec H.e H.f + vecMulVec H.f H.e with hγ
  -- R1: `z zᵀ + q(z) γ` for `z ⊥ e, f`
  have R1 : ∀ z, bf J H.e z = 0 → bf J H.f z = 0 → vecMulVec z z + qf J X z • γ ∈ N := by
    intro z hez hfz
    have := (hmv H.f z H.q_f hfz _ he).2.1
    rw [Lop2_vmv h] at this
    have hze : bf J z H.e = 0 := by rw [bf_symm h]; exact hez
    simp only [hze, H.b_fe, zero_smul, one_smul, zero_add] at this
    convert this using 2
    rw [hγ, add_comm]
  -- R2: `f fᵀ`
  have R2 : vecMulVec H.f H.f ∈ N := by
    have := (hmv H.f (H.e₁ + H.f₁) H.q_f (by simp [bf_add_right]) _ he).2.2
    rwa [Lop4_vmv h, qf_e₁f₁ H, H.b_fe, one_pow, one_smul, one_smul] at this
  -- R3, R4
  have R3 : ∀ z, bf J H.e z = 0 → bf J H.f z = 0 → vecMulVec z H.e + vecMulVec H.e z ∈ N := by
    intro z hez hfz
    have := (hmv H.f z H.q_f hfz _ he).1
    rw [Lop1_vmv h] at this
    have hze : bf J z H.e = 0 := by rw [bf_symm h]; exact hez
    simpa only [hze, H.b_fe, zero_smul, one_smul, zero_add] using this
  have R4 : ∀ z, bf J H.e z = 0 → bf J H.f z = 0 → vecMulVec z H.f + vecMulVec H.f z ∈ N := by
    intro z hez hfz
    have := (hmv H.e z H.q_e hez _ R2).1
    rw [Lop1_vmv h] at this
    have hzf : bf J z H.f = 0 := by rw [bf_symm h]; exact hfz
    simpa only [hzf, H.b_ef, zero_smul, one_smul, zero_add] using this
  -- C on the frame
  have hC : ∀ v w, Cb H v w ∈ N := by
    refine bilin_mem H (Cb H) N fun v hv w hw => ?_
    have hCs : ∀ v w, Cb H v w = Cb H w v := fun v w => by
      rw [Cb_apply, Cb_apply, bf_symm h]; abel
    rcases hv with rfl | rfl | ⟨hev, hfv⟩ <;> rcases hw with rfl | rfl | ⟨hew, hfw⟩
    · rw [Cb_apply, H.b_ee, zero_smul, add_zero, two_mat]; exact N.zero_mem
    · rw [Cb_apply, H.b_ef, one_smul, two_mat]; exact N.zero_mem
    · rw [Cb_apply, hew, zero_smul, add_zero, add_comm]; exact R3 w hew hfw
    · rw [Cb_apply, H.b_fe, one_smul, add_comm (vecMulVec H.f H.e), two_mat]; exact N.zero_mem
    · rw [Cb_apply, H.b_ff, zero_smul, add_zero, two_mat]; exact N.zero_mem
    · rw [Cb_apply, hfw, zero_smul, add_zero, add_comm]; exact R4 w hew hfw
    · rw [hCs, Cb_apply, hev, zero_smul, add_zero, add_comm]; exact R3 v hev hfv
    · rw [hCs, Cb_apply, hfv, zero_smul, add_zero, add_comm]; exact R4 v hev hfv
    · have h1 := R1 (v + w) (by rw [bf_add_right, hev, hew, add_zero])
        (by rw [bf_add_right, hfv, hfw, add_zero])
      have e : Cb H v w = (vecMulVec (v + w) (v + w) + qf J X (v + w) • γ) -
          (vecMulVec v v + qf J X v • γ) - (vecMulVec w w + qf J X w • γ) := by
        rw [Cb_apply, qf_add h, add_vecMulVec, vecMulVec_add, vecMulVec_add]; module
      rw [e]
      exact N.sub_mem (N.sub_mem h1 (R1 v hev hfv)) (R1 w hew hfw)
  -- D on all vectors
  have hD : ∀ v, vecMulVec v v + qf J X v • γ ∈ N := by
    have Dadd : ∀ v w, vecMulVec (v + w) (v + w) + qf J X (v + w) • γ =
        (vecMulVec v v + qf J X v • γ) + (vecMulVec w w + qf J X w • γ) + Cb H v w := by
      intro v w; rw [Cb_apply, qf_add h, add_vecMulVec, vecMulVec_add, vecMulVec_add]; module
    have Dsmul : ∀ (a : L) v, vecMulVec (a • v) (a • v) + qf J X (a • v) • γ =
        a ^ 2 • (vecMulVec v v + qf J X v • γ) := by
      intro a v; rw [qf_smul, smul_vecMulVec, vecMulVec_smul]; module
    intro v
    rw [H.decomp v, Dadd, Dadd, Dsmul, Dsmul]
    refine N.add_mem (N.add_mem (N.add_mem (N.add_mem (N.smul_mem _ ?_) (N.smul_mem _ ?_)) (hC _ _))
      (R1 _ (H.pi_e v) (H.pi_f v))) (hC _ _)
    · rw [H.q_e, zero_smul, add_zero]; exact he
    · rw [H.q_f, zero_smul, add_zero]; exact R2
  -- `x Z + ⟨Z, ω⟩ γ ∈ N` for every `Z`
  let Φ : Matrix (Fin n) (Fin n) L →ₗ[L] Matrix (Fin n) (Fin n) L :=
    sqX + (LinearMap.toSpanSingleton L _ γ).comp ((pp J).flip (omegaMat J))
  have hΦ : ∀ Z, Φ Z ∈ N := mem_of_vmv N Φ fun i j => by
    have : Φ (vecMulVec (Pi.single i 1) (Pi.single j 1)) = Cb H (Pi.single i 1) (Pi.single j 1) := by
      simp only [Φ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        LinearMap.toSpanSingleton_apply, sqX_vmv, pp_vmv_omega h, Cb_apply, hγ]
    rw [this]; exact hC _ _
  -- the diagonal decomposition of a symmetric matrix
  have hYs : ∀ a b, Y b a = Y a b := fun a b => by
    have := congrFun (congrFun hY a) b
    change Y a b + Y b a = 0 at this
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at this
    exact this.symm
  set U : Matrix (Fin n) (Fin n) L := Matrix.of fun i j => if i < j then Y i j else 0
  have hdec : Y = ∑ i, Y i i • vecMulVec (Pi.single i 1) (Pi.single i 1) + sqX U := by
    ext a b
    change _ = _ + (U a b + U b a)
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.single_apply, U, Matrix.of_apply, smul_eq_mul]
    have hab : Y b a = Y a b := hYs a b
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · simp [hlt, hlt.ne, not_lt.2 hlt.le]
    · simp
    · simp [hgt, not_lt.2 hgt.le, hgt.ne', hab]
  have hmem : ∑ i, Y i i • (vecMulVec (Pi.single i 1) (Pi.single i 1) +
      qf J X (Pi.single i 1) • γ) + Φ U ∈ N :=
    N.add_mem (N.sum_mem fun i _ => N.smul_mem _ (hD _)) (hΦ U)
  have hXY : pp J X Y = ∑ i, Y i i * qf J X (Pi.single i 1) + pp J U (omegaMat J) := by
    conv_lhs => rw [hdec]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, qf, pp_X_sqX h]
  have e : ∑ i, Y i i • (vecMulVec (Pi.single i 1) (Pi.single i 1) +
      qf J X (Pi.single i 1) • γ) + Φ U = (∑ i, Y i i • vecMulVec (Pi.single i 1) (Pi.single i 1) +
        sqX U) + (∑ i, Y i i * qf J X (Pi.single i 1) + pp J U (omegaMat J)) • γ := by
    simp only [Φ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.toSpanSingleton_apply, smul_add, Finset.sum_add_distrib, add_smul,
      Finset.sum_smul, smul_smul]
    abel
  rw [e, ← hdec, ← hXY, hX, zero_smul, add_zero] at hmem
  exact hmem

/-- **Generation of `ω^⊥`** (`family:orthogonal-image`: the diagonal on `H` and the full
radical). A
subspace stable under the Siegel coefficient operators, containing `Γ ∩ X^⊥` and `e e₁ᵀ`, contains
`ω^⊥`. -/
theorem genS [CharP L 2] (H : HypFrame J X) (N : Submodule L (Matrix (Fin n) (Fin n) L)) (hmv : Moves J X N)
    (hΓ : ∀ Y, sqX Y = 0 → pp J X Y = 0 → Y ∈ N) (hs : vecMulVec H.e H.e₁ ∈ N)
    (Y : Matrix (Fin n) (Fin n) L) (hY : pp J Y (omegaMat J) = 0) : Y ∈ N := by
  have h := H.od
  have hsing : ∀ v, qf J X v = 0 → vecMulVec v v ∈ N := fun v hv => hΓ _ (vmv_mem_sym v) hv
  -- S1
  have S1 : ∀ z, bf J H.e z = 0 → bf J H.e₁ z = 0 → bf J H.f₁ z = 0 → vecMulVec H.e z ∈ N := by
    intro z hez he₁z hf₁z
    have := (hmv H.f₁ z H.q_f₁ hf₁z _ hs).1
    rw [Lop1_vmv h] at this
    have hze : bf J z H.e = 0 := by rw [bf_symm h]; exact hez
    have hze₁ : bf J z H.e₁ = 0 := by rw [bf_symm h]; exact he₁z
    simpa only [hze, hze₁, H.b_f₁e, H.b_f₁e₁, zero_smul, one_smul, zero_add, add_zero,
      zero_vecMulVec] using this
  -- S2
  have S2 : vecMulVec H.e H.f₁ ∈ N := by
    have := (hmv H.f₂ H.f₁ H.q_f₂ H.b_f₂f₁ _ (S1 H.e₂ H.b_ee₂ H.b_e₁e₂ H.b_f₁e₂)).1
    rw [Lop1_vmv h] at this
    simpa only [H.b_f₁e, H.b_f₂e, H.b_f₁e₂, H.b_f₂e₂, zero_smul, one_smul, zero_add, add_zero,
      zero_vecMulVec] using this
  -- S3
  have S3 : ∀ z, bf J H.e z = 0 → bf J H.f z = 0 → vecMulVec H.e z ∈ N := by
    intro z hez hfz
    set z₀ := z - bf J H.f₁ z • H.e₁ - bf J H.e₁ z • H.f₁
    have hz : z = bf J H.f₁ z • H.e₁ + bf J H.e₁ z • H.f₁ + z₀ := by simp only [z₀]; abel
    rw [hz, vecMulVec_add, vecMulVec_add, vecMulVec_smul, vecMulVec_smul]
    refine N.add_mem (N.add_mem (N.smul_mem _ hs) (N.smul_mem _ S2)) (S1 _ ?_ ?_ ?_) <;>
      simp [z₀, bf_sub_right, bf_smul_right, hez]
  -- S4
  have S4 : ∀ z, bf J H.e z = 0 → bf J H.f z = 0 → ∀ w, vecMulVec H.e w ∈ N → Cs H z w ∈ N := by
    intro z hez hfz w hw
    have := (hmv H.f z H.q_f hfz _ hw).1
    rw [Lop1_vmv h] at this
    have hze : bf J z H.e = 0 := by rw [bf_symm h]; exact hez
    simp only [hze, H.b_fe, zero_smul, one_smul, zero_add, vecMulVec_add, vecMulVec_smul] at this
    have e : Cs H z w = (vecMulVec z w + (bf J z w • vecMulVec H.e H.f +
        bf J H.f w • vecMulVec H.e z)) - bf J H.f w • vecMulVec H.e z := by
      rw [Cs_apply]; abel
    rw [e]
    exact N.sub_mem this (N.smul_mem _ (S3 z hez hfz))
  -- S5
  have S5a : ∀ d z, bf J H.e d = 0 → bf J H.f d = 0 → qf J X d = 1 → bf J d z = 0 →
      bf J H.f z = 0 → vecMulVec H.e z ∈ N → vecMulVec H.f z ∈ N := by
    intro d z hed hfd hd hdz hfz hez
    have := (hmv H.f d H.q_f hfd _ hez).2.1
    rw [Lop2_vmv h] at this
    have hde : bf J d H.e = 0 := by rw [bf_symm h]; exact hed
    simpa only [hde, hdz, hfz, H.b_fe, hd, zero_smul, one_smul, zero_add, add_zero,
      vecMulVec_zero] using this
  have S5b : ∀ d z, bf J H.e d = 0 → bf J H.f d = 0 → qf J X d = 1 → bf J d z = 0 →
      bf J H.f z = 0 → vecMulVec z H.e ∈ N → vecMulVec z H.f ∈ N := by
    intro d z hed hfd hd hdz hfz hez
    have := (hmv H.f d H.q_f hfd _ hez).2.1
    rw [Lop2_vmv h] at this
    have hde : bf J d H.e = 0 := by rw [bf_symm h]; exact hed
    simpa only [hde, hdz, hfz, H.b_fe, hd, zero_smul, one_smul, zero_add, add_zero,
      zero_vecMulVec] using this
  have hee : vecMulVec H.e H.e ∈ N := hsing _ H.q_e
  have S5 : ∀ z, bf J H.e z = 0 → bf J H.f z = 0 → vecMulVec H.f z ∈ N ∧ vecMulVec z H.f ∈ N := by
    intro z hez hfz
    set z₁ := bf J H.f₁ z • H.e₁ + bf J H.e₁ z • H.f₁
    set z₀ := z - z₁
    have hz : z = z₁ + z₀ := by simp only [z₀]; abel
    have h1e : bf J H.e z₁ = 0 := by simp [z₁, bf_add_right, bf_smul_right]
    have h1f : bf J H.f z₁ = 0 := by simp [z₁, bf_add_right, bf_smul_right]
    have h0e : bf J H.e z₀ = 0 := by simp [z₀, bf_sub_right, hez, h1e]
    have h0f : bf J H.f z₀ = 0 := by simp [z₀, bf_sub_right, hfz, h1f]
    have hd1 : bf J (H.e₂ + H.f₂) z₁ = 0 := by
      simp [z₁, bf_add_right, bf_add_left, bf_smul_right]
    have hd0 : bf J (H.e₁ + H.f₁) z₀ = 0 := by
      simp only [z₀, z₁, bf_sub_right, bf_add_right, bf_add_left, bf_smul_right]
      rw [bf_symm h H.e₁ z, bf_symm h H.f₁ z]
      simp; ring
    have he2 : bf J H.e (H.e₂ + H.f₂) = 0 := by simp [bf_add_right]
    have hf2 : bf J H.f (H.e₂ + H.f₂) = 0 := by simp [bf_add_right]
    have he1 : bf J H.e (H.e₁ + H.f₁) = 0 := by simp [bf_add_right]
    have hf1 : bf J H.f (H.e₁ + H.f₁) = 0 := by simp [bf_add_right]
    have hz1e : vecMulVec z₁ H.e ∈ N := by
      have := S4 z₁ h1e h1f H.e hee
      rwa [Cs_apply, bf_symm h, h1e, zero_smul, add_zero] at this
    have hz0e : vecMulVec z₀ H.e ∈ N := by
      have := S4 z₀ h0e h0f H.e hee
      rwa [Cs_apply, bf_symm h, h0e, zero_smul, add_zero] at this
    rw [hz, vecMulVec_add, add_vecMulVec]
    exact ⟨N.add_mem (S5a _ _ he2 hf2 (qf_e₂f₂ H) hd1 h1f (S3 _ h1e h1f))
        (S5a _ _ he1 hf1 (qf_e₁f₁ H) hd0 h0f (S3 _ h0e h0f)),
      N.add_mem (S5b _ _ he2 hf2 (qf_e₂f₂ H) hd1 h1f hz1e)
        (S5b _ _ he1 hf1 (qf_e₁f₁ H) hd0 h0f hz0e)⟩
  -- S6
  have S6 : vecMulVec H.f H.e + vecMulVec H.e H.f ∈ N := by
    set d := H.e₁ + H.f₁
    have hed : bf J H.e d = 0 := by simp [d, bf_add_right]
    have hfd : bf J H.f d = 0 := by simp [d, bf_add_right]
    have := (hmv H.f d H.q_f hfd _ hee).2.1
    rw [Lop2_vmv h] at this
    have hde : bf J d H.e = 0 := by rw [bf_symm h]; exact hed
    have hd1 : qf J X d = 1 := qf_e₁f₁ H
    simp only [hde, H.b_fe, hd1, zero_smul, one_smul, zero_add] at this
    have hdd : vecMulVec d d ∈ N := by
      have := S4 d hed hfd d (S3 d hed hfd)
      rwa [Cs_apply, bf_self h, zero_smul, add_zero] at this
    have e : vecMulVec H.f H.e + vecMulVec H.e H.f =
        (vecMulVec d d + (vecMulVec H.f H.e + vecMulVec H.e H.f)) - vecMulVec d d := by abel
    rw [e]; exact N.sub_mem this hdd
  -- C' on the frame
  have hC : ∀ v w, Cs H v w ∈ N := by
    refine bilin_mem H (Cs H) N fun v hv w hw => ?_
    rcases hv with rfl | rfl | ⟨hev, hfv⟩ <;> rcases hw with rfl | rfl | ⟨hew, hfw⟩
    · rw [Cs_apply, H.b_ee, zero_smul, add_zero]; exact hee
    · rw [Cs_apply, H.b_ef, one_smul, two_mat]; exact N.zero_mem
    · rw [Cs_apply, hew, zero_smul, add_zero]; exact S3 w hew hfw
    · rw [Cs_apply, H.b_fe, one_smul]; exact S6
    · rw [Cs_apply, H.b_ff, zero_smul, add_zero]; exact hsing _ H.q_f
    · rw [Cs_apply, hfw, zero_smul, add_zero]; exact (S5 w hew hfw).1
    · exact S4 v hev hfv _ hee
    · rw [Cs_apply, bf_symm h, hfv, zero_smul, add_zero]; exact (S5 v hev hfv).2
    · exact S4 v hev hfv w (S3 w hew hfw)
  let Φ : Matrix (Fin n) (Fin n) L →ₗ[L] Matrix (Fin n) (Fin n) L :=
    LinearMap.id + (LinearMap.toSpanSingleton L _ (vecMulVec H.e H.f)).comp
      ((pp J).flip (omegaMat J))
  have hΦ : Φ Y ∈ N := mem_of_vmv N Φ (fun i j => by
    have : Φ (vecMulVec (Pi.single i 1) (Pi.single j 1)) = Cs H (Pi.single i 1) (Pi.single j 1) := by
      simp only [Φ, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
        LinearMap.flip_apply, LinearMap.toSpanSingleton_apply, pp_vmv_omega h, Cs_apply]
    rw [this]; exact hC _ _) Y
  simpa only [Φ, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, LinearMap.toSpanSingleton_apply, hY, zero_smul, add_zero] using hΦ

end Gen

end GroupIso.W5OrthImg
