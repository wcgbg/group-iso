import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Cov
import GroupIso.ThreeTensor.TTI2.Deep.T.T1

/-!
# The high-rank marked family: the actions on the marks and the observations

* `actX`, `actY`: the actions `a ↦ (ρ_j(h)^{-1})^T a` on `X = A_j` and `M ↦ ρ_k(h) M ρ_l(h)^T`
  on `V_k ⊗ V_l`; `cosetU_iff`: the candidates of a coset `u K` are `u` times the stabilizer `K`
  of the source;
* `noFixedAt`: an irreducible argument of dimension at least `2` has no nonzero fixed vector in
  its dual (as `W11DeepT.noFixed_of_irred`, at any position);
* `con_cov_call`: the contractions of an affine solution, with translations in `J(Z)`, are
  covariant up to pairing terms (`tensor:paired-pair-larger-unpaired-argument`, from `W17Unbal.pen_cov_call`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL jBasis)
open GroupIso.W16Jz (bB reD)
open GroupIso.W16Pair (unbalB)
open GroupIso.W17Unbal (uIdx etaF qmat con)

section Act

variable {G : Type*} [Group G] {K : Type*} [CommRing K] {d : ℕ → ℕ}
  (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) K) (j k l : ℕ)

/-- The action on `X = A_j`. -/
noncomputable def actX (h : G) (a : Fin (d j) → K) : Fin (d j) → K := (ρ j h)⁻¹ᵀ *ᵥ a

/-- The action on `V_k ⊗ V_l`. -/
def actY (h : G) (M : Matrix (Fin (d k)) (Fin (d l)) K) : Matrix (Fin (d k)) (Fin (d l)) K :=
  ρ k h * M * (ρ l h)ᵀ

theorem actX_eq (h : G) (a : Fin (d j) → K) : actX ρ j h a = (ρ j h⁻¹)ᵀ *ᵥ a := by
  rw [actX, GroupIso.W11DeepT.inv_rho]

theorem actX_mul (g h : G) (a : Fin (d j) → K) : actX ρ j (g * h) a = actX ρ j g (actX ρ j h a) := by
  rw [actX_eq, actX_eq, actX_eq, mulVec_mulVec, ← transpose_mul, ← map_mul, _root_.mul_inv_rev]

theorem actX_one (a : Fin (d j) → K) : actX ρ j 1 a = a := by
  rw [actX_eq, inv_one, map_one, transpose_one, one_mulVec]

theorem actX_inj (g : G) {a b : Fin (d j) → K} (h : actX ρ j g a = actX ρ j g b) : a = b := by
  have := congrArg (actX ρ j g⁻¹) h
  rwa [← actX_mul, ← actX_mul, inv_mul_cancel, actX_one, actX_one] at this

theorem actY_mul (g h : G) (M : Matrix (Fin (d k)) (Fin (d l)) K) :
    actY ρ k l (g * h) M = actY ρ k l g (actY ρ k l h M) := by
  simp only [actY, map_mul, transpose_mul, Matrix.mul_assoc]

theorem actY_one (M : Matrix (Fin (d k)) (Fin (d l)) K) : actY ρ k l 1 M = M := by
  simp [actY]

theorem actY_inj (g : G) {M M' : Matrix (Fin (d k)) (Fin (d l)) K}
    (h : actY ρ k l g M = actY ρ k l g M') : M = M' := by
  have := congrArg (actY ρ k l g⁻¹) h
  rwa [← actY_mul, ← actY_mul, inv_mul_cancel, actY_one, actY_one] at this

/-- **The candidates of a coset have the stabilizer of the source as group.** -/
theorem cosetU_iff {u : G} {a a' : Fin (d j) → K} {M M' : Matrix (Fin (d k)) (Fin (d l)) K}
    (ha : actX ρ j u a = a') (hM : actY ρ k l u M = M') (h : G) :
    (actX ρ j (u * h) a = a' ∧ actY ρ k l (u * h) M = M') ↔
      (actX ρ j h a = a ∧ actY ρ k l h M = M) := by
  rw [actX_mul, actY_mul, ← ha, ← hM]
  exact ⟨fun ⟨h1, h2⟩ => ⟨actX_inj ρ j u h1, actY_inj ρ k l u h2⟩,
    fun ⟨h1, h2⟩ => ⟨by rw [h1], by rw [h2]⟩⟩

end Act

/-- **An irreducible argument of dimension at least `2` has no nonzero fixed vector in its
dual.** -/
theorem noFixedAt {f : CallSt} [Fact (pOf f).Prime] {j : ℕ} (hirr : IrredArg f j)
    (hd : 2 ≤ f.1.d j)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) (a : Fin (f.1.d j) → ZMod (pOf f))
    (ha : ∀ h, actX ρ j h a = a) : a = 0 := by
  by_contra hne
  set φ : (Fin (f.1.d j) → ZMod (pOf f)) →ₗ[ZMod (pOf f)] (Fin 1 → ZMod (pOf f)) :=
    Matrix.toLin' (Matrix.of fun (_ : Fin 1) t => a t) with hφ
  have hmem : ∀ x, x ∈ LinearMap.ker φ ↔ a ⬝ᵥ x = 0 := by
    intro x
    rw [LinearMap.mem_ker, hφ, Matrix.toLin'_apply]
    constructor
    · intro h; have := congrFun h 0; simpa [Matrix.mulVec, dotProduct] using this
    · intro h; funext i; simpa [Matrix.mulVec, dotProduct] using h
  have hfix : ∀ h : f.1.H, (ρ j h)ᵀ *ᵥ a = a := by
    intro h
    have := ha h⁻¹
    rwa [actX, GroupIso.W11DeepT.inv_rho, inv_inv] at this
  have hinv : ∀ h : f.1.H, (LinearMap.ker φ).map (Matrix.toLin' (ρ j h)) ≤ LinearMap.ker φ := by
    intro h
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, hmem] at hx
    rw [hmem, Matrix.toLin'_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hfix, hx]
  rcases hirr ρ hρ (LinearMap.ker φ) hinv with hbot | htop
  · have hr := LinearMap.finrank_range_add_finrank_ker φ
    have hle : Module.finrank (ZMod (pOf f)) (LinearMap.range φ) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range φ)
      simpa using this
    rw [hbot, finrank_bot, Module.finrank_fin_fun] at hr
    omega
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 hne
    have : Pi.single t 1 ∈ LinearMap.ker φ := by rw [htop]; trivial
    rw [hmem] at this
    simp only [dotProduct_single, mul_one] at this
    exact ht this

/-- **The contractions of an affine solution are covariant up to pairing terms** (`tensor:paired-pair-larger-unpaired-argument`): in the unbalanced one-pair pattern, if `ρ_h X + w = Y` with `w ∈ J(Z)`, then
`con_{h v}(Y) = ρ_k(h) con_v(X) ρ_l(h)^T + U Q_{h v}` for one `U` and all `v`. -/
theorem con_cov_call {C : ℕ} {I : QTMTInst} [Fact I.field.p.Prime] (hs : I.shape = rootShape)
    (hun : unbalB C I = true)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (h : I.H) {X Y w : Fin I.D → ZMod I.field.p}
    (hw : w ∈ spanVecs (decFp I.field.p) I.D (jBasis C I)) (hT : I.L ρ h *ᵥ X + w = Y) :
    ∃ U : Matrix (Fin (I.d (uIdx C I))) (Fin (bB C I (uIdx C I)).length) (ZMod I.field.p),
      ∀ v, con I.d (GroupIso.W17Unbal.uIdx_spec hun).1 ((ρ (othJ (uIdx C I)) h)⁻¹ᵀ *ᵥ v)
          ((reD I hs).symm Y) =
        ρ (uIdx C I) h * con I.d (GroupIso.W17Unbal.uIdx_spec hun).1 v ((reD I hs).symm X) *
            (ρ (othL (uIdx C I)) h)ᵀ +
          U * qmat (etaF (p := I.field.p) I (uIdx C I) (bB C I (uIdx C I)))
            ((ρ (othJ (uIdx C I)) h)⁻¹ᵀ *ᵥ v) := by
  have hi := (GroupIso.W17Unbal.uIdx_spec hun).1
  rw [GroupIso.W17Unbal.jBasis_one hun] at hw
  obtain ⟨U, hU⟩ := GroupIso.W17Unbal.con_of_mem_span hi
    (etaF (p := I.field.p) I (uIdx C I) (bB C I (uIdx C I)))
    (GroupIso.W17Unbal.mem_span_insI hs hi hw)
  refine ⟨U, fun v => ?_⟩
  have hY : (reD I hs).symm Y = shapeMat I.field.p I.d (fun k => ρ k h) rootShape *ᵥ
      (reD I hs).symm X + (reD I hs).symm w := by
    rw [← hT, map_add]
    congr 1
    rw [show I.L ρ h = GroupIso.W16Jz.lZ I (fun k => ρ k h) from rfl,
      ← LinearEquiv.apply_symm_apply (reD I hs) X, GroupIso.W16Jz.L_reD hs,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rw [hY, GroupIso.W17Unbal.con_add_right, hU,
    GroupIso.W17Unbal.con_cov (hi := hi) I.field.p (fun k => ρ k h)
      (Matrix.nonsing_inv_mul _ (GroupIso.W11DeepT.isUnit_det_rho ρ (othJ (uIdx C I)) h))]

end GroupIso.W18Unbal
