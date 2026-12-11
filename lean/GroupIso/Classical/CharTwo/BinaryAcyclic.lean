import GroupIso.Classical.CharTwo.H1
import GroupIso.Classical.C2BA.Transfer
import GroupIso.Classical.C2BA.SpSymRad
import GroupIso.Classical.C2BA.SUAdjOdd

/-!
# Characteristic two (Appendix C.4): part BinaryAcyclic

Split verbatim from `GroupIso/Classical/CharTwo.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.

Steps of `family:binary-acyclic` (proof of `family:binary-acyclic`), step P6 of Phase 2 (second
wave, key `C2BA`; helpers in `GroupIso/Classical/C2BA/*.lean`, namespace
`GroupIso.Classical.P6bC2BA`):

* proved: `u_twist_pair_h1`, `su_twist_adjoint_h1` and `sp_square_h1` (the Siegel parabolic of
  `Sp_{2m}(K)` on `T`, `T/A` and `V^{[a]} ⊗ V^{[b]}`, from `hGL`);
* reduced: `su_h1_of_u_h1`, to `unitary_frame` (`DerivedTransfer.lean`) and, through
  `family_unitary_h1_transfer`, to `unitary_h1_conj_invariant` (`H1.lean`);
* proved: `su_adjoint_h1`, the even dimension `P6bC2BA.su_adjoint_h1_even` and the odd dimension
  `P6bC2BA.su_adjoint_h1_odd` (wave 4, helpers in `Classical/W4AdjR/SUOdd*.lean`), both from
  `unitary_frame` (proved).
-/

namespace GroupIso.Classical

open Matrix

/-! ### Steps of `family:binary-acyclic` -/

section BinaryAcyclic

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
/-- Subgroups of `GL_n(K)` over a finite field are finite. -/
theorem finite_subgroup_GL {n : ℕ} (G : Subgroup (GL (Fin n) K)) : Finite G := by
  have : Finite (Matrix (Fin n) (Fin n) K) := inferInstanceAs (Finite (Fin n → Fin n → K))
  exact Finite.of_injective (fun u : G => ((u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
    (fun a b h => Subtype.ext (Units.ext h))

/-- `family:trivial-h2` for a single stable factor: `H^1` and `H^2` with coefficients in a finite
pointwise fixed `2`-torsion subgroup vanish. -/
theorem trivial_h12_single {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) {k : Type*}
    [CommRing k] {W : Type} [AddCommGroup W] [Module k W] (ρ : Representation k F.derived W)
    (T : AddSubgroup W) (hT : Finite T) (h2 : ∀ x ∈ T, 2 • x = 0)
    (hfix : ∀ g, ∀ x ∈ T, ρ g x = x) :
    H1QuotZero ρ T ⊥ ∧ H2QuotZero ρ T ⊥ := by
  have := finite_subgroup_GL F.derived
  let Fa : ClFactor 2 := { K := K, n := n, form := F }
  let ι : ClProd (fun _ : Fin 1 => Fa) →* F.derived := Pi.evalMonoidHom (fun _ : Fin 1 => F.derived) 0
  have hsurj : Function.Surjective ι := fun x => ⟨fun _ => x, rfl⟩
  have hrange : ι.range = ⊤ := MonoidHom.range_eq_top.2 hsurj
  have hinj : Function.Injective ι := fun a b h => funext fun i => by
    rw [Subsingleton.elim i 0]; exact h
  have hnorm : ι.range.Normal := by rw [hrange]; infer_instance
  have hcop : Nat.Coprime ι.range.index 2 := by rw [hrange, Subgroup.index_top]; norm_num
  obtain ⟨h1, h2'⟩ := (family_trivial_h2 (fun _ : Fin 1 => Fa) (fun _ => ⟨hV, hS⟩)).2 F.derived ι
    hinj hnorm hcop W (toIntRep ρ) T hT h2 hfix
  exact ⟨(h1QuotZero_congr _ _ (fun _ _ => rfl) _ _).2 h1,
    (h2QuotZero_congr _ _ (fun _ _ => rfl) _ _).2 h2'⟩

omit [Fintype K] in
/-- Conjugation `X ↦ g X g⁻¹` is the matrix-pair module `V ⊗ V^*`. -/
theorem conjRep_eq_matPairRep {n : ℕ} (F : ClForm K n) (g : F.derived)
    (X : Matrix (Fin n) (Fin n) K) :
    conjRep F g X = Cited.matPairRep ((twistDualHom 2 n 0 false).comp F.derived.subtype)
      ((twistDualHom 2 n 0 true).comp F.derived.subtype) g X := by
  have h0 : twistHom (K := K) 2 n 0 (g : GL (Fin n) K) = g := twistDualHom_zero_false 2 _
  simp only [conjRep, Cited.matPairRep_apply, MonoidHom.coe_comp, Function.comp_apply,
    Subgroup.coe_subtype, twistDualHom, Bool.false_eq_true, ↓reduceIte, h0, MonoidHom.coe_mk,
    OneHom.coe_mk, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    InvMemClass.coe_inv]
  rfl

omit [Fintype K] [CharP K 2] in
/-- Scalar matrices are fixed under conjugation. -/
theorem conjRep_scalM_fixed {n : ℕ} (F : ClForm K n) (g : F.derived) {x : Matrix (Fin n) (Fin n) K}
    (hx : x ∈ scalM F) : conjRep F g x = x := by
  obtain ⟨c, rfl⟩ := (AddSubgroup.mem_inf.1 hx).2
  show ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Matrix.scalar (Fin n) c *
    (((g⁻¹ : F.derived) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) c
  rw [(Matrix.scalar_commute c (fun _ => Commute.all _ _) _).eq.symm, Matrix.mul_assoc,
    ← Units.val_mul, InvMemClass.coe_inv, mul_inv_cancel, Units.val_one, Matrix.mul_one]

/-- `H^1` vanishes on adjoint modules modulo fixed scalar subspaces once it vanishes on the whole
adjoint module `M` (`family:binary-acyclic`): `family:trivial-h2` and the quotient test of
`family:quotient-cocycles`. -/
theorem adjoint_quot_h1 {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hM : H1QuotZero (conjRep F) (adjM F) ⊥) (C : AddSubgroup (Matrix (Fin n) (Fin n) K))
    (hC : C ≤ scalM F) : H1QuotZero (conjRep F) (adjM F) C := by
  have hfinM : Finite (Matrix (Fin n) (Fin n) K) := inferInstanceAs (Finite (Fin n → Fin n → K))
  refine h1QuotZero_of_h2_sub (conjRep F) (hC.trans inf_le_left) hM
    (trivial_h12_single F hV hS (conjRep F) C inferInstance (fun x _ => ?_)
      (fun g x hx => conjRep_scalM_fixed F g (hC hx))).2
  rw [two_nsmul]
  ext i j
  simp only [Matrix.add_apply, Matrix.zero_apply]
  exact CharTwo.add_self_eq_zero _

omit [Fintype K] [CharP K 2] in
/-- A norm-one scalar `λ ≠ 1`: `λ = y/σ(y)` for any `y` with `σ(y) ≠ y`. -/
theorem exists_norm_one_ne_one (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K)
    (hσσ : ∀ x, σ (σ x) = x) : ∃ c : K, c ≠ 0 ∧ c * σ c = 1 ∧ c ≠ 1 := by
  obtain ⟨y, hy⟩ : ∃ y, σ y ≠ y := by
    by_contra h
    push Not at h
    exact hσ (RingEquiv.ext h)
  have hy0 : y ≠ 0 := fun h => hy (by rw [h, map_zero])
  have hσy0 : σ y ≠ 0 := fun h => hy0 (by simpa using congrArg σ h |>.trans (map_zero σ) |> fun h' => by rwa [hσσ] at h')
  refine ⟨y / σ y, div_ne_zero hy0 hσy0, ?_, fun h => hy ?_⟩
  · rw [map_div₀, hσσ, div_mul_div_comm, mul_comm (σ y) y, div_self (mul_ne_zero hy0 hσy0)]
  · rw [div_eq_one_iff_eq hσy0] at h; exact h.symm

omit [Fintype K] in
/-- **Central scalars for the unitary tensor square** (`family:binary-acyclic`): a norm-one scalar
`λ I ∈ U_n(K/K₀)`, `λ ≠ 1`, is central and acts on `T` by `λ² ≠ 1`, so `H^1(U, T) = 0` and
`H^1(U, T/A) = 0` (`h1QuotZero_of_central_scalar`). -/
theorem u_square_h1 {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) :
    H1Zero (sqRep (uG σ H)) ∧
    H1QuotZero (sqRep (uG σ H)) ⊤ (altSub (K := K) (n := n)).toAddSubgroup := by
  obtain ⟨hσ, hσσ, -, -⟩ := hV
  obtain ⟨c, hc0, hcσ, hc1⟩ := exists_norm_one_ne_one σ hσ hσσ
  let u : GL (Fin n) K := Units.map (algebraMap K (Matrix (Fin n) (Fin n) K)).toMonoidHom
    (Units.mk0 c hc0)
  have hu : (u : Matrix (Fin n) (Fin n) K) = c • 1 := by
    simp [u, Algebra.algebraMap_eq_smul_one]
  have hmem : u ∈ uG σ H := by
    show ((u : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * u = H
    rw [hu]
    have : ((c • (1 : Matrix (Fin n) (Fin n) K)).map σ) = σ c • 1 := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [this, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, hcσ, one_smul]
  let s : uG σ H := ⟨u, hmem⟩
  have hs : ∀ g : uG σ H, s * g = g * s := fun g => by
    apply Subtype.ext; apply Units.ext
    show (u : Matrix (Fin n) (Fin n) K) * _ = _ * (u : Matrix (Fin n) (Fin n) K)
    rw [hu, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hsX : ∀ X, sqRep (uG σ H) s X = (c * c) • X := fun X => by
    show (u : Matrix (Fin n) (Fin n) K) * X * (u : Matrix (Fin n) (Fin n) K)ᵀ = _
    rw [hu, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hμ : IsUnit (c * c - 1) := by
    refine isUnit_iff_ne_zero.2 fun h => hc1 ?_
    have h2 : (c - 1) * (c - 1) = 0 := by
      rw [← h]
      have h2' : (2 : K) = 0 := CharTwo.two_eq_zero
      linear_combination (1 - c) * h2'
    exact sub_eq_zero.1 (mul_self_eq_zero.1 h2)
  have key : ∀ P : Submodule K (Matrix (Fin n) (Fin n) K),
      H1QuotZero (sqRep (uG σ H)) (⊤ : Submodule K _).toAddSubgroup P.toAddSubgroup :=
    fun P => h1QuotZero_of_central_scalar (sqRep (uG σ H)) s hs (c * c) hμ
      (fun x _ => by rw [hsX, sub_self]; exact P.zero_mem)
  refine ⟨?_, ?_⟩
  · have := key ⊥
    rwa [Submodule.top_toAddSubgroup, Submodule.bot_toAddSubgroup] at this
  · have := key altSub
    rwa [Submodule.top_toAddSubgroup] at this

/-- **Central scalars for unitary tensor products** (`family:binary-acyclic`): if
`b - a ≢ f (mod 2f)`, `f = [K₀ : F_2]`, a norm-one scalar `λ` of order `q₀ + 1` acts on
`V^{[a]} ⊗ V^{[b]}` by `λ^{2^a + 2^b} ≠ 1`, so `H^1(U, V^{[a]} ⊗ V^{[b]}) = 0`.

Proved: `q₀ + 1 ∣ 2^a + 2^b` forces `b - a ≡ f (mod 2f)`, since `2` has order `2f` modulo `q₀ + 1`
(`P6bC2BA.two_pow_modEq_of_dvd`); the cyclic group `K^×` has an element of order `q₀ + 1`, which has
norm one since `σ(x) = x^{q₀}` (`P6bC2BA.exists_norm_one_twist`); it acts on the tensor product by
`λ^{2^a + 2^b}` (`P6bC2BA.tprod_twist_scalar`); then `h1QuotZero_of_central_scalar`. -/
theorem u_twist_pair_h1 {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (a b : ℕ)
    (hab : ¬a + Nat.log 2 (Fintype.card K) / 2 ≡ b [MOD Nat.log 2 (Fintype.card K)]) :
    H1Zero ((Representation.tprod (matRep (twistHom 2 n a)) (matRep (twistHom 2 n b))).comp
      (uG σ H).subtype) := by
  obtain ⟨hσ, hσσ, -, -⟩ := hV
  obtain ⟨c, hc0, hcσ, hc1⟩ := P6bC2BA.exists_norm_one_twist σ hσ hσσ a b hab
  obtain ⟨s, hsc, hs⟩ := P6bC2BA.exists_central_scalar σ H c hc0 hcσ
  have hμ : IsUnit (c ^ (2 ^ a + 2 ^ b) - 1) := isUnit_iff_ne_zero.2 (sub_ne_zero.2 hc1)
  have key := h1QuotZero_of_central_scalar
    ((Representation.tprod (matRep (twistHom 2 n a)) (matRep (twistHom 2 n b))).comp
      (uG σ H).subtype) (N := ⊤) (P := ⊥) s hs _ hμ fun x _ => by
        rw [MonoidHom.comp_apply, Subgroup.coe_subtype,
          P6bC2BA.tprod_twist_scalar (s : GL (Fin n) K) c hsc a b x, sub_self]
        exact Submodule.zero_mem _
  rwa [Submodule.top_toAddSubgroup, Submodule.bot_toAddSubgroup] at key

/-- **Transfer from `U_n` to `SU_n`** (`family:binary-acyclic`): restriction identifies
`H^1(U, M)` with `H^1(SU, M)` for `M = T`, `T/A` and `V^{[a]} ⊗ V^{[b]}`.

Proved, reduced to `unitary_frame` (an orthonormal basis `P`, `(P^σ)ᵀ H P = 1`; elementary, stated
in `DerivedTransfer.lean`) and `family_unitary_h1_transfer`: conjugation by `P` identifies
`U(σ, H) ≥ SU(σ, H)` with `U(σ, 1) ≥ SU(σ, 1)` (`P6bC2BA.h1Zero_su_of_u`); in the coordinates
`(P^{[a]})⁻¹ X ((P^{[b]})⁻¹)ᵀ` the diagonal torus weights of `X ↦ g^{[a]} X (g^{[b]})ᵀ` are
`t_i^{2^a} t_j^{2^b}` (`P6bC2BA.matPair_weights`), and on `T/A` the coordinates `Y_ii` and
`Y_ij + Y_ji` have weights `t_i t_j` (`P6bC2BA.quot_weights`), so they are supported on at most `2`
coordinates and `n > 2 + 3`. `T` is the case `a = b = 0`; `V^{[a]} ⊗ V^{[b]}` passes to matrix
coordinates and back (`P6bC2BA.h1Zero_matPairRep_of_tprod`, `h1Zero_tprod_of_matPairRep`), and `T/A`
to the quotient representation and back (`P6bC2BA.h1Zero_quotient_iff`). -/
theorem su_h1_of_u_h1 {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable) :
    (H1Zero (sqRep (uG σ H)) → H1Zero (sqRep (suG σ H))) ∧
    (H1QuotZero (sqRep (uG σ H)) ⊤ (altSub (K := K) (n := n)).toAddSubgroup →
      H1QuotZero (sqRep (suG σ H)) ⊤ (altSub (K := K) (n := n)).toAddSubgroup) ∧
    ∀ a b : ℕ, H1Zero ((Representation.tprod (matRep (twistHom 2 n a))
        (matRep (twistHom 2 n b))).comp (uG σ H).subtype) →
      H1Zero ((Representation.tprod (matRep (twistHom 2 n a)) (matRep (twistHom 2 n b))).comp
        (suG σ H).subtype) := by
  obtain ⟨P, hP⟩ := unitary_frame σ H hV
  obtain ⟨hσ, hσσ, -, -⟩ := hV
  have hn : 2 + 3 < n := by have := hS.1; omega
  have hmp : ∀ a b, H1Zero (Cited.matPairRep ((twistHom 2 n a).comp (uG σ H).subtype)
      ((twistHom 2 n b).comp (uG σ H).subtype)) →
      H1Zero (Cited.matPairRep ((twistHom 2 n a).comp (suG σ H).subtype)
        ((twistHom 2 n b).comp (suG σ H).subtype)) := fun a b h =>
    (h1QuotZero_congr _ _ (fun _ _ => rfl) _ _).1
      (P6bC2BA.h1Zero_su_of_u σ hσ hσσ H P hP _ 2 (P6bC2BA.matPair_weights σ H P hP a b) hn h)
  have htp : ∀ (G : Subgroup (GL (Fin n) K)) (a b : ℕ) (g : G) x,
      (Representation.tprod (matRep (twistHom 2 n a)) (matRep (twistHom 2 n b))).comp G.subtype g x =
        Representation.tprod (matRep ((twistHom 2 n a).comp G.subtype))
          (matRep ((twistHom 2 n b).comp G.subtype)) g x := by
    intro G a b g x
    rw [MonoidHom.comp_apply, Representation.tprod_apply, Representation.tprod_apply]
    rfl
  refine ⟨fun hT => ?_, fun hA => ?_, fun a b hab => ?_⟩
  · have e : ∀ (G : Subgroup (GL (Fin n) K)) g X, sqRep G g X =
        Cited.matPairRep ((twistHom 2 n 0).comp G.subtype) ((twistHom 2 n 0).comp G.subtype) g X := by
      intro G g X
      have h0 : twistHom (K := K) 2 n 0 (g : GL (Fin n) K) = g := twistDualHom_zero_false 2 _
      rw [Cited.matPairRep_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, h0]
      rfl
    exact (h1QuotZero_congr _ _ (e _) _ _).2 (hmp 0 0 ((h1QuotZero_congr _ _ (e _) _ _).1 hT))
  · have h1 := (P6bC2BA.h1Zero_quotient_iff (sqRep (uG σ H)) altSub
      (P6bC2BA.sqRep_altSub_le _)).2 hA
    have h2 := P6bC2BA.h1Zero_su_of_u σ hσ hσσ H P hP _ 2 (P6bC2BA.quot_weights σ H P hP) hn h1
    refine (P6bC2BA.h1Zero_quotient_iff (sqRep (suG σ H)) altSub (P6bC2BA.sqRep_altSub_le _)).1
      ((h1QuotZero_congr _ _ (fun g x => ?_) _ _).1 h2)
    obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  · have h1 := P6bC2BA.h1Zero_matPairRep_of_tprod _ _ ((h1QuotZero_congr _ _ (htp _ a b) _ _).1 hab)
    exact (h1QuotZero_congr _ _ (htp _ a b) _ _).2 (h1Zero_tprod_of_matPairRep _ _ (hmp a b h1))

/-- **The square modules of the special unitary group** (`family:binary-acyclic`): `H^1` vanishes on
`T`, on `T/A` and on `V^{[a]} ⊗ V^{[b]}` unless `b - a ≡ f (mod 2f)`, `f = [K₀ : F_2]`: central
scalars of `U_n` (`u_square_h1`, `u_twist_pair_h1`), then the transfer `su_h1_of_u_h1`. -/
theorem su_square_h1 {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable) :
    H1Zero (sqRep (suG σ H)) ∧
    H1QuotZero (sqRep (suG σ H)) ⊤ (altSub (K := K) (n := n)).toAddSubgroup ∧
    ∀ a b : ℕ, ¬a + Nat.log 2 (Fintype.card K) / 2 ≡ b [MOD Nat.log 2 (Fintype.card K)] →
      H1Zero ((Representation.tprod (matRep (twistHom 2 n a)) (matRep (twistHom 2 n b))).comp
        (suG σ H).subtype) := by
  obtain ⟨hT, hA⟩ := u_square_h1 σ H hV
  obtain ⟨tT, tA, tP⟩ := su_h1_of_u_h1 σ H hV hS
  exact ⟨tT hT, tA hA, fun a b hab => tP a b (u_twist_pair_h1 σ H hV a b hab)⟩

/-- **The adjoint module of the special unitary group** (`family:binary-acyclic`):
`H^1(SU_n(K/K₀), End_K(V)) = 0`, with `g` acting by conjugation. The input `hGL` is
`family:finite-gl` (i) for the intermediate groups of the Levi factors (`family_finite_gl`).

Proved. Even dimension (`family:binary-acyclic`) is `P6bC2BA.su_adjoint_h1_even`, from
`unitary_frame` (an orthonormal basis, proved in `DerivedTransfer.lean`), which gives a hyperbolic
basis with Gram matrix `[[0, 1], [1, 0]]`: the Siegel parabolic has odd index
(`P6bC2BA.parU_index_isUnit`); normalize a cocycle to zero on its Levi `{A : det A ∈ K₀}` by
`hGL` (`P6bC2BA.levi_su`); on the Hermitian radical `u(Z)` the bottom and diagonal blocks vanish
and the top block is `Z ↦ aZ` (`P6bC2BA.herm_dual_zero₂`, `P6bC2BA.herm_nat₂`), the coboundary of
`a` times the first-half projector (`P6bC2BA.radical_su`); odd-index restriction is injective in
characteristic `2` (`P6bC2BA.su0_adj_h1`). Odd dimension (`family:binary-acyclic`) is
`P6bC2BA.su_adjoint_h1_odd` (proved in wave 4: the odd-index parabolic stabilizing a maximal
totally isotropic `E`, Levi normalization from `hGL`, the center as in even dimension, and the
non-central radical `u(X, Z)` removed by the projector onto `K t`). -/
theorem su_adjoint_h1 {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable)
    (hGL : ∀ m : ℕ, 8 ≤ m → ∀ G : Subgroup (GL (Fin m) K), slG K m ≤ G →
      ∀ c : Component, c.length ≤ 2 → H1Zero ((glTensorRep (K := K) (F := K) 2 m [c]).comp G.subtype)) :
    H1Zero (Cited.clPairRep 2 (ClForm.unitary σ H) 0 false 0 true) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hn
  · have hm : 8 ≤ m := by have := hS.1; omega
    exact P6bC2BA.su_adjoint_h1_even σ H hV hm hGL
  · exact P6bC2BA.su_adjoint_h1_odd σ H hV hS hn hGL

omit [Fintype K] in
/-- A field with a nontrivial involution `σ` in characteristic 2 has `θ` with `θ + σ(θ) = 1`. -/
theorem exists_add_inv_eq_one (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K)
    (hσσ : ∀ x, σ (σ x) = x) : ∃ θ : K, θ + σ θ = 1 := by
  obtain ⟨y, hy⟩ : ∃ y, σ y ≠ y := by
    by_contra h
    push Not at h
    exact hσ (RingEquiv.ext h)
  have ht : y + σ y ≠ 0 := by
    intro h0
    apply hy
    have := eq_neg_of_add_eq_zero_right h0
    rwa [CharTwo.neg_eq] at this
  refine ⟨y / (y + σ y), ?_⟩
  have hσt : σ (y + σ y) = y + σ y := by
    rw [map_add, hσσ, add_comm]
  rw [map_div₀, hσt, ← add_div, div_self ht]

omit [Fintype K] in
/-- **The Hermitian part of the unitary adjoint module** (`family:binary-acyclic`): `End_K(V) = M ⊕ θ M`
for the Hermitian matrices `M` and `θ ∈ K \ K₀`, so `H^1(SU, End_K(V)) = 0` gives `H^1(SU, M) = 0`:
the projection `X ↦ σ(θ) X + θ X^†` onto `M` (`θ + σ(θ) = 1`, `X^† = H⁻¹ (X^σ)ᵀ H`) is equivariant,
so it carries a primitive in `End_K(V)` of an `M`-valued cocycle to one in `M`. -/
theorem su_hermitian_h1 {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid)
    (h : H1Zero (Cited.clPairRep 2 (ClForm.unitary σ H) 0 false 0 true)) :
    H1QuotZero (conjRep (ClForm.unitary σ H)) (adjM (ClForm.unitary σ H)) ⊥ := by
  obtain ⟨hσ, hσσ, hH, hHu⟩ := hV
  obtain ⟨θ, hθ⟩ := exists_add_inv_eq_one σ hσ hσσ
  have h' : H1QuotZero (conjRep (ClForm.unitary σ H)) ⊤ ⊥ :=
    (h1QuotZero_congr _ _ (fun g X => (conjRep_eq_matPairRep _ g X).symm) _ _).1 h
  have hmapmul : ∀ A B : Matrix (Fin n) (Fin n) K, (A * B).map σ = A.map σ * B.map σ :=
    fun A B => Matrix.map_mul (f := (σ : K →+* K))
  have hmapσσ : ∀ A : Matrix (Fin n) (Fin n) K, (A.map σ).map σ = A := fun A => by
    ext i j; simp [hσσ]
  -- the adjoint `X^† = H⁻¹ (X^σ)ᵀ H`
  let ad : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K := fun X => H⁻¹ * (X.map σ)ᵀ * H
  have hmem : ∀ X, X ∈ adjM (ClForm.unitary σ H) ↔ ad X = X := fun X => by
    rw [adjM, fixedOf, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, sub_eq_zero]
    rfl
  have had_add : ∀ X Y, ad (X + Y) = ad X + ad Y := fun X Y => by
    have : (X + Y).map σ = X.map σ + Y.map σ := by ext i j; simp
    simp only [ad, this, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  have had_smul : ∀ (c : K) X, ad (c • X) = σ c • ad X := fun c X => by
    have : (c • X).map σ = σ c • X.map σ := by ext i j; simp
    simp only [ad, this, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
  have hkey : ((H⁻¹).map σ)ᵀ * H = 1 := by
    calc ((H⁻¹).map σ)ᵀ * H = ((H⁻¹).map σ)ᵀ * (H.map σ)ᵀ := by rw [hH]
      _ = ((H * H⁻¹).map σ)ᵀ := by rw [← Matrix.transpose_mul, hmapmul]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv _ hHu, Matrix.map_one _ (map_zero σ) (map_one σ),
          Matrix.transpose_one]
  have had_invol : ∀ X, ad (ad X) = X := fun X => by
    have h1 : ((X.map σ)ᵀ).map σ = Xᵀ := by rw [Matrix.transpose_map, hmapσσ]
    have h2 : (H⁻¹ * (X.map σ)ᵀ * H).map σ = (H⁻¹).map σ * Xᵀ * H.map σ := by
      rw [hmapmul, hmapmul, h1]
    simp only [ad]
    rw [h2, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH]
    calc H⁻¹ * (H * (X * ((H⁻¹).map σ)ᵀ)) * H = (H⁻¹ * H) * X * (((H⁻¹).map σ)ᵀ * H) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [Matrix.nonsing_inv_mul _ hHu, hkey, Matrix.one_mul, Matrix.mul_one]
  have had_conj : ∀ (g : suG σ H) X,
      ad (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        (((g⁻¹ : suG σ H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) =
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ad X *
        (((g⁻¹ : suG σ H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := fun g X => by
    set G := ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    set Gi := (((g⁻¹ : suG σ H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have hGGi : G * Gi = 1 := by
      simp only [G, Gi, InvMemClass.coe_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hGiG : Gi * G = 1 := by
      simp only [G, Gi, InvMemClass.coe_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hg : (G.map σ)ᵀ * H * G = H := (g.2.1 : (g : GL (Fin n) K) ∈ uG σ H)
    have hgi : (Gi.map σ)ᵀ * H * Gi = H := ((g⁻¹).2.1 : ((g⁻¹ : suG σ H) : GL (Fin n) K) ∈ uG σ H)
    have hg' : (G.map σ)ᵀ * H = H * Gi := by
      calc (G.map σ)ᵀ * H = (G.map σ)ᵀ * H * G * Gi := by rw [Matrix.mul_assoc _ G, hGGi, Matrix.mul_one]
        _ = H * Gi := by rw [hg]
    have hgi' : (Gi.map σ)ᵀ * H = H * G := by
      calc (Gi.map σ)ᵀ * H = (Gi.map σ)ᵀ * H * Gi * G := by rw [Matrix.mul_assoc _ Gi, hGiG, Matrix.mul_one]
        _ = H * G := by rw [hgi]
    simp only [ad]
    rw [hmapmul, hmapmul, Matrix.transpose_mul, Matrix.transpose_mul]
    calc H⁻¹ * ((Gi.map σ)ᵀ * ((X.map σ)ᵀ * (G.map σ)ᵀ)) * H
        = H⁻¹ * ((Gi.map σ)ᵀ * H) * (H⁻¹ * (X.map σ)ᵀ * ((G.map σ)ᵀ * H)) := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hHu]
      _ = G * (H⁻¹ * (X.map σ)ᵀ * H) * Gi := by
          rw [hgi', hg', ← Matrix.mul_assoc H⁻¹ H G, Matrix.nonsing_inv_mul _ hHu, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  -- the equivariant projection onto the Hermitian matrices
  let P : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K := fun X => σ θ • X + θ • ad X
  have hP_mem : ∀ X, ad (P X) = P X := fun X => by
    simp only [P, had_add, had_smul, had_invol, hσσ]
    abel
  have hP_fix : ∀ X, ad X = X → P X = X := fun X hX => by
    simp only [P, hX, ← add_smul, add_comm (σ θ), hθ, one_smul]
  have hP_conj : ∀ (g : suG σ H) X, P (conjRep (ClForm.unitary σ H) g X) =
      conjRep (ClForm.unitary σ H) g (P X) := fun g X => by
    show σ θ • (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        (((g⁻¹ : suG σ H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) +
      θ • ad (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        (((g⁻¹ : suG σ H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) =
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (σ θ • X + θ • ad X) *
        (((g⁻¹ : suG σ H) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    rw [had_conj]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hP_sub : ∀ X Y, P (X - Y) = P X - P Y := fun X Y => by
    have : ad (X - Y) = ad X - ad Y := by
      rw [sub_eq_add_neg, had_add, sub_eq_add_neg, show -Y = (-1 : K) • Y by simp, had_smul]
      simp
    simp only [P, this, smul_sub]
    abel
  intro c hc hcoc
  obtain ⟨b, -, hb⟩ := h' c (fun _ => AddSubgroup.mem_top _) hcoc
  refine ⟨P b, (hmem _).2 (hP_mem b), fun g => ?_⟩
  have e := hb g
  rw [AddSubgroup.mem_bot, sub_eq_zero] at e ⊢
  calc c g = P (c g) := (hP_fix _ ((hmem _).1 (hc g))).symm
    _ = P (conjRep (ClForm.unitary σ H) g b) - P b := by rw [e, hP_sub]
    _ = _ := congrArg (· - P b) (hP_conj g b)

/-- **Unitary tensor products with relative twist `f`** (`family:binary-acyclic`): if
`b - a ≡ f (mod 2f)`, then `V^{[a]} ⊗ V^{[b]} ≅ End_K(V)^{[a]}`, since `V^{[f]} ≅ V^*` through the
Hermitian form; so `H^1(SU, End_K(V)) = 0` gives `H^1(SU, V^{[a]} ⊗ V^{[b]}) = 0`.

Proved: `σ = Frob^f` (`P6bC2BA.unitary_frob`) and twists by multiples of `2f = [K : F_2]` are trivial
on `K`, so `Frob^b = Frob^a ∘ σ`; for `g ∈ U(σ, H)`, `g^σ = H^{-t} g^{-t} Hᵗ`, and the
Frobenius-semilinear bijection `Z ↦ (Z H⁻¹)^{[a]}` carries the cocycles and coboundaries of
`End_K(V)` to those of `V^{[a]} ⊗ V^{[b]}` in matrix coordinates (`P6bC2BA.h1Zero_twist_of_adjoint`);
then `h1Zero_tprod_of_matPairRep`. -/
theorem su_twist_adjoint_h1 {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid)
    (h : H1Zero (Cited.clPairRep 2 (ClForm.unitary σ H) 0 false 0 true)) (a b : ℕ)
    (hab : a + Nat.log 2 (Fintype.card K) / 2 ≡ b [MOD Nat.log 2 (Fintype.card K)]) :
    H1Zero ((Representation.tprod (matRep (twistHom 2 n a)) (matRep (twistHom 2 n b))).comp
      (suG σ H).subtype) := by
  obtain ⟨hσ, hσσ, -, hHu⟩ := hV
  obtain ⟨f, -, hlog, -, hσf⟩ := P6bC2BA.unitary_frob σ hσ hσσ
  rw [hlog, show 2 * f / 2 = f by omega] at hab
  have hb : ∀ x : K, iterateFrobenius K 2 b x = iterateFrobenius K 2 a (σ x) := by
    intro x
    have hmod : (a + f) % Nat.log 2 (Fintype.card K) = b % Nat.log 2 (Fintype.card K) := by
      rw [hlog]; exact hab
    rw [← P6Unit.iterateFrobenius_eq_of_mod hmod, hσf, iterateFrobenius_def, iterateFrobenius_def,
      ← pow_mul, ← pow_add, add_comm]
  have hmp := P6bC2BA.h1Zero_twist_of_adjoint σ H hHu (suG σ H) inf_le_left a b hb h
  refine (h1QuotZero_congr _ _ (fun g x => ?_) _ _).1 (h1Zero_tprod_of_matPairRep _ _ hmp)
  rw [MonoidHom.comp_apply, Representation.tprod_apply, Representation.tprod_apply]
  rfl

/-- **The symplectic square modules** (`family:binary-acyclic`): for a stable `Sp_{2m}(K)`, `H^1` vanishes
on `T`, on `T/A = Sym² V` and on `V^{[a]} ⊗ V^{[b]}` with `a ≢ b (mod e)`. The input `hGL` is the
vanishing of `H^1(GL_m(K), M)` for tensor products of length one and two (`Cited.ffss99_gl_h1_short`,
the Levi `GL(E)` of the Siegel parabolic).

Proved, following the paper in a symplectic basis (`P6Sym.exists_sympl_change`): the Siegel
parabolic has odd index (`P6Sym.parP_index_isUnit`), so restriction to it is injective; the Levi
normalization uses `hGL` (`P6bC2BA.levi_h1₂`; on `T/A` also through the diagonal `Γ²/A ≅ E^{[1]}`,
`P6bC2BA.levi_quot`); on the radical the lower and middle values vanish by part (2) of
`family:parabolic-hom` for additive maps (`P6bC2BA.sym_addHom_dual_zero₂`; on the bottom grade of
`T/A` also `P6bC2BA.vec_dual_zero`), and the top value is `B ↦ κ B` (`P6Sym.sym_addHom_eq`), on
`T/A` `B ↦ κ Σ B_ii e_i²` (`P6bC2BA.sym_quot_addHom_eq`), the coboundary of `κ Σ e_i ⊗ f_i`
(`P6bC2BA.radical₂`, `P6bC2BA.radical_quot`). The module `V^{[a]} ⊗ V^{[b]}` is treated for all
twists at once in matrix coordinates `X ↦ g^{[a]} X (g^{[b]})ᵀ`, `a, b < e` (twists reduced
modulo `e`): the top grade receives `B ↦ κ B^{[a]}` with `κ = 0` unless `a = b`, so the hypothesis
`a ≢ b (mod e)` is not needed (`P6bC2BA.spG_sq_h1₂`, `P6bC2BA.spG_quot_h1₂`,
`P6bC2BA.spG_twist_pair_h1₂`). -/
theorem sp_square_h1 {m : ℕ} (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hV : (ClForm.symplectic J).Valid) (hS : (ClForm.symplectic J).Stable)
    (hGL : ∀ c : Component, 1 ≤ c.length → c.length ≤ 2 →
      H1Zero (glTensorRep (K := K) (F := K) 2 m [c])) :
    H1Zero (sqRep (spG J)) ∧
    H1QuotZero (sqRep (spG J)) ⊤ (altSub (K := K) (n := 2 * m)).toAddSubgroup ∧
    ∀ a b : ℕ, a % Nat.log 2 (Fintype.card K) ≠ b % Nat.log 2 (Fintype.card K) →
      H1Zero ((Representation.tprod (matRep (twistHom 2 (2 * m) a))
        (matRep (twistHom 2 (2 * m) b))).comp (spG J).subtype) := by
  have hm : 10 ≤ m := by have := hS.1; omega
  exact ⟨P6bC2BA.spG_sq_h1₂ hm J hV hGL, P6bC2BA.spG_quot_h1₂ hm J hV hGL,
    fun a b _ => P6bC2BA.spG_twist_pair_h1₂ hm J hV hGL a b⟩

omit [Fintype K] [CharP K 2] in
/-- `ℓ(W + Wᵀ) = tr(W J)` for a symmetric `J` with zero diagonal (the form `b(v, w) = vᵀ J w`). -/
theorem ellMat_sqX_eq_trace {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (hJ : Jᵀ = J)
    (hJd : ∀ i, J i i = 0) (W : Matrix (Fin n) (Fin n) K) :
    ellMat J (sqX W) = Matrix.trace (W * J) := by
  have hJs : ∀ i j, J j i = J i j := fun i j => by simpa using congrFun (congrFun hJ i) j
  change (∑ i, ∑ j, if i < j then (W + Wᵀ) i j * J i j else 0) = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply,
    Matrix.transpose_apply, add_mul]
  have e1 : ∀ i j, (if i < j then W i j * J i j + W j i * J i j else 0) =
      (if i < j then W i j * J i j else 0) + (if i < j then W j i * J i j else 0) := by
    intro i j; split <;> simp
  have e2 : ∀ i j, W i j * J j i =
      (if i < j then W i j * J i j else 0) + (if j < i then W i j * J j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.2 h.le, hJs]
    · simp [hJd]
    · simp [h, not_lt.2 h.le]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e1 i j,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e2 i j]
  simp only [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

omit [Fintype K] in
/-- `ℓ` is invariant under `Sp(J)` on `A` (`family:sp-square`: `ℓ(v ⊗ w + w ⊗ v) = b(v, w)`):
`ℓ(Z + Zᵀ) = tr(Z J)` and `tr(g Z gᵀ J) = tr(Z gᵀ J g) = tr(Z J)`. -/
theorem ellMat_sqRep_spG {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJ : (ClForm.symplectic J).Valid)
    (g : spG J) {a : Matrix (Fin n) (Fin n) K}
    (ha : a ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) :
    ellMat J (sqRep (spG J) g a) = ellMat J a := by
  obtain ⟨h1, hd, -⟩ := hJ
  have hJs : Jᵀ = J := by
    rw [h1]; ext i j; simp [CharTwo.neg_eq]
  have hg : ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * J *
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = J := by
    have := g.2
    simpa [spG, formStab] using this
  obtain ⟨Z, rfl⟩ := ha
  set G := ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hc : sqRep (spG J) g (sqX Z) = sqX (G * Z * Gᵀ) := by
    change G * (Z + Zᵀ) * Gᵀ = G * Z * Gᵀ + (G * Z * Gᵀ)ᵀ
    simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [hc, ellMat_sqX_eq_trace _ hJs hd, ellMat_sqX_eq_trace _ hJs hd, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hg]

omit [Fintype K] [CharP K 2] in
/-- `A` is invariant. -/
theorem sqRep_altSub {n : ℕ} (G : Subgroup (GL (Fin n) K)) (g : G)
    {a : Matrix (Fin n) (Fin n) K} (ha : a ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) :
    sqRep G g a ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
  obtain ⟨Z, rfl⟩ := ha
  refine ⟨sqRep G g Z, ?_⟩
  show sqRep G g Z + (sqRep G g Z)ᵀ = sqRep G g (Z + Zᵀ)
  simp [sqRep, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]

omit [Fintype K] [CharP K 2] in
/-- `T/X ⊕ 0` inside `T ⊕ T`: `H^1` passes to the first summand. -/
theorem h1QuotZero_sqRep2_fst {n : ℕ} (G : Subgroup (GL (Fin n) K))
    (X : Submodule K (Matrix (Fin n) (Fin n) K))
    (h : H1QuotZero (sqRep G) ⊤ X.toAddSubgroup) :
    H1QuotZero (sqRep2 G)
      (Submodule.prod (⊤ : Submodule K (Matrix (Fin n) (Fin n) K))
        (⊥ : Submodule K (Matrix (Fin n) (Fin n) K))).toAddSubgroup
      (Submodule.prod X (⊥ : Submodule K (Matrix (Fin n) (Fin n) K))).toAddSubgroup := by
  intro c hc hcoc
  have h2 : ∀ g, (c g).2 = 0 := fun g => (Submodule.mem_prod.1 (hc g)).2
  obtain ⟨b, -, hb⟩ := h (fun g => (c g).1) (fun _ => AddSubgroup.mem_top _)
    (fun g h => (Submodule.mem_prod.1 (hcoc g h)).1)
  refine ⟨(b, 0), Submodule.mem_prod.2 ⟨Submodule.mem_top, Submodule.zero_mem _⟩, fun g => ?_⟩
  refine Submodule.mem_prod.2 ⟨hb g, ?_⟩
  show (c g).2 - (sqRep G g 0 - 0) ∈ (⊥ : Submodule K _)
  simp [h2 g]

omit [Fintype K] [CharP K 2] in
/-- `(T ⊕ T)/(X ⊕ T)`: `H^1` passes to the first summand. -/
theorem h1QuotZero_sqRep2_top {n : ℕ} (G : Subgroup (GL (Fin n) K))
    (X : Submodule K (Matrix (Fin n) (Fin n) K))
    (h : H1QuotZero (sqRep G) ⊤ X.toAddSubgroup) :
    H1QuotZero (sqRep2 G) ⊤
      (Submodule.prod X (⊤ : Submodule K (Matrix (Fin n) (Fin n) K))).toAddSubgroup := by
  intro c _ hcoc
  obtain ⟨b, -, hb⟩ := h (fun g => (c g).1) (fun _ => AddSubgroup.mem_top _)
    (fun g h => (Submodule.mem_prod.1 (hcoc g h)).1)
  exact ⟨(b, 0), AddSubgroup.mem_top _, fun g =>
    Submodule.mem_prod.2 ⟨hb g, Submodule.mem_top⟩⟩

/-- **The symplectic injectives**: `H^1` vanishes on `I_H = T/Kω` (by
`family:trivial-h2` and the quotient test), and on `I_W = T/A` (`family:binary-acyclic`). The additional Lean case `I_0` follows from the exact sequences
`0 → K → I_0 → Sym² V → 0` (`m` odd; `H^1(Sp, K) = 0` since `Sp` is perfect) and
`0 → T → I_0 → Sym² V → 0` (`m` even). -/
theorem sp_injectives_h1 {m : ℕ} (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hV : (ClForm.symplectic J).Valid) (hS : (ClForm.symplectic J).Stable)
    (hT : H1Zero (sqRep (spG J)))
    (hA : H1QuotZero (sqRep (spG J)) ⊤ (altSub (K := K) (n := 2 * m)).toAddSubgroup) :
    ∀ NP ∈ spInjModels J, H1QuotZero (sqRep2 (spG J)) NP.1.toAddSubgroup NP.2.toAddSubgroup := by
  have hJu : IsUnit J.det := hV.2.2
  have hperf : ⁅(⊤ : Subgroup (spG J)), (⊤ : Subgroup (spG J))⁆ = ⊤ :=
    (Cited.steinberg81_derived_perfect_centralExt_split (p := 2) (ClForm.symplectic J) hV
      (Or.inl hS)).1
  intro NP hNP
  simp only [spInjModels, List.mem_cons, List.mem_nil_iff, or_false] at hNP
  rcases hNP with rfl | rfl | rfl
  · -- `I_H = T/Kω`
    simp only [sqNum, sqDen, reduceCtorEq, false_and, ↓reduceIte]
    refine h1QuotZero_sqRep2_fst _ _ (h1QuotZero_of_h2_fixed _ _ hT ?_)
    have hfinM : Finite (Matrix (Fin (2 * m)) (Fin (2 * m)) K) :=
      inferInstanceAs (Finite (Fin _ → Fin _ → K))
    refine (trivial_h12_single (ClForm.symplectic J) hV hS (sqRep (spG J))
      (K ∙ omegaMat J).toAddSubgroup inferInstance (fun x _ => ?_) (fun g x hx => ?_)).2
    · rw [two_nsmul]
      ext i j
      simp only [Matrix.add_apply, Matrix.zero_apply]
      exact CharTwo.add_self_eq_zero _
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul]
      exact congrArg (c • ·) (sqRep_spG_omega hJu g)
  · -- `I_W = T/A`
    simp only [sqNum, sqDen, reduceCtorEq, false_and, ↓reduceIte]
    exact h1QuotZero_sqRep2_fst _ _ hA
  · -- `I_0`
    simp only [sqNum, sqDen, true_and]
    have hinvA : ∀ (g : spG J), ∀ x ∈ (altSub : Submodule K (Matrix (Fin (2 * m)) (Fin (2 * m)) K)),
        ellMat J (sqRep (spG J) g x) = ellMat J x := fun g x hx => ellMat_sqRep_spG hV g hx
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte, Submodule.top_toAddSubgroup]
      let φ : (Matrix (Fin (2 * m)) (Fin (2 * m)) K × Matrix (Fin (2 * m)) (Fin (2 * m)) K) →+
          Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
        { toFun := fun x => x.2 - ellMat J x.1 • omegaMat J
          map_zero' := by simp
          map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel }
      refine h1QuotZero_trans (sqRep2 (spG J))
        (P' := (Submodule.prod (altSub : Submodule K (Matrix (Fin (2 * m)) (Fin (2 * m)) K))
          (⊤ : Submodule K (Matrix (Fin (2 * m)) (Fin (2 * m)) K))).toAddSubgroup) ?_ le_top
        (h1QuotZero_sqRep2_top _ _ hA) ?_
      · rintro x ⟨a, ha, rfl⟩
        exact Submodule.mem_prod.2 ⟨ha, Submodule.mem_top⟩
      refine h1QuotZero_of_linearMap (sqRep2 (spG J)) (sqRep (spG J)) _ _ φ (fun g x hx => ?_)
        (fun y => ⟨(0, y), Submodule.mem_prod.2 ⟨Submodule.zero_mem _, Submodule.mem_top⟩, ?_⟩)
        (fun x hx => ?_) (fun g x hx => ?_) hT
      · have hx1 := (Submodule.mem_prod.1 hx).1
        show (sqRep (spG J) g x.2) - ellMat J (sqRep (spG J) g x.1) • omegaMat J =
          sqRep (spG J) g (x.2 - ellMat J x.1 • omegaMat J)
        rw [hinvA g _ hx1, map_sub, map_smul, sqRep_spG_omega hJu]
      · show y - ellMat J 0 • omegaMat J = y
        simp
      · have hx1 := (Submodule.mem_prod.1 hx).1
        show x.2 - ellMat J x.1 • omegaMat J = 0 ↔ x ∈ I0Den J
        rw [sub_eq_zero]
        constructor
        · intro h
          exact ⟨x.1, hx1, Prod.ext rfl h.symm⟩
        · rintro ⟨a, -, rfl⟩
          rfl
      · have hx1 := (Submodule.mem_prod.1 hx).1
        exact Submodule.mem_prod.2 ⟨sqRep_altSub _ g hx1, Submodule.mem_top⟩
    · simp only [hm, ↓reduceIte]
      refine h1QuotZero_sqRep2_fst _ _ (h1QuotZero_trans _
        (P' := (altSub : Submodule K (Matrix (Fin (2 * m)) (Fin (2 * m)) K)).toAddSubgroup)
        (fun x hx => hx.1) le_top hA ?_)
      have := h1QuotZero_of_perfect_functional hperf (sqRep (spG J))
        (altSub : Submodule K (Matrix (Fin (2 * m)) (Fin (2 * m)) K)).toAddSubgroup
        (ellMat J).toAddMonoidHom (fun g x hx => hinvA g x hx)
      convert this using 2
      ext x
      simp only [Submodule.mem_toAddSubgroup, ellKer, Submodule.mem_inf, LinearMap.mem_ker,
        AddSubgroup.mem_inf, AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe]

end BinaryAcyclic

/-- **`family:binary-acyclic`**, `p = 2`, stable range, for the full stated groups:

1. `GL(n, K)` and `SU_n(K/K₀)`: `H^1` vanishes on the injectives `T` and `T/A`
   (`family:gl-square`, `family:su-square`), and on the adjoint modules of `family:binary-adjoint`
   (for `SL_n`, `SU_n`) modulo every fixed scalar subspace;
2. `Sp_{2m}(K)`: `H^1` vanishes on the targets `I_H, I_W` and on the additional injective `I_0` of `family:sp-injectives`;
3. tensor products `V^{[a]} ⊗ V^{[b]}` with unequal Frobenius exponents (`a ≢ b` modulo
   `[K : F_2]`) have zero `H^1` for these groups.

The general-linear clauses on `T`, `T/A` and the twisted products follow from
`Cited.ffss99_gl_h1_short` through the coordinate transports of `BinaryTransport.lean`; the adjoint
clauses use `family_finite_gl`, `family_trivial_h2` and the quotient test; the special unitary
clauses use `su_square_h1`, `su_adjoint_h1`, `su_hermitian_h1` and `su_twist_adjoint_h1`; the
symplectic clauses use `sp_square_h1` and `sp_injectives_h1`. -/
theorem family_binary_acyclic {K : Type} [Field K] [Fintype K] [CharP K 2] :
    -- (1), general linear
    (∀ n : ℕ, 64 ≤ n →
      H1Zero (sqRep (⊤ : Subgroup (GL (Fin n) K))) ∧
      H1QuotZero (sqRep (⊤ : Subgroup (GL (Fin n) K))) ⊤ (altSub (K := K) (n := n)).toAddSubgroup ∧
      (∀ C ≤ scalM (ClForm.linear : ClForm K n), H1QuotZero (conjRep .linear) (adjM .linear) C) ∧
      ∀ a b : ℕ, a % Nat.log 2 (Fintype.card K) ≠ b % Nat.log 2 (Fintype.card K) →
        H1Zero (Representation.tprod (matRep (twistHom (K := K) 2 n a))
          (matRep (twistHom (K := K) 2 n b)))) ∧
    -- (1), special unitary
    (∀ (n : ℕ) (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K), (ClForm.unitary σ H).Valid →
      (ClForm.unitary σ H).Stable →
      H1Zero (sqRep (suG σ H)) ∧
      H1QuotZero (sqRep (suG σ H)) ⊤ (altSub (K := K) (n := n)).toAddSubgroup ∧
      (∀ C ≤ scalM (ClForm.unitary σ H), H1QuotZero (conjRep (.unitary σ H)) (adjM (.unitary σ H)) C) ∧
      ∀ a b : ℕ, a % Nat.log 2 (Fintype.card K) ≠ b % Nat.log 2 (Fintype.card K) →
        H1Zero ((Representation.tprod (matRep (twistHom 2 n a)) (matRep (twistHom 2 n b))).comp
          (suG σ H).subtype)) ∧
    -- (2), (3), symplectic
    (∀ (m : ℕ) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K), (ClForm.symplectic J).Valid →
      (ClForm.symplectic J).Stable →
      (∀ NP ∈ spInjModels J,
        H1QuotZero (sqRep2 (spG J)) NP.1.toAddSubgroup NP.2.toAddSubgroup) ∧
      ∀ a b : ℕ, a % Nat.log 2 (Fintype.card K) ≠ b % Nat.log 2 (Fintype.card K) →
        H1Zero ((Representation.tprod (matRep (twistHom 2 (2 * m) a))
          (matRep (twistHom 2 (2 * m) b))).comp (spG J).subtype)) := by
  refine ⟨fun n hn => ?_, fun n σ H hV hS => ?_, fun m J hV hS => ?_⟩
  · -- general linear groups: `Cited.ffss99_gl_h1_short`, and `family_finite_gl` for `SL_n`
    obtain ⟨hc, hsym⟩ := Cited.ffss99_gl_h1_short (K := K) (p := 2) n (by omega)
    let e := Subgroup.topEquiv (G := GL (Fin n) K)
    have hT : H1Zero (sqRep (⊤ : Subgroup (GL (Fin n) K))) := by
      have h := h1Zero_matPairRep_of_glTensorRep e.toMonoidHom 0 0 false false
        (h1QuotZero_comp_mulEquiv _ e (hc [⟨0, false, 0⟩, ⟨0, false, 0⟩] (by simp) (by simp)))
      refine (h1QuotZero_congr _ _ (fun g X => ?_) _ _).1 h
      simp only [Cited.matPairRep_apply, MonoidHom.comp_apply, twistDualHom_zero_false]
      rfl
    have hA : H1QuotZero (sqRep (⊤ : Subgroup (GL (Fin n) K))) ⊤
        (altSub (K := K) (n := n)).toAddSubgroup :=
      h1QuotZero_altSub_of_symSqRep e.toMonoidHom (h1QuotZero_comp_mulEquiv _ e (hsym 0).1)
    have hSL := (family_finite_gl (p := 2) n (by omega) (slG K n) le_rfl).1
      [⟨0, false, 0⟩, ⟨0, true, 0⟩] (by simp)
    have hconj : H1QuotZero (conjRep (ClForm.linear : ClForm K n)) (adjM .linear) ⊥ :=
      (h1QuotZero_congr _ _ (fun g X => (conjRep_eq_matPairRep .linear g X).symm) _ _).1
        (h1Zero_matPairRep_of_glTensorRep (slG K n).subtype 0 0 false true hSL)
    refine ⟨hT, hA, fun C hC => adjoint_quot_h1 (ClForm.linear : ClForm K n) trivial ⟨hn, trivial⟩ hconj C hC,
      fun a b _ => h1Zero_tprod_of_matPairRep _ _
        (h1Zero_matPairRep_of_glTensorRep (MonoidHom.id _) a b false false
          (hc _ (by simp) (by simp)))⟩
  · -- special unitary groups
    obtain ⟨hT, hA, hpair⟩ := su_square_h1 σ H hV hS
    have hadj := su_adjoint_h1 σ H hV hS
      (fun m hm G hG => (family_finite_gl (p := 2) m hm G hG).1)
    refine ⟨hT, hA, fun C hC => adjoint_quot_h1 _ hV hS (su_hermitian_h1 σ H hV hadj) C hC,
      fun a b _ => ?_⟩
    by_cases hab : a + Nat.log 2 (Fintype.card K) / 2 ≡ b [MOD Nat.log 2 (Fintype.card K)]
    · exact su_twist_adjoint_h1 σ H hV hadj a b hab
    · exact hpair a b hab
  · -- symplectic groups
    have hm : 8 ≤ m := by have := hS.1; omega
    obtain ⟨hT, hA, hpair⟩ := sp_square_h1 J hV hS
      (fun c h1 h2 => (Cited.ffss99_gl_h1_short (K := K) (p := 2) m hm).1 c h1 h2)
    exact ⟨sp_injectives_h1 J hV hS hT hA, hpair⟩

end GroupIso.Classical
