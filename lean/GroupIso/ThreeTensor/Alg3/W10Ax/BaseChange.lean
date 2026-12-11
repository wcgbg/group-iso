import GroupIso.ThreeTensor.Alg3.W10Ax.Tensor

/-!
# The scalar extension of a simple module over a finite field is semisimple

A step of `GroupIso.W10Ax.cubic_witness_two_one` (`cubic:detection`, `cubic:field-descent`:
"Since `F_p` is perfect, the scalar extension of `S` is semisimple"). Let `B` be a simple
`F`-representation (`F` finite) and `K ⊇ F` a finite field. Then `K ⊗_F B`, with the action
`1 ⊗ A g` (`bfam`), is the sum of its simple invariant `K`-subspaces (`bfam_sum_simple`).

* `bfam_proj`: every invariant `K`-subspace `U` is the image of an equivariant `K`-linear
  projection: average a `K`-linear projection with the separability elements of `B`
  (`W8Cubic.sep_elements`, `W8Cubic.avg_proj`, `W8Cubic.avg_comm`), acting on the second factor.
* `bfam_sum_simple`: the sum of the simple invariant subspaces has an invariant complement, which
  would contain a simple invariant subspace, so it is everything.
* `cfam`, `cfam_simple`: the action on a simple invariant subspace `C`, and its simplicity.
-/

namespace GroupIso.W10Ax

open GroupIso.W7Cubic GroupIso.W8Cubic
open scoped TensorProduct

section BaseChange

variable {F K G B : Type} [Field F] [Field K] [Algebra F K] [AddCommGroup B] [Module F B]

variable (K) in
/-- The scalar extension `g ↦ 1 ⊗ A g` on `K ⊗_F B`. -/
noncomputable def bfam (A : G → B →ₗ[F] B) : G → K ⊗[F] B →ₗ[K] K ⊗[F] B :=
  fun g => (A g).baseChange K

@[simp] theorem bfam_tmul (A : G → B →ₗ[F] B) (g : G) (c : K) (b : B) :
    bfam K A g (c ⊗ₜ b) = c ⊗ₜ A g b := rfl

/-- **Equivariant projections in `K ⊗_F B`.** For a simple `F`-representation `B` (`F` finite),
every invariant `K`-subspace `U` of `K ⊗_F B` is the image of a `K`-linear projection commuting
with every `1 ⊗ A g`. -/
theorem bfam_proj [Finite F] [Finite K] [FiniteDimensional F B] [Nontrivial B]
    {A : G → B →ₗ[F] B}
    (hirr : ∀ U : Submodule F B, (∀ g, ∀ x ∈ U, A g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (U : Submodule K (K ⊗[F] B)) (hU : Inv (bfam K A) U) :
    ∃ π : K ⊗[F] B →ₗ[K] K ⊗[F] B, (∀ x, π x ∈ U) ∧ (∀ u ∈ U, π u = u) ∧
      ∀ g x, π (bfam K A g x) = bfam K A g (π x) := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  obtain ⟨n, a, b, ha, hb, hab, hE⟩ := sep_elements (A := A) hirr
  obtain ⟨Cc, hC⟩ := U.exists_isCompl
  set π₀ : K ⊗[F] B →ₗ[K] K ⊗[F] B := U.subtype ∘ₗ U.projectionOnto Cc hC with hπ₀
  have hπ₀U : ∀ x, π₀ x ∈ U := fun x => (U.projectionOnto Cc hC x).2
  have hπ₀ : ∀ u ∈ U, π₀ u = u := fun u hu => by
    have h := Submodule.projectionOnto_apply_left hC (⟨u, hu⟩ : U)
    exact congrArg Subtype.val h
  set π : K ⊗[F] B →ₗ[K] K ⊗[F] B := ∑ i, (a i).baseChange K ∘ₗ π₀ ∘ₗ (b i).baseChange K
    with hπ
  set α := Module.End.lTensorAlgHom F B K
  have hαapp : ∀ (c : Module.End F B) (y : K ⊗[F] B), α c y = c.baseChange K y := by
    intro c y
    rw [LinearMap.baseChange_eq_lTensor]
    rfl
  have hα : ∀ c : Module.End F B, α c = (TensorProduct.comm F B K).toLinearMap ∘ₗ
      c.rTensor K ∘ₗ (TensorProduct.comm F B K).symm.toLinearMap := by
    intro c
    refine TensorProduct.ext' fun x y => ?_
    rw [hαapp]
    simp
  set π₀F : Module.End F (K ⊗[F] B) := π₀.restrictScalars F
  have hπeq : ∀ y, π y = (∑ i, α (a i) * π₀F * α (b i)) y := by
    intro y
    simp only [hπ, LinearMap.sum_apply, LinearMap.comp_apply, mul_apply_eq_comp, hαapp]
    rfl
  -- invariance of `U` under the `α (a i)`, `α (b i)`
  have hUF : ∀ g, ∀ x ∈ U.restrictScalars F, α (A g) x ∈ U.restrictScalars F := by
    intro g x hx
    rw [hαapp]
    exact hU g x hx
  have hsum : ∑ i, α (a i) * α (b i) = 1 := by
    simp only [← map_mul, ← map_sum, hab, map_one]
  obtain ⟨hpU, hpid⟩ := avg_proj (U := U.restrictScalars F) (π := π₀F) hπ₀U hπ₀
    (fun i => α (a i)) (fun i => α (b i)) (fun i => alg_inv α hUF (ha i))
    (fun i => alg_inv α hUF (hb i)) hsum
  refine ⟨π, fun x => by rw [hπeq]; exact hpU x, fun u hu => by rw [hπeq]; exact hpid u hu,
    fun g x => ?_⟩
  have hc := avg_comm α (TensorProduct.comm F B K) hα a b (A g) (fun φ => hE φ g) π₀F
  have := LinearMap.congr_fun hc x
  simp only [mul_apply_eq_comp] at this
  rw [hπeq, hπeq]
  simp only [show ∀ y, bfam K A g y = α (A g) y from fun y => (hαapp _ _).symm]
  exact this.symm

/-- **`K ⊗_F B` is the sum of its simple invariant subspaces** (`cubic:field-descent`, for a
simple `F`-representation `B`, `F ⊆ K` finite fields). -/
theorem bfam_sum_simple [Finite F] [Finite K] [FiniteDimensional F B] [Nontrivial B]
    {A : G → B →ₗ[F] B}
    (hirr : ∀ U : Submodule F B, (∀ g, ∀ x ∈ U, A g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ s : Finset (Submodule K (K ⊗[F] B)),
      (∀ C ∈ s, Inv (bfam K A) C ∧ C ≠ ⊥ ∧
        ∀ W : Submodule K (K ⊗[F] B), Inv (bfam K A) W → W ≤ C → W = ⊥ ∨ W = C) ∧
      ⨆ C ∈ s, C = ⊤ := by
  classical
  have : Finite B := Module.finite_of_finite F
  have : Finite (K ⊗[F] B) := Module.finite_of_finite K
  have : Finite (Submodule K (K ⊗[F] B)) :=
    Finite.of_injective (fun W : Submodule K (K ⊗[F] B) => (W : Set (K ⊗[F] B)))
      SetLike.coe_injective
  let _ : Fintype (Submodule K (K ⊗[F] B)) := Fintype.ofFinite _
  let P : Submodule K (K ⊗[F] B) → Prop := fun C => Inv (bfam K A) C ∧ C ≠ ⊥ ∧
    ∀ W : Submodule K (K ⊗[F] B), Inv (bfam K A) W → W ≤ C → W = ⊥ ∨ W = C
  refine ⟨Finset.univ.filter P, fun C hC => (Finset.mem_filter.1 hC).2, ?_⟩
  set S := ⨆ C ∈ Finset.univ.filter P, C with hS
  have hSinv : Inv (bfam K A) S := by
    intro g x hx
    induction hx using Submodule.iSup_induction' with
    | mem C x hx =>
      induction hx using Submodule.iSup_induction' with
      | mem hC x hx =>
        exact Submodule.mem_iSup_of_mem C (Submodule.mem_iSup_of_mem hC
          ((Finset.mem_filter.1 hC).2.1 g x hx))
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  by_contra hne
  obtain ⟨π, hπS, hπid, hπe⟩ := bfam_proj hirr S hSinv
  have hker : Inv (bfam K A) (LinearMap.ker π) := by
    intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hπe, hx, map_zero]
  have hbot : Inv (bfam K A) (⊥ : Submodule K (K ⊗[F] B)) := by
    intro g x hx
    rw [(Submodule.mem_bot K).1 hx, map_zero]
    exact Submodule.zero_mem _
  have hpos : ⊥ < LinearMap.ker π := by
    refine bot_lt_iff_ne_bot.2 fun h0 => hne ?_
    refine Submodule.eq_top_iff'.2 fun x => ?_
    have hx : x - π x ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hπid _ (hπS x), sub_self]
    rw [h0, Submodule.mem_bot, sub_eq_zero] at hx
    rw [hx]
    exact hπS x
  obtain ⟨Z, hZ0, hZk, hsZ⟩ := exists_sq_above hbot hker hpos
  have hZP : P Z := ⟨hsZ.invN, (bot_lt_iff_ne_bot.1 hZ0),
    fun W hW hWZ => (hsZ.simple W bot_le hWZ hW)⟩
  have hZS : Z ≤ S := fun z hz =>
    Submodule.mem_iSup_of_mem Z (Submodule.mem_iSup_of_mem
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hZP⟩) hz)
  refine (bot_lt_iff_ne_bot.1 hZ0) ((Submodule.eq_bot_iff Z).2 fun z hz => ?_)
  have h1 := hπid z (hZS hz)
  rw [LinearMap.mem_ker.1 (hZk hz)] at h1
  exact h1.symm

/-- The action on an invariant subspace `C ≤ K ⊗_F B`. -/
noncomputable def cfam (A : G → B →ₗ[F] B) {C : Submodule K (K ⊗[F] B)}
    (hC : Inv (bfam K A) C) : G → C →ₗ[K] C :=
  fun g => (bfam K A g).restrict (hC g)

@[simp] theorem cfam_apply (A : G → B →ₗ[F] B) {C : Submodule K (K ⊗[F] B)}
    (hC : Inv (bfam K A) C) (g : G) (x : C) : (cfam A hC g x : K ⊗[F] B) = bfam K A g x := rfl

/-- A minimal invariant subspace is a simple module for the restricted action. -/
theorem cfam_simple (A : G → B →ₗ[F] B) {C : Submodule K (K ⊗[F] B)} (hC : Inv (bfam K A) C)
    (hmin : ∀ W : Submodule K (K ⊗[F] B), Inv (bfam K A) W → W ≤ C → W = ⊥ ∨ W = C) :
    ∀ W : Submodule K C, Inv (cfam A hC) W → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  have hWm : Inv (bfam K A) (W.map C.subtype) := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨cfam A hC g x, hW g x hx, rfl⟩
  rcases hmin _ hWm (by rintro _ ⟨x, -, rfl⟩; exact x.2) with h | h
  · left
    exact Submodule.map_injective_of_injective C.injective_subtype
      (h.trans (Submodule.map_bot _).symm)
  · right
    refine Submodule.eq_top_iff'.2 fun x => ?_
    have : (x : K ⊗[F] B) ∈ W.map C.subtype := by rw [h]; exact x.2
    obtain ⟨y, hy, hyx⟩ := this
    rw [← Subtype.ext hyx]
    exact hy

end BaseChange

end GroupIso.W10Ax
