import GroupIso.Classical.PrCubB.PairInj
import GroupIso.Cited.Structural.DjamentVespa2010

/-!
# Hyperbolic planes and the twisted natural modules of `Sp(J)`

Helpers for `GroupIso.Classical.sp_pairing_coh_injective` (`tensor:sp-cubic-cohomology`), namespace
`GroupIso.Classical.P6bPrCubB`. Let `J` be a nondegenerate alternating Gram matrix over a finite
field `K` of characteristic `2`, `u, u'` a hyperbolic pair (`u ⬝ J u' = 1`), `U = ⟨u, u'⟩`, and
`H = Sp(W)` the pointwise stabilizer of `U` (`Cited.spPairStab`), acting on the twisted natural
module `V^{[r]}` through `twistHom r`.

* `twFixed_mem`: the `H`-fixed vectors of `V^{[r]}` lie in `U^{[r]}` (`Cited.twPlane`). The
  symplectic transvections `x ↦ x + (w ⬝ J x) w` with `w ⊥ U` lie in `H`, and a vector orthogonal
  to every such `w` lies in `U` (`J` is nondegenerate).
* `lam J r z`: the functional `y ↦ y ⬝ J^{[r]} z`; for `z ∈ U^{[r]}` it is `H`-invariant
  (`lam_invariant`). These are the "linear functionals on the hyperbolic plane" of `tensor:sp-cubic-cohomology`.
* `exists_norm_pair`: for a nonzero invariant tensor `η` of `V^{[b]} ⊗ V^{[c]}` there are
  `p ∈ U^{[b]}`, `q ∈ U^{[c]}` with `(λ_p ⊗ λ_q)(η) = 1` ("a linear functional taking the invariant
  tensor of `U` to one", `tensor:sp-cubic-cohomology`). The vector `(1 ⊗ λ_q)(η)` is nonzero (the pairing `η` is
  nondegenerate, `det_ne_zero_of_invariant`) and `H`-fixed, so it lies in `U^{[b]}`, on which the
  twisted form is nondegenerate.
-/

namespace GroupIso.Classical.P6bPrCubB

open Matrix Module GroupIso.Classical GroupIso.Cited
open scoped TensorProduct

section Coord

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- The coordinate `X ⊗ Y → Y` of a functional `φ` on `X`: `x ⊗ y ↦ φ(x) y`. -/
noncomputable def tensorCoordL (φ : Module.Dual k X) : X ⊗[k] Y →ₗ[k] Y :=
  (TensorProduct.lid k Y).toLinearMap ∘ₗ φ.rTensor Y

@[simp] theorem tensorCoordL_tmul (φ : Module.Dual k X) (x : X) (y : Y) :
    tensorCoordL φ (x ⊗ₜ y) = φ x • y := by
  simp [tensorCoordL]

theorem tensorCoordL_map (φ : Module.Dual k X) (A : X →ₗ[k] X) (B : Y →ₗ[k] Y) (t : X ⊗[k] Y) :
    tensorCoordL φ (TensorProduct.map A B t) = B (tensorCoordL (φ ∘ₗ A) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add s t hs ht => simp only [map_add, hs, ht]

end Coord

section SpFacts

variable {K : Type} [Field K] [CharP K 2] {N : ℕ}

theorem twVec_eq (r : ℕ) (u : Fin N → K) : twVec r u = (iterateFrobenius K 2 r) ∘ u := rfl

theorem twVec_add (r : ℕ) (x y : Fin N → K) : twVec r (x + y) = twVec r x + twVec r y := by
  funext i
  simp [twVec_eq, map_add]

theorem twVec_sub (r : ℕ) (x y : Fin N → K) : twVec r (x - y) = twVec r x - twVec r y := by
  funext i
  simp [twVec_eq, map_sub]

theorem twVec_smul (r : ℕ) (c : K) (x : Fin N → K) :
    twVec r (c • x) = iterateFrobenius K 2 r c • twVec r x := by
  funext i
  simp [twVec_eq, map_mul]

theorem twVec_injective (r : ℕ) : Function.Injective (twVec (K := K) (N := N) r) := by
  intro x y h
  funext i
  exact (iterateFrobenius K 2 r).injective (congrFun h i)

/-- The twisted Gram matrix `J^{[r]}`. -/
noncomputable abbrev twJ (J : Matrix (Fin N) (Fin N) K) (r : ℕ) : Matrix (Fin N) (Fin N) K :=
  J.map (iterateFrobenius K 2 r)

theorem tw_dot (J : Matrix (Fin N) (Fin N) K) (r : ℕ) (x y : Fin N → K) :
    twVec r x ⬝ᵥ twJ J r *ᵥ twVec r y = iterateFrobenius K 2 r (x ⬝ᵥ J *ᵥ y) := by
  rw [RingHom.map_dotProduct]
  congr 1
  funext i
  exact (RingHom.map_mulVec _ _ _ i).symm

omit [CharP K 2] in
theorem dot_conj (A M : Matrix (Fin N) (Fin N) K) (x y : Fin N → K) :
    (A *ᵥ x) ⬝ᵥ M *ᵥ (A *ᵥ y) = x ⬝ᵥ (Aᵀ * M * A) *ᵥ y := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x,
    Matrix.vecMul_transpose]

omit [CharP K 2] in
theorem sp_mat {J : Matrix (Fin N) (Fin N) K} {g : GL (Fin N) K} (hg : g ∈ spG J) :
    (g : Matrix (Fin N) (Fin N) K)ᵀ * J * g = J := by
  have h : ((g : Matrix (Fin N) (Fin N) K).map (RingHom.id K))ᵀ * J * g = J := hg
  have e : (g : Matrix (Fin N) (Fin N) K).map (RingHom.id K) = g := by ext; rfl
  rwa [e] at h

theorem tw_form (J : Matrix (Fin N) (Fin N) K) (r : ℕ) {g : GL (Fin N) K} (hg : g ∈ spG J) :
    ((twistHom 2 N r g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K)ᵀ * twJ J r *
      ((twistHom 2 N r g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) = twJ J r := by
  show ((g : Matrix (Fin N) (Fin N) K).map _)ᵀ * J.map _ * (g : Matrix (Fin N) (Fin N) K).map _ =
    J.map _
  rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, sp_mat hg]

omit [CharP K 2] in
theorem skew_dot {J : Matrix (Fin N) (Fin N) K} (hJ : Jᵀ = -J) (x y : Fin N → K) :
    y ⬝ᵥ J *ᵥ x = -(x ⬝ᵥ J *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ, Matrix.neg_mulVec,
    neg_dotProduct, dotProduct_comm]

omit [CharP K 2] in
/-- The symplectic transvection `x ↦ x + (w ⬝ J x) w` lies in `Sp(J)`. -/
theorem sp_transv_mem (J : Matrix (Fin N) (Fin N) K) (hJ : Jᵀ = -J) (hJd : ∀ i, J i i = 0)
    (w : Fin N → K) :
    ∃ g ∈ spG J, (g : Matrix (Fin N) (Fin N) K) = 1 + Matrix.vecMulVec w (w ᵥ* J) := by
  have hua : (w ᵥ* J) ⬝ᵥ w = 0 := by
    rw [← Matrix.dotProduct_mulVec]
    exact GroupIso.MatrixGroup.LCCent.dot_self_alt hJ hJd w
  have hJu' : J *ᵥ w = -(w ᵥ* J) := by
    rw [← Matrix.mulVec_transpose J w, hJ, Matrix.neg_mulVec, neg_neg]
  have hsq : Matrix.vecMulVec w (w ᵥ* J) * Matrix.vecMulVec w (w ᵥ* J) = 0 := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hua, zero_smul, Matrix.vecMulVec_zero]
  refine ⟨⟨1 + Matrix.vecMulVec w (w ᵥ* J), 1 - Matrix.vecMulVec w (w ᵥ* J), ?_, ?_⟩, ?_, rfl⟩
  · rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hsq]; simp
  · rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hsq]; simp
  · show ((1 + Matrix.vecMulVec w (w ᵥ* J)).map (RingHom.id K))ᵀ * J *
      (1 + Matrix.vecMulVec w (w ᵥ* J)) = J
    rw [show (1 + Matrix.vecMulVec w (w ᵥ* J)).map (RingHom.id K) =
        1 + Matrix.vecMulVec w (w ᵥ* J) from Matrix.map_id' _, Matrix.transpose_add,
      Matrix.transpose_one, Matrix.transpose_vecMulVec]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.add_mulVec, hJu',
      Matrix.vecMulVec_mulVec, hua, MulOpposite.op_zero, zero_smul, add_zero,
      Matrix.neg_vecMulVec]
    abel

omit [CharP K 2] in
theorem transv_mulVec (J : Matrix (Fin N) (Fin N) K) (w x : Fin N → K) :
    (1 + Matrix.vecMulVec w (w ᵥ* J)) *ᵥ x = x + (w ⬝ᵥ J *ᵥ x) • w := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, ← Matrix.dotProduct_mulVec,
    op_smul_eq_smul]

variable [Fintype K]

/-- **Fixed vectors of the pointwise stabilizer of a hyperbolic plane** in a twisted natural
module (`tensor:sp-cubic-cohomology`): they lie in `U^{[r]}`. -/
theorem twFixed_mem (J : Matrix (Fin N) (Fin N) K) (hV : (ClForm.symplectic J).Valid)
    {u u' : Fin N → K} (huu : u ⬝ᵥ J *ᵥ u' = 1) (r : ℕ) {y : Fin N → K}
    (hy : ∀ h : spPairStab J u u',
      ((twistHom 2 N r ((h : spG J) : GL (Fin N) K) : GL (Fin N) K) :
        Matrix (Fin N) (Fin N) K) *ᵥ y = y) :
    y ∈ twPlane r u u' := by
  obtain ⟨hJ, hJd, hJu⟩ := hV
  set f := iterateFrobenius K 2 r
  have hfs : Function.Surjective f := Finite.surjective_of_injective f.injective
  choose y' hy' using fun i => hfs (y i)
  have hyy : twVec r y' = y := funext hy'
  have hsk := skew_dot hJ
  have hself : ∀ x, x ⬝ᵥ J *ᵥ x = 0 := GroupIso.MatrixGroup.LCCent.dot_self_alt hJ hJd
  have hu'u : u' ⬝ᵥ J *ᵥ u = -1 := by rw [hsk, huu]
  -- `y'` is orthogonal to `W = U^⊥`
  have hW : ∀ w, w ⬝ᵥ J *ᵥ u = 0 → w ⬝ᵥ J *ᵥ u' = 0 → w ⬝ᵥ J *ᵥ y' = 0 := by
    intro w hwu hwu'
    obtain ⟨g, hg, hgv⟩ := sp_transv_mem J hJ hJd w
    have hfix : ∀ v, w ⬝ᵥ J *ᵥ v = 0 → (g : Matrix (Fin N) (Fin N) K) *ᵥ v = v := by
      intro v hv
      rw [hgv, transv_mulVec, hv, zero_smul, add_zero]
    have hh := hy ⟨⟨g, hg⟩, hfix u hwu, hfix u' hwu'⟩
    rw [← hyy] at hh
    change ((twistHom 2 N r g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ twVec r y' =
      twVec r y' at hh
    rw [twistHom_mulVec_twVec] at hh
    have h2 := twVec_injective r hh
    rw [hgv, transv_mulVec, add_eq_left, smul_eq_zero] at h2
    rcases h2 with h2 | rfl
    · exact h2
    · simp
  -- the projection to `W`
  have hproj : ∀ v : Fin N → K,
      (v - (v ⬝ᵥ J *ᵥ u') • u + (v ⬝ᵥ J *ᵥ u) • u') ⬝ᵥ J *ᵥ u = 0 ∧
        (v - (v ⬝ᵥ J *ᵥ u') • u + (v ⬝ᵥ J *ᵥ u) • u') ⬝ᵥ J *ᵥ u' = 0 := by
    intro v
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, hself, huu, hu'u]
    constructor <;> ring
  set z := y' - (y' ⬝ᵥ J *ᵥ u') • u + (y' ⬝ᵥ J *ᵥ u) • u' with hz
  have hzW : ∀ w, w ⬝ᵥ J *ᵥ u = 0 → w ⬝ᵥ J *ᵥ u' = 0 → w ⬝ᵥ J *ᵥ z = 0 := by
    intro w hwu hwu'
    simp only [hz, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hwu, hwu', hW w hwu hwu']
    ring
  have hall : ∀ v, v ⬝ᵥ J *ᵥ z = 0 := by
    intro v
    obtain ⟨h1, h2⟩ := hproj v
    obtain ⟨h3, h4⟩ := hproj y'
    have hdec : v = (v - (v ⬝ᵥ J *ᵥ u') • u + (v ⬝ᵥ J *ᵥ u) • u') + (v ⬝ᵥ J *ᵥ u') • u -
        (v ⬝ᵥ J *ᵥ u) • u' := by abel
    rw [hdec, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      hzW _ h1 h2, hsk z u, hsk z u', h3, h4]
    simp
  have hJz : J *ᵥ z = 0 := by
    funext i
    have := hall (Pi.single i 1)
    rwa [single_one_dotProduct] at this
  have hz0 : z = 0 :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det J).2 hJu)
      (by rw [hJz, Matrix.mulVec_zero])
  have hy'e : y' = (y' ⬝ᵥ J *ᵥ u') • u - (y' ⬝ᵥ J *ᵥ u) • u' := by
    have : z + (y' ⬝ᵥ J *ᵥ u') • u - (y' ⬝ᵥ J *ᵥ u) • u' = y' := by rw [hz]; abel
    rw [hz0, zero_add] at this
    exact this.symm
  rw [← hyy, hy'e, twVec_sub, twVec_smul, twVec_smul]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- The functional `λ_z : y ↦ y ⬝ J^{[r]} z`. -/
noncomputable def lam (J : Matrix (Fin N) (Fin N) K) (r : ℕ) (z : Fin N → K) :
    Module.Dual K (Fin N → K) :=
  (Matrix.toLinearMap₂' K (twJ J r)).flip z

omit [Fintype K] in
theorem lam_apply (J : Matrix (Fin N) (Fin N) K) (r : ℕ) (z y : Fin N → K) :
    lam J r z y = y ⬝ᵥ twJ J r *ᵥ z := by
  rw [lam, LinearMap.flip_apply, Matrix.toLinearMap₂'_apply']

omit [Fintype K] in
theorem lam_smul (J : Matrix (Fin N) (Fin N) K) (r : ℕ) (c : K) (z : Fin N → K) :
    lam J r (c • z) = c • lam J r z := by
  ext y
  simp [lam_apply, Matrix.mulVec_smul]

omit [Fintype K] in
/-- `H` fixes `U^{[r]}` pointwise. -/
theorem twPlane_fixed (J : Matrix (Fin N) (Fin N) K) {u u' : Fin N → K} (r : ℕ)
    (h : spPairStab J u u') {z : Fin N → K} (hz : z ∈ twPlane r u u') :
    ((twistHom 2 N r ((h : spG J) : GL (Fin N) K) : GL (Fin N) K) :
      Matrix (Fin N) (Fin N) K) *ᵥ z = z := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, twistHom_mulVec_twVec,
    twistHom_mulVec_twVec, h.2.1, h.2.2]

omit [Fintype K] in
/-- **The functionals `λ_z`, `z ∈ U^{[r]}`, are `H`-invariant.** -/
theorem lam_invariant (J : Matrix (Fin N) (Fin N) K) {u u' : Fin N → K} (r : ℕ)
    (h : spPairStab J u u') {z : Fin N → K} (hz : z ∈ twPlane r u u') (y : Fin N → K) :
    lam J r z (((twistHom 2 N r ((h : spG J) : GL (Fin N) K) : GL (Fin N) K) :
      Matrix (Fin N) (Fin N) K) *ᵥ y) = lam J r z y := by
  rw [lam_apply, lam_apply]
  conv_lhs => rw [← twPlane_fixed J r h hz]
  rw [dot_conj, tw_form J r (h : spG J).2]

omit [Fintype K] in
/-- `λ_z ∘ ρ(h) = λ_z` as linear maps. -/
theorem lam_comp (J : Matrix (Fin N) (Fin N) K) {u u' : Fin N → K} (r : ℕ)
    (h : spPairStab J u u') {z : Fin N → K} (hz : z ∈ twPlane r u u') :
    lam J r z ∘ₗ spTwistRep J r (h : spG J) = lam J r z := by
  ext y
  simp only [LinearMap.comp_apply, MonoidHom.coe_comp, Function.comp_apply,
    Subgroup.coe_subtype, matRep_apply]
  exact lam_invariant J r h hz _

omit [Fintype K] in
/-- The right coordinate `(1 ⊗ λ_q)(ζ)` of an invariant tensor is `H`-fixed. -/
theorem coord_fixed_right (J : Matrix (Fin N) (Fin N) K) {u u' : Fin N → K} (x y : ℕ)
    {ζ : (Fin N → K) ⊗[K] (Fin N → K)}
    (hζ : ζ ∈ ((spTwistRep J x).tprod (spTwistRep J y)).invariants) {q : Fin N → K}
    (hq : q ∈ twPlane y u u') (h : spPairStab J u u') :
    spTwistRep J x (h : spG J) (tensorCoord (lam J y q) ζ) = tensorCoord (lam J y q) ζ := by
  have e := hζ (h : spG J)
  rw [Representation.tprod_apply] at e
  conv_rhs => rw [← e]
  rw [tensorCoord_map, lam_comp J y h hq]

omit [Fintype K] in
/-- The left coordinate `(λ_p ⊗ 1)(ζ)` of an invariant tensor is `H`-fixed. -/
theorem coord_fixed_left (J : Matrix (Fin N) (Fin N) K) {u u' : Fin N → K} (x y : ℕ)
    {ζ : (Fin N → K) ⊗[K] (Fin N → K)}
    (hζ : ζ ∈ ((spTwistRep J x).tprod (spTwistRep J y)).invariants) {p : Fin N → K}
    (hp : p ∈ twPlane x u u') (h : spPairStab J u u') :
    spTwistRep J y (h : spG J) (tensorCoordL (lam J x p) ζ) = tensorCoordL (lam J x p) ζ := by
  have e := hζ (h : spG J)
  rw [Representation.tprod_apply] at e
  conv_rhs => rw [← e]
  rw [tensorCoordL_map, lam_comp J x h hp]

theorem coord_mem_right (J : Matrix (Fin N) (Fin N) K) (hV : (ClForm.symplectic J).Valid)
    {u u' : Fin N → K} (huu : u ⬝ᵥ J *ᵥ u' = 1) (x y : ℕ)
    {ζ : (Fin N → K) ⊗[K] (Fin N → K)}
    (hζ : ζ ∈ ((spTwistRep J x).tprod (spTwistRep J y)).invariants) {q : Fin N → K}
    (hq : q ∈ twPlane y u u') : tensorCoord (lam J y q) ζ ∈ twPlane x u u' :=
  twFixed_mem J hV huu x fun h => by
    have := coord_fixed_right J x y hζ hq h
    simpa only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, matRep_apply]
      using this

theorem coord_mem_left (J : Matrix (Fin N) (Fin N) K) (hV : (ClForm.symplectic J).Valid)
    {u u' : Fin N → K} (huu : u ⬝ᵥ J *ᵥ u' = 1) (x y : ℕ)
    {ζ : (Fin N → K) ⊗[K] (Fin N → K)}
    (hζ : ζ ∈ ((spTwistRep J x).tprod (spTwistRep J y)).invariants) {p : Fin N → K}
    (hp : p ∈ twPlane x u u') : tensorCoordL (lam J x p) ζ ∈ twPlane y u u' :=
  twFixed_mem J hV huu y fun h => by
    have := coord_fixed_left J x y hζ hp h
    simpa only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, matRep_apply]
      using this

omit [Fintype K] in
theorem tensorCoord_lam_eq (J : Matrix (Fin N) (Fin N) K) (y : ℕ) (q : Fin N → K)
    (ζ : (Fin N → K) ⊗[K] (Fin N → K)) :
    tensorCoord (lam J y q) ζ = matOf ζ *ᵥ (twJ J y *ᵥ q) := by
  induction ζ using TensorProduct.inductionOn with
  | tmul v w =>
    rw [tensorCoord_tmul, matOf_tmul, lam_apply]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  | add s t hs ht => rw [map_add, hs, ht, map_add, Matrix.add_mulVec]

/-- **Normalizing functionals on the hyperbolic plane** (`tensor:sp-cubic-cohomology`). -/
theorem exists_norm_pair (J : Matrix (Fin N) (Fin N) K) (hV : (ClForm.symplectic J).Valid)
    (hN : 10 ≤ N) {u u' : Fin N → K} (huu : u ⬝ᵥ J *ᵥ u' = 1) (x y : ℕ)
    {η : (Fin N → K) ⊗[K] (Fin N → K)}
    (hη : η ∈ ((spTwistRep J x).tprod (spTwistRep J y)).invariants) (hη0 : η ≠ 0) :
    ∃ p ∈ twPlane x u u', ∃ q ∈ twPlane y u u', lam J x p (tensorCoord (lam J y q) η) = 1 := by
  have hJu := hV.2.2
  have hsk := skew_dot hV.1
  have hself : ∀ v, v ⬝ᵥ J *ᵥ v = 0 := GroupIso.MatrixGroup.LCCent.dot_self_alt hV.1 hV.2.1
  set q := twVec y u
  have hq : q ∈ twPlane y u u' := Submodule.subset_span (Set.mem_insert _ _)
  set y₀ := tensorCoord (lam J y q) η
  have hy₀ : y₀ ∈ twPlane x u u' := coord_mem_right J hV huu x y hη hq
  -- `y₀ ≠ 0`
  have hy₀0 : y₀ ≠ 0 := by
    have hI := (clForm_twistDual_irr_cent (p := 2) (ClForm.symplectic J) hV hN x false).1
    have hdet := det_ne_zero_of_invariant ((twistHom 2 N x).comp (spG J).subtype)
      ((twistHom 2 N y).comp (spG J).subtype) hI (matOf_invariant _ _ hη)
      (fun h => hη0 (matOf_injective (by rw [map_zero]; exact h)))
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at huu
    have hq0 : twJ J y *ᵥ q ≠ 0 := by
      intro h0
      have hdetJ : IsUnit (twJ J y).det := by
        have e : (twJ J y).det = iterateFrobenius K 2 y J.det := by
          rw [RingHom.map_det]; rfl
        rw [e]
        exact hJu.map _
      have := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hdetJ)
        (h0.trans (Matrix.mulVec_zero _).symm)
      exact hu0 (twVec_injective y (this.trans (by funext i; simp [twVec])))
    intro h0
    rw [show y₀ = matOf η *ᵥ (twJ J y *ᵥ q) from tensorCoord_lam_eq J y q η] at h0
    exact hq0 (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hdet)) (h0.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hy₀
  have hfu : lam J x (twVec x u') y₀ = s := by
    rw [lam_apply, ← hst, add_dotProduct, smul_dotProduct, smul_dotProduct, tw_dot, tw_dot,
      huu, hself, map_one, map_zero, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
  have hfu' : lam J x (twVec x u) y₀ = -t := by
    rw [lam_apply, ← hst, add_dotProduct, smul_dotProduct, smul_dotProduct, tw_dot, tw_dot,
      hself, hsk u u', huu, map_zero, map_neg, map_one, smul_eq_mul, smul_eq_mul, mul_zero,
      zero_add, mul_neg_one]
  by_cases hs : s = 0
  · have ht : t ≠ 0 := by
      rintro rfl
      apply hy₀0
      rw [← hst, hs, zero_smul, zero_smul, add_zero]
    refine ⟨(-t)⁻¹ • twVec x u,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)), q, hq, ?_⟩
    rw [lam_smul, LinearMap.smul_apply, hfu', smul_eq_mul, inv_mul_cancel₀ (neg_ne_zero.2 ht)]
  · refine ⟨s⁻¹ • twVec x u',
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)), q, hq, ?_⟩
    rw [lam_smul, LinearMap.smul_apply, hfu, smul_eq_mul, inv_mul_cancel₀ hs]

end SpFacts

end GroupIso.Classical.P6bPrCubB
