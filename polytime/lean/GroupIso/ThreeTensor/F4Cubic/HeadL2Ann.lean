import GroupIso.ThreeTensor.F4Cubic.AnnSQ
import GroupIso.ThreeTensor.F2Tens.DetectL2

/-!
# The types in `𝓛₂` are those killed by the annihilator of `W₂`

`tensor:cubic-targets-semisimple-comparison` (the set `𝓛₂` of the simple composition-factor types of the tensor products
of at most two natural or dual representations) and `cubic:detection` ("Every simple type outside
`𝓛₂` ... embeds in at least one `C_j`"), in the setting of the head (`Alg3.HeadInst`). The
detection machinery of `cubic:detection` (`W4Cubic.cubic_targets_detect`) witnesses "outside
`𝓛₂`" by an element `c` of the group algebra annihilating the degree-≤2 tensor module
`W₂ = W4Cubic.lowShape` but not the simple subquotient. This file shows that this is exactly the
negation of `F2Tens.HeadL2` (the types in `𝓛₂` defined as composition factors):

* `comp_headL2`: a nonzero simple subquotient of a component of degree at most two (any
  Frobenius twists: they act trivially over `F_p`) has a type in `𝓛₂`: the empty component is
  the trivial module, `[(k, b)]` is `slotM (ρN k) b` (the natural module `X_k` or its dual), and
  `[(k, b), (k', b')]` is `slotM (ρN k) b ⊗ slotM (ρN k') b'` (Kronecker coordinates, `mE`);
* `headL2_of_ann`: if every element of the group algebra annihilating a tensor module `sh` of
  degree at most two on the natural modules kills the nonzero simple subquotient `W/W'` of a
  `Ĥ`-module, then `W/W'` has a type in `𝓛₂` (`F4Cubic.sq_of_ann`: `W/W'` is a composition factor
  of `sh`; `W7Cubic.shape_component`: of one of its components);
* `exists_ann_of_not_headL2`: hence a nonzero simple subquotient with a type outside `𝓛₂` is not
  killed by some element of the group algebra annihilating `W₂ = lowShape`.
-/

namespace GroupIso.F4Cubic

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.W7Cubic
  GroupIso.W19KerR GroupIso.W5Cubic
open scoped TensorProduct

/-! ### Kronecker coordinates -/

section Kron

variable {K : Type*} [CommRing K]

theorem kron_apply_fp {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (i i' : Fin a) (j j' : Fin b) :
    kron A B (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = A i i' * B j j' := by
  simp [kron, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

/-- The coordinates `Fin a ≃ Fin (a * 1)`, `i ↦ (i, 0)`. -/
def e1 (a : ℕ) : Fin a ≃ Fin (a * 1) :=
  (Equiv.prodUnique (Fin a) (Fin 1)).symm.trans finProdFinEquiv

theorem e1_apply (a : ℕ) (i : Fin a) : e1 a i = finProdFinEquiv (i, (0 : Fin 1)) := rfl

/-- The coordinates `Fin a × Fin b ≃ Fin (a * (b * 1))`, `(i, j) ↦ (i, (j, 0))`. -/
def e2 (a b : ℕ) : Fin a × Fin b ≃ Fin (a * (b * 1)) :=
  ((Equiv.refl (Fin a)).prodCongr (e1 b)).trans finProdFinEquiv

theorem e2_apply (a b : ℕ) (i : Fin a) (j : Fin b) :
    e2 a b (i, j) = finProdFinEquiv (i, finProdFinEquiv (j, (0 : Fin 1))) := rfl

theorem kron1_mulVec_e1 {a : ℕ} (A : Matrix (Fin a) (Fin a) K) (w : Fin (a * 1) → K) (i : Fin a) :
    (kron A (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ w) (e1 a i) = (A *ᵥ fun j => w (e1 a j)) i := by
  simp only [mulVec, dotProduct]
  rw [← (e1 a).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e1_apply, e1_apply, kron_apply_fp]
  simp

theorem kron2_mulVec_e2 {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (w : Fin (a * (b * 1)) → K) (i : Fin a) (j : Fin b) :
    (kron A (kron B (1 : Matrix (Fin 1) (Fin 1) K)) *ᵥ w) (e2 a b (i, j)) =
      (A * Matrix.of (fun i' j' => w (e2 a b (i', j'))) * Bᵀ) i j := by
  simp only [mulVec, dotProduct]
  rw [← (e2 a b).sum_comp, Fintype.sum_prod_type]
  simp only [e2_apply, kron_apply_fp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ => ?_
  simp only [Matrix.one_apply_eq]
  ring

end Kron

/-! ### Components of degree at most two have types in `𝓛₂` -/

section Comp

variable {y : HeadInst} [Fact y.p.Prime] {ρN : W4Cubic.NatRep y}

/-- The matrix of a slot module is the matrix of the corresponding factor. -/
theorem slot_mat_eq (ρN : W4Cubic.NatRep y) (k : ℕ) (b : Bool) (t : ℕ) (g : y.base.H) :
    (if b then dualMat (ρN k) else ρN k) g =
      factorMat y.p y.nd (fun k => ρN k g) ⟨k, b, t⟩ := by
  rw [factorMat_zmod]
  cases b
  · rfl
  · show (ρN k g⁻¹)ᵀ = ((ρN k g)⁻¹)ᵀ
    congr 1
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← map_mul, inv_mul_cancel, map_one]

variable {V : Type} [AddCommGroup V] [Module (ZMod y.p) V] {A : y.base.H → V →ₗ[ZMod y.p] V}

/-- **A nonzero simple subquotient of a component of degree at most two has a type in `𝓛₂`**
(`tensor:cubic-targets-semisimple-comparison`): transport of `HeadL2` along an isomorphism `W/W' ≅ U/U'`. -/
theorem comp_headL2 {W W' : Submodule (ZMod y.p) V} (hs : SQ A W W') (comp : Component)
    (hlen : comp.length ≤ 2) (hidx : ∀ f ∈ comp, f.idx < y.natDims.length)
    {U U' : Submodule (ZMod y.p) (Fin (compDim y.nd comp) → ZMod y.p)}
    (hU : SQ (compAct y.p y.nd (fun g k => ρN k g) comp) U U') (hne : U ≠ U')
    (hiso : SQIso A W W' (compAct y.p y.nd (fun g k => ρN k g) comp) U U') :
    F2Tens.HeadL2 y ρN A W W' := by
  match comp, hlen, hidx, U, U', hU, hne, hiso with
  | [], _, _, U, U', _, _, hiso =>
    -- the trivial module
    refine Or.inl fun g x hx => ?_
    obtain ⟨f, -, hfP, -, hfe⟩ := hiso
    refine (hfP _ (W.sub_mem (hs.invN g x hx) hx)).1 ?_
    have h := hfe g x hx
    have e : compAct y.p y.nd (fun g k => ρN k g) [] g (f x) = f x := by
      simp only [compAct, compMat, Matrix.toLin'_one, LinearMap.id_apply]
    rw [e, ← map_sub] at h
    exact h
  | [⟨k, b, t⟩], _, hidx, U, U', hU, hne, hiso =>
    -- a natural or dual module
    have hk : k < y.natDims.length := hidx _ (List.mem_singleton_self _)
    let Ψ : (Fin (compDim y.nd [⟨k, b, t⟩]) → ZMod y.p) ≃ₗ[ZMod y.p] (Fin (y.nd k) → ZMod y.p) :=
      LinearEquiv.funCongrLeft (ZMod y.p) (ZMod y.p) (e1 (y.nd k))
    have hΨ : ∀ g x, Ψ (compAct y.p y.nd (fun g k => ρN k g) [⟨k, b, t⟩] g x) =
        slotM (ρN k) b g (Ψ x) := by
      intro g x
      funext i
      rw [slotM_apply, slot_mat_eq ρN k b t g]
      exact kron1_mulVec_e1 _ x i
    have iso2 := sqIso_of_equiv Ψ hΨ U U'
    refine Or.inr (Or.inl ⟨k, hk, b, U.map Ψ.toLinearMap, U'.map Ψ.toLinearMap,
      hU.of_sqIso iso2 (Submodule.map_mono hU.le) (inv_map_equiv Ψ hΨ hU.invN)
        (inv_map_equiv Ψ hΨ hU.invP), sqIso_ne hU.le iso2 hne, sqIso_trans hU.le hiso iso2⟩)
  | [⟨k, b, t⟩, ⟨k', b', t'⟩], _, hidx, U, U', hU, hne, hiso =>
    -- a tensor product of two natural or dual modules
    have hk : k < y.natDims.length := hidx _ (List.mem_cons_self ..)
    have hk' : k' < y.natDims.length := hidx _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    let Ψ0 : (Fin (compDim y.nd [⟨k, b, t⟩, ⟨k', b', t'⟩]) → ZMod y.p) ≃ₗ[ZMod y.p]
        Matrix (Fin (y.nd k)) (Fin (y.nd k')) (ZMod y.p) :=
      (LinearEquiv.funCongrLeft (ZMod y.p) (ZMod y.p) (e2 (y.nd k) (y.nd k'))).trans
        (LinearEquiv.curry (ZMod y.p) (ZMod y.p) (Fin (y.nd k)) (Fin (y.nd k')))
    let Ψ : (Fin (compDim y.nd [⟨k, b, t⟩, ⟨k', b', t'⟩]) → ZMod y.p) ≃ₗ[ZMod y.p]
        ((Fin (y.nd k) → ZMod y.p) ⊗[ZMod y.p] (Fin (y.nd k') → ZMod y.p)) := Ψ0.trans mE.symm
    have hΨm : ∀ x, mE (Ψ x) = Matrix.of fun i j => x (e2 (y.nd k) (y.nd k') (i, j)) := by
      intro x
      show mE (mE.symm (Ψ0 x)) = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have hΨ : ∀ g x, Ψ (compAct y.p y.nd (fun g k => ρN k g) [⟨k, b, t⟩, ⟨k', b', t'⟩] g x) =
        (slotM (ρN k) b).tprod (slotM (ρN k') b') g (Ψ x) := by
      intro g x
      apply mE.injective
      rw [hΨm]
      have h2 := mE_tprod (if b then dualMat (ρN k) else ρN k)
        (if b' then dualMat (ρN k') else ρN k') g (Ψ x)
      simp only [slotM]
      rw [h2, hΨm, slot_mat_eq ρN k b t g, slot_mat_eq ρN k' b' t' g]
      ext i j
      exact kron2_mulVec_e2 _ _ x i j
    have iso2 := sqIso_of_equiv Ψ hΨ U U'
    refine Or.inr (Or.inr ⟨k, hk, k', hk', b, b', U.map Ψ.toLinearMap, U'.map Ψ.toLinearMap,
      hU.of_sqIso iso2 (Submodule.map_mono hU.le) (inv_map_equiv Ψ hΨ hU.invN)
        (inv_map_equiv Ψ hΨ hU.invP), sqIso_ne hU.le iso2 hne, sqIso_trans hU.le hiso iso2⟩)
  | _ :: _ :: _ :: _, hlen, _, _, _, _, _, _ => exact absurd hlen (by simp)

/-- **A simple module killed by the annihilator of a degree-≤2 tensor module has a type in
`𝓛₂`** (`tensor:cubic-targets-semisimple-comparison`, `cubic:low-presentation`): let `W/W'` be a nonzero simple subquotient of a
`Ĥ`-module `V` (the action `A` multiplicative, `A 1 = id`), and `sh` a tensor module of degree at
most two on the natural modules. If every element `c` of `F_p Ĥ` with
`Σ_g c_g ρ_{sh}(g) = 0` kills `W/W'`, then `W/W'` has a type in `𝓛₂` (`F2Tens.HeadL2`). -/
theorem headL2_of_ann (hρN : ∀ k, ∀ g h : y.base.H, ρN k (g * h) = ρN k g * ρN k h)
    (hρN1 : ∀ k, ρN k 1 = 1)
    (hA : ∀ g h x, A (g * h) x = A g (A h x)) (hA1 : ∀ x, A 1 x = x) (sh : TensorShape)
    (hsh : ∀ c ∈ sh, c.length ≤ 2 ∧ ∀ f ∈ c, f.idx < y.natDims.length)
    {W W' : Submodule (ZMod y.p) V} (hs : SQ A W W') (hne : W ≠ W')
    (hann : ∀ c : y.base.H →₀ ZMod y.p,
      (c.sum fun g a => a • shapeMat y.p y.nd (fun k => ρN k g) sh) = 0 →
        ∀ x ∈ W, gact A c x ∈ W') :
    F2Tens.HeadL2 y ρN A W W' := by
  have hX : ∀ g h : y.base.H, shapeMat y.p y.nd (fun k => ρN k (g * h)) sh =
      shapeMat y.p y.nd (fun k => ρN k g) sh * shapeMat y.p y.nd (fun k => ρN k h) sh := by
    intro g h
    simp only [hρN]
    exact shapeMat_mul _ _ sh
  obtain ⟨N, P, hNP, hne', hiso⟩ := sq_of_ann A hA hA1
    (fun g => shapeMat y.p y.nd (fun k => ρN k g) sh) hX hs hne hann
  -- a component of `sh`
  have hX1 : shapeMat y.p y.nd (fun k => ρN k 1) sh = 1 := by
    simp only [hρN1]
    exact shapeMat_one sh
  have hc : ∃ x ∈ N, gact (shapeAct y.p y.nd (fun g k => ρN k g) sh)
      (Finsupp.single 1 1) x ∉ P := by
    obtain ⟨x, hxN, hxP⟩ : ∃ x ∈ N, x ∉ P := by
      by_contra hc
      push Not at hc
      exact hne' (le_antisymm hc hNP.le)
    refine ⟨x, hxN, ?_⟩
    rw [gact, Finsupp.sum_single_index (by simp), one_smul, shapeAct, Matrix.toLin'_apply, hX1,
      Matrix.one_mulVec]
    exact hxP
  obtain ⟨comp, hcomp, U, U', hU, hiso', -⟩ :=
    shape_component y.p y.nd (fun g k => ρN k g) (Finsupp.single 1 1) sh N P hNP hc
  exact comp_headL2 hs comp (hsh comp hcomp).1 (hsh comp hcomp).2 hU
    (sqIso_ne hNP.le hiso' hne') (sqIso_trans hNP.le hiso hiso')

/-- **A type outside `𝓛₂` is not killed by the annihilator of `W₂`**: if the nonzero simple
subquotient `W/W'` has no type in `𝓛₂`, some element of `F_p Ĥ` annihilating
`W₂ = W4Cubic.lowShape` does not kill `W/W'`. -/
theorem exists_ann_of_not_headL2 (hρN : ∀ k, ∀ g h : y.base.H, ρN k (g * h) = ρN k g * ρN k h)
    (hρN1 : ∀ k, ρN k 1 = 1)
    (hA : ∀ g h x, A (g * h) x = A g (A h x)) (hA1 : ∀ x, A 1 x = x)
    {W W' : Submodule (ZMod y.p) V} (hs : SQ A W W') (hne : W ≠ W')
    (hL : ¬F2Tens.HeadL2 y ρN A W W') :
    ∃ c : y.base.H →₀ ZMod y.p,
      (c.sum fun g a => a • shapeMat y.p y.nd (fun k => ρN k g)
        (W4Cubic.lowShape y.natDims.length)) = 0 ∧ ∃ x ∈ W, gact A c x ∉ W' := by
  by_contra hc
  push Not at hc
  exact hL (headL2_of_ann hρN hρN1 hA hA1 _
    (fun c hc => ⟨(TensorShape.length_le_degree hc).trans (W4Cubic.lowShape_degree _),
      W4Cubic.lowShape_factors _ c hc⟩) hs hne hc)

end Comp

end GroupIso.F4Cubic
