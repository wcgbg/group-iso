import GroupIso.Classical.Alg.Cogen.W20.Glue
import GroupIso.Classical.Alg.Cogen.W18.DegOne

/-!
# Repeated components: reduction to the first component

A helper for `W17Cogen.envCoverK_fqOut_square` (`family:binary-images`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`. "In particular, adjoining a natural occurrence whose simple type already
occurs [...] adds no new algebra factor" (`family:binary-images`): more simply, if every component of
`M` acts as the first one does (all components are the same module over `F_p`, as for the
Frobenius-twisted copies of one square, whose twists act trivially on `F_p`-coordinates), then the
restriction `A_ρ → A_{ρ₀}` to the first component is an isomorphism, `D(A_ρ) = D(A_{ρ₀})`, and maps
for the first component give maps for `M` (`envCovM_of_head`).

* `envAlg_eq_actM`: every element of `A_ρ` is the image of an element of `F_p[D]`.
* `headBlk`: the first component as a block of `M`.
* `envCovM_of_head`: the reduction.

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen
  GroupIso.W11Cogen Matrix

variable {I : ReprRedInst} [Fact I.p.Prime]

/-- **Every element of `A_ρ` comes from `F_p[D]`.** -/
theorem envAlg_eq_actM (a : envAlg I) :
    ∃ x : kD I, (a : Module.End (ZMod I.p) (Fin I.D → ZMod I.p)) =
      Matrix.toLin' (actM I (W10Cogen.shRep I I.shape) x) := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    exact ⟨MonoidAlgebra.of _ _ g, by rw [actM_of]; rfl⟩
  | algebraMap r =>
    refine ⟨algebraMap (ZMod I.p) _ r, ?_⟩
    show algebraMap (ZMod I.p) (Module.End (ZMod I.p) (Fin I.D → ZMod I.p)) r = _
    rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal, Module.algebraMap_end_eq_smul_id]
    ext v i
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  | add y y' _ _ hy hy' =>
    obtain ⟨x, hx⟩ := hy
    obtain ⟨x', hx'⟩ := hy'
    exact ⟨x + x', by rw [map_add, map_add, ← hx, ← hx']⟩
  | mul y y' _ _ hy hy' =>
    obtain ⟨x, hx⟩ := hy
    obtain ⟨x', hx'⟩ := hy'
    exact ⟨x * x', by rw [map_mul, Matrix.toLin'_mul, ← hx, ← hx']; rfl⟩

/-- The split of `c :: Z` into its first component and the rest. -/
theorem shSplit_head (c : Component) (Z : TensorShape) : ShSplit I (c :: Z) [c] Z := by
  have h := shSplit_filter I (fun _ => false) Z
  simp only [List.filter_false, Bool.not_false, List.filter_true] at h
  exact shSplit_consL I c h

/-- **The first component as a block of `M`.** -/
theorem exists_headBlk (c : Component) (Z : TensorShape) (hsh : I.shape = c :: Z) :
    Nonempty (Blk I [c]) := by
  have hS : ShSplit I I.shape [c] Z := by rw [hsh]; exact shSplit_head c Z
  obtain ⟨B, hB⟩ := hS
  exact ⟨⟨B.put₁, B.get₁, B.get₁_put₁, fun g y => BiData.put₁_rep hB g y⟩⟩

/-- **Reduction to the first component** (`family:binary-images`). If `I.shape = c₀ :: Z` and every
element of `F_p[D]` acting as `0` on the first component acts as `0` on every component, then maps
for the first component (`EnvCovM` of `subInst I [c₀]`) give maps for `M`. -/
theorem envCovM_of_head (c₀ : Component) (Z : TensorShape) (hsh : I.shape = c₀ :: Z)
    (hsame : ∀ x : kD I, actM I (compRep I c₀) x = 0 → ∀ c ∈ I.shape, actM I (compRep I c) x = 0)
    (h : EnvCovM (subInst I [c₀])) : EnvCovM I := by
  obtain ⟨b⟩ := exists_headBlk (I := I) c₀ Z hsh
  -- the restriction to the first component is injective
  have hinj : ∀ a a' : envAlg I, b.resL a = b.resL a' → a = a' := by
    intro a a' ha
    obtain ⟨x, hx⟩ := envAlg_eq_actM a
    obtain ⟨x', hx'⟩ := envAlg_eq_actM a'
    have h1 : Matrix.toLin' (actM I (W10Cogen.shRep I [c₀]) x) =
        Matrix.toLin' (actM I (W10Cogen.shRep I [c₀]) x') := by
      have := congrArg Subtype.val ha
      rw [Blk.resL_val, Blk.resL_val, hx, hx', res_actM, res_actM] at this
      exact this
    have h2 : actM I (W10Cogen.shRep I [c₀]) (x - x') = 0 := by
      rw [map_sub, Matrix.toLin'.injective h1, sub_self]
    rw [act_cons] at h2
    have h3 : actM I (compRep I c₀) (x - x') = 0 := by
      ext i j
      have := congrFun (congrFun h2 (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
      simp only [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁] at this
      exact this.trans rfl
    have h4 := act_shape_zero I (x - x') I.shape (hsame _ h3)
    rw [map_sub, sub_eq_zero] at h4
    exact Subtype.ext (by rw [hx, hx', h4])
  -- so `ι = dualInc` is bijective, with an equivariant inverse
  have hsurj : ∀ w : DualA I, ∃ f, b.dualInc f = w := by
    intro w
    have := Module.Free.of_divisionRing (ZMod I.p) (envAlg (subInst I [c₀]))
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective b.resL (resL_range_top b)
    have hs' : ∀ c, b.resL (s c) = c := fun c => LinearMap.congr_fun hs c
    refine ⟨DualReg.ofDual (w.toDual ∘ₗ s), DualReg.ext fun a => ?_⟩
    rw [Blk.dualInc_apply]
    change w.toDual (s (b.resL a)) = w.toDual a
    congr 1
    exact hinj _ _ (hs' _)
  choose e he using hsurj
  have he' : ∀ f, e (b.dualInc f) = f := fun f => W18Cogen.dualInc_injective I b (he _)
  let eA : DualA I →+ DualA (subInst I [c₀]) :=
    { toFun := e
      map_zero' := W18Cogen.dualInc_injective I b (by rw [he, map_zero])
      map_add' := fun w w' => W18Cogen.dualInc_injective I b (by rw [he, map_add, he, he]) }
  have heq : ∀ g w, eA (σA I g w) = σS I [c₀] g (eA w) := by
    intro g w
    apply W18Cogen.dualInc_injective I b
    change b.dualInc (e _) = _
    rw [he, Blk.dualInc_equivariant]
    change _ = σA I g (b.dualInc (e w))
    rw [he]
  have htype : ∀ w ∈ typeImgs I (σA I),
      eA w ∈ typeImgs (subInst I [c₀]) (σA (subInst I [c₀])) := by
    rintro _ ⟨τ, hτ, X, hX, x, rfl⟩
    exact ⟨τ, hτ, eA.comp X, fun g x' => (congrArg eA (hX g x')).trans (heq g _), x, rfl⟩
  have hput : ∀ y, y ∈ fixM (subInst I [c₀]) → b.put y ∈ fixM I := by
    intro y hy g
    rw [b.rep, hy g]
  have hput' : ∀ y, b.put y ∈ fixM I → y ∈ fixM (subInst I [c₀]) := by
    intro y hy g
    have h2 := congrArg b.get ((b.rep g y).symm.trans (hy g))
    rwa [b.gp, b.gp] at h2
  obtain ⟨t, π, he₁, hk₁, ht₁⟩ := h
  refine ⟨t, fun k => b.put.comp ((π k).comp eA), fun k g w => ?_, fun w hw => ?_,
    fun k w hw => ?_⟩
  · change b.put (π k (eA (σA I g w))) - I.repM g (b.put (π k (eA w))) ∈ fixM I
    rw [heq, b.rep, ← map_sub]
    exact hput _ (he₁ k g (eA w))
  · have hk : eA w ∈ AddSubgroup.closure (typeImgs (subInst I [c₀]) (σA (subInst I [c₀]))) :=
      hk₁ _ fun k => hput' _ (hw k)
    have := W10Cogen.closure_typeImgs_map I (σS I [c₀]) (σA I) b.dualInc
      b.dualInc_equivariant hk
    rwa [show b.dualInc (eA w) = w from he w] at this
  · exact hput _ (ht₁ k _ (htype w hw))

end GroupIso.W20CogenSL
