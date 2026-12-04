import GroupIso.Classical.Alg.Cogen.W11.SemiEnv

/-!
# The semisimple shapes: the characteristic-two target model

A helper for `W9Cogen.twoEnvCover_alg_sq` (`family:representation-reduction`), namespace
`GroupIso.W11Cogen`. For a semisimple shape (every component has at most one factor or is a
product of modules of two distinct factors) and at least two factors, the answer
`shapeOut (crossInst I)` (the two-factor part `M₂` of `M` as a target model in explicit
coordinates) is a characteristic-two target model with `H^1 = 0` (`twoTargetFacts_semisimple`),
and `D(A_ρ)` maps to it with a kernel spanned by images of the trivial line, the natural modules
and their duals (`envCover_semisimple`).
-/

namespace GroupIso.W11Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.W5Cogen
  GroupIso.Classical.W3Cogen GroupIso.Classical.W4OddR GroupIso.W9Cogen GroupIso.W10Cogen
  GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2

variable (I : ReprRedInst) [Fact I.p.Prime]

instance crossInst_fact : Fact (crossInst I).p.Prime := ‹Fact I.p.Prime›

theorem degree_le_two_of {Z : TensorShape} (h : ∀ c ∈ Z, c.length ≤ 2) : Z.degree ≤ 2 := by
  unfold TensorShape.degree
  have : ∀ l : List ℕ, (∀ a ∈ l, a ≤ 2) → l.foldr max 0 ≤ 2 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons]
      exact max_le (hl a (by simp)) (ih fun b hb => hl b (by simp [hb]))
  refine this _ fun a ha => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
  exact h c hc

omit [Fact I.p.Prime] in
theorem crossInst_valid (hI : I.Valid) : (crossInst I).Valid where
  prime := hI.prime
  gens_wf := hI.gens_wf
  classical := hI.classical
  factors c hc := hI.factors c (List.mem_of_mem_filter hc)
  degree := degree_le_two_of fun c hc => by
    obtain ⟨f₁, f₂, rfl, -⟩ := (crossB_iff c).1 (List.of_mem_filter hc)
    simp
  vecs_wf v hv := by simp [crossInst] at hv
  P_le_N := le_refl _
  inv := by
    intro _
    have h0 : (crossInst I).Nsp = ⊥ := by
      rw [ReprRedInst.Nsp, show (crossInst I).N = [] from rfl, W5Cogen.spanVecs_nil,
        Submodule.bot_toAddSubgroup]
    have h0' : (crossInst I).Psp = ⊥ := by
      rw [ReprRedInst.Psp, show (crossInst I).P = [] from rfl, W5Cogen.spanVecs_nil,
        Submodule.bot_toAddSubgroup]
    refine ⟨?_, ?_⟩
    · rw [h0]; intro g x hx; rw [AddSubgroup.mem_bot.1 hx, map_zero]; exact zero_mem _
    · rw [h0']; intro g x hx; rw [AddSubgroup.mem_bot.1 hx, map_zero]; exact zero_mem _
  budget := hI.budget

/-- **The two-factor part is a characteristic-two target model** (`family:representation-reduction`). -/
theorem twoTargetFacts_semisimple (hI : I.Valid) (hp : I.p = 2) :
    W8Cogen.TwoTargetFacts I (shapeOut (crossInst I)) :=
  twoTargetFacts_shapeOut (crossInst I) (crossInst_valid I hI) hp
    fun _ hc => List.of_mem_filter hc

/-- **Maps from `D(A_ρ)` to the two-factor part** (`family:representation-reduction`): for a
semisimple shape with at least two factors, `D(A_ρ)` maps to `shapeOut (crossInst I)` compatibly
with `D`, with a common kernel spanned by images of the trivial line, the natural modules and their
duals. -/
theorem envCover_semisimple (hI : I.Valid) (hZ : SemiShape I.shape) (ht : 2 ≤ I.t) :
    EnvCover I (shapeOut (crossInst I)) := by
  have hI₂ := crossInst_valid I hI
  set Z₂ := I.shape.filter crossB with hZ₂
  -- the answer has the module `M₂` with the generator matrices, numerator `M₂`, denominator `0`
  suffices key : ∀ o : ReprRedOut, o.modI = ⟨shapeDim I.d Z₂,
      Alg.genMatsL I.p (shapeDim I.d Z₂) I.dims I.gens (shapeT Z₂), idMatL (shapeDim I.d Z₂), []⟩ →
      EnvCover I o by
    refine key _ ?_
    change (⟨shDimL (crossInst I).dims (shapeT (crossInst I).shape),
      Alg.genMatsL (crossInst I).p (shDimL (crossInst I).dims (shapeT (crossInst I).shape))
        (crossInst I).dims (crossInst I).gens (shapeT (crossInst I).shape),
      idMatL (shDimL (crossInst I).dims (shapeT (crossInst I).shape)), []⟩ : QuotPres) = _
    rw [shDimL_eq (crossInst I) hI₂]
    rfl
  rintro ⟨modI, modE, iota, pi, ker, model, toModel⟩ hmod
  dsimp only at hmod
  subst hmod
  -- `M = M₂ ⊕ M_lin`, `M^{dim M}` semisimple, and a section of `M^{dim M} → D(A_ρ)`
  obtain ⟨B, hB⟩ := shSplit_filter I crossB I.shape
  have hss : IsSemisimpleAdd (W9Cogen.piRep I.repM I.D) ⊤ :=
    ss_of_sumSimple (sumSimple_piRep _ (repM_sumSimple I hI hZ ht) I.D)
  obtain ⟨s, hsl, hseq⟩ := exists_section I hss
  have hlin : ∀ c ∈ I.shape.filter (fun c => !crossB c), c.length ≤ 1 ∧ ∀ f ∈ c, f.idx < I.t := by
    intro c hc
    have hc' := List.mem_filter.1 hc
    refine ⟨(hZ c hc'.1).resolve_right fun h => by simp [h] at hc', hI.factors c hc'.1⟩
  have hnum : ∀ v, v ∈ I.numOf ⟨shapeDim I.d Z₂, Alg.genMatsL I.p (shapeDim I.d Z₂) I.dims I.gens
      (shapeT Z₂), idMatL (shapeDim I.d Z₂), []⟩ := by
    intro v
    rw [ReprRedInst.numOf]
    change v ∈ (spanVecs (decFp I.p) _ (idMatL _)).toAddSubgroup
    rw [spanVecs_idMatL]
    exact AddSubgroup.mem_top v
  refine ⟨I.D, fun b => B.get₁.comp ((Pi.evalAddMonoidHom
    (fun _ : Fin I.D => Fin I.D → ZMod I.p) b).comp s), fun k w => hnum _, ?_, ?_⟩
  · -- compatibility with the listed generators
    intro k j hj g hg w
    have e1 : s (σA I g w) k = I.repM g (s w k) := by rw [hseq]; rfl
    have e2 := (hB g (s w k)).1
    change B.get₁ (s (σA I g w) k) - _ ∈ _
    rw [e1]
    change B.get₁ (W10Cogen.mrep I (W10Cogen.shRep I I.shape) g (s w k)) - _ ∈ _
    rw [e2, W10Cogen.mrep_apply]
    have e3 : decMat (decFp I.p) (shapeDim I.d Z₂) (shapeDim I.d Z₂)
        ((Alg.genMatsL I.p (shapeDim I.d Z₂) I.dims I.gens (shapeT Z₂)).getD j []) =
        (crossInst I).genMat j :=
      Alg.decMat_genMatsL (crossInst I) hI₂ hj
    have e6 : W10Cogen.shRep I Z₂ g = (crossInst I).genMat j :=
      Matrix.toLin'.injective (LinearMap.ext fun x => Alg.repM_gen (crossInst I) hg x)
    change W10Cogen.shRep I Z₂ g *ᵥ B.get₁ (s w k) -
      decMat (decFp I.p) (shapeDim I.d Z₂) (shapeDim I.d Z₂)
        ((Alg.genMatsL I.p (shapeDim I.d Z₂) I.dims I.gens (shapeT Z₂)).getD j []) *ᵥ
          B.get₁ (s w k) ∈ _
    rw [e3, ← e6, sub_self]
    exact zero_mem _
  · -- the common kernel
    intro w hw
    rw [← hsl w, lam_apply]
    refine sum_mem fun b _ => ?_
    have h0 : B.get₁ (s w b) = 0 := by
      have := hw b
      rw [ReprRedInst.denOf] at this
      change B.get₁ (s w b) ∈ (spanVecs (decFp I.p) _ []).toAddSubgroup at this
      rw [W5Cogen.spanVecs_nil] at this
      exact this
    have hput : s w b = B.put₂ (B.get₂ (s w b)) := by
      conv_lhs => rw [← B.put_get (s w b)]
      rw [h0, map_zero, zero_add]
    have hmem : s w b ∈ AddSubgroup.closure (typeImgs I I.repM) := by
      rw [hput]
      exact closure_typeImgs_map I _ I.repM B.put₂ (fun g x => (BiData.put₂_rep hB g x).symm)
        (shape_lin_span I _ hlin _)
    exact closure_typeImgs_map I I.repM (σA I) (liftB I b) (liftB_equivariant I b) hmem

end GroupIso.W11Cogen
