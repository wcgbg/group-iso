import GroupIso.Classical.Alg.Cogen.W11.CrossFacts

/-!
# Products of natural modules of distinct factors: the target model

A helper for `W9Cogen.twoEnvCover_alg_sq` (`family:representation-reduction`), namespace
`GroupIso.W11Cogen`. If every component of the shape is a product `V_a ⊗ V_b` of natural or dual
modules of two distinct factors, the input module `M`, presented by `shapeOut`, is a
characteristic-two target model in explicit coordinates with `H^1(D, M) = 0`
(`twoTargetFacts_shapeOut`): the identity map is used, and `H^1` vanishes by
`family:product-cocycles` (`odd_whole_hom_external`, through the classical witness and the basic
modules of the factors).

* `crossInst`: the instance with the components of two distinct factors only (and `P = N = 0`).
* `twoTargetFacts_crossInst`: `TwoTargetFacts` depends only on `p`, the dimensions and the
  generators, so it passes between `I` and `crossInst I`.
-/

namespace GroupIso.W11Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.W5Cogen
  GroupIso.Classical.W3Cogen GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2

variable (I : ReprRedInst) [Fact I.p.Prime]

theorem isoVia_comp {G G' W W' : Type*} [Group G] [Group G'] [AddCommGroup W] [AddCommGroup W']
    {ρ : Representation ℤ G W} {N P : AddSubgroup W} {ρ' : Representation ℤ G W'}
    {N' P' : AddSubgroup W'} {f : W → W'} (h : IsoVia ρ N P ρ' N' P' f) (Φ : G' →* G) :
    IsoVia (ρ.comp Φ) N P (ρ'.comp Φ) N' P' f :=
  ⟨h.1, h.2.1, h.2.2.1, fun g => h.2.2.2.1 (Φ g), h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- A first basic module of a summand of `shapeOut` with first factor `f₁` is a basic module of the
factor of `f₁`. -/
theorem isBasicOf_basicOK₁ {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) (f₁ f₂ : Factor) (hcf : ∀ g ∈ [f₁, f₂], g.idx < I.t)
    (S : SumPres) (hS : S = shapeSumL I.p I.dims ([f₁, f₂].map toT)) [Fact S.field.p.Prime]
    [Fact (Irreducible S.field.toPoly)] (r : I.grp →* GL (Fin S.a) S.L)
    (hr : I.BasicOK S.field S.a S.src₁ S.coord₁ r) :
    IsBasicOf Fs ⟨f₁.idx, hcf f₁ (by simp)⟩ (r.comp Φ) := by
  subst hS
  rw [← canonRep_eq I hr]
  exact isBasicOf_canon₁ I hw f₁ [f₂] hcf _

/-- A second basic module of a summand of `shapeOut` with second factor `f₂` is a basic module of
the factor of `f₂`. -/
theorem isBasicOf_basicOK₂ {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) (f₁ f₂ : Factor) (hcf : ∀ g ∈ [f₁, f₂], g.idx < I.t)
    (S : SumPres) (hS : S = shapeSumL I.p I.dims ([f₁, f₂].map toT)) [Fact S.field.p.Prime]
    [Fact (Irreducible S.field.toPoly)] (r : I.grp →* GL (Fin S.b) S.L)
    (hr : I.BasicOK S.field S.b S.src₂ S.coord₂ r) :
    IsBasicOf Fs ⟨f₂.idx, hcf f₂ (by simp)⟩ (r.comp Φ) := by
  subst hS
  rw [← canonRep_eq I hr]
  exact isBasicOf_canon₂ I hw f₁ f₂ [] hcf _

/-- **The input module is a characteristic-two target model** when every component is a product of
modules of two distinct factors (`family:representation-reduction`): an answer with the facts of `shapeOut` and
its model satisfies `TwoTargetFacts`. -/
theorem twoTargetFacts_of_shapeFacts (hI : I.Valid) (hp : I.p = 2)
    (hZ : ∀ c ∈ I.shape, crossB c = true) (o : ReprRedOut) (hmod : o.model = shM I)
    (h : ShapeFacts I o) : W8Cogen.TwoTargetFacts I o := by
  obtain ⟨modI, modE, iota, pi, ker, model, toModel⟩ := o
  obtain ⟨hEI, hpi, hker, ρ, hpres, hnum, hden, hOK⟩ := h
  dsimp only at hEI hpi hker hmod
  subst hEI hker hmod
  have hid : ∀ v, I.matMap modE.dim modE.dim pi v = v := by
    intro v
    simp [ReprRedInst.matMap, hpi, scalarRect_one]
  have hinvN : IsInv (matRepZ ρ) (I.numOf modE) := by
    rw [hnum]; exact fun _ _ _ => AddSubgroup.mem_top _
  have hinvP : IsInv (matRepZ ρ) (I.denOf modE) := by
    rw [hden]; intro g x hx; rw [AddSubgroup.mem_bot.1 hx, map_zero]; exact zero_mem _
  -- the target model for every classical witness, and `H^1 = 0`
  have hwit : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      H1QuotZero ((matRepZ ρ).comp Φ) (I.numOf modE) (I.denOf modE) ∧
      ∃ Mo : BinaryTargetModel Fs, Mo.Valid ∧ IsoAdd ((matRepZ ρ).comp Φ)
        (I.numOf modE) (I.denOf modE) Mo.rep Mo.num Mo.den := by
    intro Fs Φ hw
    obtain ⟨hfld, hM⟩ := hOK
    have hP : ∀ j : Fin (shM I).s, Fact ((shM I).S j).field.p.Prime := shape_instP I hI
    have hIrr : ∀ j : Fin (shM I).s, Fact (Irreducible ((shM I).S j).field.toPoly) :=
      shape_instIrr I hI
    obtain ⟨ρ₁, ρ₂, hB₁, hB₂, -, -, -, hiso, hbas⟩ := @hM hP hIrr
    have hk := shape_hkind I
    have hiso' := isoVia_comp hiso Φ
    have hT := isoAdd_twoSided_of_isoVia (shM I) hk (shM_relSub I) _ _ _
      (fun j => (ρ₁ j).comp Φ) (fun j => (ρ₂ j).comp Φ) _ hiso'
    have : ∀ j, Fintype ((shM I).S j).L := fun j => @Fintype.ofFinite _ (finite_K _)
    have : ∀ j, CharP ((shM I).S j).L I.p := fun j => charP_K _ (shape_hchar I j)
    refine ⟨?_, binOfTwoSided Fs (fun j => ((shM I).S j).L) _ _ (fun j => (ρ₁ j).comp Φ)
      (fun j => (ρ₂ j).comp Φ) (fun j => (hbas Fs Φ hw j).1) (fun j => (hbas Fs Φ hw j).2.1),
      isoAdd_binOfTwoSided Fs _ _ _ _ _ _ _ _ _ _ hT⟩
    -- `H^1` of the direct sum of the products of distinct factors
    refine h1QuotZero_of_isoAdd hT (fun g x hx => hinvN (Φ g) x hx) (fun g x hx => by
      rw [AddSubgroup.mem_bot.1 hx, map_zero]; exact zero_mem _) ?_
    refine h1Zero_twoSided_of_forall _ _ fun j => ?_
    have hj := shM_idx I j
    obtain ⟨f₁, f₂, hc, hne⟩ := (crossB_iff _).1 (hZ _ (List.getElem_mem hj))
    have hcf : ∀ g ∈ [f₁, f₂], g.idx < I.t := hc ▸ hI.factors _ (List.getElem_mem hj)
    have hS : (shM I).S j = shapeSumL I.p I.dims ([f₁, f₂].map toT) := by rw [shM_S, hc]
    have hY := isBasicOf_basicOK₁ I hw f₁ f₂ hcf _ hS (ρ₁ j) (hB₁ j)
    have hX := isBasicOf_basicOK₂ I hw f₁ f₂ hcf _ hS (ρ₂ j) (hB₂ j)
    have hne' : (⟨f₂.idx, hcf f₂ (by simp)⟩ : Fin I.t) ≠ ⟨f₁.idx, hcf f₁ (by simp)⟩ :=
      fun h => hne (congrArg Fin.val h).symm
    have h := odd_whole_hom_external Fs hw.1 hne' ((ρ₁ j).comp Φ)
      ((dualHom _).comp ((ρ₂ j).comp Φ)) hY (P6Ext.isBasicOf_dual hX)
    rwa [W3Cogen.dualHom_comp_dualHom] at h
  refine ⟨rfl, hpi, rfl, ρ, ρ, hpres, hpres, hinvN, hinvP, hinvN, hinvP, ?_, ?_,
    ⟨fun x hx => ?_, fun x hx => ?_, fun g x hx => ?_⟩, ?_,
    ⟨fun Fs Φ hw => ⟨fun h2 => absurd hp h2, fun _ => (hwit Fs Φ hw).2⟩, hOK⟩,
    fun e he => absurd he List.not_mem_nil, fun y _ hy => ⟨fun e => e.elim0, ?_⟩,
    fun _ _ e => e.elim0⟩
  · rw [hden]; exact bot_le
  · rw [hden]; exact bot_le
  · rw [hid]; exact hx
  · rw [hid]; exact hx
  · rw [hid, hid, sub_self]; exact zero_mem _
  · obtain ⟨Fs, Φ, hw⟩ := hI.classical
    exact h1QuotZero_of_comp_surj Φ hw.2.2.1 (hwit Fs Φ hw).1
  · simpa [hid] using hy

/-- **The input module is a characteristic-two target model** when every component is a product of
modules of two distinct factors (`family:representation-reduction`). -/
theorem twoTargetFacts_shapeOut (hI : I.Valid) (hp : I.p = 2)
    (hZ : ∀ c ∈ I.shape, crossB c = true) : W8Cogen.TwoTargetFacts I (shapeOut I) :=
  twoTargetFacts_of_shapeFacts I hI hp hZ _ rfl (shapeOut_facts I hI)

/-- The instance with the components of two distinct factors only, and `P = N = 0`. -/
def crossInst : ReprRedInst := { I with shape := I.shape.filter crossB, P := [], N := [] }

end GroupIso.W11Cogen
