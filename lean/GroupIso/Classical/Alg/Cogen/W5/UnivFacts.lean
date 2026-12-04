import GroupIso.Classical.Alg.Cogen.W5.UnivGood

/-!
# The odd-characteristic cogenerator: the universal model is an odd target model

`univOut_oddModelFacts` (namespace `GroupIso.Classical.W5Cogen`; `family:representation-reduction`, with the
models of `family:odd-target-models`): the answer `univOut I` has `E = I`,
`π = id`, no kernel, a representation of `D` on `I` agreeing with the listed generator matrices,
an invariant numerator and denominator, and the explicit coordinates of an odd-characteristic
target model (`ReprRedInst.ModelOK`): the summands are full matrix summands over the presented
fields with basic modules given by coordinates, the relations are fixed scalar matrices, and
`v ↦ unflat (toModel v)` is an explicit isomorphism of `I` onto the model.
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.MatrixGroup.Alg GroupIso.W4Cogen GroupIso.MatrixGroup

variable (I : ReprRedInst) [Fact I.p.Prime] (hI : I.Valid)

section Inst

variable [∀ j, Fact ((univM I).S j).field.p.Prime] [∀ j, Fact (Irreducible ((univM I).S j).field.toPoly)]

/-- **The relations of the model are the image of the denominator.** -/
theorem univ_hPR : (univPI I).map (fU I hI) = (univM I).relSub I.p := by
  rw [univPI, spanVecs, span_toAddSubgroup_eq_closure, AddMonoidHom.map_closure, ModelPres.relSub]
  congr 1
  ext A
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  change (∃ x, (∃ v ∈ denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget,
      decVec (decFp I.p) (shapeDim I.d (extZ I)) v = x) ∧ fU I hI x = A) ↔
    ∃ r ∈ (denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget).map
      (mulVecRL I.p (Alg.sumNat ((sumsL I.p I.dims (shapeT I.shape) (fieldData I)).map SumPres.size))
        (dimIL I.dims (shapeT I.shape)) (univTm I)),
      (univM I).unflat (decVec (decFp I.p) (univM I).dim r) = A
  have hdec : ∀ v, (univM I).unflat (decVec (decFp I.p) (univM I).dim
      (mulVecRL I.p (Alg.sumNat ((sumsL I.p I.dims (shapeT I.shape) (fieldData I)).map
        SumPres.size)) (dimIL I.dims (shapeT I.shape)) (univTm I) v)) =
      fU I hI (decVec (decFp I.p) (shapeDim I.d (extZ I)) v) := by
    intro v
    rw [Alg.sumNat_eq, dimIL_eq I hI]
    change _ = (univM I).unflat (decMat (decFp I.p) (univM I).dim _ (univTm I) *ᵥ _)
    rw [← decVec_mulVecRL]
    rfl
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map_of_mem hv, hdec v⟩
  · rintro ⟨_, hr, rfl⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    exact ⟨_, ⟨v, hv, rfl⟩, (hdec v).symm⟩

end Inst

theorem kindOK_of_kind (S : SumPres) (hk : S.kind = 0) {G : Type*} [Group G]
    (ρ₁ : G →* GL (Fin S.a) S.L) (ρ₂ : G →* GL (Fin S.b) S.L) : S.KindOK ρ₁ ρ₂ := by
  unfold SumPres.KindOK
  rw [hk]
  refine ⟨by omega, fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega)⟩

theorem idMatL_scalarRect (N : ℕ) :
    decMat (decFp I.p) N N (idMatL N) = scalarRect (1 : ZMod I.p) := by
  rw [idMatL_dec]
  ext x y
  simp [scalarRect, Matrix.one_apply, Fin.ext_iff]

include hI in
theorem univ_instP (j : Fin (univM I).s) : Fact ((univM I).S j).field.p.Prime :=
  ⟨(univ_basic I hI j).valid.prime⟩

include hI in
theorem univ_instIrr (j : Fin (univM I).s) : Fact (Irreducible ((univM I).S j).field.toPoly) :=
  ⟨(univ_basic I hI j).valid.irreducible⟩

include hI in
theorem univ_hNI1' (x : Fin (shapeDim I.d (extZ I)) → ZMod I.p) (hx : x ∈ univNI I)
    (j : Fin (univM I).s) : blkV (extZ I) j (extZ_idx I j) x ∈ univNj I j :=
  univ_hNI1 I hI hx j _

include hI in
theorem univ_hNI2' (j : Fin (univM I).s) (u : Fin (compDim I.d (univComp I j)) → ZMod I.p)
    (hu : u ∈ univNj I j) : placeV (extZ I) j (extZ_idx I j) u ∈ univNI I :=
  univ_hNI2 I hI j _ u hu

include hI in
/-- **The universal model is an odd-characteristic target model in explicit coordinates.** -/
theorem univOut_oddModelFacts (hp : I.p ≠ 2) : W3Cogen.OddModelFacts I (univOut I) := by
  have key : ∀ N (hN : N = shapeDim I.d (extZ I)), W3Cogen.OddModelFacts I
      ⟨⟨N, Alg.genMatsL I.p N I.dims I.gens (extShape I.dims.length (shapeT I.shape)),
        numVecsL I.p I.dims I.gens (shapeT I.shape) I.budget,
        denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget⟩,
      ⟨N, Alg.genMatsL I.p N I.dims I.gens (extShape I.dims.length (shapeT I.shape)),
        numVecsL I.p I.dims I.gens (shapeT I.shape) I.budget,
        denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget⟩, [], idMatL N, [],
      univM I, univTm I⟩ := by
    rintro N rfl
    have := univ_instP I hI
    have := univ_instIrr I hI
    have hNI : ∀ x, x ∈ I.numOf ⟨shapeDim I.d (extZ I), Alg.genMatsL I.p (shapeDim I.d (extZ I))
        I.dims I.gens (extShape I.dims.length (shapeT I.shape)),
        numVecsL I.p I.dims I.gens (shapeT I.shape) I.budget,
        denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget⟩ ↔ x ∈ univNI I := fun _ => Iff.rfl
    have hPI : ∀ x, x ∈ I.denOf ⟨shapeDim I.d (extZ I), Alg.genMatsL I.p (shapeDim I.d (extZ I))
        I.dims I.gens (extShape I.dims.length (shapeT I.shape)),
        numVecsL I.p I.dims I.gens (shapeT I.shape) I.budget,
        denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget⟩ ↔ x ∈ univPI I := fun _ => Iff.rfl
    have hgood := univPI_le_good I hI
    refine ⟨rfl, idMatL_scalarRect I _, rfl, rhoN I _ rfl, ?_, ?_, ?_, ?_, ?_⟩
    · -- the generator matrices
      intro j g hg hj
      rw [rhoN_val, rhoExt_gen I hg, extShape_eq]
      exact (genMatsL_ext I hI hj).symm
    · -- the numerator is invariant
      exact glue_inv I (extZ I) (univM I) (univM_s I) (univTb I)
        (univNj I) (univC I) (univ_facts I hI) (rhoN I _ rfl) (univ_hρ I) (univNI I)
        (univ_hNI1' I hI) (univ_hNI2' I hI)
    · -- the denominator is invariant (it is fixed)
      intro g x hx
      change ((rhoN I _ rfl g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x ∈ univPI I
      rw [(hgood hx).2.1 g]; exact hx
    · -- the denominator lies in the numerator
      exact fun x hx => (hgood hx).1
    · -- the explicit coordinates of the model
      refine ⟨fun S hS => ?_, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hS
        exact ⟨(univ_basic I hI ⟨j, hj⟩).valid, (univ_basic I hI ⟨j, hj⟩).char⟩
      refine ⟨fun j => canonRep I _ _ _ _, fun j => canonRep I _ _ _ _,
        fun j => basicOK_canonRep I (univ_basic I hI j).basic₁,
        fun j => basicOK_canonRep I (univ_basic I hI j).basic₂, fun j => ?_, fun _ => ⟨fun j =>
          univ_hkind I hI j, ?_⟩, fun h2 => absurd h2 hp, ?_, fun Fs Φ hw j => ?_⟩
      · -- the kind conditions
        exact kindOK_of_kind _ (univ_hkind I hI j) _ _
      · -- the relations are fixed scalar matrices
        rw [← univ_hPR I hI]
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hxN, hxfix, hxsc, -⟩ := hgood hx
        refine ⟨(AddSubgroup.mem_pi _).2 fun j _ => hxsc j, fun g => ?_⟩
        have := glue_equiv I (extZ I) (univM I) (univM_s I) (univTm I) (univTb I) (univ_hchar I hI)
          (univNj I) (univC I) (univ_hT I hI) (univ_facts I hI) (rhoN I _ rfl) (univ_hρ I)
          (univNI I) (univ_hNI1' I hI) g x hxN
        rw [← this]
        change fU I hI (((rhoN I _ rfl g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) = _
        rw [hxfix g]
      · -- the explicit isomorphism
        exact glue_isoVia I (extZ I) (univM I) (univM_s I) (univTm I) (univTb I) (univ_hchar I hI)
          (univ_hkind I hI) (univNj I) (univC I) (univ_hT I hI) (univ_facts I hI) (rhoN I _ rfl)
          (univ_hρ I) (univNI I) (univ_hNI1' I hI) (univ_hNI2' I hI) (univPI I)
          (fun x hx => (hgood hx).1) (univ_hPR I hI)
      · -- basic modules and square kinds
        obtain ⟨h1, h2⟩ := (univ_facts I hI j).isBasic Fs Φ hw
        refine ⟨h1, h2, fun h => absurd h (by rw [univ_hkind I hI j]; omega)⟩
  exact key _ (dimIL_eq I hI)

end GroupIso.Classical.W5Cogen
