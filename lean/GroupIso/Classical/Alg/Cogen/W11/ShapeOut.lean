import GroupIso.Classical.Alg.Cogen.W5.OddAlg
import GroupIso.Classical.Alg.Cogen.W10.LinSpan

/-!
# The input module as a target model in explicit coordinates

A helper for `W9Cogen.twoEnvCover_alg_sq` (`family:representation-reduction`: products of
nontrivial simple modules of independent factors are used with their identity maps), namespace
`GroupIso.W11Cogen`. For an instance of `family:representation-reduction`, the input module `M`
(with numerator `M` and denominator `0`) is presented as a model with one kind-`0` summand
`Mat(a × b, F_p)` per component of the shape (`W5Cogen.shapeSumL`) and no relations, and the
block-diagonal `toModel` reads the coordinates of each component (`shapeOut`). This is the part of
the odd-characteristic universal model (`W5Cogen.univOut`) that consists of the components of `M`;
the proofs follow `Classical/Alg/Cogen/W5/UnivRows.lean` and `UnivFacts.lean` without the chain
components, and they do not depend on the characteristic.

* `shDimL`, `shModelL`, `shToModelL`, `shModIL`, `shapeOut`: the answer, on lists.
* `shapeOut_facts`: `E = I`, `π = id`, no kernel, a representation of `D` agreeing with the listed
  generator matrices, the whole module as numerator, zero denominator, and the explicit
  coordinates (`ReprRedInst.ModelOK`) in every characteristic (the clause for odd `p` included).
-/

namespace GroupIso.W11Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.W5Cogen
  GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2

/-! ### Lists -/

section Lists

variable (p : ℕ) (dims : List ℕ) (gens : List (List FMat)) (sh : List (List (ℕ × Bool × ℕ)))

/-- The dimension of the tensor module. -/
def shDimL : ℕ := colOffL dims sh sh.length

/-- The model: one kind-`0` summand per component, no relations. -/
def shModelL : ModelPres := ⟨sh.map (shapeSumL p dims), []⟩

/-- The matrix `toModel`: the identity blocks placed at the coordinates of their components. -/
def shToModelL : FMat :=
  (List.range sh.length).flatMap fun j => placeRowsL (colOffL dims sh j) (shapeTL dims (sh.getD j []))

/-- The module: the whole tensor module, with the generator matrices. -/
def shModIL : QuotPres :=
  ⟨shDimL dims sh, Alg.genMatsL p (shDimL dims sh) dims gens sh, idMatL (shDimL dims sh), []⟩

end Lists

/-- **The input module as an answer**: `I = E = M` (numerator `M`, denominator `0`), `π = id`, no
kernel, the model with one summand per component and the block-diagonal `toModel`. -/
def shapeOut (I : ReprRedInst) : ReprRedOut :=
  ⟨shModIL I.p I.dims I.gens (shapeT I.shape), shModIL I.p I.dims I.gens (shapeT I.shape), [],
    idMatL (shDimL I.dims (shapeT I.shape)), [], shModelL I.p I.dims (shapeT I.shape),
    shToModelL I.dims (shapeT I.shape)⟩

/-! ### Decoding -/

section Facts

variable (I : ReprRedInst) [Fact I.p.Prime] (hI : I.Valid)

omit [Fact I.p.Prime] in
include hI in
theorem shColOffL_eq (j : ℕ) : colOffL I.dims (shapeT I.shape) j = compOff I.d I.shape j := by
  rw [colOffL, Alg.sumNat_eq, compOff, shapeT, ← List.map_take, List.map_map]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  exact compDimL_toT I c (length_le_two I hI (List.mem_of_mem_take hc))

omit [Fact I.p.Prime] in
include hI in
theorem shDimL_eq : shDimL I.dims (shapeT I.shape) = I.D := by
  rw [shDimL, shColOffL_eq I hI, shapeT, List.length_map, compOff_length]

/-- The model of `shapeOut`. -/
abbrev shM : ModelPres := shModelL I.p I.dims (shapeT I.shape)

omit [Fact I.p.Prime] in
theorem shM_s : (shM I).s = I.shape.length := by
  change ((shapeT I.shape).map _).length = _
  simp [shapeT]

omit [Fact I.p.Prime] in
theorem shM_idx (j : Fin (shM I).s) : (j : ℕ) < I.shape.length := (shM_s I) ▸ j.2

omit [Fact I.p.Prime] in
theorem shM_S (j : Fin (shM I).s) :
    (shM I).S j = shapeSumL I.p I.dims ((I.shape[(j : ℕ)]'(shM_idx I j)).map toT) := by
  change ((shapeT I.shape).map _)[(j : ℕ)] = _
  simp [shapeT]

/-- The block of `toModel` of the summand `j`. -/
abbrev shTb (j : Fin (shM I).s) : FMat := shapeTL I.dims ((shapeT I.shape).getD j [])

omit [Fact I.p.Prime] in
theorem shTb_eq (j : Fin (shM I).s) :
    shTb I j = shapeTL I.dims ((I.shape[(j : ℕ)]'(shM_idx I j)).map toT) := by
  rw [shTb, List.getD_eq_getElem _ _ (by simpa [shapeT] using shM_idx I j)]
  simp [shapeT]

omit [Fact I.p.Prime] in
theorem length_shTb (j : ℕ) :
    (shapeTL I.dims ((shapeT I.shape).getD j [])).length =
      (shapeSumL I.p I.dims ((shapeT I.shape).getD j [])).size :=
  length_shapeTL I.p I.dims _

omit [Fact I.p.Prime] in
theorem shM_off (j : Fin (shM I).s) : (shM I).off j =
    ((List.range j).map fun k => (shapeTL I.dims ((shapeT I.shape).getD k [])).length).sum := by
  rw [ModelPres.off]
  change ((((shapeT I.shape).map (shapeSumL I.p I.dims)).take j).map SumPres.size).sum = _
  rw [sum_take_map_eq _ SumPres.size ⟨⟨0, []⟩, 0, 0, none, [], none, [], 0, []⟩ j (by
    have := j.2; change _ < ((shapeT I.shape).map _).length at this; omega)]
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  have hk' : k < (shapeT I.shape).length := by
    have := j.2; change _ < ((shapeT I.shape).map _).length at this; simp at hk this; omega
  rw [length_shTb, List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map,
    List.getD_eq_getElem _ _ hk']

omit [Fact I.p.Prime] in
include hI in
theorem shToModelL_row (j : Fin (shM I).s) (r : ℕ) (hr : r < ((shM I).S j).size) :
    (shToModelL I.dims (shapeT I.shape)).getD ((shM I).off j + r) [] =
      placeL (compOff I.d I.shape j) ((shTb I j).getD r []) := by
  have hjs : (j : ℕ) < (shapeT I.shape).length := by simpa [shapeT] using shM_idx I j
  have hS : (shM I).S j = shapeSumL I.p I.dims ((shapeT I.shape).getD j []) := by
    change ((shapeT I.shape).map _)[(j : ℕ)] = _
    rw [List.getElem_map, List.getD_eq_getElem _ _ hjs]
  have hr' : r < (shTb I j).length := by rw [shTb, length_shTb, ← hS]; exact hr
  rw [shM_off, shToModelL]
  have := getD_flatMap_range (fun k => placeRowsL (colOffL I.dims (shapeT I.shape) k)
    (shapeTL I.dims ((shapeT I.shape).getD k []))) [] _ j r hjs
    (by simp only [placeRowsL, List.length_map]; exact hr')
  simp only [placeRowsL, List.length_map] at this ⊢
  rw [this, List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hr'),
    List.getElem_map, shColOffL_eq I hI, List.getD_eq_getElem _ _ hr']

omit [Fact I.p.Prime] in
include hI in
/-- **The block structure of `toModel`**. -/
theorem shape_hT (v : Fin (shapeDim I.d I.shape) → ZMod I.p) (j : Fin (shM I).s) :
    (shM I).unflat (decMat (decFp I.p) (shM I).dim (shapeDim I.d I.shape)
        (shToModelL I.dims (shapeT I.shape)) *ᵥ v) j =
      psiS I ((shM I).S j) _ (shTb I j) (blkV I.shape j (shM_idx I j) v) := by
  have hjZ := shM_idx I j
  refine SumPres.unflat_congr _ _ _ _ _ fun r hr => ?_
  have hrow := shToModelL_row I hI j r hr
  have hdim := W3Cogen.off_add_size_le (shM I) j
  rw [vget_decMat_mulVec _ _ _ _ (by omega), Nat.zero_add, vget_decMat_mulVec _ _ _ _ hr, hrow]
  have hle : compOff I.d I.shape j + compDim I.d I.shape[(j : ℕ)] ≤ shapeDim I.d I.shape := by
    rw [← compOff_succ _ _ hjZ, ← compOff_length]; exact compOff_mono _ (by omega)
  have hrl : ((shTb I j).getD r []).length ≤ compDim I.d I.shape[(j : ℕ)] := by
    by_cases hr' : r < (shTb I j).length
    · have hmem : (shTb I j).getD r [] ∈ shTb I j := by
        rw [List.getD_eq_getElem _ _ hr']; exact List.getElem_mem hr'
      rw [shTb_eq] at hmem ⊢
      rw [← compDimL_toT I _ (length_le_two I hI (List.getElem_mem hjZ))]
      rcases List.mem_append.1 hmem with h | h
      · obtain ⟨k, -, hk⟩ := List.mem_map.1 h; rw [← hk]; simp
      · rw [List.eq_of_mem_replicate h]; simp
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hr')]; simp
  rw [sum_placeL _ _ _ hle _ hrl]
  rfl

/-- The action of `g` on the component `j`. -/
noncomputable def shC (j : Fin (shM I).s) (g : I.grp) :
    Matrix (Fin (compDim I.d (I.shape[(j : ℕ)]'(shM_idx I j))))
      (Fin (compDim I.d (I.shape[(j : ℕ)]'(shM_idx I j)))) (ZMod I.p) :=
  compMat I.p I.d (fun i => ((I.natGL i g : GL _ _) : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)))
    (I.shape[(j : ℕ)]'(shM_idx I j))

/-- The action of `D` on `M`, as invertible matrices. -/
noncomputable def shRho : I.grp →* GL (Fin (shapeDim I.d I.shape)) (ZMod I.p) :=
  (W10Cogen.shRep I I.shape).toHomUnits

theorem shRho_val (g : I.grp) :
    ((shRho I g : GL _ _) : Matrix _ _ (ZMod I.p)) = W10Cogen.shRep I I.shape g := rfl

theorem shape_hρ (g : I.grp) (v : Fin (shapeDim I.d I.shape) → ZMod I.p) (j : Fin (shM I).s) :
    blkV I.shape j (shM_idx I j) (((shRho I g : GL _ _) :
      Matrix (Fin (shapeDim I.d I.shape)) (Fin (shapeDim I.d I.shape)) (ZMod I.p)) *ᵥ v) =
      shC I j g *ᵥ blkV I.shape j (shM_idx I j) v := by
  rw [shRho_val]
  exact blkV_shapeMat _ _ _ _ _ v

include hI in
theorem shape_basic (j : Fin (shM I).s) : SumBasic I ((shM I).S j) := by
  rw [shM_S]
  exact shapeSum_basic I hI (List.getElem_mem _)

include hI in
theorem shape_facts [∀ j, Fact ((shM I).S j).field.p.Prime]
    [∀ j, Fact (Irreducible ((shM I).S j).field.toPoly)] (j : Fin (shM I).s) :
    SumFacts I ((shM I).S j) _ (shTb I j) ⊤ (shC I j) := by
  have hj := shM_idx I j
  refine shapeSum_facts I hI (List.getElem_mem hj) _ (shM_S I j) _ rfl _ (shTb_eq I j) _ ?_
  intro g w A hw x y
  exact compMat_mulVec I g _ (length_le_two I hI (List.getElem_mem hj)) A w hw x y

include hI in
theorem shape_instP (j : Fin (shM I).s) : Fact ((shM I).S j).field.p.Prime :=
  ⟨(shape_basic I hI j).valid.prime⟩

include hI in
theorem shape_instIrr (j : Fin (shM I).s) : Fact (Irreducible ((shM I).S j).field.toPoly) :=
  ⟨(shape_basic I hI j).valid.irreducible⟩

omit [Fact I.p.Prime] in
theorem shape_hkind (j : Fin (shM I).s) : ((shM I).S j).kind = 0 := by
  rw [shM_S]; rfl

omit [Fact I.p.Prime] in
theorem shape_hchar (j : Fin (shM I).s) : ((shM I).S j).field.p = I.p := by
  rw [shM_S]; rfl

omit [Fact I.p.Prime] in
theorem shM_relSub : (shM I).relSub I.p = ⊥ := by
  rw [ModelPres.relSub]
  refine (AddSubgroup.closure_eq_bot_iff).2 ?_
  rintro _ ⟨r, hr, -⟩
  exact absurd hr List.not_mem_nil

theorem decVec_idMatL_row (n : ℕ) (k i : Fin n) :
    decVec (decFp I.p) n ((idMatL n).getD k []) i = if k = i then 1 else 0 := by
  have hk : (k : ℕ) < n := k.2
  have hi : (i : ℕ) < n := i.2
  simp only [decVec, idMatL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    List.getElem?_range hi, Option.map_some, Option.getD_some, Fin.ext_iff]
  split_ifs <;> simp [decFp]

theorem spanVecs_idMatL (n : ℕ) : spanVecs (decFp I.p) n (idMatL n) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = ∑ k : Fin n, v k • decVec (decFp I.p) n ((idMatL n).getD k []) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, decVec_idMatL_row, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hv]
  refine sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  rw [List.getD_eq_getElem _ _ (by simp [idMatL])]
  exact List.getElem_mem _

end Facts

/-! ### The facts -/

/-- **What `shapeOut` provides**: `E = I`, `π` the identity matrix, an empty kernel presentation, a
representation of `D` agreeing with the listed generator matrices, numerator everything and
denominator zero, and the explicit coordinates of a target model (`ReprRedInst.ModelOK`). -/
def ShapeFacts (I : ReprRedInst) [Fact I.p.Prime] (o : ReprRedOut) : Prop :=
  o.modE = o.modI ∧ decMat (decFp I.p) o.modE.dim o.modI.dim o.pi = scalarRect 1 ∧ o.ker = [] ∧
  ∃ ρ : I.grp →* GL (Fin o.modE.dim) (ZMod I.p), I.PresRep o.modE ρ ∧
    I.numOf o.modE = ⊤ ∧ I.denOf o.modE = ⊥ ∧ I.ModelOK o ρ

theorem shapeOut_facts (I : ReprRedInst) [Fact I.p.Prime] (hI : I.Valid) :
    ShapeFacts I (shapeOut I) := by
  have key : ∀ N (hN : N = shapeDim I.d I.shape), ShapeFacts I
      ⟨⟨N, Alg.genMatsL I.p N I.dims I.gens (shapeT I.shape), idMatL N, []⟩,
        ⟨N, Alg.genMatsL I.p N I.dims I.gens (shapeT I.shape), idMatL N, []⟩, [], idMatL N, [],
        shM I, shToModelL I.dims (shapeT I.shape)⟩ := by
    rintro N rfl
    have := shape_instP I hI
    have := shape_instIrr I hI
    have hnum : I.numOf ⟨shapeDim I.d I.shape, Alg.genMatsL I.p (shapeDim I.d I.shape) I.dims
        I.gens (shapeT I.shape), idMatL (shapeDim I.d I.shape), []⟩ = ⊤ := by
      rw [ReprRedInst.numOf]
      change (spanVecs (decFp I.p) _ (idMatL _)).toAddSubgroup = ⊤
      rw [spanVecs_idMatL]
      rfl
    have hden : I.denOf ⟨shapeDim I.d I.shape, Alg.genMatsL I.p (shapeDim I.d I.shape) I.dims
        I.gens (shapeT I.shape), idMatL (shapeDim I.d I.shape), []⟩ = ⊥ := by
      rw [ReprRedInst.denOf]
      change (spanVecs (decFp I.p) _ []).toAddSubgroup = ⊥
      rw [W5Cogen.spanVecs_nil]
      rfl
    have hNI1 : ∀ x ∈ (⊤ : AddSubgroup (Fin (shapeDim I.d I.shape) → ZMod I.p)), ∀ j : Fin (shM I).s,
        blkV I.shape j (shM_idx I j) x ∈ (⊤ : AddSubgroup _) := fun _ _ _ => AddSubgroup.mem_top _
    have hNI2 : ∀ j : Fin (shM I).s, ∀ u ∈ (⊤ : AddSubgroup (Fin (compDim I.d (I.shape[(j : ℕ)]'(shM_idx I j)))
        → ZMod I.p)), placeV I.shape j (shM_idx I j) u ∈ (⊤ : AddSubgroup _) :=
      fun _ _ _ => AddSubgroup.mem_top _
    refine ⟨rfl, idMatL_scalarRect I _, rfl, shRho I, ?_, hnum, hden, ?_⟩
    · -- the generator matrices
      intro j g hg hj
      rw [shRho_val]
      change W10Cogen.shRep I I.shape g = decMat (decFp I.p) I.D I.D
        ((Alg.genMatsL I.p I.D I.dims I.gens (shapeT I.shape)).getD j [])
      rw [Alg.decMat_genMatsL I hI hj]
      exact Matrix.toLin'.injective (LinearMap.ext fun x => Alg.repM_gen I hg x)
    · -- the explicit coordinates of the model
      refine ⟨fun S hS => ?_, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hS
        exact ⟨(shape_basic I hI ⟨j, hj⟩).valid, (shape_basic I hI ⟨j, hj⟩).char⟩
      refine ⟨fun j => canonRep I _ _ _ _, fun j => canonRep I _ _ _ _,
        fun j => basicOK_canonRep I (shape_basic I hI j).basic₁,
        fun j => basicOK_canonRep I (shape_basic I hI j).basic₂,
        fun j => kindOK_of_kind _ (shape_hkind I j) _ _, fun _ => ⟨fun j => shape_hkind I j, ?_⟩,
        fun _ => ?_, ?_, fun Fs Φ hw j => ?_⟩
      · rw [shM_relSub]; exact bot_le
      · rw [shM_relSub]; exact bot_le
      · -- the explicit isomorphism
        rw [hnum, hden]
        exact glue_isoVia I I.shape (shM I) (shM_s I) (shToModelL I.dims (shapeT I.shape))
          (shTb I) (shape_hchar I) (shape_hkind I) (fun _ => ⊤) (shC I) (shape_hT I hI)
          (shape_facts I hI) (shRho I) (shape_hρ I) ⊤ hNI1 hNI2 ⊥ bot_le
          (by rw [AddSubgroup.map_bot, shM_relSub])
      · -- basic modules and square kinds
        obtain ⟨h1, h2⟩ := (shape_facts I hI j).isBasic Fs Φ hw
        exact ⟨h1, h2, fun h => absurd h (by rw [shape_hkind I j]; omega)⟩
  exact key _ (shDimL_eq I hI)

end GroupIso.W11Cogen
