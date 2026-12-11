import GroupIso.Deg2.R2.ConvDropDef
import GroupIso.Deg2.R2.ConvSubstMain

/-!
# The conversion: deleting unused converted factors, the relation to the old call

`rewrite:step-flag`, `transport:charge-conversion-dimension-it-removes`. For a call `f` and flags `del` marking only active factor modules
that occur in no tensor summand (`DropHyp`), the dropped instance `dropInst f del`
(`Deg2/R2/ConvDropDef.lean`) is the old instance with the kept modules renumbered:

* `newIdx_spec`, `omD_newIdx`, `newIdx_omD`: the renumbering `newIdx` and the old index `omD` of
  a new module are inverse on the kept modules; `fac_kept`: every factor of the tensor shape is a
  kept module;
* `drop_shapeRel`, `dropInst_D`, `srcS_id`: the new shape is the old one with every factor
  renumbered (`ShapeRel` of `Deg2/Alg3/Compress.lean`, all summands kept), the tensor modules have
  the same dimension, and the coordinate `k` of the new tensor module is the coordinate `k` of
  the old one;
* `drop_repOK`, `drop_projHyp`: the representations of the kept modules (`compHom` with the
  identity selections) are representations of the new instance, and the identity selection of
  coordinates is equivariant: `ProjHyp` of `Deg2/Alg3/Proj.lean`.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg Matrix

/-- **The hypotheses of the drop step**: `f` satisfies the invariants, and the flagged modules are
active factors occurring in no tensor summand. -/
structure DropHyp (R : RootPar) (f : CallSt) (del : List Bool) : Prop where
  pre : Pre f R
  del : ∀ i < nmod f, del.getD i false = true → kindOf f i = 0 ∧ usedB f i = false

/-- The old index of the new module `j`. -/
abbrev omD (f : CallSt) (del : List Bool) (j : ℕ) : ℕ := (keepIdx f del).getD j 0

variable {R : RootPar} {f : CallSt} {del : List Bool}

/-! ### The renumbering -/

theorem keepIdx_split {i : ℕ} (hi : i < nmod f) (hd : del.getD i false = false) :
    keepIdx f del = (List.range i).filter (fun k => !del.getD k false) ++
      i :: ((List.range (nmod f - i - 1)).map (fun k => i + 1 + k)).filter
        (fun k => !del.getD k false) := by
  obtain ⟨k, hk⟩ : ∃ k, nmod f = i + 1 + k := ⟨nmod f - i - 1, by omega⟩
  unfold keepIdx
  rw [hk, show i + 1 + k - i - 1 = k by omega, List.range_add, List.range_succ, List.filter_append,
    List.filter_append]
  have hd' : del[i]?.getD false = false := by rwa [List.getD_eq_getElem?_getD] at hd
  simp [hd']

theorem newIdx_spec {i : ℕ} (hi : i < nmod f) (hd : del.getD i false = false) :
    newIdx del i < (keepIdx f del).length ∧ omD f del (newIdx del i) = i := by
  rw [omD, keepIdx_split hi hd]
  refine ⟨by simp [newIdx], ?_⟩
  unfold newIdx
  rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
  rfl

theorem omD_mem {j : ℕ} (hj : j < (keepIdx f del).length) :
    omD f del j < nmod f ∧ del.getD (omD f del j) false = false := by
  have h := List.getElem_mem hj
  rw [← List.getD_eq_getElem _ 0 hj] at h
  exact mem_keepIdx.1 h

theorem omD_newIdx {i : ℕ} (hi : i < nmod f) (hd : del.getD i false = false) :
    omD f del (newIdx del i) = i := (newIdx_spec hi hd).2

theorem newIdx_omD {j : ℕ} (hj : j < (keepIdx f del).length) : newIdx del (omD f del j) = j := by
  obtain ⟨h1, h2⟩ := omD_mem hj
  exact keepIdx_inj (newIdx_spec h1 h2).1 hj (newIdx_spec h1 h2).2

theorem keepIdx_length_le : (keepIdx f del).length ≤ nmod f := by
  unfold keepIdx
  exact (List.length_filter_le _ _).trans (by simp)

theorem usedB_iff {g : CallSt} {i : ℕ} : usedB g i = true ↔ ∃ c ∈ g.1.shape, ∃ x ∈ c, x.idx = i := by
  unfold usedB
  simp only [List.any_eq_true, List.mem_map, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨c, hc, x, hx, rfl⟩
  · rintro ⟨c, hc, x, hx, rfl⟩
    exact ⟨_, ⟨c, hc, rfl⟩, x.idx, List.mem_map_of_mem hx, rfl⟩

/-- Every factor of the tensor shape is a kept module. -/
theorem fac_kept (hD : DropHyp R f del) {c : Component} (hc : c ∈ f.1.shape) {x : Factor}
    (hx : x ∈ c) : x.idx < nmod f ∧ del.getD x.idx false = false := by
  have h1 : x.idx < nmod f := hD.pre.valid.factors c hc x hx
  refine ⟨h1, ?_⟩
  by_contra h
  have h2 := (hD.del x.idx h1 (by simpa using h)).2
  rw [usedB_iff.2 ⟨c, hc, x, hx, rfl⟩] at h2
  exact absurd h2 (by simp)

theorem newIdx_fac_lt (hD : DropHyp R f del) {c : Component} (hc : c ∈ f.1.shape) {x : Factor}
    (hx : x ∈ c) : newIdx del x.idx < (keepIdx f del).length :=
  (newIdx_spec (fac_kept hD hc hx).1 (fac_kept hD hc hx).2).1

/-- The auxiliary modules are kept. -/
theorem aux_kept (hD : DropHyp R f del) {i : ℕ} (hi : i < nmod f) (hk : kindOf f i = 1) :
    del.getD i false = false := by
  by_contra h
  have := (hD.del i hi (by simpa using h)).1
  omega

/-! ### Dimensions and the tensor shape -/

theorem dropInst_dims_length : (dropInst f del).dims.length = (keepIdx f del).length := by
  simp [dropInst, projInst, dropDims]

theorem dropD_lt {j : ℕ} (hj : j < (keepIdx f del).length) :
    (dropInst f del).d j = f.1.d (omD f del j) := by
  show (dropDims f del).getD j 0 = f.1.dims.getD _ 0
  unfold dropDims
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, ← List.getD_eq_getElem _ 0 hj]

theorem dropD_ge {j : ℕ} (hj : (keepIdx f del).length ≤ j) : (dropInst f del).d j = 0 := by
  show (dropDims f del).getD j 0 = 0
  unfold dropDims
  rw [List.getD_eq_default _ _ (by simpa using hj)]

theorem dropD_le (j : ℕ) : (dropInst f del).d j ≤ f.1.d (omD f del j) := by
  by_cases hj : j < (keepIdx f del).length
  · exact (dropD_lt hj).le
  · rw [dropD_ge (by omega)]; exact Nat.zero_le _

theorem dropShape_cons (c : Component) (Z : TensorShape) :
    dropShape del (c :: Z) = c.map (dropFac del) :: dropShape del Z := rfl

theorem drop_compRel (hD : DropHyp R f del) {c : Component} (hc : c ∈ f.1.shape) :
    CompRel (omD f del) (c.map (dropFac del)) c := by
  unfold CompRel
  rw [List.forall₂_map_left_iff]
  refine List.forall₂_same.2 fun x hx => ?_
  obtain ⟨h1, h2⟩ := fac_kept hD hc hx
  exact ⟨(omD_newIdx h1 h2).symm, rfl, rfl⟩

/-- **The new shape is the old one, renumbered.** -/
theorem drop_shapeRel (hD : DropHyp R f del) :
    ShapeRel (omD f del) (dropShape del f.1.shape) f.1.shape (f.1.shape.map fun _ => true) := by
  have key : ∀ Z : TensorShape, (∀ c ∈ Z, c ∈ f.1.shape) →
      ShapeRel (omD f del) (dropShape del Z) Z (Z.map fun _ => true) := by
    intro Z
    induction Z with
    | nil => intro _; exact ShapeRel.nil
    | cons c Z ih =>
      intro hZ
      rw [dropShape_cons, List.map_cons]
      exact ShapeRel.keep (drop_compRel hD (hZ c (List.mem_cons_self ..)))
        (ih fun c' hc' => hZ c' (List.mem_cons_of_mem _ hc'))
  exact key _ fun c hc => hc

theorem drop_d_fac (hD : DropHyp R f del) {c : Component} (hc : c ∈ f.1.shape) :
    ∀ x ∈ c.map (dropFac del), (dropInst f del).d x.idx = f.1.d (omD f del x.idx) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact dropD_lt (newIdx_fac_lt hD hc hy)

theorem drop_compDim (hD : DropHyp R f del) {c : Component} (hc : c ∈ f.1.shape) :
    compDim (dropInst f del).d (c.map (dropFac del)) = compDim f.1.d c := by
  rw [compDim_rel (d := f.1.d) (drop_compRel hD hc)]
  unfold compDim
  congr 1
  exact List.map_congr_left (drop_d_fac hD hc)

/-- **The tensor modules have the same dimension.** -/
theorem dropInst_D (hD : DropHyp R f del) : (dropInst f del).D = f.1.D := by
  show shapeDim (dropInst f del).d (dropShape del f.1.shape) = shapeDim f.1.d f.1.shape
  unfold shapeDim dropShape
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun c hc => drop_compDim hD hc

/-- The identity selection of the coordinates of a component. -/
theorem srcC_id {d d' om : ℕ → ℕ} {c' c : Component} (h : CompRel om c' c)
    (hd : ∀ x ∈ c', d' x.idx = d (om x.idx)) {k : ℕ} (hk : k < compDim d' c') :
    srcC d d' (fun _ a => a) c' c k = k := by
  induction h generalizing k with
  | nil => simp [compDim] at hk; subst hk; rfl
  | @cons f' f c' c hf hc ih =>
    have hcd : compDim d c = compDim d' c' := by
      rw [compDim_rel hc]
      unfold compDim
      congr 1
      exact List.map_congr_left fun x hx => (hd x (List.mem_cons_of_mem _ hx)).symm
    rw [compDim_cons] at hk
    have hB' : 0 < compDim d' c' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk; simp at hk
    simp only [srcC]
    rw [ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (Nat.mod_lt k hB'), hcd]
    exact Nat.div_add_mod' k _

/-- The identity selection of the coordinates of a tensor module, all summands kept. -/
theorem srcS_id {d d' om : ℕ → ℕ} {Z' Z : TensorShape} {ks : List Bool} (h : ShapeRel om Z' Z ks)
    (hks : ∀ b ∈ ks, b = true) (hd : ∀ c ∈ Z', ∀ x ∈ c, d' x.idx = d (om x.idx)) {k : ℕ}
    (hk : k < shapeDim d' Z') : srcS d d' (fun _ a => a) Z' Z ks k = k := by
  induction h generalizing k with
  | nil => simp [shapeDim] at hk
  | @keep c' c Z' Z ks hc _ ih =>
    have hcd : compDim d c = compDim d' c' := by
      rw [compDim_rel hc]
      unfold compDim
      congr 1
      exact List.map_congr_left fun x hx => (hd c' (List.mem_cons_self ..) x hx).symm
    simp only [srcS]
    split_ifs with h1
    · exact srcC_id hc (hd c' (List.mem_cons_self ..)) h1
    · simp only [shapeDim, List.map_cons, List.sum_cons] at hk
      rw [ih (fun b hb => hks b (List.mem_cons_of_mem _ hb))
        (fun c hc => hd c (List.mem_cons_of_mem _ hc)) (by unfold shapeDim; omega), hcd]
      omega
  | drop _ _ => exact absurd (hks false (List.mem_cons_self ..)) (by simp)

/-! ### The representations -/

/-- The identity selections. -/
abbrev dSel : ℕ → ℕ → ℕ := fun _ a => a

theorem drop_selLt : SelLt f.1.d (dropInst f del).d (omD f del) dSel :=
  fun j _ ha => lt_of_lt_of_le ha (dropD_le j)

theorem drop_selInj : SelInj (dropInst f del).d dSel := fun _ _ _ _ _ h => h

theorem drop_rowStable {K : Type*} [CommRing K] {G : Type*} [Group G]
    (ρ : (i : ℕ) → G →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) K) :
    RowStable f.1.d (dropInst f del).d (omD f del) dSel ρ := by
  intro j g a ha l hl _
  by_cases hj : j < (keepIdx f del).length
  · exact ⟨l, by rw [dropD_lt hj]; exact hl, rfl⟩
  · rw [dropD_ge (by omega)] at ha
    omega

theorem decMat_compF_id {p n m : ℕ} (hmn : m ≤ n) (A : FMat) :
    compF (decMat (decFp p) n n A) m (fun a => a) = decMat (decFp p) m m A := by
  ext a b
  simp only [compF, Matrix.of_apply, mv,
    dite_eq_left (And.intro (lt_of_lt_of_le a.2 hmn) (lt_of_lt_of_le b.2 hmn))]
  rfl

theorem dropReps_getD {j s : ℕ} (hs : s < f.1.reps.length) (hj : j < (keepIdx f del).length) :
    ((dropReps f del).getD s []).getD j [] = (f.1.reps.getD s []).getD (omD f del j) [] := by
  have e1 : (dropReps f del).getD s [] =
      (keepIdx f del).map fun i => (f.1.reps.getD s []).getD i [] := by
    unfold dropReps
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hs), List.getElem_map,
      List.getD_eq_getElem _ _ hs]
  rw [e1, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hj]

/-- The representations of the kept modules. -/
noncomputable abbrev dropRep {K : Type*} [CommRing K]
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) K) :
    (j : ℕ) → f.1.H →* Matrix (Fin ((dropInst f del).d j)) (Fin ((dropInst f del).d j)) K :=
  compHom drop_selLt drop_selInj ρ (drop_rowStable ρ)

/-- **The representations of the kept modules are representations of the new instance.** -/
theorem drop_repOK (hD : DropHyp R f del)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) : (dropInst f del).RepOK (decFp R.p) (dropRep ρ) := by
  intro j hj s hs σ hσ
  have hj' : j < (keepIdx f del).length := by rwa [dropInst_dims_length] at hj
  have hom := omD_mem hj'
  have h1 := hρ (omD f del j) hom.1 s hs σ hσ
  have hs' : s < f.1.reps.length := by rw [hD.pre.valid.reps_len]; exact hs
  have hs'' : s < (dropReps f del).length := by rw [dropReps, List.length_map]; exact hs'
  show compF (ρ (omD f del j) _) ((dropInst f del).d j) (dSel j) = _
  refine (congrArg (fun M => compF M ((dropInst f del).d j) (dSel j)) h1).trans ?_
  show compF ((f.1.reps.map fun r => decMat (decFp R.p) (f.1.d (omD f del j))
      (f.1.d (omD f del j)) (r.getD (omD f del j) [])).getD s 1) _ _ =
    ((dropReps f del).map fun r => decMat (decFp R.p) ((dropInst f del).d j)
      ((dropInst f del).d j) (r.getD j [])).getD s 1
  rw [getD_map_of_lt _ hs' 1 [], getD_map_of_lt _ hs'' 1 [], dropReps_getD hs' hj']
  exact decMat_compF_id (dropD_le j) _

theorem x_length (hD : DropHyp R f del) : f.1.x.length = f.1.D := by
  have h := hD.pre.valid.vecs_wf f.1.x (by simp)
  exact h.1

theorem drop_srcL (hD : DropHyp R f del) :
    List.range f.1.x.length = (List.range (dropInst f del).D).map fun k => k := by
  rw [List.map_id', x_length hD, dropInst_D hD]

/-- **The identity selection of coordinates is a projection** in the sense of `ProjHyp`. -/
theorem drop_projHyp (hD : DropHyp R f del) :
    ProjHyp f.1 R.p R.r (dropDims f del) (dropReps f del) (dropShape del f.1.shape)
      (List.range f.1.x.length) := by
  have : Fact R.p.Prime := ⟨hD.pre.prime⟩
  have hv := hD.pre.valid
  have hfp : f.1.field.p = R.p := by rw [hD.pre.field]; rfl
  have hdeg : f.1.field.deg = 1 := by rw [hD.pre.field]; rfl
  have hDD := dropInst_D hD
  refine ⟨?_, fun s hs => ?_, ?_, fun r hr => ?_, fun c hc x hx => ?_, ?_, ?_, fun ρ hρ => ?_⟩
  · show (List.range f.1.x.length).length = (dropInst f del).D
    rw [List.length_range, x_length hD, hDD]
  · rw [List.mem_range, x_length hD] at hs; exact hs
  · show (f.1.reps.map _).length = _
    rw [List.length_map]; exact hv.reps_len
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hrl, hrw⟩ := hv.reps_wf row hrow
    refine ⟨by simp [dropDims], fun j hj => ?_⟩
    have hj' : j < (keepIdx f del).length := by simpa [dropDims] using hj
    have hom := omD_mem hj'
    have hA := hrw (omD f del j) hom.1
    rw [hfp, hdeg] at hA
    have e1 : ((keepIdx f del).map fun i => row.getD i []).getD j [] = row.getD (omD f del j) [] := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
        ← List.getD_eq_getElem _ 0 hj']
    rw [e1]
    have e2 : (dropDims f del).getD j 0 = f.1.d (omD f del j) := dropD_lt hj'
    rw [e2]
    exact hA
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [show (dropDims f del).length = (keepIdx f del).length by simp [dropDims]]
    exact newIdx_fac_lt hD hc0 hy
  · rw [degree_le_iff]
    intro c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    rw [List.length_map]
    exact (degree_le_iff _ _).1 hv.degree _ hc0
  · have hb := hv.budget
    rw [hfp, hdeg, one_mul] at hb
    refine le_trans (Nat.pow_le_pow_right hD.pre.prime.pos ?_) hb
    unfold dropDims keepIdx
    have hsub : ((List.range (nmod f)).filter fun i => !del.getD i false).Sublist
        (List.range (nmod f)) := List.filter_sublist
    refine (hsub.map _).sum_le_sum (fun _ _ => Nat.zero_le _) |>.trans (le_of_eq ?_)
    unfold nmod
    refine congrArg List.sum (List.ext_getElem (by simp) fun n h1 h2 => ?_)
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2
  · refine ⟨dropRep ρ, drop_repOK hD hρ, fun h z _ => ?_⟩
    have hs := drop_shapeRel hD
    have hks : ∀ b ∈ f.1.shape.map (fun _ => true), b = true := by simp
    have hd' : ∀ c ∈ dropShape del f.1.shape, ∀ x ∈ c,
        (dropInst f del).d x.idx = f.1.d (omD f del x.idx) := by
      intro c hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      exact drop_d_fac hD hc0
    show prL (shapeDim f.1.d f.1.shape) (shapeDim (dropInst f del).d (dropShape del f.1.shape))
        (List.range f.1.x.length)
        ((shapeMat f.1.field.p f.1.d (fun i => ρ i h) f.1.shape).mulVec z) =
      (shapeMat f.1.field.p (dropInst f del).d (fun j => dropRep ρ j h)
        (dropShape del f.1.shape)).mulVec (prL (shapeDim f.1.d f.1.shape)
          (shapeDim (dropInst f del).d (dropShape del f.1.shape)) (List.range f.1.x.length) z)
    have hsrc : List.range f.1.x.length =
        (List.range (shapeDim (dropInst f del).d (dropShape del f.1.shape))).map fun k => k :=
      drop_srcL hD
    have hDD' : shapeDim (dropInst f del).d (dropShape del f.1.shape) = shapeDim f.1.d f.1.shape :=
      hDD
    rw [hsrc, hfp]
    refine prL_mulVec (fun k => k) (fun k hk => lt_of_lt_of_eq hk hDD')
      (fun k _ k' _ he => he) _ _ (fun k hk k' hk' => ?_) z
      (fun k _ l hl _ => ⟨l, lt_of_lt_of_eq hl hDD'.symm, rfl⟩)
    rw [mv_shapeMat_srcS drop_selLt (facComp_compHom drop_selLt drop_selInj ρ (drop_rowStable ρ) h)
      hs hk hk', srcS_id hs hks hd' hk, srcS_id hs hks hd' hk']

end GroupIso.Deg2.W3Convert
