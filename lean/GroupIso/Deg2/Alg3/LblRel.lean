import GroupIso.Deg2.Alg3.LblMods

/-!
# The plan of a label projection: the shapes and the source coordinates

`transport:selected-coordinates-splitting-parameter`, `rewrite:step-evaluate`. For a call `f`, a position `i` and labels `S`, the computed plan
of `Deg2/Alg3/Lbl.lean` relates the new shape to the old one (`recRel_plan`, hence `ShapeRel`),
with the new dimensions `dN`, the old modules `omN` and the selections `selN`; and the computed
source coordinates are `srcS` (`srcList_eq`). The hypotheses `PlanOK` hold for every call
satisfying the invariants (`planOK_of_pre`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

/-! ### The list data of a call -/

section Data

variable (f : CallSt)

theorem facT_eq (c t : ℕ) : facT (lblData f) c t = FpA.toT (facOf f c t) := by
  simp only [facT, lblData, FpA.shapeT, facOf]
  rw [show ([] : List (ℕ × Bool × ℕ)) = List.map FpA.toT [] from rfl, List.getD_map,
    show ((0, false, 0) : ℕ × Bool × ℕ) = FpA.toT ⟨0, false, 0⟩ from rfl, List.getD_map]

theorem lenT_eq (c : ℕ) : lenT (lblData f) c = compLen f c := by
  simp only [lenT, lblData, FpA.shapeT, compLen]
  rw [show ([] : List (ℕ × Bool × ℕ)) = List.map FpA.toT [] from rfl, List.getD_map,
    List.length_map]

theorem posT_eq (c t : ℕ) : posT (lblData f) c t = posOf f c t := rfl
theorem dimT_eq (μ : ℕ) : dimT (lblData f) μ = f.1.d μ := rfl
theorem kindT_eq (μ : ℕ) : kindT (lblData f) μ = kindOf f μ := rfl
theorem blocksT_eq (μ : ℕ) : blocksT (lblData f) μ = blocksOf f μ := rfl
theorem nmodT_eq : nmodT (lblData f) = nmod f := rfl
theorem lenShape_eq : (lblData f).1.length = f.1.shape.length := by simp [lblData, FpA.shapeT]

end Data

/-! ### The objects of the plan -/

section Objects

variable (f : CallSt) (i : ℕ) (S : List (ℕ × ℕ))

/-- The dimensions of the new modules. -/
def dN (j : ℕ) : ℕ := (newDims (lblData f) i S).getD j 0

/-- The old module of a new module. -/
def omN (j : ℕ) : ℕ := ((mods (lblData f) i S).getD j (0, false)).1

/-- The selection of a new module. -/
def selN (j a : ℕ) : ℕ := (selCo (lblData f) S ((mods (lblData f) i S).getD j (0, false))).getD a 0

/-- A factor from its tuple form. -/
def ofT (y : ℕ × Bool × ℕ) : Factor := ⟨y.1, y.2.1, y.2.2⟩

/-- The new shape. -/
def newShape : TensorShape := (newShapeT (lblData f) i S).map (List.map ofT)

/-- The flags of the kept summands. -/
def ksN : List Bool := (List.range f.1.shape.length).map (keepC (lblData f) i S)

/-- The record of the old summand `c` for the source walk. -/
def recN (cap c : ℕ) : WRec :=
  (keepC (lblData f) i S c, oldDimC (lblData f) i S cap c, newDimC (lblData f) i S cap c,
    srcCF (lblData f) i S cap c)

/-- The new component of the old summand `c`. -/
def newComp (c : ℕ) : Component :=
  (List.range (compLen f c)).map fun t =>
    ⟨newIdx (lblData f) i S ((facOf f c t).idx, isRestr (lblData f) i c t), (facOf f c t).dual,
      (facOf f c t).twist⟩

/-- The factor data of the old summand `c`. -/
def ysN (c : ℕ) : List (ℕ × List ℕ × ℕ) := (List.range (compLen f c)).map (facD (lblData f) i S c)

end Objects

/-- **The hypotheses on a call for its label projections**: factors name modules, the blocks of
an auxiliary module are positive and sum to its dimension, and the positions of the factors of a
summand are distinct. -/
structure PlanOK (f : CallSt) : Prop where
  fac : ∀ c < f.1.shape.length, ∀ t < compLen f c, (facOf f c t).idx < nmod f
  aux : ∀ μ < nmod f, kindOf f μ = 1 → (blocksOf f μ).sum = f.1.d μ ∧ ∀ s ∈ blocksOf f μ, 0 < s
  pos : ∀ c < f.1.shape.length, ∀ t < compLen f c, ∀ t' < compLen f c,
    posOf f c t = posOf f c t' → t = t'

section Plan

variable {f : CallSt} {i : ℕ} {S : List (ℕ × ℕ)}

theorem shape_eq_map_range : f.1.shape = (List.range f.1.shape.length).map fun c => f.1.shape.getD c [] := by
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ h1]

theorem comp_eq_map_range (c : ℕ) :
    f.1.shape.getD c [] = (List.range (compLen f c)).map fun t => facOf f c t := by
  refine List.ext_getElem (by simp [compLen]) fun n h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, facOf]
  rw [List.getD_eq_getElem _ _ h1]

/-- The key of a factor of a kept summand is a module of the child. -/
theorem key_mem (hp : PlanOK f) {c t : ℕ} (hc : c < f.1.shape.length)
    (hk : keepC (lblData f) i S c = true) (ht : t < compLen f c) :
    ((facOf f c t).idx, isRestr (lblData f) i c t) ∈ mods (lblData f) i S := by
  refine mem_mods.2 ⟨by rw [nmodT_eq]; exact hp.fac c hc t ht, ?_⟩
  simp only [usedK, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range]
  refine ⟨c, ?_, t, by rw [lenT_eq]; exact ht, by rw [facT_eq]; rfl, rfl⟩
  simp only [keptL, List.mem_filter, List.mem_range]
  exact ⟨by rw [lenShape_eq]; exact hc, hk⟩

theorem omN_newIdx (hp : PlanOK f) {c t : ℕ} (hc : c < f.1.shape.length)
    (hk : keepC (lblData f) i S c = true) (ht : t < compLen f c) :
    omN f i S (newIdx (lblData f) i S ((facOf f c t).idx, isRestr (lblData f) i c t)) =
      (facOf f c t).idx := by
  rw [omN, newIdx_getD (key_mem hp hc hk ht)]

/-- The new component of a kept summand is related to the old one. -/
theorem compRel_newComp (hp : PlanOK f) {c : ℕ} (hc : c < f.1.shape.length)
    (hk : keepC (lblData f) i S c = true) :
    CompRel (omN f i S) (newComp f i S c) (f.1.shape.getD c []) := by
  rw [comp_eq_map_range c, newComp]
  refine List.forall₂_iff_get.2 ⟨by simp, fun t h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  simp only [List.length_map, List.length_range] at h1
  exact ⟨(omN_newIdx hp hc hk h1).symm, rfl, rfl⟩

theorem isRestr_unique (hp : PlanOK f) {c t t' : ℕ} (hc : c < f.1.shape.length)
    (ht : t < compLen f c) (ht' : t' < compLen f c) (h : isRestr (lblData f) i c t = true)
    (h' : isRestr (lblData f) i c t' = true) : t = t' := by
  simp only [isRestr, Bool.and_eq_true, beq_iff_eq, posT_eq] at h h'
  exact hp.pos c hc t ht t' ht' (h.1.trans h'.1.symm)

theorem auxAt_of_restr (hp : PlanOK f) {c t : ℕ} (hc : c < f.1.shape.length)
    (ht : t < compLen f c) (h : isRestr (lblData f) i c t = true) :
    auxAt (lblData f) i c = some (facOf f c t).idx := by
  unfold auxAt
  have hex : ∃ t' ∈ List.range (lenT (lblData f) c), isRestr (lblData f) i c t' = true :=
    ⟨t, by rw [List.mem_range, lenT_eq]; exact ht, h⟩
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
  have h1 := List.find?_some ht'
  have h2 := List.mem_of_find?_eq_some ht'
  rw [List.mem_range, lenT_eq] at h2
  rw [ht', Option.map_some, isRestr_unique hp hc h2 ht h1 h, facT_eq]
  rfl

theorem keepC_dims {c : ℕ} (hk : keepC (lblData f) i S c = true) {t : ℕ} (ht : t < compLen f c) :
    0 < f.1.d (facOf f c t).idx := by
  simp only [keepC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
  have := hk.1 (FpA.toT (facOf f c t)) (by
    rw [lblData, FpA.shapeT, show ([] : List (ℕ × Bool × ℕ)) = List.map FpA.toT [] from rfl,
      List.getD_map]
    exact List.mem_map.2 ⟨_, getD_mem_of_lt ht _, rfl⟩)
  exact this

theorem keepC_restr (hp : PlanOK f) {c : ℕ} (hc : c < f.1.shape.length)
    (hk : keepC (lblData f) i S c = true) {t : ℕ} (ht : t < compLen f c)
    (h : isRestr (lblData f) i c t = true) : selBl (lblData f) S (facOf f c t).idx ≠ [] := by
  simp only [keepC, Bool.and_eq_true] at hk
  rw [auxAt_of_restr hp hc ht h, Option.elim_some] at hk
  simpa using hk.2

theorem kind_of_isRestr {c t : ℕ} (h : isRestr (lblData f) i c t = true) :
    kindOf f (facOf f c t).idx = 1 := by
  simp only [isRestr, Bool.and_eq_true, beq_iff_eq] at h
  rw [facT_eq] at h
  exact h.2

/-- The factor data of a kept summand are positive and in range. -/
theorem dataOK_ysN (hp : PlanOK f) {c : ℕ} (hc : c < f.1.shape.length)
    (hk : keepC (lblData f) i S c = true) : DataOK (ysN f i S c) := by
  intro y hy
  simp only [ysN, List.mem_map, List.mem_range] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  have hidx := hp.fac c hc t ht
  have hd := keepC_dims hk ht
  have hsum : ((facT (lblData f) c t).1, isRestr (lblData f) i c t).2 = true →
      (blocksT (lblData f) ((facT (lblData f) c t).1, isRestr (lblData f) i c t).1).sum =
        dimT (lblData f) ((facT (lblData f) c t).1, isRestr (lblData f) i c t).1 := by
    intro hr
    rw [facT_eq]
    exact (hp.aux _ hidx (kind_of_isRestr hr)).1
  refine ⟨?_, by simp only [facD, dimT_eq, facT_eq]; exact hd, fun a ha => ?_⟩
  · simp only [facD]
    cases hr : isRestr (lblData f) i c t
    · simp only [selCo, Bool.false_eq_true, ite_false, List.length_range, dimT_eq, facT_eq]
      exact hd
    · have hne := keepC_restr hp hc hk ht hr
      obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil _ hne
      have hpos := (hp.aux _ hidx (kind_of_isRestr hr)).2
      have hαb := (selBl_sub hα).1
      have hb : 0 < (blocksT (lblData f) (facOf f c t).idx).getD α 0 :=
        hpos _ (getD_mem_of_lt hαb 0)
      refine List.length_pos_of_mem (a := blkStart (lblData f) (facOf f c t).idx α) ?_
      rw [facT_eq]
      simp only [FpA.toT]
      exact mem_selCo_restr.2 ⟨α, hα, le_rfl, by omega⟩
  · simp only [facD] at ha ⊢
    exact selCo_lt hsum (getD_mem_of_lt ha 0)

theorem dN_newIdx {key : ℕ × Bool} (hm : key ∈ mods (lblData f) i S) :
    dN f i S (newIdx (lblData f) i S key) = (selCo (lblData f) S key).length := by
  have hlt := newIdx_lt hm
  rw [dN, newDims, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt),
    List.getElem_map, ← List.getD_eq_getElem _ (0, false) hlt, newIdx_getD hm]

theorem selN_newIdx {key : ℕ × Bool} (hm : key ∈ mods (lblData f) i S) (a : ℕ) :
    selN f i S (newIdx (lblData f) i S key) a = (selCo (lblData f) S key).getD a 0 := by
  rw [selN, newIdx_getD hm]

theorem forall2_new (hp : PlanOK f) {c : ℕ} (hc : c < f.1.shape.length)
    (hk : keepC (lblData f) i S c = true) :
    List.Forall₂ (fun f' y => y.1 = dN f i S f'.idx ∧ ∀ a, y.2.1.getD a 0 = selN f i S f'.idx a)
      (newComp f i S c) (ysN f i S c) := by
  refine List.forall₂_iff_get.2 ⟨by simp [newComp, ysN], fun t h1 h2 => ?_⟩
  simp only [newComp, List.length_map, List.length_range] at h1
  simp only [List.get_eq_getElem, newComp, ysN, List.getElem_map, List.getElem_range, facD,
    facT_eq]
  have hm := key_mem hp hc hk h1 (S := S)
  exact ⟨(dN_newIdx hm).symm, fun a => (selN_newIdx hm a).symm⟩

theorem forall2_old (c : ℕ) :
    List.Forall₂ (fun g y => y.2.2 = f.1.d g.idx) (f.1.shape.getD c []) (ysN f i S c) := by
  rw [comp_eq_map_range c]
  refine List.forall₂_iff_get.2 ⟨by simp [ysN], fun t h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, ysN, List.getElem_map, List.getElem_range, facD, facT_eq]
  rfl

theorem compDim_eq_pdo {d : ℕ → ℕ} {c : Component} {ys : List (ℕ × List ℕ × ℕ)}
    (h : List.Forall₂ (fun g y => y.2.2 = d g.idx) c ys) : compDim d c = pdo ys := by
  induction h with
  | nil => rfl
  | cons hy _ ih => rw [compDim_cons, ih, ← hy]; simp [pdo]

theorem pdn_le_pdo {ys : List (ℕ × List ℕ × ℕ)} (h : ∀ y ∈ ys, y.1 ≤ y.2.2) : pdn ys ≤ pdo ys := by
  induction ys with
  | nil => simp [pdn, pdo]
  | cons y ys ih =>
    simp only [pdn, pdo, List.map_cons, List.prod_cons] at ih ⊢
    exact Nat.mul_le_mul (h y (List.mem_cons_self ..))
      (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem ysN_le (hp : PlanOK f) {c : ℕ} (hc : c < f.1.shape.length) :
    ∀ y ∈ ysN f i S c, y.1 ≤ y.2.2 := by
  intro y hy
  simp only [ysN, List.mem_map, List.mem_range] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  simp only [facD]
  refine selCo_length_le fun hr => ?_
  rw [facT_eq]
  exact (hp.aux _ (hp.fac c hc t ht) (kind_of_isRestr hr)).1

theorem newShape_eq : newShape f i S =
    ((List.range f.1.shape.length).filter (keepC (lblData f) i S)).map (newComp f i S) := by
  rw [newShape, newShapeT, keptL, lenShape_eq, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, newComp, List.map_map, lenT_eq]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, ofT, facT_eq]
  rfl

/-- **The records of the plan describe the shapes.** -/
theorem recRel_plan (hp : PlanOK f) {cap : ℕ} (hcap1 : 1 ≤ cap)
    (hcap : ∀ c < f.1.shape.length, compDim f.1.d (f.1.shape.getD c []) ≤ cap) :
    RecRel f.1.d (dN f i S) (omN f i S) (selN f i S)
      ((List.range f.1.shape.length).map (recN f i S cap)) (newShape f i S) f.1.shape
      (ksN f i S) := by
  rw [newShape_eq]
  have key := recRel_range (d := f.1.d) (d' := dN f i S) (om := omN f i S) (sel := selN f i S)
    f.1.shape.length (keepC (lblData f) i S) (newComp f i S) (fun c => f.1.shape.getD c [])
    (recN f i S cap)
  rw [← shape_eq_map_range] at key
  refine key (fun c hc hk => ?_) (fun c hc hk => ?_)
  · obtain ⟨hs1, hs2, hs3⟩ := srcC_eq_srcCL (compRel_newComp hp hc hk) (forall2_new hp hc hk)
      (forall2_old c)
    have hpo := hcap c hc
    rw [hs3] at hpo
    have hpn := (pdn_le_pdo (ysN_le hp hc)).trans hpo
    have hdata := dataOK_ysN hp hc hk
    refine ⟨compRel_newComp hp hc hk, hk, ?_, ?_, fun k hk' => ?_⟩
    · show oldDimC (lblData f) i S cap c = _
      rw [oldDimC, lenT_eq, capFold_eq' cap (fun y => y.2.2) _ 1 (by omega), one_mul, hs3]
      exact min_eq_left hpo
    · show newDimC (lblData f) i S cap c = _
      rw [newDimC, lenT_eq, capFold_eq' cap (fun y => y.1) _ 1 (by omega), one_mul, hs2]
      exact min_eq_left hpn
    · show srcCF (lblData f) i S cap c k = _
      rw [hs2] at hk'
      rw [srcCF, lenT_eq, show (List.range (compLen f c)).map (facD (lblData f) i S c) =
        ysN f i S c from rfl, srcFold_spec hdata (by omega), hs1, Nat.mod_eq_of_lt hk']
      simp
  · refine ⟨hk, ?_⟩
    show oldDimC (lblData f) i S cap c = _
    have hpo := hcap c hc
    rw [compDim_eq_pdo (forall2_old c)] at hpo ⊢
    rw [oldDimC, lenT_eq, capFold_eq' cap (fun y => y.2.2) _ 1 (by omega), one_mul]
    exact min_eq_left hpo

theorem capSum_eq {l : List ℕ} {g : ℕ → ℕ} {cap : ℕ} :
    ∀ a, a + (l.map g).sum ≤ cap → l.foldl (fun a c => min (a + g c) cap) a = a + (l.map g).sum := by
  induction l with
  | nil => intro a _; simp
  | cons c l ih =>
    intro a h
    simp only [List.map_cons, List.sum_cons] at h ⊢
    rw [List.foldl_cons, min_eq_left (by omega), ih _ (by omega)]
    ring

/-- **The dimension of the child**: the capped sum is exact, and it is at most the old
dimension. -/
theorem newDC_eq (hp : PlanOK f) {cap : ℕ} (hD : shapeDim f.1.d f.1.shape < cap) :
    newDC (lblData f) i S cap = shapeDim (dN f i S) (newShape f i S) ∧
      shapeDim (dN f i S) (newShape f i S) ≤ shapeDim f.1.d f.1.shape := by
  have hcap : ∀ c < f.1.shape.length, compDim f.1.d (f.1.shape.getD c []) ≤ cap := fun c hc =>
    (FpA.compDim_le_shapeDim _ _ _ (getD_mem_of_lt hc [])).trans hD.le
  set L := (List.range f.1.shape.length).filter (keepC (lblData f) i S) with hL
  have hnew : shapeDim (dN f i S) (newShape f i S) = (L.map fun c => pdn (ysN f i S c)).sum := by
    rw [newShape_eq, shapeDim, List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨hc1, hk⟩ := List.mem_filter.1 hc
    rw [List.mem_range] at hc1
    exact (srcC_eq_srcCL (compRel_newComp hp hc1 hk) (forall2_new hp hc1 hk) (forall2_old c)).2.1
  have hold : shapeDim f.1.d f.1.shape =
      ((List.range f.1.shape.length).map fun c => pdo (ysN f i S c)).sum := by
    conv_lhs => rw [shape_eq_map_range, shapeDim, List.map_map]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    exact compDim_eq_pdo (forall2_old c)
  have hle : shapeDim (dN f i S) (newShape f i S) ≤ shapeDim f.1.d f.1.shape := by
    rw [hnew, hold]
    calc (L.map fun c => pdn (ysN f i S c)).sum ≤ (L.map fun c => pdo (ysN f i S c)).sum :=
          List.sum_le_sum fun c hc => by
            obtain ⟨hc1, -⟩ := List.mem_filter.1 hc
            exact pdn_le_pdo (ysN_le hp (List.mem_range.1 hc1))
      _ ≤ _ := ((List.filter_sublist).map _).sum_le_sum fun _ _ => Nat.zero_le _
  refine ⟨?_, hle⟩
  have e : newDC (lblData f) i S cap =
      L.foldl (fun a c => min (a + newDimC (lblData f) i S cap c) cap) 0 := by
    rw [newDC, keptL, lenShape_eq]
  have hmap : L.map (newDimC (lblData f) i S cap) = L.map fun c => pdn (ysN f i S c) := by
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨hc1, hk⟩ := List.mem_filter.1 hc
    rw [List.mem_range] at hc1
    have hpo := hcap c hc1
    rw [compDim_eq_pdo (forall2_old c)] at hpo
    have hpn := (pdn_le_pdo (ysN_le hp hc1)).trans hpo
    rw [newDimC, lenT_eq, capFold_eq' cap (fun y => y.1) _ 1 (by omega), one_mul]
    exact min_eq_left hpn
  rw [e, capSum_eq 0 (by rw [zero_add, hmap, ← hnew]; omega), zero_add, hmap, hnew]

/-- **The computed source coordinates are `srcS`.** -/
theorem srcList_eq (hp : PlanOK f) {cap : ℕ} (hD : shapeDim f.1.d f.1.shape < cap) :
    srcList (lblData f) i S cap = (List.range (shapeDim (dN f i S) (newShape f i S))).map
      (srcS f.1.d (dN f i S) (selN f i S) (newShape f i S) f.1.shape (ksN f i S)) := by
  have hcap : ∀ c < f.1.shape.length, compDim f.1.d (f.1.shape.getD c []) ≤ cap := fun c hc =>
    (FpA.compDim_le_shapeDim _ _ _ (getD_mem_of_lt hc [])).trans hD.le
  have hrel := recRel_plan (i := i) (S := S) hp (by omega) hcap
  rw [srcList, (newDC_eq hp hD).1]
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  have e : srcF (lblData f) i S cap k =
      (((List.range f.1.shape.length).map (recN f i S cap)).foldl (walkStep k) (0, 0, 0)).2.2 := by
    rw [List.foldl_map, srcF, lenShape_eq]
    rfl
  rw [e, walk_spec hrel k 0 0 0 (Nat.zero_le _) (by omega)]
  simp

end Plan

end GroupIso.Deg2.Alg3
