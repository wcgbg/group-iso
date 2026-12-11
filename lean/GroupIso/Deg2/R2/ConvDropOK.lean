import GroupIso.Deg2.R2.ConvDropRel

/-!
# The conversion: deleting unused converted factors, correctness

`rewrite:step-flag`, `transport:charge-conversion-dimension-it-removes`. Under `DropHyp` (the deleted modules are active factors occurring
in no tensor summand), the dropped call `dropCall (f, del)` satisfies `DropOK`
(`Deg2/R2/ConvDrop.lean`):

* the bookkeeping of the kept modules is that of the old modules (`kindOf_drop`, `usedAt_drop`,
  `botAt_drop`), so `BookOK`, `AuxOK`, the size bounds and `b` carry over (`drop_bookOK`,
  `drop_auxOK`, `drop_sizeOK`, `drop_bDef`);
* the auxiliary modules are all kept, so `auxDim` is unchanged, and `v` does not grow
  (`drop_auxDim`, `drop_vOf_le`); `transport:hereditary` carries over (`drop_hered`);
* the coordinate selection is the identity, so the transporter and `m` are unchanged
  (`drop_tr`, `drop_mOf`, from `projInst_trans` of `Deg2/Alg3/Proj.lean`);
* `dropOK`: the specification.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg Matrix

variable {R : RootPar} {f : CallSt} {del : List Bool}

/-! ### The bookkeeping -/

theorem dropCall_fst : (dropCall (f, del)).1 = dropInst f del := rfl

theorem nmod_drop : nmod (dropCall (f, del)) = (keepIdx f del).length :=
  dropInst_dims_length

theorem book_getD {α : Type*} {g : ℕ → α} {j : ℕ} (d : α) (hj : j < (keepIdx f del).length) :
    ((keepIdx f del).map g).getD j d = g (omD f del j) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, ← List.getD_eq_getElem _ 0 hj]

theorem kindOf_drop {j : ℕ} (hj : j < (keepIdx f del).length) :
    kindOf (dropCall (f, del)) j = kindOf f (omD f del j) := book_getD 0 hj

theorem blocksOf_drop {j : ℕ} (hj : j < (keepIdx f del).length) :
    blocksOf (dropCall (f, del)) j = blocksOf f (omD f del j) := book_getD [] hj

theorem parentOf_drop {j : ℕ} (hj : j < (keepIdx f del).length) :
    parentOf (dropCall (f, del)) j = parentOf f (omD f del j) := book_getD 0 hj

theorem dropFac_zero : dropFac del ⟨0, false, 0⟩ = ⟨0, false, 0⟩ := rfl

theorem facOf_drop (c t : ℕ) : facOf (dropCall (f, del)) c t = dropFac del (facOf f c t) := by
  show ((f.1.shape.map (List.map (dropFac del))).getD c []).getD t ⟨0, false, 0⟩ = _
  rw [← List.map_nil (f := dropFac del), List.getD_map, ← dropFac_zero, List.getD_map]
  rfl

theorem compLen_drop (c : ℕ) : compLen (dropCall (f, del)) c = compLen f c := by
  show ((f.1.shape.map (List.map (dropFac del))).getD c []).length = _
  rw [← List.map_nil (f := dropFac del), List.getD_map, List.length_map]
  rfl

theorem shape_length_drop : (dropCall (f, del)).1.shape.length = f.1.shape.length :=
  List.length_map _

theorem facOf_mem (c t : ℕ) (hc : c < f.1.shape.length) (ht : t < compLen f c) :
    ∃ cc ∈ f.1.shape, facOf f c t ∈ cc :=
  ⟨_, getD_mem_of_lt hc [], getD_mem_of_lt ht _⟩

/-- Under `DropHyp`, the kept module `j` occurs in a position exactly when its old module does. -/
theorem usedAt_drop (hD : DropHyp R f del) {j : ℕ} (hj : j < (keepIdx f del).length) (pos : ℕ) :
    usedAt (dropCall (f, del)) j pos ↔ usedAt f (omD f del j) pos := by
  unfold usedAt
  rw [shape_length_drop]
  refine exists_congr fun c => and_congr_right fun hc => ?_
  rw [compLen_drop]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  rw [facOf_drop]
  obtain ⟨cc, hcc, hx⟩ := facOf_mem c t hc ht
  obtain ⟨h1, h2⟩ := fac_kept hD hcc hx
  show newIdx del (facOf f c t).idx = j ∧ posOf f c t = pos ↔ _
  constructor
  · rintro ⟨he, hp⟩
    refine ⟨?_, hp⟩
    rw [← he, omD_newIdx h1 h2]
  · rintro ⟨he, hp⟩
    refine ⟨?_, hp⟩
    rw [he, newIdx_omD hj]

theorem botAt_drop (hD : DropHyp R f del) (pos : ℕ) :
    botAt (dropCall (f, del)) pos ↔ botAt f pos := by
  unfold botAt
  rw [shape_length_drop]
  refine exists_congr fun c => and_congr_right fun hc => ?_
  rw [compLen_drop]
  refine or_congr Iff.rfl (exists_congr fun t => and_congr_right fun ht => ?_)
  rw [facOf_drop]
  obtain ⟨cc, hcc, hx⟩ := facOf_mem c t hc ht
  obtain ⟨h1, h2⟩ := fac_kept hD hcc hx
  show posOf f c t = pos ∧ kindOf (dropCall (f, del)) (newIdx del (facOf f c t).idx) = 0 ↔ _
  rw [kindOf_drop (newIdx_spec h1 h2).1, omD_newIdx h1 h2]

theorem usedB_drop (hD : DropHyp R f del) {j : ℕ} (hj : j < (keepIdx f del).length) :
    usedB (dropCall (f, del)) j = usedB f (omD f del j) := by
  refine Bool.eq_iff_iff.2 ?_
  rw [usedB_iff, usedB_iff]
  constructor
  · rintro ⟨c, hc, x, hx, rfl⟩
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := fac_kept hD hc0 hy
    exact ⟨c0, hc0, y, hy, (omD_newIdx h1 h2).symm⟩
  · rintro ⟨c, hc, y, hy, he⟩
    refine ⟨c.map (dropFac del), List.mem_map_of_mem hc, dropFac del y, List.mem_map_of_mem hy, ?_⟩
    show newIdx del y.idx = j
    rw [he, newIdx_omD hj]

/-- **The bookkeeping of the dropped call is consistent.** -/
theorem drop_bookOK (hD : DropHyp R f del) : BookOK (dropCall (f, del)) R := by
  have hb := hD.pre.book
  have hn : nmod (dropCall (f, del)) = (keepIdx f del).length := nmod_drop
  refine ⟨by rw [hn]; simp [dropCall, dropBook], fun j hj => ?_, by rw [hn]; simp [dropCall, dropBook],
    fun j hj h0 => ?_, by rw [hn]; simp [dropCall, dropBook], ?_, fun c hc => ?_,
    fun j hj h1 => ?_, fun j hj j' hj' h1 h1' hp pos hu hu' => ?_⟩
  · rw [hn] at hj
    rw [kindOf_drop hj]
    exact hb.kind_le _ (omD_mem hj).1
  · rw [hn] at hj
    rw [kindOf_drop hj] at h0
    rw [blocksOf_drop hj]
    exact hb.active_blocks _ (omD_mem hj).1 h0
  · show f.2.2.2.2.1.length = (dropCall (f, del)).1.shape.length
    rw [shape_length_drop]; exact hb.pos_len
  · rw [shape_length_drop] at hc
    have := hb.pos_comp c hc
    rw [compLen_drop]
    exact this
  · rw [hn] at hj
    rw [kindOf_drop hj] at h1
    obtain ⟨pos, hpos, hu⟩ := hb.used _ (omD_mem hj).1 h1
    exact ⟨pos, hpos, (usedAt_drop hD hj pos).2 hu⟩
  · rw [hn] at hj hj'
    rw [kindOf_drop hj] at h1
    rw [kindOf_drop hj'] at h1'
    rw [parentOf_drop hj, parentOf_drop hj'] at hp
    have := hb.uniq _ (omD_mem hj).1 _ (omD_mem hj').1 h1 h1' hp pos ((usedAt_drop hD hj pos).1 hu)
      ((usedAt_drop hD hj' pos).1 hu')
    exact keepIdx_inj hj hj' this

/-! ### The representations -/

theorem colOf_dropReps {n j : ℕ} (hj : j < (keepIdx f del).length) :
    (dropReps f del).map (fun r => decMat (decFp R.p) n n (r.getD j [])) =
      (colOf f (omD f del j)).map (decMat (decFp R.p) n n) := by
  unfold dropReps colOf
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  show decMat (decFp R.p) n n (((keepIdx f del).map fun i => r.getD i []).getD j []) = _
  rw [book_getD [] hj]
  rfl

theorem hom_drop
    {ρ' : (i : ℕ) → (dropCall (f, del)).1.H →*
      Matrix (Fin ((dropCall (f, del)).1.d i)) (Fin ((dropCall (f, del)).1.d i)) (ZMod R.p)}
    (hρ' : (dropCall (f, del)).1.RepOK (decFp R.p) ρ') {j : ℕ} (hj : j < (keepIdx f del).length) :
    HomOnGens f.1.gens ((colOf f (omD f del j)).map (decMat (decFp R.p)
      ((dropInst f del).d j) ((dropInst f del).d j))) (ρ' j) := by
  have h := hρ' j (by rw [show (dropCall (f, del)).1.dims.length = (keepIdx f del).length from
    dropInst_dims_length]; exact hj)
  rw [← colOf_dropReps hj]
  exact h

/-- **The summands of the auxiliary modules** carry over. -/
theorem drop_auxOK (hD : DropHyp R f del) : AuxOK (dropCall (f, del)) R := by
  have : Fact R.p.Prime := ⟨hD.pre.prime⟩
  obtain ⟨ρ, hρ⟩ := hD.pre.valid.rep
  intro j hj h1
  rw [nmod_drop] at hj
  rw [kindOf_drop hj] at h1
  have hom := omD_mem hj
  obtain ⟨hsum, hpos, hprop⟩ := hD.pre.aux _ hom.1 h1
  have hdj : (dropCall (f, del)).1.d j = f.1.d (omD f del j) := dropD_lt hj
  rw [blocksOf_drop hj]
  refine ⟨by rw [hdj]; exact hsum, hpos, fun ρ' hρ' => ?_⟩
  exact blkProp_cast (bs := blocksOf f (omD f del j)) (bnd := R.p ^ (R.cstab * R.d)) hdj
    (hom_drop hρ' hj) (homF hD.pre hρ hom.1) (hprop ρ hρ)

/-- **`transport:hereditary`** carries over: the joint image of the auxiliary modules of the
dropped call is a quotient of that of `f`. -/
theorem drop_hered (hD : DropHyp R f del) :
    ∀ ρ', (dropCall (f, del)).1.RepOK (decFp R.p) ρ' →
      GroupIso.Deg2.SecGood (GroupIso.Deg2.HeredGood R.weak R.p (R.p ^ (R.Cstar * R.d)))
        (auxImage (dropCall (f, del)) R ρ').range := by
  intro ρ' hρ'
  have : Fact R.p.Prime := ⟨hD.pre.prime⟩
  obtain ⟨ρ, hρ⟩ := hD.pre.valid.rep
  refine GroupIso.Deg2.SecGood.of_ker_le (auxImage f R ρ) (auxImage (dropCall (f, del)) R ρ')
    (fun h hh => ?_) (hD.pre.hered ρ hρ)
  rw [MonoidHom.mem_ker] at hh
  refine MonoidHom.mem_ker.2 ?_
  funext j
  have hj : (j : ℕ) < (keepIdx f del).length := lt_of_lt_of_eq j.2 nmod_drop
  simp only [auxImage, Pi.one_apply]
  erw [MonoidHom.pi_apply]
  split_ifs with hk
  · ext1
    show ρ' j h = 1
    rw [kindOf_drop hj] at hk
    have hom := omD_mem hj
    refine hom_eq_one_cast (dropD_lt hj) (hom_drop hρ' hj) h fun ψ hψ => ?_
    rw [homOnGens_unique hψ (homF hD.pre hρ hom.1)]
    have := congrFun hh ⟨_, hom.1⟩
    simp only [auxImage, MonoidHom.pi_apply, hk, ↓reduceIte, Pi.one_apply] at this
    exact congrArg Units.val this
  · rfl

/-! ### The dimension budget -/

theorem classSup_image {s : Finset ℕ} {om par d : ℕ → ℕ} :
    classSup (s.image om) par d = classSup s (fun j => par (om j)) (fun j => d (om j)) := by
  unfold classSup
  rw [Finset.image_image]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.filter_image, Finset.sup_image]
  rfl

theorem drop_auxDim (hD : DropHyp R f del) : auxDim (dropCall (f, del)) = auxDim f := by
  classical
  rw [auxDim_eq_classSup, auxDim_eq_classSup]
  set Ag := (Finset.range (nmod (dropCall (f, del)))).filter
    fun j => kindOf (dropCall (f, del)) j = 1
  have hA : (Finset.range (nmod f)).filter (fun i => kindOf f i = 1) = Ag.image (omD f del) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Ag, nmod_drop]
    constructor
    · rintro ⟨hi, hk⟩
      have hd := aux_kept hD hi hk
      obtain ⟨h1, h2⟩ := newIdx_spec hi hd
      exact ⟨newIdx del i, ⟨h1, by rw [kindOf_drop h1, h2]; exact hk⟩, h2⟩
    · rintro ⟨j, ⟨hj, hk⟩, rfl⟩
      rw [kindOf_drop hj] at hk
      exact ⟨(omD_mem hj).1, hk⟩
  rw [hA, classSup_image]
  refine classSup_congr (fun j hj => ?_) (fun j hj => ?_)
  · have hj' : j < (keepIdx f del).length := by
      have := (Finset.mem_filter.1 hj).1
      rw [Finset.mem_range, nmod_drop] at this; exact this
    exact parentOf_drop hj'
  · have hj' : j < (keepIdx f del).length := by
      have := (Finset.mem_filter.1 hj).1
      rw [Finset.mem_range, nmod_drop] at this; exact this
    exact dropD_lt hj'

theorem drop_vOf_le : vOf (dropCall (f, del)) ≤ vOf f := by
  classical
  unfold vOf
  set Vg := (Finset.range (nmod (dropCall (f, del)))).filter
    fun j => kindOf (dropCall (f, del)) j = 0
  have hlt : ∀ j ∈ Vg, j < (keepIdx f del).length := fun j hj => by
    have := (Finset.mem_filter.1 hj).1
    rw [Finset.mem_range, nmod_drop] at this; exact this
  have e : ∑ j ∈ Vg, (dropCall (f, del)).1.d j = ∑ i ∈ Vg.image (omD f del), f.1.d i := by
    rw [Finset.sum_image fun a ha b hb h => keepIdx_inj (hlt a ha) (hlt b hb) h]
    exact Finset.sum_congr rfl fun j hj => dropD_lt (hlt j hj)
  rw [e]
  refine Finset.sum_le_sum_of_subset fun i hi => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
  have hk := (Finset.mem_filter.1 hj).2
  rw [kindOf_drop (hlt j hj)] at hk
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (omD_mem (hlt j hj)).1, hk⟩

/-! ### Sizes and `b` -/

theorem drop_sizeOK (hD : DropHyp R f del) : SizeOK (dropCall (f, del)) R := by
  have hsz := hD.pre.size
  have hDD := dropInst_D hD
  refine ⟨hsz.gens, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (f.1.c.map _).length ≤ _
    rw [List.length_map]; exact hsz.c_len
  · rw [shape_length_drop]; exact hsz.shape
  · rw [nmod_drop]; exact keepIdx_length_le.trans hsz.nmod
  · intro c hc x hx
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hsz.twist c0 hc0 y hy
  · show (f.1.N.map _).length ≤ (dropInst f del).D + R.L
    rw [List.length_map, hDD]; exact hsz.N
  · show (f.1.P.map _).length ≤ (dropInst f del).D + R.L
    rw [List.length_map, hDD]; exact hsz.P
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
    have hkn := (mem_keepIdx.1 hk).1
    refine hsz.parent _ (getD_mem_of_lt ?_ 0)
    rw [hD.pre.book.parent_len]; exact hkn

theorem drop_bDef (hD : DropHyp R f del) : bDef (dropCall (f, del)) R.r = bDef f R.r := by
  classical
  unfold bDef
  refine Finset.sum_congr rfl fun pos _ => ?_
  congr 1
  · set Sg := (Finset.range (nmod (dropCall (f, del)))).filter
      fun j => kindOf (dropCall (f, del)) j = 1 ∧ usedAt (dropCall (f, del)) j pos
    have hlt : ∀ j ∈ Sg, j < (keepIdx f del).length := fun j hj => by
      have := (Finset.mem_filter.1 hj).1
      rw [Finset.mem_range, nmod_drop] at this; exact this
    have hS : (Finset.range (nmod f)).filter (fun i => kindOf f i = 1 ∧ usedAt f i pos) =
        Sg.image (omD f del) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Sg, nmod_drop]
      constructor
      · rintro ⟨hi, hk, hu⟩
        have hd := aux_kept hD hi hk
        obtain ⟨h1, h2⟩ := newIdx_spec hi hd
        refine ⟨newIdx del i, ⟨h1, by rw [kindOf_drop h1, h2]; exact hk, ?_⟩, h2⟩
        rw [usedAt_drop hD h1, h2]; exact hu
      · rintro ⟨j, ⟨hj, hk, hu⟩, rfl⟩
        rw [kindOf_drop hj] at hk
        exact ⟨(omD_mem hj).1, hk, (usedAt_drop hD hj pos).1 hu⟩
    rw [hS, Finset.sum_image fun a ha b hb h => keepIdx_inj (hlt a ha) (hlt b hb) h]
    exact Finset.sum_congr rfl fun j hj => by rw [blocksOf_drop (hlt j hj)]
  · simp only [botAt_drop hD pos]

/-! ### The invariants, the transporter and `m` -/

theorem drop_valid (hD : DropHyp R f del) : (dropCall (f, del)).1.ValidOver (decFp R.p) R.r :=
  have : Fact R.p.Prime := ⟨hD.pre.prime⟩
  projInst_valid (drop_projHyp hD) hD.pre.valid hD.pre.field

/-- **The dropped call satisfies the invariants.** -/
theorem drop_pre (hD : DropHyp R f del) : Pre (dropCall (f, del)) R := by
  have hf := hD.pre
  refine ⟨hf.prime, hf.field, hf.m_eq, hf.budget, drop_valid hD, drop_bookOK hD, drop_auxOK hD, ?_,
    drop_hered hD, drop_sizeOK hD, ?_, hf.d_eq⟩
  · have h1 := drop_vOf_le (f := f) (del := del)
    have h2 := hf.dimBudget
    rw [drop_auxDim hD]
    have : R.kap * vOf (dropCall (f, del)) ≤ R.kap * vOf f := Nat.mul_le_mul_left _ h1
    omega
  · show bnum f = _
    rw [hf.bnum_eq, drop_bDef hD]

theorem mOf_eq_drop {g : CallSt} (hg : Pre g R) :
    mOf g = Module.finrank (ZMod R.p) (g.1.Nsp (decFp R.p)) -
      Module.finrank (ZMod R.p) (g.1.Psp (decFp R.p)) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := g
  have hfield := hg.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  rfl

/-- The identity selection of coordinates is injective. -/
theorem prL_range_injective {K : Type*} [CommRing K] {D D' : ℕ} (h : D' = D) :
    Function.Injective (prL (K := K) D D' (List.range D)) := by
  subst h
  intro n q he
  funext k
  have := congrFun he k
  simpa [prL_apply, vv, List.getD_eq_getElem?_getD] using this

theorem drop_pr_injective (hD : DropHyp R f del) :
    Function.Injective (prL (K := ZMod R.p) f.1.D (dropInst f del).D (List.range f.1.x.length)) := by
  rw [x_length hD]
  exact prL_range_injective (dropInst_D hD)

/-- **`m` is unchanged.** -/
theorem drop_mOf (hD : DropHyp R f del) : mOf (dropCall (f, del)) = mOf f := by
  have : Fact R.p.Prime := ⟨hD.pre.prime⟩
  have hJ := drop_projHyp hD
  have hinj := drop_pr_injective hD
  rw [mOf_eq_drop (drop_pre hD), mOf_eq_drop hD.pre, dropCall_fst]
  have hinj' : Function.Injective (prJ (p := R.p) f.1 (dropDims f del) (dropReps f del)
      (dropShape del f.1.shape) (List.range f.1.x.length)) := hinj
  have e1 := (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj' (f.1.Nsp (decFp R.p))))
  have e2 := (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj' (f.1.Psp (decFp R.p))))
  unfold dropInst
  rw [projInst_N hJ, projInst_P hJ, ← e1, ← e2]

/-- **The transporter is unchanged.** -/
theorem drop_tr (hD : DropHyp R f del) : tr (dropCall (f, del)) R.m = tr f R.m := by
  have : Fact R.p.Prime := ⟨hD.pre.prime⟩
  have hpre := drop_pre hD
  have hJ := drop_projHyp hD
  have hinj := drop_pr_injective hD
  have hf := hD.pre
  have hv := hf.valid
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm' := hf.m_eq
  dsimp only at hm'
  subst hm'
  obtain ⟨ρ, ch, hρ, hch⟩ := exists_pair hf
  obtain ⟨ρ', ch', hρ', hch', hsub, heq⟩ := projInst_trans hJ hv hρ hch
  have htr := tr_eq_trans hf hρ hch
  have htr' := tr_eq_trans hpre (ρ := ρ') (ch := ch') hρ' hch'
  rw [htr', htr]
  refine Set.Subset.antisymm (heq fun n _ hn => ?_) hsub
  obtain ⟨q, hq, he⟩ := hn
  rw [hinj he] at hq
  exact hq

/-- **The drop step is correct.** -/
theorem dropOK (hD : DropHyp R f del) : DropOK R f del (dropCall (f, del)) where
  pre := drop_pre hD
  gens_eq := rfl
  deg_eq := rfl
  tr_eq := drop_tr hD
  m_eq := drop_mOf hD
  b_le := le_refl _
  v_le := drop_vOf_le (f := f) (del := del)
  nmod_eq := nmod_drop
  kind := fun i hi => kindOf_drop (by rw [← nmod_drop]; exact hi)
  dim := fun i hi => dropD_lt (by rw [← nmod_drop]; exact hi)
  reps := fun j hj i hi => dropReps_getD (by rw [hD.pre.valid.reps_len]; exact hj)
    (by rw [← nmod_drop]; exact hi)
  used := fun i hi => usedB_drop hD (by rw [← nmod_drop]; exact hi)

end GroupIso.Deg2.W3Convert
