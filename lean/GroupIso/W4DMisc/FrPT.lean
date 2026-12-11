import GroupIso.W4DMisc.FrAlg
import GroupIso.Deg2.Ctrl.ExpandPT
import GroupIso.MTC.Alg.Deg1PolyTime
import GroupIso.Deg2.Alg2.FpArithPolyTime

/-!
# `transport:frames` from `transport:degree-two-evaluation`: polynomial time

Certificates for `GroupIso/W4DMisc/FrAlg.lean`: the instance `frInst` and the projection `frOut`
are polynomial-time. The summands of `C₀` are read as triples `(idx, dual, twist)`, as in the
tuple form of `FramesInst`; products of dimensions are capped (`cprod`); the number of vectors of
`E` is at most `budget^c`, a polynomial for fixed `c`.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.W3Eval GroupIso.ThreeTensor.TTI
  GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg GroupIso.MTC.Alg Turing.MultiTapeTM
  ComputableInPolyTime

local notation "E" => FramesInst.enc

/-- The encoding of the tuple form of an instance. -/
abbrev encFT : FramesInst.Tuple ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList (encList encUnary))
    (encPair (encList encUnary) (encPair (encList (encList QTMTInst.encFMat))
      (encPair encUnary (encPair CataloguePres.enc (encPair encUnary
        (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
          (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec)
            (encPair encUnary (encPair QTMTInst.encFMat
              (encPair QTMTInst.encFMat encUnary)))))))))))))

theorem fT_polyTime : ComputableInPolyTime FramesInst.equivTuple E encFT := of_eq fun _ => rfl

/-- The summands of `C₀` as triples. -/
def c0T (I : FramesInst) : List (List Tri) := I.C₀.map (List.map toTri)

theorem f_p : ComputableInPolyTime (fun I : FramesInst => I.p) E encUnary := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst => (FramesInst.equivTuple I).1) E
    encUnary by polytime)

theorem f_m : ComputableInPolyTime (fun I : FramesInst => I.m) E encUnary := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst => (FramesInst.equivTuple I).2.1) E
    encUnary by polytime)

theorem f_gens : ComputableInPolyTime (fun I : FramesInst => I.gens) E
    (encList (encList encUnary)) := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst => (FramesInst.equivTuple I).2.2.1) E
    (encList (encList encUnary)) by polytime)

theorem f_dims : ComputableInPolyTime (fun I : FramesInst => I.dims) E (encList encUnary) := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst => (FramesInst.equivTuple I).2.2.2.1) E
    (encList encUnary) by polytime)

theorem f_reps : ComputableInPolyTime (fun I : FramesInst => I.reps) E
    (encList (encList QTMTInst.encFMat)) := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst => (FramesInst.equivTuple I).2.2.2.2.1) E
    (encList (encList QTMTInst.encFMat)) by polytime)

theorem f_s : ComputableInPolyTime (fun I : FramesInst => I.s) E encUnary := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst => (FramesInst.equivTuple I).2.2.2.2.2.1)
    E encUnary by polytime)

theorem f_cat : ComputableInPolyTime (fun I : FramesInst => I.cat) E CataloguePres.enc := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst =>
    (FramesInst.equivTuple I).2.2.2.2.2.2.1) E CataloguePres.enc by polytime)

theorem f_vIdx : ComputableInPolyTime (fun I : FramesInst => I.vIdx) E encUnary := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst =>
    (FramesInst.equivTuple I).2.2.2.2.2.2.2.1) E encUnary by polytime)

theorem f_c0T : ComputableInPolyTime c0T E
    (encList (encList (encPair encUnary (encPair encBool encUnary)))) := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst =>
    (FramesInst.equivTuple I).2.2.2.2.2.2.2.2.1) E _ by polytime)

theorem f_U₀ : ComputableInPolyTime (fun I : FramesInst => I.U₀) E
    (encList QTMTInst.encFVec) := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst =>
    (FramesInst.equivTuple I).2.2.2.2.2.2.2.2.2.1) E _ by polytime)

theorem f_K₀ : ComputableInPolyTime (fun I : FramesInst => I.K₀) E
    (encList QTMTInst.encFVec) := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst =>
    (FramesInst.equivTuple I).2.2.2.2.2.2.2.2.2.2.1) E _ by polytime)

theorem f_e : ComputableInPolyTime (fun I : FramesInst => I.e) E encUnary := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst =>
    (FramesInst.equivTuple I).2.2.2.2.2.2.2.2.2.2.2.1) E _ by polytime)

theorem f_f : ComputableInPolyTime (fun I : FramesInst => I.f) E QTMTInst.encFMat := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst =>
    (FramesInst.equivTuple I).2.2.2.2.2.2.2.2.2.2.2.2.1) E _ by polytime)

theorem f_g : ComputableInPolyTime (fun I : FramesInst => I.g) E QTMTInst.encFMat := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst =>
    (FramesInst.equivTuple I).2.2.2.2.2.2.2.2.2.2.2.2.2.1) E _ by polytime)

theorem f_budget : ComputableInPolyTime (fun I : FramesInst => I.budget) E encUnary := by
  have h := fT_polyTime
  exact (show ComputableInPolyTime (fun I : FramesInst =>
    (FramesInst.equivTuple I).2.2.2.2.2.2.2.2.2.2.2.2.2.2) E _ by polytime)

/-- Transfer a certificate along a pointwise equality. -/
theorem cpt_congr {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := (funext h : f = g) ▸ hf

/-! ### Numbers -/

theorem pow_const_polyTime {γ : Type} {enc : γ ↪ List Bool} {b : γ → ℕ}
    (hb : ComputableInPolyTime b enc encUnary) (k : ℕ) :
    ComputableInPolyTime (fun x => b x ^ k) enc encUnary := by
  induction k with
  | zero => simpa using (const (encIn := enc) (encOut := encUnary) 1)
  | succ k ih => simpa [pow_succ] using unary_mul' ih hb

variable (r c : ℕ)

theorem frNB_polyTime : ComputableInPolyTime (frNB c) E encUnary :=
  pow_const_polyTime f_budget c

theorem frNE_polyTime : ComputableInPolyTime (frNE c) E encUnary := by
  have := allVecs_polyTime' f_p f_e (frNB_polyTime c)
  unfold frNE
  polytime

theorem c0T_length (I : FramesInst) : (c0T I).length = I.C₀.length := by simp [c0T]

theorem frCap_polyTime : ComputableInPolyTime (frCap r) E encUnary := by
  have h1 : ComputableInPolyTime (fun I : FramesInst => (c0T I).length + 1) E encUnary := by
    have := f_c0T; polytime
  have h2 := pow_const_polyTime (unary_add' f_budget (const (encIn := E) 1)) r
  refine cpt_congr (unary_mul' h1 h2) fun I => ?_
  simp [frCap, c0T_length]

theorem frA_polyTime : ComputableInPolyTime frA E encUnary := by
  have := f_dims; have := f_vIdx
  unfold frA; polytime

/-- `frCD` on triples. -/
def frCDT (I : FramesInst) (ct : List Tri) : ℕ := cprod (frCap r I) (ct.map fun x => I.dims.getD x.1 0)

theorem frCD_eq (I : FramesInst) (cc : Component) : frCD r I cc = frCDT r I (cc.map toTri) := by
  simp [frCD, frCDT, Function.comp_def, toTri]

theorem frCDT_polyTime : ComputableInPolyTime (fun z : FramesInst × List Tri => frCDT r z.1 z.2)
    (encPair E (encList (encPair encUnary (encPair encBool encUnary)))) encUnary := by
  have h1 := (frCap_polyTime r).comp (fst E (encList (encPair encUnary (encPair encBool encUnary))))
  have h2 : ComputableInPolyTime (fun z : FramesInst × List Tri => z.2.map fun x => z.1.dims.getD x.1 0)
      (encPair E (encList (encPair encUnary (encPair encBool encUnary)))) (encList encUnary) :=
    mapWithInput (f := fun (z : FramesInst × List Tri) (x : Tri) => z.1.dims.getD x.1 0) (snd _ _)
      (listGetDWithInput (f_dims.comp ((fst _ _).comp (fst _ _)))
        ((fst _ _).comp (snd (encPair E (encList (encPair encUnary (encPair encBool encUnary))))
          (encPair encUnary (encPair encBool encUnary)))) 0)
  exact cprod_pt' h1 h2

theorem frCD_fun (I : FramesInst) : frCD r I = frCDT r I ∘ List.map toTri :=
  funext fun cc => frCD_eq r I cc

theorem frD0_eq (I : FramesInst) : frD0 r I = sumL ((c0T I).map (frCDT r I)) := by
  rw [frD0, c0T, List.map_map, frCD_fun]

theorem frOff_eq (I : FramesInst) (k : ℕ) :
    frOff r I k = sumL (((c0T I).take k).map (frCDT r I)) := by
  rw [frOff, c0T, ← List.map_take, List.map_map, frCD_fun]

theorem frCDk_eq (I : FramesInst) (k : ℕ) :
    frCD r I (I.C₀.getD k []) = frCDT r I ((c0T I).getD k []) := by
  rw [frCD_eq]
  congr 1
  simp only [c0T, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases I.C₀[k]? <;> rfl

theorem frD0_polyTime : ComputableInPolyTime (frD0 r) E encUnary := by
  have h := mapWithInput (f := fun I ct => frCDT r I ct) f_c0T (frCDT_polyTime r)
  exact cpt_congr (sumL_polyTime.comp h) fun I => (frD0_eq r I).symm

theorem frOff_polyTime : ComputableInPolyTime (fun z : FramesInst × ℕ => frOff r z.1 z.2)
    (encPair E encUnary) encUnary := by
  have h0 : ComputableInPolyTime (fun z : FramesInst × ℕ => (c0T z.1).take z.2) (encPair E encUnary)
      (encList (encList (encPair encUnary (encPair encBool encUnary)))) :=
    listTakeWithInput (f_c0T.comp (fst _ _)) (snd _ _)
  have h := mapWithInput (f := fun (z : FramesInst × ℕ) ct => frCDT r z.1 ct) h0
    ((frCDT_polyTime r).comp (g := fun w : (FramesInst × ℕ) × List Tri => (w.1.1, w.2))
      (((fst E encUnary).comp (fst (encPair E encUnary)
        (encList (encPair encUnary (encPair encBool encUnary))))).prod (snd _ _)))
  exact cpt_congr (sumL_polyTime.comp h) fun z => (frOff_eq r z.1 z.2).symm

theorem frCDk_polyTime : ComputableInPolyTime
    (fun z : FramesInst × ℕ => frCD r z.1 (z.1.C₀.getD z.2 [])) (encPair E encUnary) encUnary := by
  have h0 : ComputableInPolyTime (fun z : FramesInst × ℕ => (c0T z.1).getD z.2 [])
      (encPair E encUnary) (encList (encPair encUnary (encPair encBool encUnary))) :=
    listGetDWithInput (f_c0T.comp (fst _ _)) (snd _ _) []
  exact cpt_congr ((frCDT_polyTime r).comp (g := fun z : FramesInst × ℕ =>
    (z.1, (c0T z.1).getD z.2 [])) ((fst _ _).prod h0)) fun z => (frCDk_eq r z.1 z.2).symm

/-! ### The coordinates -/

/-- `frBlock` with its numbers as parameters. -/
def blockL (x : (ℕ × ℕ × ℕ × ℕ × ℕ) × FMat) : FVec :=
  (List.range (x.1.1 * (x.1.2.1 * x.1.2.2.1))).map fun t =>
    ent x.2 ((t % (x.1.2.1 * x.1.2.2.1)) / x.1.2.2.1 * x.1.2.2.2.1 + x.1.2.2.2.2 + t % x.1.2.2.1)
      (t / (x.1.2.1 * x.1.2.2.1))

theorem blockL_polyTime : ComputableInPolyTime blockL
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      QTMTInst.encFMat) QTMTInst.encFVec := by
  unfold blockL
  polytime

theorem frBlock_eq (I : FramesInst) (F : FMat) (k : ℕ) :
    frBlock r I F k = blockL ((I.e, frA I, frCD r I (I.C₀.getD k []), frD0 r I, frOff r I k), F) :=
  rfl

theorem frBlock_polyTime : ComputableInPolyTime (fun z : (FramesInst × FMat) × ℕ =>
    frBlock r z.1.1 z.1.2 z.2) (encPair (encPair E QTMTInst.encFMat) encUnary)
    QTMTInst.encFVec := by
  have hI := (fst E QTMTInst.encFMat).comp (fst (encPair E QTMTInst.encFMat) encUnary)
  have hF := (snd E QTMTInst.encFMat).comp (fst (encPair E QTMTInst.encFMat) encUnary)
  have hk := snd (encPair E QTMTInst.encFMat) encUnary
  have hcd := (frCDk_polyTime r).comp (g := fun z : (FramesInst × FMat) × ℕ => (z.1.1, z.2))
    (hI.prod hk)
  have hoff := (frOff_polyTime r).comp (g := fun z : (FramesInst × FMat) × ℕ => (z.1.1, z.2))
    (hI.prod hk)
  exact cpt_congr (blockL_polyTime.comp (g := fun z : (FramesInst × FMat) × ℕ =>
    ((z.1.1.e, frA z.1.1, frCD r z.1.1 (z.1.1.C₀.getD z.2 []), frD0 r z.1.1, frOff r z.1.1 z.2),
      z.1.2)) (((f_e.comp hI).prod ((frA_polyTime.comp hI).prod (hcd.prod
        (((frD0_polyTime r).comp hI).prod hoff)))).prod hF)) fun z => (frBlock_eq r _ _ _).symm

theorem frVec_polyTime : ComputableInPolyTime (fun z : FramesInst × FMat => frVec r z.1 z.2)
    (encPair E QTMTInst.encFMat) QTMTInst.encFVec := by
  have hlen : ComputableInPolyTime (fun z : FramesInst × FMat => List.range z.1.C₀.length)
      (encPair E QTMTInst.encFMat) (encList encUnary) := by
    have h : ComputableInPolyTime (fun z : FramesInst × FMat => List.range (c0T z.1).length)
        (encPair E QTMTInst.encFMat) (encList encUnary) := by
      have := f_c0T; polytime
    exact cpt_congr h fun z => by simp [c0T_length]
  exact flatMapWithInput (f := fun z k => frBlock r z.1 z.2 k) hlen (frBlock_polyTime r)

/-- `colMat` with its numbers as parameters `(a, D₀, e, i, j)`. -/
def colMatL (x : (ℕ × ℕ × ℕ × ℕ × ℕ) × FVec) : FMat :=
  (List.range (x.1.1 * x.1.2.1)).map fun rr => (List.range x.1.2.2.1).map fun jj =>
    if (jj == x.1.2.2.2.2 && rr / x.1.2.1 == x.1.2.2.2.1) then x.2.getD (rr % x.1.2.1) [0] else [0]

theorem colMatL_polyTime : ComputableInPolyTime colMatL
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      QTMTInst.encFVec) QTMTInst.encFMat := by
  unfold colMatL
  polytime

theorem colMat_eq (I : FramesInst) (i : ℕ) (u : FVec) (j : ℕ) :
    colMat r I i u j = colMatL ((frA I, frD0 r I, I.e, i, j), u) := by
  simp only [colMat, colMatL, Bool.and_eq_true, beq_iff_eq]

theorem colMat_polyTime : ComputableInPolyTime
    (fun z : FramesInst × ℕ × FVec × ℕ => colMat r z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair E (encPair encUnary (encPair QTMTInst.encFVec encUnary))) QTMTInst.encFMat := by
  have hI := fst E (encPair encUnary (encPair QTMTInst.encFVec encUnary))
  have := colMatL_polyTime
  have := frA_polyTime
  have := frD0_polyTime r
  have := f_e
  exact cpt_congr (by polytime : ComputableInPolyTime (fun z : FramesInst × ℕ × FVec × ℕ =>
    colMatL ((frA z.1, frD0 r z.1, z.1.e, z.2.1, z.2.2.2), z.2.2.1)) _ _)
    fun z => (colMat_eq r _ _ _ _).symm

theorem frHom_polyTime : ComputableInPolyTime (fun z : FramesInst × List FVec => frHom r z.1 z.2)
    (encPair E (encList QTMTInst.encFVec)) (encList QTMTInst.encFVec) := by
  have h1 := frVec_polyTime r
  have h2 := colMat_polyTime r
  have := frA_polyTime
  have := f_e
  unfold frHom
  polytime

/-! ### Generators and matrices -/

theorem frPar_polyTime {β : Type} {encB : β ↪ List Bool} : ComputableInPolyTime
    (fun z : FramesInst × β => (z.1.p, z.1.e, frNB c z.1, z.1.m)) (encPair E encB)
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) :=
  (f_p.comp (fst E encB)).prod ((f_e.comp (fst E encB)).prod
    (((frNB_polyTime c).comp (fst E encB)).prod (f_m.comp (fst E encB))))

theorem frGen1_polyTime : ComputableInPolyTime (fun z : FramesInst × List ℕ =>
    pairPermK z.1.p z.1.e (frNB c z.1) z.1.m (idM 1 z.1.e, z.2))
    (encPair E (encList encUnary)) (encList encUnary) :=
  pairPermK_polyTime.comp (g := fun z : FramesInst × List ℕ =>
    ((z.1.p, z.1.e, frNB c z.1, z.1.m), (idM 1 z.1.e, z.2)))
    ((frPar_polyTime c).prod ((idM_polyTime' (const 1) (f_e.comp (fst _ _))).prod (snd _ _)))

theorem frGen2_polyTime : ComputableInPolyTime (fun z : FramesInst × FMat =>
    pairPermK z.1.p z.1.e (frNB c z.1) z.1.m (z.2, List.range z.1.m))
    (encPair E QTMTInst.encFMat) (encList encUnary) :=
  pairPermK_polyTime.comp (g := fun z : FramesInst × FMat =>
    ((z.1.p, z.1.e, frNB c z.1, z.1.m), (z.2, List.range z.1.m)))
    ((frPar_polyTime c).prod ((snd _ _).prod (range.comp' (f_m.comp (fst _ _)))))

theorem frGL_polyTime : ComputableInPolyTime (fun I : FramesInst => glGens I.p 1 (frNB c I) I.e) E
    (encList QTMTInst.encFMat) := glGens_polyTime' f_p (const 1) (frNB_polyTime c) f_e

theorem frGens_polyTime : ComputableInPolyTime (frGens c) E (encList (encList encUnary)) := by
  have h1 := mapWithInput (f := fun (I : FramesInst) g =>
    pairPermK I.p I.e (frNB c I) I.m (idM 1 I.e, g)) f_gens (frGen1_polyTime c)
  have h2 := mapWithInput (f := fun (I : FramesInst) A =>
    pairPermK I.p I.e (frNB c I) I.m (A, List.range I.m)) (frGL_polyTime c) (frGen2_polyTime c)
  exact cpt_congr (listAppend' h1 h2) fun I => rfl

theorem insAt_polyTime {α : Type} {encA : α ↪ List Bool} :
    ComputableInPolyTime (fun x : ℕ × α × List α => insAt x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encA (encList encA))) (encList encA) := by
  unfold insAt
  polytime

theorem idRow_polyTime : ComputableInPolyTime idRow E (encList QTMTInst.encFMat) := by
  have := f_dims
  have := idM_polyTime
  unfold idRow
  polytime

theorem frReps_polyTime : ComputableInPolyTime (frReps c) E (encList (encList QTMTInst.encFMat)) := by
  have hins := insAt_polyTime (encA := QTMTInst.encFMat)
  have hgl : ComputableInPolyTime (fun I : FramesInst => glGens I.p 1 (frNB c I) I.e) E
      (encList QTMTInst.encFMat) := glGens_polyTime' f_p (const 1) (frNB_polyTime c) f_e
  have h1 : ComputableInPolyTime (fun z : FramesInst × List FMat => insAt z.1.s (idM 1 z.1.e) z.2)
      (encPair E (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat) :=
    hins.comp (g := fun z : FramesInst × List FMat => (z.1.s, idM 1 z.1.e, z.2))
      ((f_s.comp (fst _ _)).prod ((idM_polyTime' (const 1) (f_e.comp (fst _ _))).prod (snd _ _)))
  have h2 : ComputableInPolyTime (fun z : FramesInst × FMat => insAt z.1.s z.2 (idRow z.1))
      (encPair E QTMTInst.encFMat) (encList QTMTInst.encFMat) :=
    hins.comp (g := fun z : FramesInst × FMat => (z.1.s, z.2, idRow z.1))
      ((f_s.comp (fst _ _)).prod ((snd _ _).prod (idRow_polyTime.comp (fst _ _))))
  unfold frReps
  exact listAppend' (mapWithInput (f := fun I row => insAt I.s (idM 1 I.e) row) f_reps h1)
    (mapWithInput (f := fun I A => insAt I.s A (idRow I)) hgl h2)

theorem shiftIdx_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => shiftIdx x.1 x.2)
    (encPair encUnary encUnary) encUnary := by
  unfold shiftIdx
  polytime

/-- The shape of the instance as triples. -/
def frShapeT (I : FramesInst) : List (List Tri) :=
  (c0T I).map fun ct => (I.s, true, 0) :: (I.vIdx, false, 0) ::
    ct.map fun x => (shiftIdx I.s x.1, x.2.1, x.2.2)

theorem frShapeT_eq (I : FramesInst) :
    (frShape I).map (List.map fun f => (f.idx, f.dual, f.twist)) = frShapeT I := by
  simp [frShape, frShapeT, c0T, toTri, shiftF, Function.comp_def]

theorem frShapeT_polyTime : ComputableInPolyTime frShapeT E
    (encList (encList (encPair encUnary (encPair encBool encUnary)))) := by
  have := f_c0T; have := f_s; have := f_vIdx; have := shiftIdx_polyTime
  unfold frShapeT
  polytime

/-! ### The instance -/

/-- The encoding of the tuple form of quotient tensor module transporter instances. -/
abbrev encQT : QTMTInst.Tuple ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary))
    (encPair encUnary (encPair (encList (encList encUnary)) (encPair (encList encUnary)
      (encPair (encList (encList QTMTInst.encFMat))
        (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
          (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec)
            (encPair (encList QTMTInst.encFVec)
              (encPair QTMTInst.encFVec (encPair QTMTInst.encFVec encUnary))))))))))

/-- The tuple form of the base instance. -/
def frBaseT (I : FramesInst) : QTMTInst.Tuple :=
  ((I.p, [0, 1]), frNE c I + I.m, frGens c I, insAt I.s I.e I.dims, frReps c I, frShapeT I,
    frHom r I I.K₀, frHom r I I.U₀, (frGens c I).map (fun _ => (frVec r I I.f).map fun _ => [0]),
    frVec r I I.f, frVec r I I.g, I.budget * frNB c I)

theorem frBase_eq (I : FramesInst) : frBase r c I = QTMTInst.equivTuple.symm (frBaseT r c I) := by
  apply QTMTInst.equivTuple.injective
  rw [Equiv.apply_symm_apply]
  simp only [frBaseT, QTMTInst.equivTuple, Equiv.coe_fn_mk, frBase, frShapeT_eq]
  rfl

theorem frBase_polyTime : ComputableInPolyTime (frBase r c) E QTMTInst.enc := by
  have ho : ComputableInPolyTime QTMTInst.equivTuple.symm encQT QTMTInst.enc :=
    of_eq fun t => by simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hT : ComputableInPolyTime (frBaseT r c) E encQT := by
    have hv : ∀ {F : FramesInst → FMat}, ComputableInPolyTime F E QTMTInst.encFMat →
        ComputableInPolyTime (fun I => frVec r I (F I)) E QTMTInst.encFVec := fun {F} hF =>
      (frVec_polyTime r).comp (g := fun I => (I, F I)) (id'.prod hF)
    have hh : ∀ {F : FramesInst → List FVec}, ComputableInPolyTime F E (encList QTMTInst.encFVec) →
        ComputableInPolyTime (fun I => frHom r I (F I)) E (encList QTMTInst.encFVec) := fun {F} hF =>
      (frHom_polyTime r).comp (g := fun I => (I, F I)) (id'.prod hF)
    have hz : ComputableInPolyTime (fun I : FramesInst =>
        (frGens c I).map (fun _ => (frVec r I I.f).map fun _ => [0])) E
        (encList QTMTInst.encFVec) := by
      have := hv f_f
      have := frGens_polyTime c
      polytime
    have hd : ComputableInPolyTime (fun I : FramesInst => insAt I.s I.e I.dims) E
        (encList encUnary) :=
      (insAt_polyTime (encA := encUnary)).comp (g := fun I : FramesInst => (I.s, I.e, I.dims))
        (f_s.prod (f_e.prod f_dims))
    have hm : ComputableInPolyTime (fun I : FramesInst => frNE c I + I.m) E encUnary :=
      unary_add' (frNE_polyTime c) f_m
    have hb : ComputableInPolyTime (fun I : FramesInst => I.budget * frNB c I) E encUnary :=
      unary_mul' f_budget (frNB_polyTime c)
    exact (f_p.prod (const _)).prod (hm.prod ((frGens_polyTime c).prod (hd.prod
      ((frReps_polyTime c).prod (frShapeT_polyTime.prod ((hh f_K₀).prod ((hh f_U₀).prod
        (hz.prod ((hv f_f).prod ((hv f_g).prod hb))))))))))
  exact cpt_congr (ho.comp hT) fun I => (frBase_eq r c I).symm

/-! ### The catalogue -/

/-- The encoding of the tuple form of catalogues. -/
abbrev encCT : CataloguePres.Tuple ↪ List Bool :=
  encPair encUnary (encPair (encList (encList (encList QTMTInst.encFVec)))
    (encPair (encList (encList (encList encUnary)))
      (encList (encPair (encList encUnary) (encList (encPair QTMTInst.encElt encUnary))))))

theorem cT_polyTime : ComputableInPolyTime CataloguePres.equivTuple CataloguePres.enc encCT :=
  of_eq fun _ => rfl

theorem cT_symm_polyTime : ComputableInPolyTime CataloguePres.equivTuple.symm encCT
    CataloguePres.enc :=
  of_eq fun t => by simp only [CataloguePres.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem padL_polyTime {α : Type} {encA : α ↪ List Bool} (d x : α) :
    ComputableInPolyTime (fun z : ℕ × List α × List FMat => padL d x z.1 z.2.1 z.2.2)
      (encPair encUnary (encPair (encList encA) (encList QTMTInst.encFMat))) (encList encA) := by
  unfold padL
  polytime

/-- The identity permutations of the summand indices, from the tuple form. -/
def idPermsT (ct : CataloguePres.Tuple) : List (List ℕ) :=
  (List.range ct.1).map fun t => List.range ((ct.2.1.getD t []).length)

theorem idPermsT_polyTime : ComputableInPolyTime idPermsT encCT (encList (encList encUnary)) := by
  have hg : ComputableInPolyTime (fun w : CataloguePres.Tuple × ℕ => w.1.2.1.getD w.2 [])
      (encPair encCT encUnary) (encList (encList QTMTInst.encFVec)) :=
    listGetDWithInput ((fst _ _).comp ((snd _ _).comp (fst _ _))) (snd _ _) []
  have hl := (length_list (encList QTMTInst.encFVec)).comp hg
  have h0 : ComputableInPolyTime (fun ct : CataloguePres.Tuple => List.range ct.1) encCT
      (encList encUnary) := range.comp' (fst _ _)
  exact cpt_congr (mapWithInput (f := fun (ct : CataloguePres.Tuple) t =>
    List.range ((ct.2.1.getD t []).length)) h0 (range.comp' hl)) fun _ => rfl

/-- The new lines, from the tuple form. -/
def linesT (n : ℕ) (k : List FMat) (ls : List (List ℕ × List (FElt × ℕ))) :
    List (List ℕ × List (FElt × ℕ)) :=
  ls.map fun ln => (ln.1, padL ([], 0) ([1], 0) n ln.2 k)

theorem linesT_polyTime : ComputableInPolyTime
    (fun z : ℕ × List FMat × List (List ℕ × List (FElt × ℕ)) => linesT z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair (encList QTMTInst.encFMat)
      (encList (encPair (encList encUnary) (encList (encPair QTMTInst.encElt encUnary))))))
    (encList (encPair (encList encUnary) (encList (encPair QTMTInst.encElt encUnary)))) := by
  have := padL_polyTime (encA := encPair QTMTInst.encElt encUnary) ([], 0) ([1], 0)
  unfold linesT
  polytime

/-- The tuple form of the new catalogue. -/
def frCatT (I : FramesInst) : CataloguePres.Tuple :=
  ((CataloguePres.equivTuple I.cat).1, (CataloguePres.equivTuple I.cat).2.1,
    padL [] (idPermsT (CataloguePres.equivTuple I.cat)) I.gens.length
      (CataloguePres.equivTuple I.cat).2.2.1 (glGens I.p 1 (frNB c I) I.e),
    linesT I.gens.length (glGens I.p 1 (frNB c I) I.e) (CataloguePres.equivTuple I.cat).2.2.2)

theorem frCat_eq (I : FramesInst) : frCat c I = CataloguePres.equivTuple.symm (frCatT c I) := rfl

theorem frCat_polyTime : ComputableInPolyTime (frCat c) E CataloguePres.enc := by
  have hct : ComputableInPolyTime (fun I : FramesInst => CataloguePres.equivTuple I.cat) E encCT :=
    cT_polyTime.comp f_cat
  have hgl := frGL_polyTime c
  have hn : ComputableInPolyTime (fun I : FramesInst => I.gens.length) E encUnary := by
    have := f_gens; polytime
  have h1 : ComputableInPolyTime (fun I : FramesInst => (CataloguePres.equivTuple I.cat).1) E
      encUnary := (fst _ _).comp hct
  have h2 : ComputableInPolyTime (fun I : FramesInst => (CataloguePres.equivTuple I.cat).2.1) E
      (encList (encList (encList QTMTInst.encFVec))) := (fst _ _).comp ((snd _ _).comp hct)
  have h3 : ComputableInPolyTime (fun I : FramesInst => (CataloguePres.equivTuple I.cat).2.2.1) E
      (encList (encList (encList encUnary))) := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hct))
  have h4 : ComputableInPolyTime (fun I : FramesInst => (CataloguePres.equivTuple I.cat).2.2.2) E
      (encList (encPair (encList encUnary) (encList (encPair QTMTInst.encElt encUnary)))) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hct))
  have hP : ComputableInPolyTime (fun I : FramesInst => padL [] (idPermsT (CataloguePres.equivTuple
      I.cat)) I.gens.length (CataloguePres.equivTuple I.cat).2.2.1 (glGens I.p 1 (frNB c I) I.e)) E
      (encList (encList (encList encUnary))) := by
    unfold padL
    have hid := idPermsT_polyTime.comp hct
    have hm : ComputableInPolyTime (fun I : FramesInst => (List.range I.gens.length).map
        (fun g => (CataloguePres.equivTuple I.cat).2.2.1.getD g [])) E
        (encList (encList (encList encUnary))) := by
      have := (padL_polyTime (encA := encList (encList encUnary)) [] []).comp
        (g := fun I : FramesInst => (I.gens.length, (CataloguePres.equivTuple I.cat).2.2.1,
          ([] : List FMat))) (hn.prod (h3.prod (const _)))
      exact cpt_congr this fun I => by simp [padL]
    exact cpt_congr (listAppend' hm (mapWithInput (f := fun (I : FramesInst) (_ : FMat) =>
      idPermsT (CataloguePres.equivTuple I.cat)) hgl (hid.comp (fst E QTMTInst.encFMat))))
      fun _ => rfl
  have hL : ComputableInPolyTime (fun I : FramesInst => linesT I.gens.length
      (glGens I.p 1 (frNB c I) I.e) (CataloguePres.equivTuple I.cat).2.2.2) E
      (encList (encPair (encList encUnary) (encList (encPair QTMTInst.encElt encUnary)))) :=
    linesT_polyTime.comp (g := fun I : FramesInst => (I.gens.length, glGens I.p 1 (frNB c I) I.e,
      (CataloguePres.equivTuple I.cat).2.2.2)) (hn.prod (hgl.prod h4))
  have hT : ComputableInPolyTime (frCatT c) E encCT :=
    cpt_congr (h1.prod (h2.prod (hP.prod hL))) fun _ => rfl
  exact cpt_congr (cT_symm_polyTime.comp hT) fun I => (frCat_eq c I).symm

theorem frInst_polyTime : ComputableInPolyTime (frInst r c) E EvalQTMTInst.enc := by
  have ho : ComputableInPolyTime EvalQTMTInst.equivTuple.symm
      (encPair QTMTInst.enc (encPair encUnary CataloguePres.enc)) EvalQTMTInst.enc :=
    of_eq fun t => by simp only [EvalQTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact cpt_congr (ho.comp (g := fun I => (frBase r c I, I.s + 1, frCat c I))
    ((frBase_polyTime r c).prod ((unary_add' f_s (const 1)).prod (frCat_polyTime c))))
    fun I => rfl

/-! ### The projection -/

/-- The encoding of a witness with generators. -/
abbrev encWGs : List ℕ × List (List ℕ) ↪ List Bool :=
  encPair (encList encUnary) (encList (encList encUnary))

theorem frNE_q_polyTime : ComputableInPolyTime (fun q : (FramesInst × TransOut) × (List ℕ × List (List ℕ)) =>
      frNE c q.1.1) (encPair (encPair E QTMTInst.encOut) encWGs) encUnary :=
    (frNE_polyTime c).comp (g := fun q : (FramesInst × TransOut) × (List ℕ × List (List ℕ)) => q.1.1) ((fst _ _).comp (fst _ _))

theorem frOutW_polyTime : ComputableInPolyTime (fun q : (FramesInst × TransOut) × (List ℕ × List (List ℕ)) =>
      projL (frNE c q.1.1) q.2.1) (encPair (encPair E QTMTInst.encOut) encWGs)
      (encList encUnary) :=
    projL_polyTime.comp (g := fun q : (FramesInst × TransOut) × (List ℕ × List (List ℕ)) =>
      (frNE c q.1.1, q.2.1)) ((frNE_q_polyTime c).prod ((fst _ _).comp (snd _ _)))

theorem frOutG_polyTime : ComputableInPolyTime (fun q : (FramesInst × TransOut) × (List ℕ × List (List ℕ)) =>
      q.2.2.map (projL (frNE c q.1.1))) (encPair (encPair E QTMTInst.encOut) encWGs)
      (encList (encList encUnary)) :=
    mapWithInput (f := fun (q : (FramesInst × TransOut) × (List ℕ × List (List ℕ))) l => projL (frNE c q.1.1) l) ((snd _ _).comp (snd _ _))
      (projL_polyTime.comp (g := fun w : ((FramesInst × TransOut) × (List ℕ × List (List ℕ))) ×
        List ℕ => (frNE c w.1.1.1, w.2)) (((frNE_q_polyTime c).comp (g := fun w : ((FramesInst × TransOut) × (List ℕ × List (List ℕ))) ×
        List ℕ => w.1) (fst _ _)).prod (snd _ _)))

theorem frOut_polyTime : ComputableInPolyTime (fun z : FramesInst × TransOut => frOut c z.1 z.2)
    (encPair E QTMTInst.encOut) QTMTInst.encOut := by
  have h := optionMapWithInput (f := fun (z : FramesInst × TransOut) (wg : List ℕ × List (List ℕ)) =>
    (projL (frNE c z.1) wg.1, wg.2.map (projL (frNE c z.1)))) (snd E QTMTInst.encOut) ((frOutW_polyTime c).prod (frOutG_polyTime c))
  exact cpt_congr h fun z => rfl
end GroupIso.W4DMisc
