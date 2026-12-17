import GroupIso.Deg2.Ctrl.ExpandCall
import GroupIso.Deg2.Alg.PolyTime
import GroupIso.MTC.Alg.Deg1PolyTime

/-!
# Evaluation on the bases of the argument factors: polynomial time

The call `evCall` (`Deg2/Ctrl/ExpandCall.lean`) is computable in polynomial time. The factors of a
summand are read as triples `(idx, dual, twist)`, as in the tuple form of `QTMTInst`; the folds
store only numbers capped at `cap` (`cprod`, `srcStep`) or quotients of stored numbers, so their
states grow by a bounded amount per step (`foldlWith_of_bounded_growth`).
-/

namespace GroupIso.Deg2.W3Eval

open GroupIso.Deg2.Alg Turing.MultiTapeTM ComputableInPolyTime

/-! ### The computations on triples -/

/-- A factor as a triple. -/
abbrev Tri : Type := ℕ × Bool × ℕ

/-- The triple of a factor. -/
def toTri (f : Factor) : Tri := (f.idx, f.dual, f.twist)

section Triples

variable (cap : ℕ) (dims kinds : List ℕ)

/-- `facs` on triples. -/
def facsT (c : List Tri) : List (Bool × ℕ) := c.map fun x => (axL kinds x.1, dL dims x.1)

/-- `cdC` on triples. -/
def cdT (c : List Tri) : ℕ := cprod cap (c.map fun x => dL dims x.1)

/-- `dAc` on triples. -/
def dAT (c : List Tri) : ℕ := cprod cap ((c.filter fun x => !axL kinds x.1).map fun x => dL dims x.1)

/-- `nAc` on triples. -/
def nAT (c : List Tri) : ℕ := cprod cap ((c.filter fun x => axL kinds x.1).map fun x => dL dims x.1)

/-- `walkStep` on triples, with the parameters `((cap, dims, kinds), k)`. -/
def walkT (par : (ℕ × List ℕ × List ℕ) × ℕ) (st : ℕ × ℕ) (c : List Tri) : ℕ × ℕ :=
  (min (st.1 + cdT par.1.1 par.1.2.1 c) par.1.1,
    if st.1 ≤ par.2 ∧ par.2 < st.1 + cdT par.1.1 par.1.2.1 c then
      st.1 + srcCF par.1.1 (facsT par.1.2.1 par.1.2.2 c)
        ((par.2 - st.1) / dAT par.1.1 par.1.2.1 par.1.2.2 c)
        ((par.2 - st.1) % dAT par.1.1 par.1.2.1 par.1.2.2 c)
    else st.2)

/-- `srcSF` on triples. -/
def srcSFT (Z : List (List Tri)) (k : ℕ) : ℕ := (Z.foldl (walkT ((cap, dims, kinds), k)) (0, 0)).2

/-- `srcList` on triples. -/
def srcListT (Z : List (List Tri)) (n : ℕ) : List ℕ :=
  (List.range n).map (srcSFT cap dims kinds Z)

/-- `shapeL` on triples. -/
def shapeLT (Z : List (List Tri)) : List (List Tri) :=
  Z.flatMap (fun c => List.replicate (nAT cap dims kinds c) (c.filter fun x => !axL kinds x.1)) ++
    ((auxIdx kinds dims.length).map (fun i => [((i, false, 0) : Tri)]) ++ [[]])

end Triples

section Agree

variable {cap : ℕ} {dims kinds : List ℕ}

theorem facs_eq_T (c : Component) : facs dims kinds c = facsT dims kinds (c.map toTri) := by
  simp [facs, facsT, toTri]

theorem cdC_eq_T (c : Component) : cdC cap dims c = cdT cap dims (c.map toTri) := by
  simp only [cdC, cdT, List.map_map]; rfl

theorem dAc_eq_T (c : Component) : dAc cap dims kinds c = dAT cap dims kinds (c.map toTri) := by
  simp [dAc, dAT, toTri, List.filter_map, Function.comp_def]

theorem nAc_eq_T (c : Component) : nAc cap dims kinds c = nAT cap dims kinds (c.map toTri) := by
  simp [nAc, nAT, toTri, List.filter_map, Function.comp_def]

theorem srcSF_eq_T (Z : TensorShape) (k : ℕ) :
    srcSF cap dims kinds Z k = srcSFT cap dims kinds (Z.map (List.map toTri)) k := by
  unfold srcSF srcSFT
  rw [List.foldl_map]
  congr 1
  congr 1
  funext st c
  simp only [walkStep, walkT, cdC_eq_T, facs_eq_T, dAc_eq_T]

theorem srcList_eq_T (Z : TensorShape) (n : ℕ) :
    srcList cap dims kinds Z n = srcListT cap dims kinds (Z.map (List.map toTri)) n := by
  unfold srcList srcListT
  exact List.map_congr_left fun k _ => srcSF_eq_T Z k

theorem shapeL_eq_T (Z : TensorShape) :
    (shapeL cap dims kinds Z).map (List.map toTri) =
      shapeLT cap dims kinds (Z.map (List.map toTri)) := by
  unfold shapeL shapeLT extrasL
  simp only [List.map_append, List.map_flatMap, List.flatMap_map, List.map_replicate, List.map_map]
  congr 1
  · refine List.flatMap_congr fun c _ => ?_
    rw [nAc_eq_T, List.filter_map]
    rfl

end Agree

/-! ### Certificates -/

section PT

variable {γ : Type} {enc : γ ↪ List Bool}

theorem capMul_pt : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => capMul q.1.1 q.1.2 q.2)
    (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold capMul; polytime

theorem cprod_pt : ComputableInPolyTime (fun q : ℕ × List ℕ => cprod q.1 q.2)
    (encPair encUnary (encList encUnary)) encUnary := by
  have hgrowth : PolyBounded (fun q : ℕ × List ℕ => (encPair encUnary (encList encUnary) q).length)
      (fun q => q.1 + 1) := by
    have h1 : ComputableInPolyTime (fun q : ℕ × List ℕ => q.1 + 1)
        (encPair encUnary (encList encUnary)) encUnary := by polytime
    exact h1.polyBounded
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (encP := encUnary) (par := fun q => q.1) (list := fun q => q.2) (init := fun _ => 1)
    (step := capMul) (by polytime) (by polytime) (by polytime) capMul_pt hgrowth
    fun q a y _ => by
      simp only [capMul, encUnary_apply, List.length_replicate]
      omega

@[fun_prop]
theorem cprod_pt' {cap : γ → ℕ} {l : γ → List ℕ} (hcap : ComputableInPolyTime cap enc encUnary)
    (hl : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun a => cprod (cap a) (l a)) enc encUnary :=
  cprod_pt.comp (g := fun a => (cap a, l a)) (hcap.prod hl)

/-- The encoding of the states of the source fold. -/
abbrev encSt4 : ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary encUnary))

/-- The encoding of factor data. -/
abbrev encFac : Bool × ℕ ↪ List Bool := encPair encBool encUnary

theorem srcStep_pt : ComputableInPolyTime
    (fun q : (ℕ × (ℕ × ℕ × ℕ × ℕ)) × (Bool × ℕ) => srcStep q.1.1 q.1.2 q.2)
    (encPair (encPair encUnary encSt4) encFac) encSt4 := by
  unfold srcStep; polytime

theorem srcFold_pt : ComputableInPolyTime
    (fun q : (ℕ × List (Bool × ℕ)) × ℕ × ℕ =>
      (q.1.2.reverse.foldl (srcStep q.1.1) (q.2.1, q.2.2, 0, 1)))
    (encPair (encPair encUnary (encList encFac)) (encPair encUnary encUnary)) encSt4 := by
  let E := encPair (encPair encUnary (encList encFac)) (encPair encUnary encUnary)
  have hgrowth : PolyBounded (fun q : (ℕ × List (Bool × ℕ)) × ℕ × ℕ => (E q).length)
      (fun q => 16 * q.1.1 + 64) := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × List (Bool × ℕ)) × ℕ × ℕ => 16 * q.1.1 + 64) E
        encUnary := by polytime
    exact h1.polyBounded
  have hpar : ComputableInPolyTime (fun q : (ℕ × List (Bool × ℕ)) × ℕ × ℕ => q.1.1) E encUnary := by
    polytime
  have hlist : ComputableInPolyTime (fun q : (ℕ × List (Bool × ℕ)) × ℕ × ℕ => q.1.2.reverse) E
      (encList encFac) := by polytime
  have hinit : ComputableInPolyTime
      (fun q : (ℕ × List (Bool × ℕ)) × ℕ × ℕ => ((q.2.1, q.2.2, 0, 1) : ℕ × ℕ × ℕ × ℕ)) E encSt4 := by
    polytime
  have hg : ∀ (q : (ℕ × List (Bool × ℕ)) × ℕ × ℕ) (st : ℕ × ℕ × ℕ × ℕ) (y : Bool × ℕ),
      y ∈ q.1.2.reverse → (encSt4 (srcStep q.1.1 st y)).length ≤
        (encSt4 st).length + (16 * q.1.1 + 64) := by
    intro q st y _
    have h1 : st.1 / y.2 ≤ st.1 := Nat.div_le_self _ _
    have h2 : st.2.1 / y.2 ≤ st.2.1 := Nat.div_le_self _ _
    have h3 := min_le_right (st.2.2.1 + st.1 % y.2 * st.2.2.2) q.1.1
    have h4 := min_le_right (st.2.2.1 + st.2.1 % y.2 * st.2.2.2) q.1.1
    have h5 := min_le_right (st.2.2.2 * y.2) q.1.1
    unfold srcStep
    split <;> simp only [length_encPair, encUnary_apply, List.length_replicate] <;> omega
  exact foldlWith_of_bounded_growth (encA := encFac) (encL := encList encFac) (encB := encSt4)
    (encP := encUnary) hpar hlist hinit srcStep_pt hgrowth hg

theorem srcCF_pt : ComputableInPolyTime
    (fun q : (ℕ × List (Bool × ℕ)) × ℕ × ℕ => srcCF q.1.1 q.1.2 q.2.1 q.2.2)
    (encPair (encPair encUnary (encList encFac)) (encPair encUnary encUnary)) encUnary := by
  have hf := srcFold_pt
  have hsnd : ComputableInPolyTime (fun st : ℕ × ℕ × ℕ × ℕ => st.2.2.1) encSt4 encUnary := by
    polytime
  exact hsnd.comp hf

@[fun_prop]
theorem srcCF_pt' {cap : γ → ℕ} {fs : γ → List (Bool × ℕ)} {a b : γ → ℕ}
    (hcap : ComputableInPolyTime cap enc encUnary) (hfs : ComputableInPolyTime fs enc (encList encFac))
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => srcCF (cap x) (fs x) (a x) (b x)) enc encUnary :=
  srcCF_pt.comp (g := fun x => ((cap x, fs x), a x, b x)) ((hcap.prod hfs).prod (ha.prod hb))

theorem srcFold_le (cap : ℕ) : ∀ (l : List (Bool × ℕ)) (st : ℕ × ℕ × ℕ × ℕ), st.2.2.1 ≤ cap →
    (l.foldl (srcStep cap) st).2.2.1 ≤ cap := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons y l ih =>
    intro st _
    refine ih _ ?_
    unfold srcStep
    split <;> exact min_le_right _ _

theorem srcCF_le (cap : ℕ) (fs : List (Bool × ℕ)) (a b : ℕ) : srcCF cap fs a b ≤ cap :=
  srcFold_le cap _ _ (Nat.zero_le _)

/-- The encoding of factor triples and summands. -/
abbrev encTri : Tri ↪ List Bool := encPair encUnary (encPair encBool encUnary)
abbrev encCT : List Tri ↪ List Bool := encList encTri

@[fun_prop]
theorem dL_pt' {dims : γ → List ℕ} {i : γ → ℕ} (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => dL (dims x) (i x)) enc encUnary := by
  unfold dL; polytime

@[fun_prop]
theorem axL_pt' {kinds : γ → List ℕ} {i : γ → ℕ}
    (hk : ComputableInPolyTime kinds enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => axL (kinds x) (i x)) enc encBool := by
  unfold axL; polytime

theorem facsT_pt : ComputableInPolyTime (fun q : (List ℕ × List ℕ) × List Tri => facsT q.1.1 q.1.2 q.2)
    (encPair (encPair (encList encUnary) (encList encUnary)) encCT) (encList encFac) := by
  unfold facsT; polytime

@[fun_prop]
theorem facsT_pt' {dims kinds : γ → List ℕ} {c : γ → List Tri}
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hk : ComputableInPolyTime kinds enc (encList encUnary)) (hc : ComputableInPolyTime c enc encCT) :
    ComputableInPolyTime (fun x => facsT (dims x) (kinds x) (c x)) enc (encList encFac) :=
  facsT_pt.comp (g := fun x => ((dims x, kinds x), c x)) ((hd.prod hk).prod hc)

theorem cdT_pt : ComputableInPolyTime (fun q : (ℕ × List ℕ) × List Tri => cdT q.1.1 q.1.2 q.2)
    (encPair (encPair encUnary (encList encUnary)) encCT) encUnary := by
  unfold cdT; polytime

@[fun_prop]
theorem cdT_pt' {cap : γ → ℕ} {dims : γ → List ℕ} {c : γ → List Tri}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary)) (hc : ComputableInPolyTime c enc encCT) :
    ComputableInPolyTime (fun x => cdT (cap x) (dims x) (c x)) enc encUnary :=
  cdT_pt.comp (g := fun x => ((cap x, dims x), c x)) ((hcap.prod hd).prod hc)

theorem dAT_pt : ComputableInPolyTime
    (fun q : (ℕ × List ℕ × List ℕ) × List Tri => dAT q.1.1 q.1.2.1 q.1.2.2 q.2)
    (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encCT) encUnary := by
  unfold dAT; polytime

@[fun_prop]
theorem dAT_pt' {cap : γ → ℕ} {dims kinds : γ → List ℕ} {c : γ → List Tri}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hk : ComputableInPolyTime kinds enc (encList encUnary)) (hc : ComputableInPolyTime c enc encCT) :
    ComputableInPolyTime (fun x => dAT (cap x) (dims x) (kinds x) (c x)) enc encUnary :=
  dAT_pt.comp (g := fun x => ((cap x, dims x, kinds x), c x)) ((hcap.prod (hd.prod hk)).prod hc)

theorem nAT_pt : ComputableInPolyTime
    (fun q : (ℕ × List ℕ × List ℕ) × List Tri => nAT q.1.1 q.1.2.1 q.1.2.2 q.2)
    (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encCT) encUnary := by
  unfold nAT; polytime

@[fun_prop]
theorem nAT_pt' {cap : γ → ℕ} {dims kinds : γ → List ℕ} {c : γ → List Tri}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hk : ComputableInPolyTime kinds enc (encList encUnary)) (hc : ComputableInPolyTime c enc encCT) :
    ComputableInPolyTime (fun x => nAT (cap x) (dims x) (kinds x) (c x)) enc encUnary :=
  nAT_pt.comp (g := fun x => ((cap x, dims x, kinds x), c x)) ((hcap.prod (hd.prod hk)).prod hc)

/-- The encoding of the parameters of the walk. -/
abbrev encWP : (ℕ × List ℕ × List ℕ) × ℕ ↪ List Bool :=
  encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encUnary

theorem walkT_pt : ComputableInPolyTime
    (fun q : (((ℕ × List ℕ × List ℕ) × ℕ) × (ℕ × ℕ)) × List Tri => walkT q.1.1 q.1.2 q.2)
    (encPair (encPair encWP (encPair encUnary encUnary)) encCT) (encPair encUnary encUnary) := by
  unfold walkT; polytime

theorem srcSFT_pt : ComputableInPolyTime
    (fun q : (ℕ × List ℕ × List ℕ) × List (List Tri) × ℕ => srcSFT q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
    (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
      (encPair (encList encCT) encUnary)) encUnary := by
  let E := encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
      (encPair (encList encCT) encUnary)
  have hgrowth : PolyBounded (fun q : (ℕ × List ℕ × List ℕ) × List (List Tri) × ℕ => (E q).length)
      (fun q => 16 * q.1.1 + 64) := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × List (List Tri) × ℕ =>
        16 * q.1.1 + 64) E encUnary := by polytime
    exact h1.polyBounded
  have hpar : ComputableInPolyTime
      (fun q : (ℕ × List ℕ × List ℕ) × List (List Tri) × ℕ => ((q.1.1, q.1.2.1, q.1.2.2), q.2.2)) E
      encWP := by polytime
  have hlist : ComputableInPolyTime (fun q : (ℕ × List ℕ × List ℕ) × List (List Tri) × ℕ => q.2.1)
      E (encList encCT) := by polytime
  have hinit : ComputableInPolyTime
      (fun _ : (ℕ × List ℕ × List ℕ) × List (List Tri) × ℕ => ((0, 0) : ℕ × ℕ)) E
      (encPair encUnary encUnary) := by polytime
  have hg : ∀ (q : (ℕ × List ℕ × List ℕ) × List (List Tri) × ℕ) (st : ℕ × ℕ) (c : List Tri),
      c ∈ q.2.1 → (encPair encUnary encUnary
        (walkT ((q.1.1, q.1.2.1, q.1.2.2), q.2.2) st c)).length ≤
        (encPair encUnary encUnary st).length + (16 * q.1.1 + 64) := by
    intro q st c _
    have h1 := min_le_right (st.1 + cdT q.1.1 q.1.2.1 c) q.1.1
    have h2 := srcCF_le q.1.1 (facsT q.1.2.1 q.1.2.2 c)
      ((q.2.2 - st.1) / dAT q.1.1 q.1.2.1 q.1.2.2 c) ((q.2.2 - st.1) % dAT q.1.1 q.1.2.1 q.1.2.2 c)
    unfold walkT
    split <;> simp only [length_encPair, encUnary_apply, List.length_replicate] <;> omega
  have h := foldlWith_of_bounded_growth (encA := encCT) (encL := encList encCT)
    (encB := encPair encUnary encUnary) (encP := encWP) hpar hlist hinit walkT_pt hgrowth hg
  have hsnd : ComputableInPolyTime (fun st : ℕ × ℕ => st.2) (encPair encUnary encUnary) encUnary :=
    by polytime
  exact hsnd.comp h

@[fun_prop]
theorem srcSFT_pt' {cap : γ → ℕ} {dims kinds : γ → List ℕ} {Z : γ → List (List Tri)} {k : γ → ℕ}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hd : ComputableInPolyTime dims enc (encList encUnary))
    (hk : ComputableInPolyTime kinds enc (encList encUnary))
    (hZ : ComputableInPolyTime Z enc (encList encCT)) (hkk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => srcSFT (cap x) (dims x) (kinds x) (Z x) (k x)) enc encUnary :=
  srcSFT_pt.comp (g := fun x => ((cap x, dims x, kinds x), Z x, k x))
    ((hcap.prod (hd.prod hk)).prod (hZ.prod hkk))

theorem srcListT_pt : ComputableInPolyTime
    (fun q : (ℕ × List ℕ × List ℕ) × List (List Tri) × ℕ =>
      srcListT q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
    (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
      (encPair (encList encCT) encUnary)) (encList encUnary) := by
  unfold srcListT; polytime

theorem shapeLT_pt : ComputableInPolyTime
    (fun q : (ℕ × List ℕ × List ℕ) × List (List Tri) => shapeLT q.1.1 q.1.2.1 q.1.2.2 q.2)
    (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList encCT))
    (encList encCT) := by
  unfold shapeLT auxIdx; polytime

theorem vmapL_pt : ComputableInPolyTime (fun q : (List ℕ × ℕ) × FVec => vmapL q.1.1 q.1.2 q.2)
    (encPair (encPair (encList encUnary) encUnary) QTMTInst.encFVec) QTMTInst.encFVec := by
  unfold vmapL; polytime

theorem extraDim_eq (dims kinds : List ℕ) :
    extraDim dims kinds = MTC.Alg.sumL ((auxIdx kinds dims.length).map fun i => dims.getD i 0) + 1 :=
  rfl

theorem extraDim_pt : ComputableInPolyTime (fun q : List ℕ × List ℕ => extraDim q.1 q.2)
    (encPair (encList encUnary) (encList encUnary)) encUnary := by
  have := MTC.Alg.sumL_polyTime
  simp only [extraDim_eq]
  unfold auxIdx axL
  polytime

end PT

/-! ### The call -/

/-- The cap, from the tuple form of the instance. -/
def capT (t : QTMTInst.Tuple) : ℕ := t.2.2.2.2.2.2.2.2.2.1.length + 1

/-- The source coordinates, from the tuple form of the instance and the kinds. -/
def srcT (t : QTMTInst.Tuple) (kinds : List ℕ) : List ℕ :=
  srcListT (capT t) t.2.2.2.1 kinds t.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1.length

/-- The tuple form of `evInst`. -/
def evTup (t : QTMTInst.Tuple) (kinds : List ℕ) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, shapeLT (capT t) t.2.2.2.1 kinds t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1.map (vmapL (srcT t kinds) (extraDim t.2.2.2.1 kinds)),
    t.2.2.2.2.2.2.2.1.map (vmapL (srcT t kinds) (extraDim t.2.2.2.1 kinds)),
    t.2.2.2.2.2.2.2.2.1.map (vmapL (srcT t kinds) (extraDim t.2.2.2.1 kinds)),
    vmapL (srcT t kinds) (extraDim t.2.2.2.1 kinds) t.2.2.2.2.2.2.2.2.2.1,
    vmapL (srcT t kinds) (extraDim t.2.2.2.1 kinds) t.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2 ^ 4)

/-- The tuple form of `evBook`. -/
def evBookT (t : QTMTInst.Tuple) (bk : Book) : Book :=
  (bk.1, bk.2.1, List.range t.2.2.2.1.length,
    (shapeLT (capT t) t.2.2.2.1 bk.1 t.2.2.2.2.2.1).map (fun c => List.range c.length),
    MTC.Alg.sumL ((auxIdx bk.1 t.2.2.2.1.length).map fun i => (bk.2.1.getD i []).length) + 2,
    bk.2.2.2.2.2 + MTC.Alg.sumL t.2.2.2.1)

theorem shape_tuple (I : QTMTInst) :
    (QTMTInst.equivTuple I).2.2.2.2.2.1 = I.shape.map (List.map toTri) := rfl

theorem evTup_eq (I : QTMTInst) (kinds : List ℕ) :
    QTMTInst.equivTuple (evInst I kinds) = evTup (QTMTInst.equivTuple I) kinds := by
  have hsrc : srcQ I kinds = srcT (QTMTInst.equivTuple I) kinds := by
    unfold srcQ srcT
    rw [srcList_eq_T, ← shape_tuple]
    rfl
  have hvm : vmQ I kinds = vmapL (srcT (QTMTInst.equivTuple I) kinds) (extraDim I.dims kinds) := by
    unfold vmQ exQ; rw [hsrc]
  have hsh : (shapeQ I kinds).map (List.map fun f => (f.idx, f.dual, f.twist)) =
      shapeLT (capT (QTMTInst.equivTuple I)) I.dims kinds
        (I.shape.map (List.map fun f => (f.idx, f.dual, f.twist))) := by
    unfold shapeQ; exact shapeL_eq_T I.shape
  show ((I.field.p, I.field.poly), I.m, I.gens, I.dims, I.reps,
    (shapeQ I kinds).map (List.map fun f => (f.idx, f.dual, f.twist)), I.P.map (vmQ I kinds),
    I.N.map (vmQ I kinds), I.c.map (vmQ I kinds), vmQ I kinds I.x, vmQ I kinds I.y,
    I.budget ^ 4) = _
  rw [hsh, hvm]
  rfl

theorem evBook_eq (f : CallSt) : evBook f = evBookT (QTMTInst.equivTuple f.1) f.2 := by
  have hsh : (shapeQ f.1 f.2.1).map (List.map toTri) =
      shapeLT (capT (QTMTInst.equivTuple f.1)) f.1.dims f.2.1 (f.1.shape.map (List.map toTri)) := by
    unfold shapeQ
    rw [shapeL_eq_T]
    rfl
  have hlen : (shapeQ f.1 f.2.1).map (fun c => List.range c.length) =
      (shapeLT (capT (QTMTInst.equivTuple f.1)) f.1.dims f.2.1
        (f.1.shape.map (List.map toTri))).map (fun c => List.range c.length) := by
    rw [← hsh, List.map_map]
    simp [Function.comp_def]
  simp only [evBook, evBookT, hlen]
  rfl

section PT2

/-- Instances from their tuples. -/
theorem ofTuple_pt :
    ComputableInPolyTime QTMTInst.equivTuple.symm encQT QTMTInst.enc :=
  ComputableInPolyTime.of_eq fun t => by
    simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem srcT_pt : ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ => srcT q.1 q.2)
    (encPair encQT (encList encUnary)) (encList encUnary) := by
  have h := srcListT_pt
  have h1 : ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ =>
      ((capT q.1, q.1.2.2.2.1, q.2), q.1.2.2.2.2.2.1, q.1.2.2.2.2.2.2.2.2.2.1.length))
      (encPair encQT (encList encUnary))
      (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
        (encPair (encList encCT) encUnary)) := by
    clear h; unfold capT; polytime
  exact h.comp (g := fun q : QTMTInst.Tuple × List ℕ =>
    ((capT q.1, q.1.2.2.2.1, q.2), q.1.2.2.2.2.2.1, q.1.2.2.2.2.2.2.2.2.2.1.length)) h1

theorem evTup_pt : ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ => evTup q.1 q.2)
    (encPair encQT (encList encUnary)) encQT := by
  have hs := srcT_pt
  have hsh := shapeLT_pt
  have hv := vmapL_pt
  have he := extraDim_pt
  have hsh' : ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ =>
      shapeLT (capT q.1) q.1.2.2.2.1 q.2 q.1.2.2.2.2.2.1) (encPair encQT (encList encUnary))
      (encList encCT) :=
    hsh.comp (g := fun q : QTMTInst.Tuple × List ℕ =>
      ((capT q.1, q.1.2.2.2.1, q.2), q.1.2.2.2.2.2.1)) (by clear hs hsh hv he; unfold capT; polytime)
  have he' : ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ => extraDim q.1.2.2.2.1 q.2)
      (encPair encQT (encList encUnary)) encUnary :=
    he.comp (g := fun q : QTMTInst.Tuple × List ℕ => (q.1.2.2.2.1, q.2))
      (by clear hs hsh hv he hsh'; polytime)
  have hvm : ComputableInPolyTime (fun p : (QTMTInst.Tuple × List ℕ) × FVec =>
      vmapL (srcT p.1.1 p.1.2) (extraDim p.1.1.2.2.2.1 p.1.2) p.2)
      (encPair (encPair encQT (encList encUnary)) QTMTInst.encFVec) QTMTInst.encFVec :=
    hv.comp (g := fun p : (QTMTInst.Tuple × List ℕ) × FVec =>
      ((srcT p.1.1 p.1.2, extraDim p.1.1.2.2.2.1 p.1.2), p.2))
      (((hs.comp (fst _ _)).prod (he'.comp (fst _ _))).prod (snd _ _))
  have hmapL : ∀ (sel : QTMTInst.Tuple → List FVec),
      ComputableInPolyTime sel encQT (encList QTMTInst.encFVec) →
      ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ =>
        (sel q.1).map (vmapL (srcT q.1 q.2) (extraDim q.1.2.2.2.1 q.2)))
        (encPair encQT (encList encUnary)) (encList QTMTInst.encFVec) := fun sel hsel =>
    mapWith (f := fun p : (QTMTInst.Tuple × List ℕ) × FVec =>
      vmapL (srcT p.1.1 p.1.2) (extraDim p.1.1.2.2.2.1 p.1.2) p.2) hvm id' (hsel.comp (fst _ _))
  have hP := hmapL (fun t => t.2.2.2.2.2.2.1) (by polytime)
  have hN := hmapL (fun t => t.2.2.2.2.2.2.2.1) (by polytime)
  have hc := hmapL (fun t => t.2.2.2.2.2.2.2.2.1) (by polytime)
  have hx : ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ =>
      vmapL (srcT q.1 q.2) (extraDim q.1.2.2.2.1 q.2) q.1.2.2.2.2.2.2.2.2.2.1)
      (encPair encQT (encList encUnary)) QTMTInst.encFVec :=
    hvm.comp (g := fun q : QTMTInst.Tuple × List ℕ => (q, q.1.2.2.2.2.2.2.2.2.2.1))
      (id'.prod (by polytime))
  have hy : ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ =>
      vmapL (srcT q.1 q.2) (extraDim q.1.2.2.2.1 q.2) q.1.2.2.2.2.2.2.2.2.2.2.1)
      (encPair encQT (encList encUnary)) QTMTInst.encFVec :=
    hvm.comp (g := fun q : QTMTInst.Tuple × List ℕ => (q, q.1.2.2.2.2.2.2.2.2.2.2.1))
      (id'.prod (by polytime))
  have hb : ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ => q.1.2.2.2.2.2.2.2.2.2.2.2 ^ 4)
      (encPair encQT (encList encUnary)) encUnary := by polytime
  have h1 : ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ => q.1.1)
      (encPair encQT (encList encUnary)) (encPair encUnary (encList encUnary)) := by polytime
  have h2 : ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ => q.1.2.1)
      (encPair encQT (encList encUnary)) encUnary := by polytime
  have h3 : ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ => q.1.2.2.1)
      (encPair encQT (encList encUnary)) (encList (encList encUnary)) := by polytime
  have h4 : ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ => q.1.2.2.2.1)
      (encPair encQT (encList encUnary)) (encList encUnary) := by polytime
  have h5 : ComputableInPolyTime (fun q : QTMTInst.Tuple × List ℕ => q.1.2.2.2.2.1)
      (encPair encQT (encList encUnary)) (encList (encList QTMTInst.encFMat)) := by polytime
  exact h1.prod (h2.prod (h3.prod (h4.prod (h5.prod (hsh'.prod (hP.prod (hN.prod (hc.prod
    (hx.prod (hy.prod hb))))))))))

/-- **The call with two positions is computable in polynomial time.** -/
theorem evCall_polyTime : ComputableInPolyTime evCall encCallSt encCallSt := by
  have ht := tupleC_polyTime
  have hk : ComputableInPolyTime (fun f : CallSt => f.2.1) encCallSt (encList encUnary) := by
    polytime
  have h1 : ComputableInPolyTime (fun f : CallSt => evInst f.1 f.2.1) encCallSt QTMTInst.enc := by
    have e : (fun f : CallSt => evInst f.1 f.2.1) =
        fun f => QTMTInst.equivTuple.symm (evTup (QTMTInst.equivTuple f.1) f.2.1) := by
      funext f; rw [← evTup_eq, Equiv.symm_apply_apply]
    rw [e]
    exact ofTuple_pt.comp (evTup_pt.comp (g := fun f : CallSt => (QTMTInst.equivTuple f.1, f.2.1))
      (ht.prod hk))
  have h2 : ComputableInPolyTime (fun f : CallSt => evBook f) encCallSt encBook := by
    have e : (fun f : CallSt => evBook f) = fun f => evBookT (QTMTInst.equivTuple f.1) f.2 := by
      funext f; exact evBook_eq f
    rw [e]
    have hsh := shapeLT_pt
    have hs := MTC.Alg.sumL_polyTime
    have hb : ComputableInPolyTime (fun f : CallSt => f.2) encCallSt encBook := by polytime
    have hsh' : ComputableInPolyTime (fun f : CallSt =>
        shapeLT (capT (QTMTInst.equivTuple f.1)) (QTMTInst.equivTuple f.1).2.2.2.1 f.2.1
          (QTMTInst.equivTuple f.1).2.2.2.2.2.1) encCallSt (encList encCT) :=
      hsh.comp (g := fun f : CallSt => ((capT (QTMTInst.equivTuple f.1),
        (QTMTInst.equivTuple f.1).2.2.2.1, f.2.1), (QTMTInst.equivTuple f.1).2.2.2.2.2.1))
        (by clear hsh hs hb; unfold capT; polytime)
    clear hsh
    have hlen : ComputableInPolyTime (fun p : List (List ℕ) × ℕ => (p.1.getD p.2 []).length)
        (encPair (encList (encList encUnary)) encUnary) encUnary :=
      (length_list encUnary).comp (listGetDWithInput (encA := encList encUnary) (fst _ _)
        (snd _ _) [])
    have haux : ComputableInPolyTime (fun f : CallSt =>
        auxIdx f.2.1 (QTMTInst.equivTuple f.1).2.2.2.1.length) encCallSt (encList encUnary) := by
      clear hlen hsh' hs hb; unfold auxIdx axL; polytime
    have hblk : ComputableInPolyTime (fun f : CallSt =>
        (auxIdx f.2.1 (QTMTInst.equivTuple f.1).2.2.2.1.length).map
          fun i => (f.2.2.1.getD i []).length) encCallSt (encList encUnary) :=
      mapWith (f := fun p : List (List ℕ) × ℕ => (p.1.getD p.2 []).length) hlen
        (by clear hlen haux hsh' hs hb; polytime) haux
    clear hlen haux
    unfold evBookT
    polytime
  exact h1.prod h2

end PT2

end GroupIso.Deg2.W3Eval
