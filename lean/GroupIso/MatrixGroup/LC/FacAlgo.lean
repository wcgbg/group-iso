import GroupIso.MatrixGroup.LC.FacSteps

/-!
# `app:matrix-links`: the algorithm

`app:matrix-links` (proof of `app:matrix-links`). The construction of the factors of
`C = O_p(H)·[M_blk, M_blk]`, composed from four sub-algorithms (passed as parameters): generators
of `M_blk` (`mblkA`, `fac_mblk`), central elements of local components (`centA`,
`fac_central`), the derived subgroup (`derA`, `fac_derived`) and the centrality test (`cenT`,
`fac_central_test`). On an instance `J` with `t` blocks:

1. `ncOf`: the blocks on which `M_blk` is noncentral (a generator fails the test);
2. `jGens J s`: the kernel `J_s` of `M_blk → S_s/Z(S_s)` (`app:matrix-links`);
3. `clsOf J s`: the diagonal class of `s`, the noncentral blocks `j` with `J_s ≤ J_j`, i.e.
   `J_s = J_j` (`app:matrix-links`, mutual generator membership); `repsOf`: the blocks that are
   the first of their class;
4. for a representative `s` with class `I` (`factorOf`): `R_I = ⋂_{j ∉ I} J_j` (`rGens`),
   `Q_I = O_p(H)·[R_I, R_I]` (`qGens`) and its centre, the elements of `Q_I` central in the
   local components of `I` (`app:matrix-links`).

`facAlg_polyTime` (proved): the composite runs in polynomial time when the four sub-algorithms
do.
-/

namespace GroupIso.MatrixGroup.LCLinks

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MatrixGroup.LC

section Alg

variable (mblkA : LinksInst → List FMat) (centA : (LinksInst × List FMat) × List ℕ → List FMat)
  (derA : MatGrpInst × List FMat → List FMat) (cenT : (LinksInst × FMat) × ℕ → Bool)

/-- The number of blocks. -/
abbrev tOf (J : LinksInst) : ℕ := FlagOut.t J.base.flag

/-- All listed elements pass the centrality test at block `j`. -/
def cenAll (J : LinksInst) (gs : List FMat) (j : ℕ) : Bool := gs.all fun M => cenT ((J, M), j)

/-- The blocks on which `M_blk` is noncentral. -/
def ncOf (J : LinksInst) : List ℕ :=
  (List.range (tOf J)).filter fun s => !cenAll cenT J (mblkA J) s

/-- Generators of the kernel `J_s` of `M_blk → S_s/Z(S_s)`. -/
def jGens (J : LinksInst) (s : ℕ) : List FMat := centA ((J, mblkA J), [s])

/-- The diagonal class of `s`: the noncentral blocks `j` with `J_s ≤ J_j`. -/
def clsOf (J : LinksInst) (s : ℕ) : List ℕ :=
  (ncOf mblkA cenT J).filter fun j => cenAll cenT J (jGens mblkA centA J s) j

/-- The representatives: the noncentral blocks that come first in their class. -/
def repsOf (J : LinksInst) : List ℕ :=
  (ncOf mblkA cenT J).filter fun s => decide ((clsOf mblkA centA cenT J s).headD 0 = s)

/-- Generators of `R_I = ⋂_{j ∉ I} J_j` for the class `I` of `s`. -/
def rGens (J : LinksInst) (s : ℕ) : List FMat :=
  centA ((J, mblkA J), (List.range (tOf J)).filter fun j =>
    !(clsOf mblkA centA cenT J s).contains j)

/-- Generators of `Q_I = O_p(H)·[R_I, R_I]` for the class `I` of `s`. -/
def qGens (J : LinksInst) (s : ℕ) : List FMat := derA (J.base.base, rGens mblkA centA cenT J s)

/-- The factor of the class of `s`: its support, generators of `Q_I` and of its centre. -/
def factorOf (J : LinksInst) (s : ℕ) : FactorOut :=
  (clsOf mblkA centA cenT J s, qGens mblkA centA derA cenT J s,
    centA ((J, qGens mblkA centA derA cenT J s), clsOf mblkA centA cenT J s))

/-- **The algorithm of `app:matrix-links`.** -/
def facAlg (J : LinksInst) : List FactorOut :=
  (repsOf mblkA centA cenT J).map (factorOf mblkA centA derA cenT J)

end Alg

/-! ### Polynomial time -/

section PolyTime

variable {mblkA : LinksInst → List FMat} {centA : (LinksInst × List FMat) × List ℕ → List FMat}
  {derA : MatGrpInst × List FMat → List FMat} {cenT : (LinksInst × FMat) × ℕ → Bool}

theorem linksTuple_polyTime : ComputableInPolyTime LinksInst.equivTuple LinksInst.enc
    (encPair LargeCompInst.enc (encList encLocalOut)) :=
  of_eq fun _ => rfl

theorem linksBase_polyTime : ComputableInPolyTime (fun J : LinksInst => J.base) LinksInst.enc
    LargeCompInst.enc :=
  (fst _ _).comp linksTuple_polyTime

theorem tOf_polyTime : ComputableInPolyTime tOf LinksInst.enc encUnary :=
  t_polyTime.comp (flag_polyTime.comp linksBase_polyTime)

theorem matBase_polyTime : ComputableInPolyTime (fun J : LinksInst => J.base.base) LinksInst.enc
    MatGrpInst.enc :=
  base_polyTime.comp linksBase_polyTime

theorem range_tOf_polyTime : ComputableInPolyTime (fun J : LinksInst => List.range (tOf J))
    LinksInst.enc (encList encUnary) :=
  range.comp tOf_polyTime

theorem cenAll_polyTime
    (hcenT : ComputableInPolyTime cenT (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary)
      encBool) :
    ComputableInPolyTime (fun x : (LinksInst × List FMat) × ℕ => cenAll cenT x.1.1 x.1.2 x.2)
      (encPair (encPair LinksInst.enc (encList QTMTInst.encFMat)) encUnary) encBool :=
  allWith (test := fun q : (LinksInst × ℕ) × FMat => cenT ((q.1.1, q.2), q.1.2))
    (par := fun x : (LinksInst × List FMat) × ℕ => (x.1.1, x.2))
    (list := fun x : (LinksInst × List FMat) × ℕ => x.1.2)
    (hcenT.comp (g := fun q : (LinksInst × ℕ) × FMat => ((q.1.1, q.2), q.1.2))
      ((((fst _ _).comp (fst _ _)).prod (snd _ _)).prod ((snd _ _).comp (fst _ _))))
    (((fst _ _).comp (fst _ _)).prod (snd _ _)) ((snd _ _).comp (fst _ _))

theorem ncOf_polyTime (hmblkA : ComputableInPolyTime mblkA LinksInst.enc
      (encList QTMTInst.encFMat))
    (hcenT : ComputableInPolyTime cenT (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary)
      encBool) :
    ComputableInPolyTime (ncOf mblkA cenT) LinksInst.enc (encList encUnary) := by
  have htest : ComputableInPolyTime (fun p : LinksInst × ℕ => !cenAll cenT p.1 (mblkA p.1) p.2)
      (encPair LinksInst.enc encUnary) encBool :=
    bool_not.comp (g := fun p : LinksInst × ℕ => cenAll cenT p.1 (mblkA p.1) p.2)
      ((cenAll_polyTime hcenT).comp (g := fun p : LinksInst × ℕ => ((p.1, mblkA p.1), p.2))
        (((fst _ _).prod (hmblkA.comp (fst _ _))).prod (snd _ _)))
  exact filterWithInput (test := fun J s => !cenAll cenT J (mblkA J) s) range_tOf_polyTime htest

theorem jGens_polyTime (hmblkA : ComputableInPolyTime mblkA LinksInst.enc
      (encList QTMTInst.encFMat))
    (hcentA : ComputableInPolyTime centA
      (encPair (encPair LinksInst.enc (encList QTMTInst.encFMat)) (encList encUnary))
      (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun p : LinksInst × ℕ => jGens mblkA centA p.1 p.2)
      (encPair LinksInst.enc encUnary) (encList QTMTInst.encFMat) :=
  hcentA.comp (g := fun p : LinksInst × ℕ => ((p.1, mblkA p.1), [p.2]))
    (((fst _ _).prod (hmblkA.comp (fst _ _))).prod
      ((cons encUnary).comp (g := fun p : LinksInst × ℕ => (p.2, ([] : List ℕ)))
        ((snd _ _).prod (const []))))

theorem clsOf_polyTime (hmblkA : ComputableInPolyTime mblkA LinksInst.enc
      (encList QTMTInst.encFMat))
    (hcentA : ComputableInPolyTime centA
      (encPair (encPair LinksInst.enc (encList QTMTInst.encFMat)) (encList encUnary))
      (encList QTMTInst.encFMat))
    (hcenT : ComputableInPolyTime cenT (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary)
      encBool) :
    ComputableInPolyTime (fun p : LinksInst × ℕ => clsOf mblkA centA cenT p.1 p.2)
      (encPair LinksInst.enc encUnary) (encList encUnary) := by
  have htest : ComputableInPolyTime (fun q : (LinksInst × ℕ) × ℕ =>
      cenAll cenT q.1.1 (jGens mblkA centA q.1.1 q.1.2) q.2)
      (encPair (encPair LinksInst.enc encUnary) encUnary) encBool :=
    (cenAll_polyTime hcenT).comp (g := fun q : (LinksInst × ℕ) × ℕ =>
      ((q.1.1, jGens mblkA centA q.1.1 q.1.2), q.2))
      ((((fst _ _).comp (fst _ _)).prod ((jGens_polyTime hmblkA hcentA).comp (fst _ _))).prod
        (snd _ _))
  exact filterWith (test := fun q : (LinksInst × ℕ) × ℕ =>
      cenAll cenT q.1.1 (jGens mblkA centA q.1.1 q.1.2) q.2) (par := id)
    (list := fun p : LinksInst × ℕ => ncOf mblkA cenT p.1) htest id'
    ((ncOf_polyTime hmblkA hcenT).comp (fst _ _))

theorem repsOf_polyTime (hmblkA : ComputableInPolyTime mblkA LinksInst.enc
      (encList QTMTInst.encFMat))
    (hcentA : ComputableInPolyTime centA
      (encPair (encPair LinksInst.enc (encList QTMTInst.encFMat)) (encList encUnary))
      (encList QTMTInst.encFMat))
    (hcenT : ComputableInPolyTime cenT (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary)
      encBool) :
    ComputableInPolyTime (repsOf mblkA centA cenT) LinksInst.enc (encList encUnary) := by
  have htest : ComputableInPolyTime (fun p : LinksInst × ℕ =>
      decide ((clsOf mblkA centA cenT p.1 p.2).headD 0 = p.2))
      (encPair LinksInst.enc encUnary) encBool :=
    decide_eq' (listHeadDWithInput (clsOf_polyTime hmblkA hcentA hcenT) (const 0)) (snd _ _)
  exact filterWithInput (test := fun J s => decide ((clsOf mblkA centA cenT J s).headD 0 = s))
    (ncOf_polyTime hmblkA hcenT) htest

theorem rGens_polyTime (hmblkA : ComputableInPolyTime mblkA LinksInst.enc
      (encList QTMTInst.encFMat))
    (hcentA : ComputableInPolyTime centA
      (encPair (encPair LinksInst.enc (encList QTMTInst.encFMat)) (encList encUnary))
      (encList QTMTInst.encFMat))
    (hcenT : ComputableInPolyTime cenT (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary)
      encBool) :
    ComputableInPolyTime (fun p : LinksInst × ℕ => rGens mblkA centA cenT p.1 p.2)
      (encPair LinksInst.enc encUnary) (encList QTMTInst.encFMat) := by
  have htest : ComputableInPolyTime (fun q : (LinksInst × ℕ) × ℕ =>
      !(clsOf mblkA centA cenT q.1.1 q.1.2).contains q.2)
      (encPair (encPair LinksInst.enc encUnary) encUnary) encBool :=
    bool_not.comp (g := fun q : (LinksInst × ℕ) × ℕ =>
      (clsOf mblkA centA cenT q.1.1 q.1.2).contains q.2)
      (contains ((clsOf_polyTime hmblkA hcentA hcenT).comp (fst _ _)) (snd _ _))
  have hlist : ComputableInPolyTime (fun p : LinksInst × ℕ => (List.range (tOf p.1)).filter
      fun j => !(clsOf mblkA centA cenT p.1 p.2).contains j)
      (encPair LinksInst.enc encUnary) (encList encUnary) :=
    filterWith (test := fun q : (LinksInst × ℕ) × ℕ =>
        !(clsOf mblkA centA cenT q.1.1 q.1.2).contains q.2) (par := id)
      (list := fun p : LinksInst × ℕ => List.range (tOf p.1)) htest id'
      (range_tOf_polyTime.comp (fst _ _))
  exact hcentA.comp (g := fun p : LinksInst × ℕ => ((p.1, mblkA p.1), (List.range (tOf p.1)).filter
      fun j => !(clsOf mblkA centA cenT p.1 p.2).contains j))
    (((fst _ _).prod (hmblkA.comp (fst _ _))).prod hlist)

theorem qGens_polyTime (hmblkA : ComputableInPolyTime mblkA LinksInst.enc
      (encList QTMTInst.encFMat))
    (hcentA : ComputableInPolyTime centA
      (encPair (encPair LinksInst.enc (encList QTMTInst.encFMat)) (encList encUnary))
      (encList QTMTInst.encFMat))
    (hderA : ComputableInPolyTime derA (encPair MatGrpInst.enc (encList QTMTInst.encFMat))
      (encList QTMTInst.encFMat))
    (hcenT : ComputableInPolyTime cenT (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary)
      encBool) :
    ComputableInPolyTime (fun p : LinksInst × ℕ => qGens mblkA centA derA cenT p.1 p.2)
      (encPair LinksInst.enc encUnary) (encList QTMTInst.encFMat) :=
  hderA.comp (g := fun p : LinksInst × ℕ => (p.1.base.base, rGens mblkA centA cenT p.1 p.2))
    ((matBase_polyTime.comp (fst _ _)).prod (rGens_polyTime hmblkA hcentA hcenT))

theorem factorOf_polyTime (hmblkA : ComputableInPolyTime mblkA LinksInst.enc
      (encList QTMTInst.encFMat))
    (hcentA : ComputableInPolyTime centA
      (encPair (encPair LinksInst.enc (encList QTMTInst.encFMat)) (encList encUnary))
      (encList QTMTInst.encFMat))
    (hderA : ComputableInPolyTime derA (encPair MatGrpInst.enc (encList QTMTInst.encFMat))
      (encList QTMTInst.encFMat))
    (hcenT : ComputableInPolyTime cenT (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary)
      encBool) :
    ComputableInPolyTime (fun p : LinksInst × ℕ => factorOf mblkA centA derA cenT p.1 p.2)
      (encPair LinksInst.enc encUnary) encFactorOut := by
  have hq := qGens_polyTime hmblkA hcentA hderA hcenT
  have hc := clsOf_polyTime hmblkA hcentA hcenT
  have hz : ComputableInPolyTime (fun p : LinksInst × ℕ =>
      centA ((p.1, qGens mblkA centA derA cenT p.1 p.2), clsOf mblkA centA cenT p.1 p.2))
      (encPair LinksInst.enc encUnary) (encList QTMTInst.encFMat) :=
    hcentA.comp (g := fun p : LinksInst × ℕ =>
      ((p.1, qGens mblkA centA derA cenT p.1 p.2), clsOf mblkA centA cenT p.1 p.2))
      (((fst _ _).prod hq).prod hc)
  exact hc.prod (hq.prod hz)

/-- **Polynomial time of the algorithm of `app:matrix-links`.** -/
theorem facAlg_polyTime (hmblkA : ComputableInPolyTime mblkA LinksInst.enc
      (encList QTMTInst.encFMat))
    (hcentA : ComputableInPolyTime centA
      (encPair (encPair LinksInst.enc (encList QTMTInst.encFMat)) (encList encUnary))
      (encList QTMTInst.encFMat))
    (hderA : ComputableInPolyTime derA (encPair MatGrpInst.enc (encList QTMTInst.encFMat))
      (encList QTMTInst.encFMat))
    (hcenT : ComputableInPolyTime cenT (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary)
      encBool) :
    ComputableInPolyTime (facAlg mblkA centA derA cenT) LinksInst.enc (encList encFactorOut) :=
  mapWithInput (f := fun J s => factorOf mblkA centA derA cenT J s)
    (repsOf_polyTime hmblkA hcentA hcenT) (factorOf_polyTime hmblkA hcentA hderA hcenT)

end PolyTime

end GroupIso.MatrixGroup.LCLinks
