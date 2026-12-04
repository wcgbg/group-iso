import GroupIso.MatrixGroup.LC.Defs

/-!
# `thm:large-component`: the algorithm

`thm:large-component`, proof `thm:large-component`. The algorithm of `thm:large-component`, composed
from five sub-algorithms (passed as parameters): the local step `locA` (item 1, one block), the
construction `lnk` of `app:matrix-links` (item 2), the classical recognition `clsA` (natural
coordinates of one block), the size test `bigA` (one factor) and the link step `lkA` (one pair
of blocks of one factor). On an instance `J`:

1. `locOf`: the local outputs of the blocks `0, …, t - 1` (item 1);
2. `facOf`: the factors of the central product `C` (item 2);
3. `selOf`: the selected factors, those whose blocks are all classical (`clsA` answers) and whose
   central quotient exceeds the threshold (`bigA`) (`thm:large-component`);
4. `dgOf`: the generators of the selected factors, which generate `D` (item 3);
5. `coordsOf`: natural coordinates on the blocks in the supports of the selected factors, which
   are the blocks where `D` acts nontrivially (item 4);
6. `linksOf`: the links between consecutive blocks of every selected factor (item 4).

`lcAlg_polyTime` (proved): the composite runs in polynomial time when the five sub-algorithms do.
-/

namespace GroupIso.MatrixGroup.LC

open Turing.MultiTapeTM ComputableInPolyTime

section Alg

variable (locA : LargeCompInst × ℕ → LocalOut) (lnk : LinksInst → List FactorOut)
  (clsA : (LargeCompInst × List LocalOut) × ℕ → CoordOut)
  (bigA : LargeCompInst × FactorOut → Bool)
  (lkA : (LargeCompInst × List LocalOut × List CoordOut) × FactorOut × ℕ × ℕ → LinkData)

/-- Item 1: the local outputs of all blocks. -/
def locOf (J : LargeCompInst) : List LocalOut :=
  (List.range (FlagOut.t J.flag)).map fun s => locA (J, s)

/-- Item 2: the factors of the central product. -/
def facOf (J : LargeCompInst) : List FactorOut := lnk ⟨J, locOf locA J⟩

/-- The selection test of a factor: all its blocks are classical and its central quotient is
above the threshold. -/
def selTest (J : LargeCompInst) (loc : List LocalOut) (f : FactorOut) : Bool :=
  f.1.all (fun s => (clsA ((J, loc), s)).isSome) && bigA (J, f)

/-- The selected factors. -/
def selOf (J : LargeCompInst) : List FactorOut :=
  (facOf locA lnk J).filter (selTest clsA bigA J (locOf locA J))

/-- Item 3: generators of `D`, the generators of the selected factors. -/
def dgOf (J : LargeCompInst) : List FMat := (selOf locA lnk clsA bigA J).flatMap (·.2.1)

/-- The blocks in the supports of the selected factors. -/
def selBlocks (J : LargeCompInst) : List ℕ := (selOf locA lnk clsA bigA J).flatMap (·.1)

/-- Item 4: natural coordinates on the blocks in the supports of the selected factors. -/
def coordsOf (J : LargeCompInst) : List CoordOut :=
  (List.range (FlagOut.t J.flag)).map fun s =>
    if (selBlocks locA lnk clsA bigA J).contains s then clsA ((J, locOf locA J), s) else none

/-- The consecutive pairs of blocks of the selected factors. -/
def pairsOf (J : LargeCompInst) : List (FactorOut × ℕ × ℕ) :=
  (selOf locA lnk clsA bigA J).flatMap fun f =>
    (List.range (f.1.length - 1)).map fun i => (f, f.1.getD i 0, f.1.getD (i + 1) 0)

/-- Item 4: the links between consecutive blocks of the selected factors. -/
def linksOf (J : LargeCompInst) : List LinkOut :=
  (pairsOf locA lnk clsA bigA J).map fun q =>
    (q.2.1, q.2.2, lkA ((J, locOf locA J, coordsOf locA lnk clsA bigA J), q))

/-- **The algorithm of `thm:large-component`.** -/
def lcAlg (J : LargeCompInst) : LargeCompOut :=
  (locOf locA J, facOf locA lnk J, dgOf locA lnk clsA bigA J, coordsOf locA lnk clsA bigA J,
    linksOf locA lnk clsA bigA lkA J)

end Alg

/-! ### Polynomial time -/

section PolyTime

variable {locA : LargeCompInst × ℕ → LocalOut} {lnk : LinksInst → List FactorOut}
  {clsA : (LargeCompInst × List LocalOut) × ℕ → CoordOut}
  {bigA : LargeCompInst × FactorOut → Bool}
  {lkA : (LargeCompInst × List LocalOut × List CoordOut) × FactorOut × ℕ × ℕ → LinkData}

theorem range_t_polyTime : ComputableInPolyTime (fun J : LargeCompInst =>
    List.range (FlagOut.t J.flag)) LargeCompInst.enc (encList encUnary) :=
  range.comp (t_polyTime.comp flag_polyTime)

theorem locOf_polyTime
    (hlocA : ComputableInPolyTime locA (encPair LargeCompInst.enc encUnary) encLocalOut) :
    ComputableInPolyTime (locOf locA) LargeCompInst.enc (encList encLocalOut) :=
  mapWithInput (f := fun J s => locA (J, s)) range_t_polyTime hlocA

theorem linksInst_polyTime : ComputableInPolyTime LinksInst.equivTuple.symm
    (encPair LargeCompInst.enc (encList encLocalOut)) LinksInst.enc :=
  of_eq fun t => by simp only [LinksInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem facOf_polyTime
    (hlocA : ComputableInPolyTime locA (encPair LargeCompInst.enc encUnary) encLocalOut)
    (hlnk : ComputableInPolyTime lnk LinksInst.enc (encList encFactorOut)) :
    ComputableInPolyTime (facOf locA lnk) LargeCompInst.enc (encList encFactorOut) :=
  hlnk.comp (g := fun J => (⟨J, locOf locA J⟩ : LinksInst))
    (linksInst_polyTime.comp (g := fun J => (J, locOf locA J)) (id'.prod (locOf_polyTime hlocA)))

theorem selTest_polyTime
    (hclsA : ComputableInPolyTime clsA (encPair (encPair LargeCompInst.enc (encList encLocalOut))
      encUnary) encCoordOut)
    (hbigA : ComputableInPolyTime bigA (encPair LargeCompInst.enc encFactorOut) encBool) :
    ComputableInPolyTime (fun x : (LargeCompInst × List LocalOut) × FactorOut =>
      selTest clsA bigA x.1.1 x.1.2 x.2)
      (encPair (encPair LargeCompInst.enc (encList encLocalOut)) encFactorOut) encBool := by
  have hall : ComputableInPolyTime (fun x : (LargeCompInst × List LocalOut) × FactorOut =>
      x.2.1.all fun s => (clsA (x.1, s)).isSome)
      (encPair (encPair LargeCompInst.enc (encList encLocalOut)) encFactorOut) encBool :=
    allWith (test := fun q : (LargeCompInst × List LocalOut) × ℕ => (clsA q).isSome)
      (par := fun x : (LargeCompInst × List LocalOut) × FactorOut => x.1)
      (list := fun x : (LargeCompInst × List LocalOut) × FactorOut => x.2.1)
      (optionIsSome hclsA) (fst _ _)
      ((fst _ _).comp (snd _ _))
  have hbig : ComputableInPolyTime (fun x : (LargeCompInst × List LocalOut) × FactorOut =>
      bigA (x.1.1, x.2))
      (encPair (encPair LargeCompInst.enc (encList encLocalOut)) encFactorOut) encBool :=
    hbigA.comp (g := fun x : (LargeCompInst × List LocalOut) × FactorOut => (x.1.1, x.2))
      (((fst _ _).comp (fst _ _)).prod (snd _ _))
  exact bool_and' hall hbig

theorem selOf_polyTime
    (hlocA : ComputableInPolyTime locA (encPair LargeCompInst.enc encUnary) encLocalOut)
    (hlnk : ComputableInPolyTime lnk LinksInst.enc (encList encFactorOut))
    (hclsA : ComputableInPolyTime clsA (encPair (encPair LargeCompInst.enc (encList encLocalOut))
      encUnary) encCoordOut)
    (hbigA : ComputableInPolyTime bigA (encPair LargeCompInst.enc encFactorOut) encBool) :
    ComputableInPolyTime (selOf locA lnk clsA bigA) LargeCompInst.enc (encList encFactorOut) :=
  filterWith (test := fun x : (LargeCompInst × List LocalOut) × FactorOut =>
      selTest clsA bigA x.1.1 x.1.2 x.2) (par := fun J => (J, locOf locA J))
    (list := facOf locA lnk) (selTest_polyTime hclsA hbigA) (id'.prod (locOf_polyTime hlocA))
    (facOf_polyTime hlocA hlnk)

theorem dgOf_polyTime
    (hsel : ComputableInPolyTime (selOf locA lnk clsA bigA) LargeCompInst.enc
      (encList encFactorOut)) :
    ComputableInPolyTime (dgOf locA lnk clsA bigA) LargeCompInst.enc
      (encList QTMTInst.encFMat) :=
  flatMapWithInput (f := fun (_ : LargeCompInst) (f : FactorOut) => f.2.1) hsel
    ((fst _ _).comp ((snd _ _).comp (snd _ _)))

theorem selBlocks_polyTime
    (hsel : ComputableInPolyTime (selOf locA lnk clsA bigA) LargeCompInst.enc
      (encList encFactorOut)) :
    ComputableInPolyTime (selBlocks locA lnk clsA bigA) LargeCompInst.enc (encList encUnary) :=
  flatMapWithInput (f := fun (_ : LargeCompInst) (f : FactorOut) => f.1) hsel
    ((fst _ _).comp (snd _ _))

theorem coordsOf_polyTime
    (hlocA : ComputableInPolyTime locA (encPair LargeCompInst.enc encUnary) encLocalOut)
    (hclsA : ComputableInPolyTime clsA (encPair (encPair LargeCompInst.enc (encList encLocalOut))
      encUnary) encCoordOut)
    (hsel : ComputableInPolyTime (selOf locA lnk clsA bigA) LargeCompInst.enc
      (encList encFactorOut)) :
    ComputableInPolyTime (coordsOf locA lnk clsA bigA) LargeCompInst.enc (encList encCoordOut) := by
  have hcls : ComputableInPolyTime (fun q : LargeCompInst × ℕ => clsA ((q.1, locOf locA q.1), q.2))
      (encPair LargeCompInst.enc encUnary) encCoordOut :=
    hclsA.comp (g := fun q : LargeCompInst × ℕ => ((q.1, locOf locA q.1), q.2))
      (((fst _ _).prod ((locOf_polyTime hlocA).comp (fst _ _))).prod (snd _ _))
  have hc : ComputableInPolyTime (fun q : LargeCompInst × ℕ =>
      (selBlocks locA lnk clsA bigA q.1).contains q.2) (encPair LargeCompInst.enc encUnary)
      encBool :=
    contains ((selBlocks_polyTime hsel).comp (fst _ _)) (snd _ _)
  have hf : ComputableInPolyTime (fun q : LargeCompInst × ℕ =>
      if (selBlocks locA lnk clsA bigA q.1).contains q.2 then clsA ((q.1, locOf locA q.1), q.2)
      else none) (encPair LargeCompInst.enc encUnary) encCoordOut :=
    ite' hc hcls (const none)
  exact mapWithInput (f := fun J s => if (selBlocks locA lnk clsA bigA J).contains s then
    clsA ((J, locOf locA J), s) else none) range_t_polyTime hf

theorem pairs_polyTime : ComputableInPolyTime (fun f : FactorOut =>
    (List.range (f.1.length - 1)).map fun i => (f, f.1.getD i 0, f.1.getD (i + 1) 0))
    encFactorOut (encList (encPair encFactorOut (encPair encUnary encUnary))) := by
  polytime

theorem pairsOf_polyTime
    (hsel : ComputableInPolyTime (selOf locA lnk clsA bigA) LargeCompInst.enc
      (encList encFactorOut)) :
    ComputableInPolyTime (pairsOf locA lnk clsA bigA) LargeCompInst.enc
      (encList (encPair encFactorOut (encPair encUnary encUnary))) :=
  flatMapWithInput (f := fun (_ : LargeCompInst) (f : FactorOut) =>
      (List.range (f.1.length - 1)).map fun i => (f, f.1.getD i 0, f.1.getD (i + 1) 0)) hsel
    (pairs_polyTime.comp (snd _ _))

theorem linksOf_polyTime
    (hlocA : ComputableInPolyTime locA (encPair LargeCompInst.enc encUnary) encLocalOut)
    (hclsA : ComputableInPolyTime clsA (encPair (encPair LargeCompInst.enc (encList encLocalOut))
      encUnary) encCoordOut)
    (hlkA : ComputableInPolyTime lkA (encPair (encPair LargeCompInst.enc
        (encPair (encList encLocalOut) (encList encCoordOut)))
      (encPair encFactorOut (encPair encUnary encUnary))) encLinkData)
    (hsel : ComputableInPolyTime (selOf locA lnk clsA bigA) LargeCompInst.enc
      (encList encFactorOut)) :
    ComputableInPolyTime (linksOf locA lnk clsA bigA lkA) LargeCompInst.enc
      (encList encLinkOut) := by
  have hctx : ComputableInPolyTime (fun J : LargeCompInst =>
      (J, locOf locA J, coordsOf locA lnk clsA bigA J)) LargeCompInst.enc
      (encPair LargeCompInst.enc (encPair (encList encLocalOut) (encList encCoordOut))) :=
    id'.prod ((locOf_polyTime hlocA).prod (coordsOf_polyTime hlocA hclsA hsel))
  have hlk : ComputableInPolyTime (fun x : LargeCompInst × (FactorOut × ℕ × ℕ) =>
      lkA ((x.1, locOf locA x.1, coordsOf locA lnk clsA bigA x.1), x.2))
      (encPair LargeCompInst.enc (encPair encFactorOut (encPair encUnary encUnary)))
      encLinkData :=
    hlkA.comp (g := fun x : LargeCompInst × (FactorOut × ℕ × ℕ) =>
      ((x.1, locOf locA x.1, coordsOf locA lnk clsA bigA x.1), x.2))
      ((hctx.comp (fst _ _)).prod (snd _ _))
  have hf : ComputableInPolyTime (fun x : LargeCompInst × (FactorOut × ℕ × ℕ) =>
      (x.2.2.1, x.2.2.2, lkA ((x.1, locOf locA x.1, coordsOf locA lnk clsA bigA x.1), x.2)))
      (encPair LargeCompInst.enc (encPair encFactorOut (encPair encUnary encUnary)))
      encLinkOut :=
    ((fst _ _).comp ((snd _ _).comp (snd _ _))).prod
      (((snd _ _).comp ((snd _ _).comp (snd _ _))).prod hlk)
  exact mapWithInput (f := fun J q => (q.2.1, q.2.2,
    lkA ((J, locOf locA J, coordsOf locA lnk clsA bigA J), q))) (pairsOf_polyTime hsel) hf

/-- **Polynomial time of the algorithm of `thm:large-component`.** -/
theorem lcAlg_polyTime
    (hlocA : ComputableInPolyTime locA (encPair LargeCompInst.enc encUnary) encLocalOut)
    (hlnk : ComputableInPolyTime lnk LinksInst.enc (encList encFactorOut))
    (hclsA : ComputableInPolyTime clsA (encPair (encPair LargeCompInst.enc (encList encLocalOut))
      encUnary) encCoordOut)
    (hbigA : ComputableInPolyTime bigA (encPair LargeCompInst.enc encFactorOut) encBool)
    (hlkA : ComputableInPolyTime lkA (encPair (encPair LargeCompInst.enc
        (encPair (encList encLocalOut) (encList encCoordOut)))
      (encPair encFactorOut (encPair encUnary encUnary))) encLinkData) :
    ComputableInPolyTime (lcAlg locA lnk clsA bigA lkA) LargeCompInst.enc encLargeCompOut := by
  have hsel := selOf_polyTime hlocA hlnk hclsA hbigA
  rw [encLargeCompOut_eq]
  exact (locOf_polyTime hlocA).prod ((facOf_polyTime hlocA hlnk).prod ((dgOf_polyTime hsel).prod
    ((coordsOf_polyTime hlocA hclsA hsel).prod (linksOf_polyTime hlocA hclsA hlkA hsel))))

end PolyTime

end GroupIso.MatrixGroup.LC
