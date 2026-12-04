import GroupIso.Deg2.R2.ConvAltPres
import GroupIso.Deg2.R2.ConvJointOK
import GroupIso.Deg2.R2.ConvRBGeom
import GroupIso.Deg2.R2.ConvBound

/-!
# The conversion: the auxiliary presentations of the selected factors

`rewrite:step-evaluate` (step R2(d) of `rewrite:common-algorithm`: "For each remaining module, compute
its auxiliary presentation") and `rewrite:conversion` (Appendix `rewrite:conversion`, "Separate the
actions on the current factors" and "Present each alternating-dominant factor inside an auxiliary
module"), with `transport:hereditary` (`transport:structural-guarantees-recursive-data`, proof of `transport:hereditary`).

* `selPres f D presAt`: the list, indexed by modules, of the presentations `presAt i` of the
  active factors `i` not moved by `D`, and `none` for the other modules.
* `presAtOf lay altP`: the presentation of one factor: trivial for a zero factor; inside the
  assembled auxiliary module (`altP`, case (iii)) when every block of its layer is alternating on
  at least `5` letters (`altLargeF`); otherwise by its own blocks (`rbPres`, cases (i)–(ii)).
  `presAtOf_polyTime`: its polynomial time.
* `conv_presentations`: presentations of the selected factors satisfying `PresOK`, whose joint
  auxiliary image satisfies `JointOK`, are computable in polynomial time. Proved from the
  proved steps `conv_layers` (`Deg2/R2/ConvLayer.lean`) and `conv_altPres`
  (`Deg2/R2/ConvAltPres.lean`), with the proved `rbPres_ok` (`Deg2/R2/ConvRB.lean`), `rbHyp_layer`
  (`Deg2/R2/ConvRBGeom.lean`), `layer_bound` (`Deg2/R2/ConvBound.lean`), `factor_sectionBound`
  (`Deg2/R2/ConvFactorSB.lean`) and `jointOK_of` (`Deg2/R2/ConvJointOK.lean`).
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Turing.MultiTapeTM Matrix
  ComputableInPolyTime

open Classical in
/-- The presentations of the selected factors, indexed by modules: `presAt i` for the active
factors `i` not moved by `D` (`rewrite:step-evaluate`), `none` for the other modules. -/
noncomputable def selPres (f : CallSt)
    (D : Subgroup (GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))))
    (presAt : ℕ → AuxPres) : List (Option AuxPres) :=
  (List.range (nmod f)).map fun i =>
    if kindOf f i = 0 ∧ ¬ MovedBy D (jBlock f i) then some (presAt i) else none

/-! ### The algorithm -/

/-- `sIdx` without a sum. -/
def offF (o : FlagOut) (j : ℕ) : ℕ :=
  ((List.range j).flatMap fun j' => List.replicate (FlagOut.nblocks o j') true).length

theorem offF_add (o : FlagOut) (j α : ℕ) : offF o j + α = sIdx o j α := by
  unfold offF sIdx
  congr 1
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.map_append,
      List.sum_append]
    simp

/-- The degree of the auxiliary permutation module of the block `s`, with `Option.elim`. -/
def altDegF (alt : AltDomOut) (s : ℕ) : ℕ := (alt.2.2.2.2.1.getD s none).elim 0 fun b => b.1

theorem altDegF_eq (alt : AltDomOut) (s : ℕ) : altDegF alt s = altDeg alt s := by
  unfold altDegF altDeg
  cases alt.2.2.2.2.1.getD s none <;> rfl

/-- `altLargeB` in a form with polynomial-time rules. -/
def altLargeF (o : FlagOut) (alt : AltDomOut) (j : ℕ) : Bool :=
  (List.range (FlagOut.nblocks o j)).all fun α => decide (5 ≤ altDegF alt (offF o j + α))

theorem altLargeF_eq (o : FlagOut) (alt : AltDomOut) (j : ℕ) :
    altLargeF o alt j = altLargeB o alt j := by
  unfold altLargeF altLargeB
  simp only [offF_add, altDegF_eq]

theorem nblocks_polyTime : ComputableInPolyTime (fun x : FlagOut × ℕ => FlagOut.nblocks x.1 x.2)
    (encPair encFlagOut encUnary) encUnary := by
  unfold FlagOut.nblocks
  exact (length_list _).comp (listGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) [])

theorem offF_polyTime : ComputableInPolyTime (fun x : FlagOut × ℕ => offF x.1 x.2)
    (encPair encFlagOut encUnary) encUnary := by
  have ha : ComputableInPolyTime (fun q : (FlagOut × ℕ) × ℕ =>
      List.replicate (FlagOut.nblocks q.1.1 q.2) true)
      (encPair (encPair encFlagOut encUnary) encUnary) (encList encBool) :=
    replicate (nblocks_polyTime.comp (g := fun q : (FlagOut × ℕ) × ℕ => (q.1.1, q.2))
      (by polytime)) (const true)
  have hfl : ComputableInPolyTime (fun x : FlagOut × ℕ =>
      (List.range x.2).flatMap fun j' => List.replicate (FlagOut.nblocks x.1 j') true)
      (encPair encFlagOut encUnary) (encList encBool) :=
    flatMapWithInput (range.comp (snd _ _)) ha
  unfold offF
  exact (length_list encBool).comp hfl

theorem altDegF_polyTime : ComputableInPolyTime (fun x : AltDomOut × ℕ => altDegF x.1 x.2)
    (encPair encAltDomOut encUnary) encUnary := by
  unfold altDegF
  refine optionElimWithInput (listGetDWithInput (by polytime) (snd _ _) none) (const 0) ?_
  polytime

theorem altLargeF_polyTime : ComputableInPolyTime (fun x : (FlagOut × AltDomOut) × ℕ =>
    altLargeF x.1.1 x.1.2 x.2) (encPair (encPair encFlagOut encAltDomOut) encUnary) encBool := by
  have hoff := offF_polyTime
  have hdeg := altDegF_polyTime
  have inner : ComputableInPolyTime (fun r : ((FlagOut × AltDomOut) × ℕ) × ℕ =>
      decide (5 ≤ altDegF r.1.1.2 (offF r.1.1.1 r.1.2 + r.2)))
      (encPair (encPair (encPair encFlagOut encAltDomOut) encUnary) encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun r : ((FlagOut × AltDomOut) × ℕ) × ℕ =>
        offF r.1.1.1 r.1.2) (encPair (encPair (encPair encFlagOut encAltDomOut) encUnary) encUnary)
        encUnary := hoff.comp (g := fun r : ((FlagOut × AltDomOut) × ℕ) × ℕ => (r.1.1.1, r.1.2))
          (by polytime)
    have h2 : ComputableInPolyTime (fun r : ((FlagOut × AltDomOut) × ℕ) × ℕ =>
        altDegF r.1.1.2 (offF r.1.1.1 r.1.2 + r.2))
        (encPair (encPair (encPair encFlagOut encAltDomOut) encUnary) encUnary) encUnary :=
      hdeg.comp (g := fun r : ((FlagOut × AltDomOut) × ℕ) × ℕ =>
        (r.1.1.2, offF r.1.1.1 r.1.2 + r.2)) (by polytime)
    polytime
  have hnb : ComputableInPolyTime (fun x : (FlagOut × AltDomOut) × ℕ => FlagOut.nblocks x.1.1 x.2)
      (encPair (encPair encFlagOut encAltDomOut) encUnary) encUnary :=
    nblocks_polyTime.comp (g := fun x : (FlagOut × AltDomOut) × ℕ => (x.1.1, x.2)) (by polytime)
  unfold altLargeF
  polytime

/-- **The presentation of the factor `i`** (step R2(d)): `0`-dimensional factors are presented
trivially; a factor whose layer is alternating with large degrees inside the assembled auxiliary
module (`altP`); every other factor by its own blocks (`rbPres`). -/
def presAtOf (lay : ConvIn × ℕ → LayerData) (altP : (ConvIn × ℕ) × LayerData → AuxPres)
    (q : ConvIn × ℕ) : AuxPres :=
  if 0 < q.1.1.1.d q.2 then
    (if altLargeF q.1.2.1 q.1.2.2.2 (lay q).1 then altP (q, lay q)
      else rbPres q.1.1.1.field.p (q.1.1.1.d q.2) (colOf q.1.1 q.2) (lay q))
  else rbPres q.1.1.1.field.p 0 (colOf q.1.1 q.2) (0, [], [], [])

theorem presAtOf_polyTime {lay : ConvIn × ℕ → LayerData}
    {altP : (ConvIn × ℕ) × LayerData → AuxPres}
    (hlay : ComputableInPolyTime lay (encPair encConvIn encUnary) encLayerData)
    (haltP : ComputableInPolyTime altP (encPair (encPair encConvIn encUnary) encLayerData)
      encAuxPres) :
    ComputableInPolyTime (presAtOf lay altP) (encPair encConvIn encUnary) encAuxPres := by
  have hT := tupleC_polyTime.comp (fst encCallSt (encPair encFlagOut (encPair encLargeCompOut
    encAltDomOut)))
  have hd : ComputableInPolyTime (fun q : ConvIn × ℕ => q.1.1.1.d q.2)
      (encPair encConvIn encUnary) encUnary := by
    have e : (fun q : ConvIn × ℕ => q.1.1.1.d q.2) =
        fun q => (QTMTInst.equivTuple q.1.1.1).2.2.2.1.getD q.2 0 := rfl
    rw [e]
    have := hT.comp (fst encConvIn encUnary)
    polytime
  have hp : ComputableInPolyTime (fun q : ConvIn × ℕ => q.1.1.1.field.p)
      (encPair encConvIn encUnary) encUnary := cpOf_polyTime.comp (by polytime)
  have hcol : ComputableInPolyTime (fun q : ConvIn × ℕ => colOf q.1.1 q.2)
      (encPair encConvIn encUnary) (encList encFMat) := by
    have e : (fun q : ConvIn × ℕ => colOf q.1.1 q.2) =
        fun q => (QTMTInst.equivTuple q.1.1.1).2.2.2.2.1.map fun r => r.getD q.2 [] := rfl
    rw [e]
    have := hT.comp (fst encConvIn encUnary)
    refine mapWithInput (f := fun (q : ConvIn × ℕ) (r : List FMat) => r.getD q.2 []) (by polytime)
      (by polytime)
  have hA : ComputableInPolyTime (fun q : ConvIn × ℕ => altLargeF q.1.2.1 q.1.2.2.2 (lay q).1)
      (encPair encConvIn encUnary) encBool :=
    altLargeF_polyTime.comp (g := fun q : ConvIn × ℕ => ((q.1.2.1, q.1.2.2.2), (lay q).1))
      (by have := hlay; polytime)
  have hR := rbPres_polyTime
  have hRB : ComputableInPolyTime (fun q : ConvIn × ℕ =>
      rbPres q.1.1.1.field.p (q.1.1.1.d q.2) (colOf q.1.1 q.2) (lay q))
      (encPair encConvIn encUnary) encAuxPres :=
    hR.comp (g := fun q : ConvIn × ℕ =>
      ((q.1.1.1.field.p, q.1.1.1.d q.2, colOf q.1.1 q.2), lay q)) ((hp.prod (hd.prod hcol)).prod hlay)
  have hR0 : ComputableInPolyTime (fun q : ConvIn × ℕ =>
      rbPres q.1.1.1.field.p 0 (colOf q.1.1 q.2) (0, [], [], []))
      (encPair encConvIn encUnary) encAuxPres :=
    hR.comp (g := fun q : ConvIn × ℕ =>
      ((q.1.1.1.field.p, 0, colOf q.1.1 q.2), ((0, [], [], []) : LayerData)))
      ((hp.prod ((const 0).prod hcol)).prod (const _))
  have hAP : ComputableInPolyTime (fun q : ConvIn × ℕ => altP (q, lay q))
      (encPair encConvIn encUnary) encAuxPres :=
    haltP.comp (g := fun q : ConvIn × ℕ => (q, lay q)) (by have := hlay; polytime)
  unfold presAtOf
  polytime

/-- **The auxiliary presentations of the selected factors** (step R2(d) of
`rewrite:common-algorithm`, `rewrite:step-evaluate`, and Appendix `rewrite:conversion`, with `transport:hereditary`, `transport:structural-guarantees-recursive-data`, proof of `transport:hereditary`). Input: a call
`f` with irreducible active factors, the outputs `o`, `comp`, `alt` of `thm:group-1`,
`thm:large-component` and `thm:alternating-dominant-actions` (constants `c₀`, `C_*`) on its joint
matrix image `H_J = (jointInst f).H`, and a module index `i`; `D = ⟨comp.2.2.1⟩ O_p(H_J)` is the
selected classical product. Output: for every active factor `U_i` not moved by `D`, an auxiliary
presentation satisfying `PresOK` with stabilizer bound `p^{c₁ d}`; the joint image of `H` on the
auxiliary modules of all these presentations satisfies `JointOK` for `T_cl = p^{C_* d}`. The
output for the other modules is arbitrary. The selection itself (which factors are moved by `D`)
is decided by `movedB` (`Deg2/R2/ConvMoved.lean`).

The algorithm is `presAtOf`. Every nonzero converted factor `U_i` is identified with a layer
`V_{j+1}/V_j` of `o`, and its blocks with the blocks of the layer (`conv_layers`). If every block
of the layer is alternating on at least `5` letters, `U_i` is presented inside the assembled
auxiliary module of `alt` (`conv_altPres`, case (iii), summand stabilizer bound `p^{5d}`).
Otherwise it is presented by its own blocks (`rbPres`, cases (i)–(ii)); the blocks of the layer
are conjugate, and one of them is bounded, an unselected classical block, or alternating on fewer
than `5` letters, so every summand stabilizer image has order at most `p^{(c₀ + C_* + 10) d}`
(`layer_bound`; a large classical block would be moved by `D`). Hence `c₁ = c₀ + C_* + 10`.
`JointOK` (`jointOK_of`): the kernel of the joint action contains the kernels of `H` on the
factors presented by their blocks and the kernel of the assembled auxiliary module, and the
images of `H` on these satisfy the section bound (`factor_sectionBound`,
`assembled_sectionBound`), for `C_* ≥ 2`.

Proved from the proved steps `conv_layers` and `conv_altPres`. -/
theorem conv_presentations (c₀ : ℕ) : ∃ C₁ : ℕ, ∀ Cstar ≥ C₁, ∃ c₁ : ℕ,
    ∃ presAt : ConvIn × ℕ → AuxPres,
      ComputableInPolyTime presAt (encPair encConvIn encUnary) encAuxPres ∧
      ∀ R : RootPar, R.Cstar = Cstar → R.Bounds →
        ∀ f, Pre f R → IrredActive f R → ∀ (o : FlagOut) (comp : LargeCompOut) (alt : AltDomOut),
          FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H →
          LargeCompSpec (jointInst f).H o c₀ Cstar comp →
          AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt →
          (∀ i < nmod f, kindOf f i = 0 →
            ¬ MovedBy (liftGroup (jointInst f).H comp.2.2.1) (jBlock f i) →
            PresOK R.p f.1.m f.1.gens (f.1.d i) (colOf f i) (R.p ^ (c₁ * R.d))
              (presAt ((f, o, comp, alt), i))) ∧
          JointOK R.p f.1.m f.1.gens
            (selPres f (liftGroup (jointInst f).H comp.2.2.1)
              fun i => presAt ((f, o, comp, alt), i))
            (R.p ^ (R.Cstar * R.d)) := by
  classical
  obtain ⟨lay, hlayPT, hlay⟩ := conv_layers
  obtain ⟨altP, haltPT, haltP⟩ := conv_altPres
  refine ⟨2, fun Cstar hC => ⟨c₀ + Cstar + 10, presAtOf lay altP,
    presAtOf_polyTime hlayPT haltPT, fun R hRC hB f hf hirr o comp alt ho hcomp halt => ?_⟩⟩
  have hpR : f.1.field.p = R.p := by rw [hf.field]; rfl
  have : Fact R.p.Prime := ⟨hf.prime⟩
  set D := liftGroup (jointInst f).H comp.2.2.1
  have hBm : ∀ i, (colOf f i).length = f.1.gens.length := fun i => by
    simp [colOf, hf.valid.reps_len]
  -- the presentation of every selected factor
  have hcase : ∀ i < nmod f, kindOf f i = 0 → ¬ MovedBy D (jBlock f i) →
      PresOK R.p f.1.m f.1.gens (f.1.d i) (colOf f i) (R.p ^ ((c₀ + Cstar + 10) * R.d))
        (presAtOf lay altP ((f, o, comp, alt), i)) ∧
      ((∃ ld : LayerData, (f.1.d i = 0 ∨ LayerOK f o i ld) ∧
          decMat (decFp R.p) (f.1.d i) (f.1.d i) ld.2.1 *
            decMat (decFp R.p) (f.1.d i) (f.1.d i) ld.2.2.1 = 1 ∧
          presAtOf lay altP ((f, o, comp, alt), i) = rbPres R.p (f.1.d i) (colOf f i) ld) ∨
        matKer R.p f.1.m f.1.gens (altTotal alt.2.2.2.2.1) alt.2.2.2.2.2 ≤
          presKer R.p f.1.m f.1.gens (presAtOf lay altP ((f, o, comp, alt), i))) := by
    intro i hi hk hmov
    unfold presAtOf
    simp only
    by_cases he : 0 < f.1.d i
    · rw [ite_eq_left he]
      have hld := hlay R hB f hf hirr o comp alt ho i hi hk he
      by_cases hA : altLargeF o alt (lay ((f, o, comp, alt), i)).1 = true
      · rw [ite_eq_left hA]
        have hA' : AltLarge o alt (lay ((f, o, comp, alt), i)).1 := by
          rw [← altLargeB_iff, ← altLargeF_eq]; exact hA
        obtain ⟨hok, hker⟩ := haltP c₀ Cstar R hRC hB f hf hirr o comp alt ho hcomp halt i hi hk
          hmov _ hld hA'
        refine ⟨hok.mono ?_, Or.inr hker⟩
        exact Nat.pow_le_pow_right hf.prime.pos (Nat.mul_le_mul_right _ (by omega))
      · rw [ite_eq_right hA, hpR]
        have hA' : ¬ AltLarge o alt (lay ((f, o, comp, alt), i)).1 := by
          rw [← altLargeB_iff, ← altLargeF_eq]; exact hA
        have hbnd := layer_bound hRC hB hf hirr ho hcomp halt hi hk hmov hld hA'
        have hH := rbHyp_layer hf hB ho hi hk hld hbnd
        exact ⟨rbPres_ok hH, Or.inl ⟨_, Or.inr hld, hH.TT, rfl⟩⟩
    · rw [ite_eq_right he, hpR]
      have h0 : f.1.d i = 0 := by omega
      have hH := rbHyp_zero (p := R.p) (m := f.1.m) (hBm i) (R.p ^ ((c₀ + Cstar + 10) * R.d))
      refine ⟨?_, Or.inl ⟨(0, [], [], []), Or.inl h0, ?_, by rw [h0]⟩⟩
      · rw [h0]; exact rbPres_ok hH
      · rw [h0]; exact hH.TT
  refine ⟨fun i hi hk hmov => (hcase i hi hk hmov).1, ?_⟩
  refine jointOK_of hRC (by omega) hB hf hirr ho hcomp halt _ fun pr hpr => ?_
  rw [List.reduceOption_mem_iff] at hpr
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hpr
  have hi' : i < nmod f := by simpa [selPres] using hi
  have hsel : (selPres f (liftGroup (jointInst f).H comp.2.2.1) fun i =>
      presAtOf lay altP ((f, o, comp, alt), i)).getD i none = some pr := by
    rw [List.getD_eq_getElem _ _ hi, hget]
  unfold selPres at hsel
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range] at hsel
  split_ifs at hsel with hc
  obtain rfl := Option.some.inj hsel
  exact ⟨i, hi', hc.1, hc.2, (hcase i hi' hc.1 hc.2).2⟩

end GroupIso.Deg2.W3Convert
