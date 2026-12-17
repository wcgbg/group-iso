import GroupIso.Deg2.R2.ConvSubst
import GroupIso.Deg2.R2.ConvDropMain
import GroupIso.Deg2.R2.ConvPresMain

/-!
# Step R2(d)–(e): the conversion, assembled

`rewrite:step-evaluate` (steps R2(c)–(e) of `rewrite:common-algorithm`) and `rewrite:conversion` (Appendix
`rewrite:conversion`). The statement `convert` moved here, unchanged, from
`Deg2/R2/Convert.lean` (which keeps its specification `ConvOK`), so that it can import the files
of its proof. It is composed of three steps, following the paragraphs of the appendix:

1. `conv_present` (`Deg2/R2/ConvPresMain.lean`, `rewrite:conversion`): the selection of the
   active factors not moved by `D` (`movedB`, proved) and their auxiliary presentations
   (`conv_presentations`, `Deg2/R2/ConvPresAt.lean`, proved from the proved steps
   `conv_layers` and `conv_altPres`);
2. `conv_drop` (`Deg2/R2/ConvDropMain.lean`; proved): the deletion of the converted
   factors that occur in no tensor summand;
3. `conv_subst` (`Deg2/R2/ConvSubst.lean`, `rewrite:conversion`; proved): the substitution of the
   presentations and the pullback of `N`, `P`, `c`, `x`, `y`.

* `delOf`, `presKeep`, `convAlg`: the assembled algorithm; `convAlg_polyTime` (proved).
* `convert` (proved from `conv_presentations`, hence from the proved steps `conv_layers`
  and `conv_altPres`): the conversion constant is `a = 3 r`.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Turing.MultiTapeTM Matrix
  ComputableInPolyTime

/-! ### The assembled algorithm -/

/-- The modules deleted before the substitution: the converted modules occurring in no tensor
summand. -/
def delOf (f : CallSt) (pres : List (Option AuxPres)) : List Bool :=
  (List.range (nmod f)).map fun i => (pres.getD i none).isSome && !usedB f i

/-- The presentations of the kept modules, renumbered. -/
def presKeep (f : CallSt) (pres : List (Option AuxPres)) : List (Option AuxPres) :=
  (keepIdx f (delOf f pres)).map fun i => pres.getD i none

/-- **The conversion**: the presentations, the deletion of the unused converted modules, and the
substitution. -/
def convAlg (pres : ConvIn → List (Option AuxPres)) (drop : CallSt × List Bool → CallSt)
    (subst : CallSt × List (Option AuxPres) → CallSt) (x : ConvIn) : CallSt :=
  subst (drop (x.1, delOf x.1 (pres x)), presKeep x.1 (pres x))

/-! ### Polynomial time -/

section PolyTime

theorem idxs_polyTime : ComputableInPolyTime (fun f : CallSt => f.1.shape.map (List.map Factor.idx))
    encCallSt (encList (encList encUnary)) := by
  have h := tupleC_polyTime
  have e : (fun f : CallSt => f.1.shape.map (List.map Factor.idx)) =
      fun f => (QTMTInst.equivTuple f.1).2.2.2.2.2.1.map (List.map Prod.fst) := by
    funext f
    simp [QTMTInst.equivTuple, Function.comp_def]
  rw [e]
  polytime

theorem anyEq_polyTime : ComputableInPolyTime
    (fun x : List (List ℕ) × ℕ => x.1.any fun c => c.any fun y => y == x.2)
    (encPair (encList (encList encUnary)) encUnary) encBool := by
  polytime

theorem usedB_polyTime : ComputableInPolyTime (fun x : CallSt × ℕ => usedB x.1 x.2)
    (encPair encCallSt encUnary) encBool :=
  anyEq_polyTime.comp (g := fun x : CallSt × ℕ => (x.1.1.shape.map (List.map Factor.idx), x.2))
    ((idxs_polyTime.comp (fst _ _)).prod (snd _ _))

theorem delOf_polyTime : ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => delOf x.1 x.2)
    (encPair encCallSt (encList (encOption encAuxPres))) (encList encBool) := by
  have h := usedB_polyTime
  have h2 := nmod_polyTime
  have h3 : ComputableInPolyTime
      (fun x : (CallSt × List (Option AuxPres)) × ℕ => (x.1.2.getD x.2 none).isSome)
      (encPair (encPair encCallSt (encList (encOption encAuxPres))) encUnary) encBool :=
    isSomePres_polyTime.comp (g := fun x : (CallSt × List (Option AuxPres)) × ℕ => (x.1.2, x.2))
      (by polytime)
  unfold delOf
  polytime

theorem presKeep_polyTime :
    ComputableInPolyTime (fun x : CallSt × List (Option AuxPres) => presKeep x.1 x.2)
      (encPair encCallSt (encList (encOption encAuxPres))) (encList (encOption encAuxPres)) := by
  have hk : ComputableInPolyTime
      (fun x : CallSt × List (Option AuxPres) => keepIdx x.1 (delOf x.1 x.2))
      (encPair encCallSt (encList (encOption encAuxPres))) (encList encUnary) :=
    keepIdx_polyTime.comp (g := fun x : CallSt × List (Option AuxPres) => (x.1, delOf x.1 x.2))
      ((fst _ _).prod delOf_polyTime)
  have h3 : ComputableInPolyTime
      (fun x : (CallSt × List (Option AuxPres)) × ℕ => x.1.2.getD x.2 none)
      (encPair (encPair encCallSt (encList (encOption encAuxPres))) encUnary)
      (encOption encAuxPres) :=
    getPres_polyTime.comp (g := fun x : (CallSt × List (Option AuxPres)) × ℕ => (x.1.2, x.2))
      (by polytime)
  unfold presKeep
  exact mapWithInput hk h3

/-- **Polynomial time of the conversion.** -/
theorem convAlg_polyTime {pres : ConvIn → List (Option AuxPres)}
    {drop : CallSt × List Bool → CallSt} {subst : CallSt × List (Option AuxPres) → CallSt}
    (hp : ComputableInPolyTime pres encConvIn (encList (encOption encAuxPres)))
    (hd : ComputableInPolyTime drop (encPair encCallSt (encList encBool)) encCallSt)
    (hs : ComputableInPolyTime subst (encPair encCallSt (encList (encOption encAuxPres))) encCallSt) :
    ComputableInPolyTime (convAlg pres drop subst) encConvIn encCallSt := by
  have hfp : ComputableInPolyTime (fun x : ConvIn => (x.1, pres x)) encConvIn
      (encPair encCallSt (encList (encOption encAuxPres))) := (fst _ _).prod hp
  have hdel : ComputableInPolyTime (fun x : ConvIn => (x.1, delOf x.1 (pres x))) encConvIn
      (encPair encCallSt (encList encBool)) :=
    (fst _ _).prod (delOf_polyTime.comp hfp)
  have hkeep : ComputableInPolyTime (fun x : ConvIn => presKeep x.1 (pres x)) encConvIn
      (encList (encOption encAuxPres)) := presKeep_polyTime.comp hfp
  exact hs.comp (g := fun x : ConvIn => (drop (x.1, delOf x.1 (pres x)), presKeep x.1 (pres x)))
    ((hd.comp hdel).prod hkeep)

end PolyTime

/-! ### Correctness of the glue -/

section Glue

variable {f : CallSt} {pres : List (Option AuxPres)} {del : List Bool}

theorem presKeep_getD {i : ℕ} (hi : i < (keepIdx f (delOf f pres)).length) :
    (presKeep f pres).getD i none = pres.getD ((keepIdx f (delOf f pres)).getD i 0) none := by
  unfold presKeep
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

theorem presKeep_getD_of_le {i : ℕ} (hi : (keepIdx f (delOf f pres)).length ≤ i) :
    (presKeep f pres).getD i none = none := by
  unfold presKeep
  rw [List.getD_eq_default _ _ (by simpa using hi)]

theorem delOf_getD {i : ℕ} (hi : i < nmod f) :
    (delOf f pres).getD i false = ((pres.getD i none).isSome && !usedB f i) := by
  unfold delOf
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem reduceOption_presKeep_sub : ∀ pr ∈ (presKeep f pres).reduceOption, pr ∈ pres.reduceOption := by
  intro pr hpr
  rw [List.reduceOption_mem_iff] at hpr ⊢
  unfold presKeep at hpr
  obtain ⟨i, -, hi⟩ := List.mem_map.1 hpr
  by_cases hl : i < pres.length
  · rw [List.getD_eq_getElem _ _ hl] at hi
    rw [← hi]
    exact List.getElem_mem hl
  · rw [List.getD_eq_default _ _ (by omega)] at hi
    exact absurd hi (by simp)

/-- `JointOK` passes to sub-lists of presentations: the joint kernel grows, so the joint image
is a quotient. -/
theorem jointOK_mono {p m : ℕ} {gens : List (List ℕ)} {pres pres' : List (Option AuxPres)}
    {T : ℕ} (hsub : ∀ pr ∈ pres'.reduceOption, pr ∈ pres.reduceOption)
    (h : JointOK p m gens pres T) : JointOK p m gens pres' T := by
  have hle : jointKer p m gens pres ≤ jointKer p m gens pres' := by
    intro x hx
    simp only [jointKer, Subgroup.mem_iInf] at hx ⊢
    exact fun pr hpr => hx pr (hsub pr hpr)
  exact GroupIso.Deg2.SimpleSectionBound.of_surjective h
    (QuotientGroup.map _ _ (MonoidHom.id _) hle) (fun y => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨QuotientGroup.mk x, rfl⟩)

/-- `PresOK` is monotone in the stabilizer bound. -/
theorem presOK_mono {p m : ℕ} {gens : List (List ℕ)} {e : ℕ} {Bm : List FMat} {bnd bnd' : ℕ}
    {pr : AuxPres} (hb : bnd ≤ bnd') (h : PresOK p m gens e Bm bnd pr) :
    PresOK p m gens e Bm bnd' pr := by
  refine { h with rep := fun ρB hρB => ?_ }
  obtain ⟨ρR, h1, h2, h3, h4, h5⟩ := h.rep ρB hρB
  exact ⟨ρR, h1, h2, h3, h4, fun α hα => (h5 α hα).trans hb⟩

theorem colOf_drop {R : RootPar} {f₁ : CallSt} (hf : Pre f R) (hd : DropOK R f del f₁) {i : ℕ}
    (hi : i < nmod f₁) : colOf f₁ i = colOf f ((keepIdx f del).getD i 0) := by
  have h1 : f₁.1.reps.length = f.1.gens.length := by
    rw [hd.pre.valid.reps_len, hd.gens_eq]
  have h2 : f.1.reps.length = f.1.gens.length := hf.valid.reps_len
  unfold colOf
  refine List.ext_getElem (by simp [h1, h2]) fun j hj₁ hj₂ => ?_
  simp only [List.getElem_map]
  have hj₁' : j < f₁.1.reps.length := by simpa using hj₁
  have hj₂' : j < f.1.reps.length := by simpa using hj₂
  have hj : j < f.1.gens.length := by rw [← h1]; exact hj₁'
  have := hd.reps j hj i hi
  rwa [List.getD_eq_getElem f₁.1.reps [] hj₁', List.getD_eq_getElem f.1.reps [] hj₂'] at this

end Glue

end GroupIso.Deg2.W3Convert

namespace GroupIso.Deg2.R2

open GroupIso.Deg2.Alg GroupIso.MatrixGroup GroupIso.Deg2.W3Convert Turing.MultiTapeTM

/-- **The conversion** (steps R2(d)–(e) of `rewrite:common-algorithm`, `rewrite:step-evaluate`, and
Appendix `rewrite:conversion`; the substitution of
`transport:section`, `transport:substituting-an-auxiliary-presentation`, with `transport:preimage-quotient`).
Input: a call `f` with irreducible active factors, and the outputs `o`, `comp`, `alt` of
`thm:group-1`, `thm:large-component` and `thm:alternating-dominant-actions` (constants `c₀`,
`C_*`) on its joint matrix image `H_J = (jointInst f).H`. Let `D = ⟨comp.2.2.1⟩ O_p(H_J)` be the
selected classical product.

`conv` keeps the active factors `U_i` on which `D` acts nontrivially (some listed generator of `D`
moves the block of `U_i`), unchanged. Every other active factor `B = U_i` is an irreducible
`H`-module isomorphic to a layer `V_{j+1}/V_j` of the flag `o` (an isomorphism is a nonzero
solution of the linear equations for intertwiners; `B` is irreducible), whose blocks are bounded,
unselected classical, or alternating. It is replaced by an auxiliary module `R ⊇ Y ⊇ K` with
`Y/K ≅ B` (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`): `R = Y = B`, `K = 0`, with the blocks as summands, for bounded
and unselected classical blocks (`alt` item 1); the assembled permutation module
`⊕_s F_p^{a_s} ⊗ M_s` with `Y/K = (P_aug ⊗ M)/((P_aug ∩ F_p 1) ⊗ M)`, with the axes
`F_p e_j ⊗ M_s` as summands, for alternating blocks (`alt` item 2). The summands are made
coordinate blocks by a change of basis. The new module gets one selection per position where
`B` occurs, with all its summands. The substitution map `η : Ẑ₀ ↠ Z` (tensor products of the
maps `Y ↠ B`, or `K^⊥ ↠ B^*` for dual occurrences, with identities) pulls back `N` and `P`, and
`c`, `x`, `y` are transported through `N̂/P̂ ≅ N/P`; `d` is copied.

Why it is true. The group is unchanged, and `η` restricted to `N̂` maps onto `N` with kernel in
`P̂`, so the transporter is unchanged (`transport:preimage-quotient`) and so is `m`. The kept
factors are those of `f`, so `v' ≤ v`, and the converted dimension `c = v - v'` pays for the new
selected indices: a converted factor occurs in at most `r` positions and its module has at most
`3c_B` summands (`dim R ≤ 3 dim B`: `a m ≤ 3 (a - 2) m` for the alternating presentations, whose
layer has dimension at least `(a - 2) m`), and no new fixed symbol `⊥_j` appears; so
`b' ≤ b + 3 r c` (`transport:charge-conversion-dimension-it-removes`). The invariants: the dimension budget
`auxDim' + κ v' ≤ κ d` from `dim R ≤ 3 dim B ≤ κ dim B` (`κ ≥ a + 1`; `transport:charge-conversion-dimension-it-removes`);
summand stabilizer images of order at most `p^{c₁ d}` (bounded blocks `p^{c₀ d}`, unselected
classical blocks `p^{(C_* + 6) d}`, axes of the permutation modules `|im μ| ≤ p^{5 d}`; `transport:present-each-alternating-dominant-factor-inside-auxiliary-module`, `thm:alternating-dominant-actions`); `transport:hereditary` for the new auxiliary image, a subgroup of the
product of the old auxiliary image and the images of `alt`, whose nonalternating simple sections
are bounded by `T_cl` (`alt.sections` with the extension argument
`thm_alternating_dominant_actions_sections`, and a simple section of a subgroup of a product is
a section of a factor; `transport:hereditary`). The threshold of §5 is `p^{C_* d}` with the
original `d`, because the joint image is padded to dimension `d` (`jointInst`).

Proved (moved here unchanged from `Deg2/R2/Convert.lean`) from
`GroupIso.Deg2.W3Convert.conv_presentations` (the presentations of the selected factors, through
`conv_present`, which also makes the selection; it rests on the proved steps
`conv_layers` and `conv_altPres`) and the proved
steps
`GroupIso.Deg2.W3Convert.conv_drop` (deleting unused converted factors) and
`GroupIso.Deg2.W3Convert.conv_subst` (the substitution), with `a = 3 r`. -/
theorem convert (r : ℕ) (hr : 2 ≤ r) (c₀ : ℕ) : ∃ C₁ : ℕ, ∀ Cstar ≥ C₁, ∃ a c₁ : ℕ,
    ∃ conv : ConvIn → CallSt, ComputableInPolyTime conv encConvIn encCallSt ∧
      ∀ R : RootPar, R.r = r → R.Cstar = Cstar → a + 1 ≤ R.kap → c₁ ≤ R.cstab → R.Bounds →
        ∀ f, Pre f R → IrredActive f R → ∀ (o : FlagOut) (comp : LargeCompOut) (alt : AltDomOut),
          FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H →
          LargeCompSpec (jointInst f).H o c₀ Cstar comp →
          AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt →
          ConvOK R a f (conv (f, o, comp, alt)) (liftGroup (jointInst f).H comp.2.2.1) := by
  obtain ⟨C₁, hP⟩ := conv_present c₀
  obtain ⟨drop, hdPT, hd⟩ := conv_drop
  obtain ⟨subst, hsPT, hs⟩ := conv_subst r
  refine ⟨C₁, fun Cstar hC => ?_⟩
  obtain ⟨c₁, pres, hpPT, hp⟩ := hP Cstar hC
  refine ⟨3 * r, c₁, convAlg pres drop subst, convAlg_polyTime hpPT hdPT hsPT,
    fun R hRr hRC ha hc hB f hf hirr o comp alt ho hcomp halt => ?_⟩
  set D := liftGroup (jointInst f).H comp.2.2.1
  set P := pres (f, o, comp, alt) with hPdef
  have hps : PresSpec R c₁ f D P := hp R hRC hB f hf hirr o comp alt ho hcomp halt
  set del := delOf f P with hdel
  set f₁ := drop (f, del) with hf₁
  set P₁ := presKeep f P with hP₁
  set K := keepIdx f del with hK
  -- the drop step
  have hdelOK : ∀ i < nmod f, del.getD i false = true → kindOf f i = 0 ∧ usedB f i = false := by
    intro i hi h
    rw [hdel, delOf_getD hi] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨((hps.some_iff i hi).1 h.1).1, h.2⟩
  have hD : DropOK R f del f₁ := hd R f del hf hdelOK
  -- the presentations of the kept modules
  have hP₁get : ∀ i < nmod f₁, P₁.getD i none = P.getD (K.getD i 0) none := fun i hi =>
    presKeep_getD (by rw [← hD.nmod_eq]; exact hi)
  have hP₁ge : ∀ i, nmod f₁ ≤ i → P₁.getD i none = none := fun i hi =>
    presKeep_getD_of_le (by rw [← hD.nmod_eq]; exact hi)
  have hKlt : ∀ i < nmod f₁, K.getD i 0 < nmod f := fun i hi =>
    keepIdx_lt (by rw [← hD.nmod_eq]; exact hi)
  have hKdel : ∀ i < nmod f₁, del.getD (K.getD i 0) false = false := by
    intro i hi
    have hi' : i < K.length := by rw [← hD.nmod_eq]; exact hi
    have := (mem_keepIdx.1 (List.getElem_mem hi')).2
    rwa [List.getD_eq_getElem _ _ hi']
  have hkap : 3 ≤ R.kap := by omega
  have hsh : SubstHyp R f₁ P₁ := by
    refine ⟨hD.pre, hB, by omega, hkap, fun i pr hpr => ?_, ?_⟩
    · have hi : i < nmod f₁ := by
        by_contra hge
        rw [hP₁ge i (by omega)] at hpr
        exact absurd hpr (by simp)
      rw [hP₁get i hi] at hpr
      have hik := hKlt i hi
      have hsome : (P.getD (K.getD i 0) none).isSome := by rw [hpr]; rfl
      have hk0 := ((hps.some_iff _ hik).1 hsome).1
      have hused : usedB f (K.getD i 0) = true := by
        have := hKdel i hi
        rw [hdel, delOf_getD hik, hsome] at this
        simpa using this
      refine ⟨hi, by rw [hD.kind i hi]; exact hk0, by rw [hD.used i hi]; exact hused, ?_⟩
      have hok := hps.ok _ pr hpr
      rw [hD.deg_eq, hD.gens_eq, hD.dim i hi, colOf_drop hf hD hi]
      exact presOK_mono (Nat.pow_le_pow_right (by have := hB.two_le_p; omega)
        (Nat.mul_le_mul_right _ hc)) hok
    · rw [hD.deg_eq, hD.gens_eq]
      exact jointOK_mono reduceOption_presKeep_sub hps.joint
  have hS : SubstOK R f₁ P₁ (subst (f₁, P₁)) := hs R hRr f₁ P₁ hsh
  -- assemble
  show ConvOK R (3 * r) f (subst (f₁, P₁)) D
  set f' := subst (f₁, P₁)
  have hgens : f'.1.gens = f.1.gens := hS.gens_eq.trans hD.gens_eq
  have hm : f'.1.m = f.1.m := hS.deg_eq.trans hD.deg_eq
  have hv := hS.v_eq
  refine ⟨hS.pre, ?_, hS.tr_eq.trans hD.tr_eq, hS.m_eq.trans hD.m_eq, ?_, ?_, ?_⟩
  · show genGroup R.m f'.1.gens = genGroup R.m f.1.gens
    rw [hgens]
  · have := hD.v_le; omega
  · have h1 := hS.b_le
    have h2 := hD.b_le
    have h3 := hD.v_le
    rw [hRr] at h1
    have h4 : convDim f₁ P₁ ≤ vOf f - vOf f' := by omega
    calc bnum f' ≤ bnum f₁ + 3 * r * convDim f₁ P₁ := h1
      _ ≤ bnum f + 3 * r * (vOf f - vOf f') := by
        have := Nat.mul_le_mul_left (3 * r) h4
        omega
  · -- the kept factors
    refine ⟨hgens, hm, fun i => K.getD i 0, fun i hi hk => ?_, fun i hi i' hi' hk hk' he => ?_,
      fun i hi hk => ?_⟩
    · rw [hS.nmod_eq] at hi
      have hnone : P₁.getD i none = none := by
        by_contra hne
        have := hS.conv i hi (Option.isSome_iff_ne_none.2 hne)
        rw [hk] at this
        exact absurd this (by norm_num)
      obtain ⟨hk1, hd1, hr1⟩ := hS.kept i hi hnone
      refine ⟨hKlt i hi, by rw [← hD.kind i hi, ← hk1]; exact hk, by rw [hd1, hD.dim i hi], ?_⟩
      intro j hj
      have hj₁ : j < f₁.1.gens.length := by rw [hD.gens_eq]; exact hj
      rw [hr1 j hj₁, hD.reps j hj i hi]
    · rw [hS.nmod_eq] at hi hi'
      exact keepIdx_inj (by rw [← hD.nmod_eq]; exact hi) (by rw [← hD.nmod_eq]; exact hi') he
    · constructor
      · intro hmov
        have hnone : P.getD i none = none := by
          by_contra hne
          have := (hps.some_iff i hi).1 (Option.isSome_iff_ne_none.2 hne)
          exact this.2 hmov
        have hdel0 : del.getD i false = false := by
          rw [hdel, delOf_getD hi, hnone]; rfl
        obtain ⟨i', hi', he⟩ := exists_keepIdx (mem_keepIdx.2 ⟨hi, hdel0⟩)
        have hi'₁ : i' < nmod f₁ := by rw [hD.nmod_eq]; exact hi'
        have hn1 : P₁.getD i' none = none := by rw [hP₁get i' hi'₁, he, hnone]
        refine ⟨i', by rw [hS.nmod_eq]; exact hi'₁, ?_, he⟩
        rw [(hS.kept i' hi'₁ hn1).1, hD.kind i' hi'₁, he, hk]
      · rintro ⟨i', hi', hk', he⟩
        have he' : K.getD i' 0 = i := he
        rw [hS.nmod_eq] at hi'
        have hnone : P₁.getD i' none = none := by
          by_contra hne
          have := hS.conv i' hi' (Option.isSome_iff_ne_none.2 hne)
          rw [hk'] at this
          exact absurd this (by norm_num)
        rw [hP₁get i' hi', he'] at hnone
        by_contra hmov
        have := (hps.some_iff i hi).2 ⟨hk, hmov⟩
        rw [hnone] at this
        exact absurd this (by simp)

end GroupIso.Deg2.R2
