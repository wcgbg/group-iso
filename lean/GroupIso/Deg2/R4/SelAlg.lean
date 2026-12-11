import GroupIso.Deg2.R4.ClassDefs
import GroupIso.Deg2.R4.SelGroup
import GroupIso.Deg2.R4.SelOut
import GroupIso.MatrixGroup.Alg.LayerMain
import GroupIso.MatrixGroup.LC.Standard
import GroupIso.Deg2.R4b.Quasisimple

/-!
# Recomputing the classical product of a prepared call

Step R4(a) of `rewrite:common-algorithm` (`rewrite:step-local`) uses the classical product
`D ⊴ A` selected in R2 (`transport:structural-guarantees-recursive-data`: the product of the classical quasisimple factors
whose simple central quotients have order above `T_cl = p^{C_* d}`). The call state does not
store `D`; this file recomputes it from the image `A` of the group on the active factors, when
the index bound `p^{c d}` of `Prepared` is at most `T_cl` (`c ≤ C_*`; the other case of the
paper's regime, `C_* ≥ C₂`, is `selAlg_spec_large` in `Deg2/R4/SelLarge.lean`):

* `selAlg`: compute the components of `A` (`app:matrix-layer`, `app:matrix-components`:
  `MatrixGroup.app_matrix_layer`, on the joint matrix image `actInst f` of the active factors),
  keep those whose simple central quotient has order above `T_cl` (the order of the listed
  permutation representation with kernel `Z(Q)`, `Cited.sims71_order`), and output their
  generators as block-diagonal matrices on all factor modules (`toBd`).
* `selAlg_spec`: on a prepared call with `c ≤ C_*`, the output meets `ClassGens`. The selected
  components generate exactly the classical product `D` of `Prepared` (`iSup_selected_eq`): its
  factors are components of `A` above `T_cl`, and a component outside `D` has central quotient of
  order at most `[A : D] ≤ p^{c d} ≤ T_cl`.
* `selAlg_spec_wit_eq`: the listed elements generate the classical product `D` of `Prepared`
  itself (so a normal subgroup of `A`), used for the normal classical core of the local step of
  `thm:deg3` (`GroupIso.W4Bridge.selAlg_specN`).
* `selAlg_polyTime`.
-/

namespace GroupIso.Deg2.W3R4

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R2 GroupIso.Deg2.R2bStruct
  GroupIso.Deg2.R4 GroupIso.Deg2.R4b GroupIso.MatrixGroup Matrix Turing.MultiTapeTM
  ComputableInPolyTime

/-! ### The algorithm -/

/-- The threshold `T_cl = p^{C_* d}` of a call, with the stored dimension `d`. -/
def thrOf (Cstar : ℕ) (f : CallSt) : ℕ := f.1.field.p ^ (Cstar * origDim f)

/-- The selection test: the simple central quotient of the listed component has order above
`T_cl`. -/
def selTest (Cstar : ℕ) (ordA : PermGrp → ℕ) (f : CallSt) (c : LC.LayerEntry) : Bool :=
  decide (thrOf Cstar f < ordA (LC.quotGrp c))

/-- The generators (in the joint matrix image of the active factors) of the selected
components. -/
def selGens (layA : MatGrpInst → LayerOut) (ordA : PermGrp → ℕ) (Cstar : ℕ) (f : CallSt) :
    List FMat :=
  ((layA (actInst f)).filter (selTest Cstar ordA f)).flatMap fun c => c.1

/-- **The recomputed classical product**: the block-diagonal matrices on all factor modules of
the generators of the selected components. -/
def selAlg (layA : MatGrpInst → LayerOut) (ordA : PermGrp → ℕ) (Cstar : ℕ) (f : CallSt) :
    List FMat :=
  (selGens layA ordA Cstar f).map (toBd f)

/-! ### Polynomial time -/

section PolyTime

theorem actInst_polyTime : ComputableInPolyTime actInst encCallSt MatGrpInst.enc := by
  have hjp := jpOf_polyTime
  have hg := R2.gens_polyTime
  have hb := cbudOf_polyTime
  have hp := cpOf_polyTime
  have hv : ComputableInPolyTime vA encCallSt encUnary := by
    unfold vA
    exact vv_polyTime' hjp
  have hjA : ComputableInPolyTime jpA encCallSt encJP := by
    unfold jpA
    have h1 : ComputableInPolyTime (fun f : CallSt => (jpOf f).1) encCallSt encUnary :=
      (fst _ _).comp hjp
    have h2 : ComputableInPolyTime (fun f : CallSt => (jpOf f).2.2) encCallSt
        (encPair (encList encUnary) (encPair (encList encUnary)
          (encList (encList QTMTInst.encFMat)))) :=
      (snd _ _).comp ((snd _ _).comp hjp)
    exact h1.prod (hv.prod h2)
  have hgl : ComputableInPolyTime (fun f : CallSt => (cgensOf f).length) encCallSt encUnary :=
    (length_list _).comp cgensOf_polyTime
  have ht : ComputableInPolyTime (fun f : CallSt =>
      ((cpOf f, vA f, JP.gens (jpA f) (cgensOf f).length, R4.cbudOf f) : MatGrpInst.Tuple))
      encCallSt MatGrpInst.encTuple := by
    have hgg : ComputableInPolyTime (fun f : CallSt => JP.gens (jpA f) (cgensOf f).length)
        encCallSt (encList QTMTInst.encFMat) :=
      hg.comp (g := fun f : CallSt => (jpA f, (cgensOf f).length)) (hjA.prod hgl)
    exact hp.prod (hv.prod (hgg.prod hb))
  exact matOfTuple_polyTime.comp ht

variable {layA : MatGrpInst → LayerOut} {ordA : PermGrp → ℕ}

theorem selTest_polyTime (Cstar : ℕ) (hord : ComputableInPolyTime ordA PermGrp.enc encNat) :
    ComputableInPolyTime (fun q : CallSt × LC.LayerEntry => selTest Cstar ordA q.1 q.2)
      (encPair encCallSt (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
        (encPair encUnary (encList (encList encUnary)))))) encBool := by
  have hp : ComputableInPolyTime (fun q : CallSt × LC.LayerEntry => q.1.1.field.p)
      (encPair encCallSt (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
        (encPair encUnary (encList (encList encUnary)))))) encUnary :=
    cpOf_polyTime.comp (fst _ _)
  have hd : ComputableInPolyTime (fun q : CallSt × LC.LayerEntry => Cstar * origDim q.1)
      (encPair encCallSt (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
        (encPair encUnary (encList (encList encUnary)))))) encUnary := by
    have h1 : ComputableInPolyTime origDim encCallSt encUnary := by
      unfold origDim; polytime
    exact unary_mul' (const Cstar) (h1.comp (fst _ _))
  have hpow := binary_pow' (unary_to_binary.comp hp) hd
  have hq : ComputableInPolyTime (fun q : CallSt × LC.LayerEntry => ordA (LC.quotGrp q.2))
      (encPair encCallSt (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
        (encPair encUnary (encList (encList encUnary)))))) encNat :=
    hord.comp (LC.quotGrp_polyTime.comp (snd _ _))
  unfold selTest thrOf
  exact binary_lt' hpow hq

theorem selGens_polyTime (Cstar : ℕ) (hlay : ComputableInPolyTime layA MatGrpInst.enc encLayerOut)
    (hord : ComputableInPolyTime ordA PermGrp.enc encNat) :
    ComputableInPolyTime (selGens layA ordA Cstar) encCallSt (encList QTMTInst.encFMat) := by
  have hl : ComputableInPolyTime (fun f : CallSt => layA (actInst f)) encCallSt encLayerOut :=
    hlay.comp actInst_polyTime
  have hfil : ComputableInPolyTime (fun f : CallSt =>
      (layA (actInst f)).filter fun c => selTest Cstar ordA f c) encCallSt encLayerOut :=
    filterWith (test := fun q : CallSt × LC.LayerEntry => selTest Cstar ordA q.1 q.2)
      (par := fun f => f) (selTest_polyTime Cstar hord) id' hl
  have hfl : ComputableInPolyTime (fun c : LC.LayerEntry => c.1)
      (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
        (encPair encUnary (encList (encList encUnary))))) (encList QTMTInst.encFMat) := fst _ _
  unfold selGens
  exact flatMapWithInput (f := fun (_ : CallSt) (c : LC.LayerEntry) => c.1) hfil
    (hfl.comp (snd _ _))

/-- **The recomputation of the classical product is computable in polynomial time.** -/
theorem selAlg_polyTime (Cstar : ℕ) (hlay : ComputableInPolyTime layA MatGrpInst.enc encLayerOut)
    (hord : ComputableInPolyTime ordA PermGrp.enc encNat) :
    ComputableInPolyTime (selAlg layA ordA Cstar) encCallSt (encList QTMTInst.encFMat) := by
  unfold selAlg
  exact mapWithInput (f := fun (f : CallSt) (M : FMat) => toBd f M)
    (selGens_polyTime Cstar hlay hord) toBd_polyTime

end PolyTime

/-! ### Correctness -/

section Spec

variable {layA : MatGrpInst → LayerOut} {ordA : PermGrp → ℕ}

theorem actFam_eq_actFamP (R : RootPar) (f : CallSt) (x : ActTgt R f) :
    actFam R f x = actFamP R.p f x := rfl

/-- The specification of `app:matrix-layer` on the joint matrix image of the active factors,
read with the prime `p` of the root. -/
theorem layerSpec_actInst (hlay : ∀ I : MatGrpInst, I.Valid → LayerSpec I.H (layA I))
    {R : RootPar} {f : CallSt} (hf : Pre f R) : LayerSpec (HA R.p f) (layA (actInst f)) := by
  have hv := (actInst_valid hf).1
  have key : ∀ q (hq : f.1.field.p = q), LayerSpec (HA q f) (layA (actInst f)) := by
    intro q hq
    subst hq
    exact hlay _ hv
  exact key R.p (by rw [hf.field]; rfl)

/-- **The recomputed classical product is correct, for one representation, with the subgroup
made explicit** (`transport:structural-guarantees-recursive-data`, `rewrite:step-local`): if `(cp, π)` is a classical product of the call
with the properties of `Prepared` and its index `[A : D]` is at most the threshold
`T_cl = p^{C_* d}`, then the matrices listed by `selAlg` are the block-diagonal matrices of
generators of `D = π(∏ G_i)` itself (so the listed elements generate `π.range`, which is normal in
`A` when `π.range` is). -/
theorem selAlg_spec_wit_eq (hlay : ∀ I : MatGrpInst, I.Valid → LayerSpec I.H (layA I))
    (hord : ∀ G : PermGrp, G.Valid → ordA G = Nat.card G.G) {R : RootPar} {cst : ℕ}
    {f : CallSt} (hf : Pre f R)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) {cp : CentralProductPres} {π : cp.Cover →* ActTgt R f}
    (hcp : cp.Valid R.p)
    (hfac : ∀ F ∈ cp.factors, F.Stable ∧
      GroupIso.Deg2.IsNonalternating (↥F.group ⧸ Subgroup.center ↥F.group) ∧
      R.p ^ (R.Cstar * R.d) < Nat.card (↥F.group ⧸ Subgroup.center ↥F.group))
    (hle : π.range ≤ (actImage f R ρ).range)
    (hnorm : ∀ a ∈ (actImage f R ρ).range, ∀ x ∈ π.range, a * x * a⁻¹ ∈ π.range)
    (hidx : (π.range.subgroupOf (actImage f R ρ).range).index ≤ R.p ^ (cst * R.d))
    (hnat : NatAct R f cp π)
    (hidxT : (π.range.subgroupOf (actImage f R ρ).range).index ≤ R.p ^ (R.Cstar * R.d)) :
    ∃ xs : List (ActTgt R f),
      List.Forall₂ (fun X x => decMat (decFp R.p) (dimSum f.1.dims) (dimSum f.1.dims) X =
        bdMat R.p f.1 (actFam R f x)) (selAlg layA ordA R.Cstar f) xs ∧
      ClassWit R cst f ρ (Subgroup.closure {x | x ∈ xs}) ∧
      Subgroup.closure {x | x ∈ xs} = π.range := by
  have hfp : f.1.field.p = R.p := by rw [hf.field]; rfl
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have : Finite (Module.End (ZMod R.p) (Vec R.p (vA f))) := Module.finite_of_finite (ZMod R.p)
  have : Finite (GLin (ZMod R.p) (Vec R.p (vA f))) := Finite.of_injective _ Units.val_injective
  obtain ⟨Θ, hΘinj, hΘrel, hΘrange⟩ :=
    exists_theta (p := R.p) hfp hρ hf.valid.perms hf.valid.reps_len
  have hL := layerSpec_actInst hlay hf
  set T := R.p ^ (R.Cstar * R.d) with hT
  have hthr : thrOf R.Cstar f = T := by rw [thrOf, hfp, hf.d_eq]
  -- the cover, transported to the joint matrix image
  have hπΘ : ∀ c, π c ∈ Θ.range := fun c => by
    rw [hΘrange]
    exact hle ⟨c, rfl⟩
  let Θ' := MonoidHom.ofInjective hΘinj
  let πJ : cp.Cover →* HA R.p f := Θ'.symm.toMonoidHom.comp (π.codRestrict Θ.range hπΘ)
  have hΘπ : ∀ c, Θ (πJ c) = π c := fun c => by
    have := congrArg Subtype.val (Θ'.apply_symm_apply ⟨π c, hπΘ c⟩)
    rw [MonoidHom.ofInjective_apply] at this
    exact this
  have hnormJ : πJ.range.Normal := ⟨fun n hn g => by
    obtain ⟨c, rfl⟩ := hn
    have hg : Θ g ∈ (actImage f R ρ).range := by
      rw [actImage_eq_actP, ← hΘrange]
      exact ⟨g, rfl⟩
    obtain ⟨c', hc'⟩ := hnorm (Θ g) hg (π c) ⟨c, rfl⟩
    refine ⟨c', hΘinj ?_⟩
    rw [hΘπ, hc', map_mul, map_mul, map_inv, hΘπ]⟩
  have hidxJ : πJ.range.index ≤ T := by
    let e : HA R.p f ≃* (actImage f R ρ).range := Θ'.trans (MulEquiv.subgroupCongr hΘrange)
    have he : ∀ g, (e g : ActTgtP R.p f) = Θ g := fun g => by
      show ((Θ' g : Θ.range) : ActTgtP R.p f) = Θ g
      rw [MonoidHom.ofInjective_apply]
    have hmap : πJ.range.map e.toMonoidHom = π.range.subgroupOf (actImage f R ρ).range := by
      ext y
      constructor
      · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
        rw [Subgroup.mem_subgroupOf]
        show (e (πJ c) : ActTgtP R.p f) ∈ π.range
        rw [he, hΘπ]
        exact ⟨c, rfl⟩
      · intro hy
        rw [Subgroup.mem_subgroupOf] at hy
        obtain ⟨c, hc⟩ := hy
        refine ⟨πJ c, ⟨c, rfl⟩, Subtype.ext ?_⟩
        show (e (πJ c) : ActTgtP R.p f) = y
        rw [he, hΘπ, hc]
    have h1 := Subgroup.index_map_equiv (H := πJ.range) e
    rw [show (Subgroup.map (e : HA R.p f →* (actImage f R ρ).range) πJ.range) =
      πJ.range.map e.toMonoidHom from rfl, hmap] at h1
    rw [← h1]
    exact hidxT
  -- the selected components
  let S : Subgroup (HA R.p f) → Prop := fun Q => ∃ c ∈ layA (actInst f),
    selTest R.Cstar ordA f c = true ∧ (matGroup R.p (vA f) c.1).subgroupOf (HA R.p f) = Q
  have hcard : ∀ c ∈ layA (actInst f), ordA (LC.quotGrp c) =
      Nat.card (↥(matGroup R.p (vA f) c.1) ⧸ Subgroup.center ↥(matGroup R.p (vA f) c.1)) :=
    fun c hc => by
      obtain ⟨hv, hc'⟩ := LC.quotGrp_spec hL hc
      rw [hord _ hv, hc']
  have hS : ∀ Q, S Q → IsQuasisimple Q ∧ T < Nat.card (Q ⧸ Subgroup.center Q) := by
    rintro Q ⟨c, hc, htest, rfl⟩
    let e := Subgroup.subgroupOfEquivOfLe (Alg.matGroup_le_of_liftsOK (hL.lifts c hc).1)
    refine ⟨LC.isQuasisimple_of_mulEquiv e.symm (hL.component c hc).2, ?_⟩
    rw [LC.card_center_quot_of_mulEquiv e, ← hcard c hc, ← hthr]
    simpa [selTest] using htest
  have hcompl : ∀ Q : Subgroup (HA R.p f), Q.IsSubnormal → IsQuasisimple Q →
      T < Nat.card (Q ⧸ Subgroup.center Q) → S Q := by
    intro Q hsub hq hbig
    have hQ'le : Q.map (HA R.p f).subtype ≤ HA R.p f := Subgroup.map_subtype_le Q
    have hQ'sub : (Q.map (HA R.p f).subtype).subgroupOf (HA R.p f) = Q :=
      Subgroup.comap_map_eq_self_of_injective (HA R.p f).subtype_injective Q
    let eQ : Q ≃* Q.map (HA R.p f).subtype :=
      Q.equivMapOfInjective _ (HA R.p f).subtype_injective
    have hq' : IsQuasisimple (Q.map (HA R.p f).subtype) := LC.isQuasisimple_of_mulEquiv eQ hq
    obtain ⟨c, hc, hcQ⟩ := hL.complete _ hQ'le (by rw [hQ'sub]; exact hsub) hq'
    refine ⟨c, hc, ?_, by rw [hcQ, hQ'sub]⟩
    simp only [selTest, decide_eq_true_eq]
    rw [hthr, hcard c hc, hcQ, ← LC.card_center_quot_of_mulEquiv eQ]
    exact hbig
  have hsel := @iSup_selected_eq _ _ _ (fun t => ↥(cp.factors[t]).group) _ _
    (fun t => classicalFactor_quasisimple _ (hcp.factors _ (List.getElem_mem _)).1
      (hfac _ (List.getElem_mem _)).1) πJ hnormJ T hidxJ
    (fun t => (hfac _ (List.getElem_mem _)).2.2)
    S hS hcompl
  -- the listed generators
  have hgens : ∀ M ∈ selGens layA ordA R.Cstar f, ∃ c ∈ layA (actInst f),
      selTest R.Cstar ordA f c = true ∧ M ∈ c.1 := by
    intro M hM
    simp only [selGens, List.mem_flatMap, List.mem_filter] at hM
    obtain ⟨c, ⟨hc, ht⟩, hMc⟩ := hM
    exact ⟨c, hc, ht, hMc⟩
  have hex : ∀ M ∈ selGens layA ordA R.Cstar f, ∃ g : HA R.p f,
      (g.1 : Vec R.p (vA f) →ₗ[ZMod R.p] Vec R.p (vA f)) = matLin R.p (vA f) M := by
    intro M hM
    obtain ⟨c, hc, -, hMc⟩ := hgens M hM
    obtain ⟨-, g, hg, hgM⟩ := (hL.lifts c hc).1 M hMc
    exact ⟨⟨g, hg⟩, hgM⟩
  obtain ⟨gs, hgs⟩ := exists_forall₂_of_forall _ hex
  refine ⟨gs.map Θ, ?_, ?_⟩
  · unfold selAlg
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hgs.imp fun M g hgM => decMat_toBd_of_jrel hfp hgM (hΘrel g)
  · have h1 : Subgroup.closure {g | g ∈ gs} = πJ.range := by
      rw [← hsel]
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro g hg
        obtain ⟨M, hM, hgM⟩ := forall₂_mem_right' hgs hg
        obtain ⟨c, hc, ht, hMc⟩ := hgens M hM
        refine le_iSup₂_of_le (f := fun (Q : Subgroup (HA R.p f)) (_ : S Q) => Q)
          ((matGroup R.p (vA f) c.1).subgroupOf (HA R.p f)) ⟨c, hc, ht, rfl⟩ le_rfl ?_
        rw [Subgroup.mem_subgroupOf]
        exact Subgroup.subset_closure ⟨M, hMc, hgM⟩
      · refine iSup₂_le fun Q hQ => ?_
        obtain ⟨c, hc, ht, rfl⟩ := hQ
        intro y hy
        rw [Subgroup.mem_subgroupOf] at hy
        have hle' : matGroup R.p (vA f) c.1 ≤
            (Subgroup.closure {g | g ∈ gs}).map (HA R.p f).subtype := by
          rw [matGroup, Subgroup.closure_le]
          rintro g ⟨M, hMc, hgM⟩
          have hM : M ∈ selGens layA ordA R.Cstar f := by
            simp only [selGens, List.mem_flatMap, List.mem_filter]
            exact ⟨c, ⟨hc, ht⟩, hMc⟩
          obtain ⟨g', hg', hg'M⟩ := forall₂_mem_left' hgs hM
          exact ⟨g', Subgroup.subset_closure hg', Units.ext (hg'M.trans hgM.symm)⟩
        obtain ⟨y', hy', hyy⟩ := hle' hy
        rwa [show y' = y from Subtype.ext hyy] at hy'
    have hcl : Subgroup.closure {x | x ∈ gs.map Θ} = π.range := by
      have e1 : {x | x ∈ gs.map Θ} = Θ '' {g | g ∈ gs} := by
        ext x
        simp
      rw [e1, ← MonoidHom.map_closure, h1, MonoidHom.range_eq_map, MonoidHom.range_eq_map,
        Subgroup.map_map]
      congr 1
      exact MonoidHom.ext hΘπ
    exact ⟨⟨cp, π, hcp, hfac, hle, hidx, hnat, hcl.symm⟩, hcl⟩

/-- **The recomputed classical product is correct, for one representation** (`transport:structural-guarantees-recursive-data`, `rewrite:step-local`): if `(cp, π)` is a classical product of the call with the properties of `Prepared`
and its index `[A : D]` is at most the threshold `T_cl = p^{C_* d}`, then the matrices listed by
`selAlg` are the block-diagonal matrices of generators of `D = π(∏ G_i)` itself
(`selAlg_spec_wit_eq`). -/
theorem selAlg_spec_wit (hlay : ∀ I : MatGrpInst, I.Valid → LayerSpec I.H (layA I))
    (hord : ∀ G : PermGrp, G.Valid → ordA G = Nat.card G.G) {R : RootPar} {cst : ℕ}
    {f : CallSt} (hf : Pre f R)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) {cp : CentralProductPres} {π : cp.Cover →* ActTgt R f}
    (hcp : cp.Valid R.p)
    (hfac : ∀ F ∈ cp.factors, F.Stable ∧
      GroupIso.Deg2.IsNonalternating (↥F.group ⧸ Subgroup.center ↥F.group) ∧
      R.p ^ (R.Cstar * R.d) < Nat.card (↥F.group ⧸ Subgroup.center ↥F.group))
    (hle : π.range ≤ (actImage f R ρ).range)
    (hnorm : ∀ a ∈ (actImage f R ρ).range, ∀ x ∈ π.range, a * x * a⁻¹ ∈ π.range)
    (hidx : (π.range.subgroupOf (actImage f R ρ).range).index ≤ R.p ^ (cst * R.d))
    (hnat : NatAct R f cp π)
    (hidxT : (π.range.subgroupOf (actImage f R ρ).range).index ≤ R.p ^ (R.Cstar * R.d)) :
    ∃ xs : List (ActTgt R f),
      List.Forall₂ (fun X x => decMat (decFp R.p) (dimSum f.1.dims) (dimSum f.1.dims) X =
        bdMat R.p f.1 (actFam R f x)) (selAlg layA ordA R.Cstar f) xs ∧
      ClassWit R cst f ρ (Subgroup.closure {x | x ∈ xs}) := by
  obtain ⟨xs, h1, h2, -⟩ := selAlg_spec_wit_eq hlay hord hf hρ hcp hfac hle hnorm hidx hnat hidxT
  exact ⟨xs, h1, h2⟩

/-- **The recomputed classical product is correct** (`transport:structural-guarantees-recursive-data`, `rewrite:step-local`): on a
prepared call whose index bound `p^{c d}` is at most the threshold `T_cl = p^{C_* d}`
(`c ≤ C_*`), the matrices listed by `selAlg` are the block-diagonal matrices of generators of
the classical product `D` of `Prepared` (`ClassGens`). -/
theorem selAlg_spec (hlay : ∀ I : MatGrpInst, I.Valid → LayerSpec I.H (layA I))
    (hord : ∀ G : PermGrp, G.Valid → ordA G = Nat.card G.G) {R : RootPar} {cst : ℕ}
    (hcst : cst ≤ R.Cstar) {f : CallSt} (hf : Pre f R) (hp : Prepared f R cst) :
    ClassGens R cst f (selAlg layA ordA R.Cstar f) := by
  intro ρ hρ
  obtain ⟨cp, π, hcp, hfac, hle, hnorm, hidx, hnat⟩ := hp ρ hρ
  exact selAlg_spec_wit hlay hord hf hρ hcp hfac hle hnorm hidx hnat
    (hidx.trans (Nat.pow_le_pow_right hf.prime.pos (Nat.mul_le_mul_right _ hcst)))

end Spec

end GroupIso.Deg2.W3R4
