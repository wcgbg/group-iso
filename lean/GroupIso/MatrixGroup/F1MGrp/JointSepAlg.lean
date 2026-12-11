import GroupIso.MatrixGroup.F1MGrp.JointSepMath

/-!
# Separation in a simultaneous image: the construction

`lem:joint-separation` (the constructive clause of `lem:joint-separation`) and its proof, `lem:joint-separation`. Lift the simultaneous image `(e, 1)` for each generator of `E`. These lifts and the generators of the joint kernel generate the full preimage.

`Γ` acts on `F_p^{n_A} ⊔ F_p^{n_B}` through `θ = (α, β)` (degree `p^{n_A} + p^{n_B}`), listed on
its generators (`abGens`). The construction `jsAlg memb ps`:

* the pairs `(e, 1)` for the listed generators `e` of `E`;
* for each `e`, a lift: a straight-line program for the permutation of `(e, 1)` in the listed
  generators of `θ(Γ)` (`Cited.sims71_membership`), evaluated on the generators of `Γ`
  (`F1MGrp.liftOf`);
* generators of `ker(α, β) = ker θ`, a pointwise stabiliser (`Cited.sims71_pointwiseStabilizer`,
  `F1MGrp.kerOf`).

This uses `|E-gens| + 1` membership and stabiliser operations, polynomially many.

* `jsAlg_polyTime`: polynomial time for polynomial-time `memb`, `ps`;
* `js_lift`, `js_ker`: correctness of the lifts and of the kernel; the assembly is in
  `GroupIso/MatrixGroup/Separation.lean`.

All proved.
-/

namespace GroupIso.F1MGrp

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MatrixGroup GroupIso.MatrixGroup.LCLinks
  GroupIso.GroupIsoSec.ModAlg

/-! ### The algorithm -/

/-- The number `p^{n_A}` of vectors of `F_p^{n_A}`. -/
abbrev nAv (J : JointSepInst) : ℕ := (allVecs J.p J.nA J.budget).length

/-- The number `p^{n_B}` of vectors of `F_p^{n_B}`. -/
abbrev nBv (J : JointSepInst) : ℕ := (allVecs J.p J.nB J.budget).length

/-- The generators `γ_j` of `Γ` acting on `F_p^{n_A} ⊔ F_p^{n_B}` through `(α(γ_j), β(γ_j))`. -/
def abGens (J : JointSepInst) : List (List ℕ) :=
  (List.range J.Ggens.length).map fun i => pairL (nAv J)
    (vecPermL J.p J.nA J.budget (J.Aimgs.getD i [])) (vecPermL J.p J.nB J.budget (J.Bimgs.getD i []))

/-- The permutation of `F_p^{n_A} ⊔ F_p^{n_B}` induced by `(e, 1)`. -/
def eTarget (J : JointSepInst) (e : FMat) : List ℕ :=
  pairL (nAv J) (vecPermL J.p J.nA J.budget e) (List.range (nBv J))

/-- The lift of `(e, 1)` to `Γ`. -/
def liftE (memb : PermGrp × List ℕ → Option SLP) (J : JointSepInst) (e : FMat) : FMat :=
  liftOf memb J.p J.d (nAv J + nBv J) J.Ggens (abGens J) (eTarget J e)

/-- The generators of `ker(α, β)`. -/
def kerAB (ps : PermGrp × List ℕ → ElemsOut) (J : JointSepInst) : List FMat :=
  kerOf ps J.p J.d J.budget (nAv J + nBv J) J.Ggens (abGens J)

/-- **The construction of `lem:joint-separation`**: the pairs `(e, 1)`,
and the lifts of the `(e, 1)` together with generators of `ker(α, β)`. -/
def jsAlg (memb : PermGrp × List ℕ → Option SLP) (ps : PermGrp × List ℕ → ElemsOut)
    (J : JointSepInst) : JointSepOut :=
  (J.Egens.map fun e => (e, idMatL J.nB), J.Egens.map (liftE memb J) ++ kerAB ps J)

/-! ### Polynomial time -/

section PolyTime

theorem jsTuple_polyTime : ComputableInPolyTime JointSepInst.equivTuple JointSepInst.enc
    JointSepInst.encTuple :=
  of_eq fun _ => rfl

theorem jsP_polyTime : ComputableInPolyTime (fun J : JointSepInst => J.p) JointSepInst.enc
    encUnary := (fst _ _).comp jsTuple_polyTime

theorem jsD_polyTime : ComputableInPolyTime (fun J : JointSepInst => J.d) JointSepInst.enc
    encUnary := (fst _ _).comp ((snd _ _).comp jsTuple_polyTime)

theorem jsNA_polyTime : ComputableInPolyTime (fun J : JointSepInst => J.nA) JointSepInst.enc
    encUnary := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp jsTuple_polyTime))

theorem jsNB_polyTime : ComputableInPolyTime (fun J : JointSepInst => J.nB) JointSepInst.enc
    encUnary := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp jsTuple_polyTime)))

theorem jsG_polyTime : ComputableInPolyTime (fun J : JointSepInst => J.Ggens) JointSepInst.enc
    (encList QTMTInst.encFMat) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    jsTuple_polyTime))))

theorem jsA_polyTime : ComputableInPolyTime (fun J : JointSepInst => J.Aimgs) JointSepInst.enc
    (encList QTMTInst.encFMat) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp jsTuple_polyTime)))))

theorem jsB_polyTime : ComputableInPolyTime (fun J : JointSepInst => J.Bimgs) JointSepInst.enc
    (encList QTMTInst.encFMat) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp ((snd _ _).comp jsTuple_polyTime))))))

theorem jsE_polyTime : ComputableInPolyTime (fun J : JointSepInst => J.Egens) JointSepInst.enc
    (encList QTMTInst.encFMat) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp jsTuple_polyTime)))))))

theorem jsBudget_polyTime : ComputableInPolyTime (fun J : JointSepInst => J.budget)
    JointSepInst.enc encUnary :=
  (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp jsTuple_polyTime)))))))

theorem nAv_polyTime : ComputableInPolyTime nAv JointSepInst.enc encUnary :=
  (length_list _).comp (LCLinks.allVecs_polyTime' jsP_polyTime jsNA_polyTime jsBudget_polyTime)

theorem nBv_polyTime : ComputableInPolyTime nBv JointSepInst.enc encUnary :=
  (length_list _).comp (LCLinks.allVecs_polyTime' jsP_polyTime jsNB_polyTime jsBudget_polyTime)

theorem nGv_polyTime : ComputableInPolyTime (fun J : JointSepInst =>
    (allVecs J.p J.d J.budget).length) JointSepInst.enc encUnary :=
  (length_list _).comp (LCLinks.allVecs_polyTime' jsP_polyTime jsD_polyTime jsBudget_polyTime)

theorem abGens_polyTime : ComputableInPolyTime abGens JointSepInst.enc encPermLs := by
  have hp := jsP_polyTime
  have hb := jsBudget_polyTime
  unfold abGens
  exact mapWithInput (f := fun (J : JointSepInst) (i : ℕ) => pairL (nAv J)
      (vecPermL J.p J.nA J.budget (J.Aimgs.getD i []))
      (vecPermL J.p J.nB J.budget (J.Bimgs.getD i [])))
    (range.comp ((length_list _).comp jsG_polyTime))
    (pairL_polyTime' (nAv_polyTime.comp (fst _ _))
      (vecPermL_polyTime' (hp.comp (fst _ _)) (jsNA_polyTime.comp (fst _ _)) (hb.comp (fst _ _))
        (listGetDWithInput (jsA_polyTime.comp (fst _ _)) (snd _ _) []))
      (vecPermL_polyTime' (hp.comp (fst _ _)) (jsNB_polyTime.comp (fst _ _)) (hb.comp (fst _ _))
        (listGetDWithInput (jsB_polyTime.comp (fst _ _)) (snd _ _) [])))

theorem eTarget_polyTime : ComputableInPolyTime (fun q : JointSepInst × FMat => eTarget q.1 q.2)
    (encPair JointSepInst.enc QTMTInst.encFMat) (encList encUnary) := by
  unfold eTarget
  exact pairL_polyTime' (nAv_polyTime.comp (fst _ _))
    (vecPermL_polyTime' (jsP_polyTime.comp (fst _ _)) (jsNA_polyTime.comp (fst _ _))
      (jsBudget_polyTime.comp (fst _ _)) (snd _ _))
    (range.comp (nBv_polyTime.comp (fst _ _)))

theorem liftE_polyTime {memb : PermGrp × List ℕ → Option SLP}
    (hmemb : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (fun q : JointSepInst × FMat => liftE memb q.1 q.2)
      (encPair JointSepInst.enc QTMTInst.encFMat) QTMTInst.encFMat := by
  have hp := jsP_polyTime.comp (fst JointSepInst.enc QTMTInst.encFMat)
  have hd := jsD_polyTime.comp (fst JointSepInst.enc QTMTInst.encFMat)
  have hG := jsG_polyTime.comp (fst JointSepInst.enc QTMTInst.encFMat)
  have hN := addU_polyTime' (nAv_polyTime.comp (fst JointSepInst.enc QTMTInst.encFMat))
    (nBv_polyTime.comp (fst JointSepInst.enc QTMTInst.encFMat))
  have hgrp := permGrp_polyTime' hN (abGens_polyTime.comp (fst _ _))
  have hS := slpOf_polyTime' hmemb hgrp eTarget_polyTime
  have hev := matOpsF_evalL_polyTime.comp (g := fun q : JointSepInst × FMat =>
    (((q.1.p, q.1.d), q.1.Ggens), slpOf memb ⟨nAv q.1 + nBv q.1, abGens q.1⟩ (eTarget q.1 q.2)))
    (((hp.prod hd).prod hG).prod hS)
  have hh := (ComputableInPolyTime.headD (encA := QTMTInst.encFMat)
    (encL := encList QTMTInst.encFMat) []).comp hev
  unfold liftE liftOf
  exact normF_polyTime' hp hd hh

theorem kerAB_polyTime {ps : PermGrp × List ℕ → ElemsOut}
    (hps : ComputableInPolyTime ps (encPair PermGrp.enc (encList encUnary)) encElemsOut) :
    ComputableInPolyTime (kerAB ps) JointSepInst.enc (encList QTMTInst.encFMat) := by
  have hp := jsP_polyTime
  have hd := jsD_polyTime
  have hb := jsBudget_polyTime
  have hG := jsG_polyTime
  have hN := addU_polyTime' nAv_polyTime nBv_polyTime
  have hgens : ComputableInPolyTime (fun J : JointSepInst =>
      kerGensOf J.p J.d J.budget J.Ggens (abGens J)) JointSepInst.enc encPermLs := by
    unfold kerGensOf
    exact mapWithInput (f := fun (J : JointSepInst) (i : ℕ) => pairL
        (allVecs J.p J.d J.budget).length (vecPermL J.p J.d J.budget (J.Ggens.getD i []))
        ((abGens J).getD i [])) (range.comp ((length_list _).comp hG))
      (pairL_polyTime' (nGv_polyTime.comp (fst _ _))
        (vecPermL_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _)) (hb.comp (fst _ _))
          (listGetDWithInput (hG.comp (fst _ _)) (snd _ _) []))
        (listGetDWithInput (abGens_polyTime.comp (fst _ _)) (snd _ _) []))
  have hpts : ComputableInPolyTime (fun J : JointSepInst =>
      kerPtsOf J.p J.d J.budget (nAv J + nBv J)) JointSepInst.enc (encList encUnary) := by
    unfold kerPtsOf
    exact mapWithInput (f := fun (J : JointSepInst) (i : ℕ) => (allVecs J.p J.d J.budget).length + i)
      (range.comp hN) (addU_polyTime' (nGv_polyTime.comp (fst _ _)) (snd _ _))
  have hgrp := permGrp_polyTime' (addU_polyTime' nGv_polyTime hN) hgens
  have hP := (snd _ _).comp (hps.comp (hgrp.prod hpts))
  have hev := matOpsF_evalL_polyTime.comp (g := fun J : JointSepInst =>
    (((J.p, J.d), J.Ggens), (ps (⟨(allVecs J.p J.d J.budget).length + (nAv J + nBv J),
      kerGensOf J.p J.d J.budget J.Ggens (abGens J)⟩,
        kerPtsOf J.p J.d J.budget (nAv J + nBv J))).2)) (((hp.prod hd).prod hG).prod hP)
  unfold kerAB kerOf
  exact mapWithInput (f := fun (J : JointSepInst) (M : FMat) => normF J.p J.d M) hev
    (normF_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _)) (snd _ _))

/-- **The construction runs in polynomial time** for polynomial-time membership and pointwise
stabiliser algorithms. -/
theorem jsAlg_polyTime {memb : PermGrp × List ℕ → Option SLP} {ps : PermGrp × List ℕ → ElemsOut}
    (hmemb : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
    (hps : ComputableInPolyTime ps (encPair PermGrp.enc (encList encUnary)) encElemsOut) :
    ComputableInPolyTime (jsAlg memb ps) JointSepInst.enc encJointSepOut := by
  have h1 : ComputableInPolyTime (fun J : JointSepInst => J.Egens.map fun e => (e, idMatL J.nB))
      JointSepInst.enc (encList (encPair QTMTInst.encFMat QTMTInst.encFMat)) :=
    mapWithInput (f := fun (J : JointSepInst) (e : FMat) => (e, idMatL J.nB)) jsE_polyTime
      ((snd _ _).prod (idMatL_polyTime' (jsNB_polyTime.comp (fst _ _))))
  have h2 : ComputableInPolyTime (fun J : JointSepInst => J.Egens.map (liftE memb J))
      JointSepInst.enc (encList QTMTInst.encFMat) :=
    mapWithInput (f := fun (J : JointSepInst) (e : FMat) => liftE memb J e) jsE_polyTime
      (liftE_polyTime hmemb)
  have h3 := (listAppend QTMTInst.encFMat).comp (h2.prod (kerAB_polyTime hps))
  unfold jsAlg
  exact h1.prod h3

end PolyTime

/-! ### Correctness of the lifts and of the kernel -/

theorem exists_forall₂_of_forall {α β : Type*} {R : α → β → Prop} :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, R a b) → ∃ l' : List β, List.Forall₂ R l l'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl'⟩ := exists_forall₂_of_forall l fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

theorem matOK_idMatL' {p : ℕ} [Fact p.Prime] (n : ℕ) : MatOK p n (idMatL n) := by
  refine ⟨⟨by simp [idMatL], fun r hr => ?_⟩, ?_⟩
  · simp only [idMatL, List.mem_map, List.mem_range] at hr
    obtain ⟨i, -, rfl⟩ := hr
    refine ⟨by simp, fun e he => ?_⟩
    simp only [List.mem_map, List.mem_range] at he
    obtain ⟨j, -, rfl⟩ := he
    have := (Fact.out : p.Prime).one_lt
    split_ifs <;> simp <;> omega
  · rw [idMatL_dec]; simp

theorem isLift_idMatL' {p : ℕ} [Fact p.Prime] (n : ℕ) : IsLift p n (idMatL n) 1 := by
  show matLin p n (idMatL n) = _
  rw [matLin, idMatL_dec, Matrix.toLin'_one]
  rfl

section Correct

variable {J : JointSepInst} [Fact J.p.Prime]

/-- The action `θ = (α, β)` of `Γ` on `F_p^{n_A} ⊔ F_p^{n_B}`. -/
noncomputable def thetaAB (hbA : J.p ^ J.nA ≤ J.budget) (hbB : J.p ^ J.nB ≤ J.budget)
    (α : J.G →* GLin (ZMod J.p) (Vec J.p J.nA)) (β : J.G →* GLin (ZMod J.p) (Vec J.p J.nB)) :
    J.G →* Equiv.Perm (Fin (nAv J + nBv J)) :=
  (pairHomL hbA hbB).comp (α.prod β)

theorem abGens_rep (hbA : J.p ^ J.nA ≤ J.budget) (hbB : J.p ^ J.nB ≤ J.budget)
    (α : J.G →* GLin (ZMod J.p) (Vec J.p J.nA)) (β : J.G →* GLin (ZMod J.p) (Vec J.p J.nB))
    (hα : LinOnGens J.Ggens J.Aimgs α) (hβ : LinOnGens J.Ggens J.Bimgs β)
    (Gs : List J.G) (hGs : List.Forall₂ (IsLift J.p J.d) J.Ggens (Gs.map J.G.subtype)) :
    List.Forall₂ (PermRep (nAv J + nBv J)) (abGens J) (Gs.map (thetaAB hbA hbB α β)) := by
  have hlenG : J.Ggens.length = Gs.length := by simpa using hGs.length_eq
  rw [List.forall₂_iff_get]
  refine ⟨by simp [abGens, hlenG], fun i h1 h2 => ?_⟩
  have hi : i < Gs.length := by simpa using h2
  have hiG : i < J.Ggens.length := hlenG ▸ hi
  have hL : IsLift J.p J.d J.Ggens[i] (Gs[i] : GLin (ZMod J.p) (Vec J.p J.d)) := by
    have := (List.forall₂_iff_get.1 hGs).2 i hiG (by simpa using hi)
    simpa using this
  have hA : IsLift J.p J.nA (J.Aimgs.getD i []) (α Gs[i]) := (hα i hiG Gs[i] hL.symm).symm
  have hB : IsLift J.p J.nB (J.Bimgs.getD i []) (β Gs[i]) := (hβ i hiG Gs[i] hL.symm).symm
  simp only [List.get_eq_getElem, abGens, List.getElem_map, List.getElem_range]
  exact pairL_rep_pair hbA hbB hA hB

/-- **The lifts are correct**: if `(ê, 1) ∈ (α, β)(Γ)` for the element `ê` listed by `e`, then
`liftE memb J e` is a well-formed matrix of an element `g ∈ Γ` with `α(g) = ê` and `β(g) = 1`. -/
theorem js_lift {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembSpecOK memb)
    (hbA : J.p ^ J.nA ≤ J.budget) (hbB : J.p ^ J.nB ≤ J.budget)
    (α : J.G →* GLin (ZMod J.p) (Vec J.p J.nA)) (β : J.G →* GLin (ZMod J.p) (Vec J.p J.nB))
    (hα : LinOnGens J.Ggens J.Aimgs α) (hβ : LinOnGens J.Ggens J.Bimgs β)
    (Gs : List J.G) (hGs : List.Forall₂ (IsLift J.p J.d) J.Ggens (Gs.map J.G.subtype))
    (htop : Subgroup.closure {g | g ∈ Gs} = ⊤) {e : FMat} {ê : GLin (ZMod J.p) (Vec J.p J.nA)}
    (he : IsLift J.p J.nA e ê) (hmem : (ê, (1 : GLin (ZMod J.p) (Vec J.p J.nB))) ∈ (α.prod β).range) :
    ∃ g : J.G, α g = ê ∧ β g = 1 ∧ IsLift J.p J.d (liftE memb J e) g ∧
      MatOK J.p J.d (liftE memb J e) := by
  obtain ⟨g₀, hg₀⟩ := hmem
  have h1 : PermRep (allVecs J.p J.nB J.budget).length (List.range (nBv J)) (vecHom hbB 1) := by
    rw [map_one]; exact GroupIso.GroupIsoSec.SmallSubsetAlg.permRep_range
  have hσ : PermRep (nAv J + nBv J) (eTarget J e) (thetaAB hbA hbB α β g₀) := by
    have : thetaAB hbA hbB α β g₀ = pairHomL hbA hbB (ê, 1) := by
      simp only [thetaAB, MonoidHom.coe_comp, Function.comp_apply]
      rw [hg₀]
    rw [this]
    exact pairL_rep (vecPermL_rep hbA he) h1
  obtain ⟨g, hθ, hL, hok⟩ := liftOf_spec hmemb Gs hGs htop (thetaAB hbA hbB α β)
    (abGens_rep hbA hbB α β hα hβ Gs hGs) hσ
  have h2 := pairHomL_injective hbA hbB hθ
  rw [hg₀, MonoidHom.prod_apply] at h2
  exact ⟨g, congrArg Prod.fst h2, congrArg Prod.snd h2, hL, hok⟩

/-- **The kernel is correct**: `kerAB ps J` lists well-formed matrices of elements of `Γ`
generating `ker(α, β)`. -/
theorem js_ker {ps : PermGrp × List ℕ → ElemsOut} (hps : PSSpec ps) (hbG : J.p ^ J.d ≤ J.budget)
    (hbA : J.p ^ J.nA ≤ J.budget) (hbB : J.p ^ J.nB ≤ J.budget)
    (α : J.G →* GLin (ZMod J.p) (Vec J.p J.nA)) (β : J.G →* GLin (ZMod J.p) (Vec J.p J.nB))
    (hα : LinOnGens J.Ggens J.Aimgs α) (hβ : LinOnGens J.Ggens J.Bimgs β)
    (Gs : List J.G) (hGs : List.Forall₂ (IsLift J.p J.d) J.Ggens (Gs.map J.G.subtype))
    (htop : Subgroup.closure {g | g ∈ Gs} = ⊤) :
    ∃ ks : List J.G, List.Forall₂ (IsLift J.p J.d) (kerAB ps J) (ks.map J.G.subtype) ∧
      Subgroup.closure {k | k ∈ ks} = (α.prod β).ker ∧ ∀ M ∈ kerAB ps J, MatOK J.p J.d M := by
  obtain ⟨ks, hks, hcl, hok⟩ := kerOf_spec hps hbG Gs hGs htop (thetaAB hbA hbB α β)
    (abGens_rep hbA hbB α β hα hβ Gs hGs)
  refine ⟨ks, hks, ?_, hok⟩
  rw [hcl]
  ext g
  simp only [MonoidHom.mem_ker, thetaAB, MonoidHom.coe_comp, Function.comp_apply]
  constructor
  · intro h
    exact pairHomL_injective hbA hbB (h.trans (map_one _).symm)
  · intro h
    rw [h, map_one]

end Correct

end GroupIso.F1MGrp
