import GroupIso.MatrixGroup.LC.FacAlgo

/-!
# `app:matrix-links`: correctness of the algorithm

`app:matrix-links`. `facAlg_spec`: when the four sub-algorithms meet their specifications
(`SubSpec`, the conclusions of `fac_mblk`, `fac_central`, `fac_derived`, `fac_central_test`), the
output of `facAlg` satisfies `FactorSpec` (item 2 of `thm:large-component`). The computed lists
are identified with the explicit factors of `GroupIso.MatrixGroup.LinksAbstract`:

* the computed noncentral blocks are those of `NC` (`mem_ncOf`), `jGens J s` generates the kernel
  `J s` (`jGens_spec`), the computed class of `s` is `{j : J j = J s}` (`mem_clsOf`);
* `rGens`, `qGens` generate `R s` and `Q s` (`rGens_spec`, `qGens_spec`), and the last
  component generates the centre (`zGens_spec`).

All proved.
-/

namespace GroupIso.MatrixGroup.LCLinks

open Turing.MultiTapeTM

/-- `g` is central modulo the block kernel in the local component preimage of block `j`. -/
abbrev Cen (J : LinksInst) (j : ℕ) (g : GLin (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d)) :
    Prop :=
  CentralMod (localS J.base.base.H J.base.flag J.loc j)
    (blockKer J.base.base.H (FlagOut.L J.base.base.p J.base.base.d J.base.flag j)
      (FlagOut.U J.base.base.p J.base.base.d J.base.flag j)) g

/-- The specifications of the four sub-algorithms for the constant `c₀`: the conclusions of
`fac_mblk`, `fac_central`, `fac_derived` and `fac_central_test`. -/
structure SubSpec (c₀ : ℕ) (mblkA : LinksInst → List FMat)
    (centA : (LinksInst × List FMat) × List ℕ → List FMat)
    (derA : MatGrpInst × List FMat → List FMat) (cenT : (LinksInst × FMat) × ℕ → Bool) :
    Prop where
  mblk_spec : ∀ J : LinksInst, J.Valid c₀ →
    LiftsOK J.base.base.p J.base.base.d J.base.base.H (mblkA J) ∧
      liftGroup J.base.base.H (mblkA J) = mblk J.base.base.H J.base.flag J.loc
  cent_spec : ∀ (J : LinksInst) (gs : List FMat) (js : List ℕ), J.Valid c₀ →
    LiftsOK J.base.base.p J.base.base.d J.base.base.H gs →
    liftGroup J.base.base.H gs ≤ mblk J.base.base.H J.base.flag J.loc →
    (∀ j ∈ js, j < FlagOut.t J.base.flag) →
    LiftsOK J.base.base.p J.base.base.d J.base.base.H (centA ((J, gs), js)) ∧
    ∀ g, g ∈ liftGroup J.base.base.H (centA ((J, gs), js)) ↔
      g ∈ liftGroup J.base.base.H gs ∧ ∀ j ∈ js,
        CentralMod (localS J.base.base.H J.base.flag J.loc j)
          (blockKer J.base.base.H (FlagOut.L J.base.base.p J.base.base.d J.base.flag j)
            (FlagOut.U J.base.base.p J.base.base.d J.base.flag j)) g
  der_spec : ∀ (I : MatGrpInst) (gs : List FMat), I.Valid → LiftsOK I.p I.d I.H gs →
    LiftsOK I.p I.d I.H (derA (I, gs)) ∧
    liftGroup I.H (derA (I, gs)) = opc I.H ⊔ ⁅liftGroup I.H gs, liftGroup I.H gs⁆
  test_spec : ∀ (J : LinksInst) (M : FMat) (j : ℕ) (g : GLin (ZMod J.base.base.p)
      (Vec J.base.base.p J.base.base.d)), J.Valid c₀ →
    g ∈ mblk J.base.base.H J.base.flag J.loc →
    (g : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p]
      Vec J.base.base.p J.base.base.d) = matLin J.base.base.p J.base.base.d M →
    j < FlagOut.t J.base.flag →
    (cenT ((J, M), j) = true ↔
      CentralMod (localS J.base.base.H J.base.flag J.loc j)
        (blockKer J.base.base.H (FlagOut.L J.base.base.p J.base.base.d J.base.flag j)
          (FlagOut.U J.base.base.p J.base.base.d J.base.flag j)) g)

section Correct

variable {c₀ : ℕ} {mblkA : LinksInst → List FMat}
  {centA : (LinksInst × List FMat) × List ℕ → List FMat}
  {derA : MatGrpInst × List FMat → List FMat} {cenT : (LinksInst × FMat) × ℕ → Bool}
  (hsub : SubSpec c₀ mblkA centA derA cenT) {X : LinksInst} (hc₀ : 11 ≤ c₀) (hJ : X.Valid c₀)

include hc₀ hJ in
/-- The setting of `app:matrix-links` for a valid instance. -/
theorem setting_of : LinksSetting (opc X.base.base.H) (mblk X.base.base.H X.base.flag X.loc)
    (LsOf X.base X.loc) (KsOf X.base) :=
  facSetting hc₀ hJ.1 hJ.2.1 hJ.2.2

include hsub hJ in
/-- The centrality test of a list of lifts of a subgroup of `M_blk`. -/
theorem cenAll_iff (hc₀ : 11 ≤ c₀) {gs : List FMat}
    (hgs : LiftsOK X.base.base.p X.base.base.d X.base.base.H gs)
    (hle : liftGroup X.base.base.H gs ≤ mblk X.base.base.H X.base.flag X.loc) {j : ℕ}
    (hj : j < tOf X) :
    cenAll cenT X gs j = true ↔ ∀ g ∈ liftGroup X.base.base.H gs, Cen X j g := by
  have hLS := setting_of hc₀ hJ
  set Z := centralModSub _ _ (hLS.K_normal ⟨j, hj⟩)
  have hML : mblk X.base.base.H X.base.flag X.loc ≤ localS X.base.base.H X.base.flag X.loc j :=
    hLS.M_le_L ⟨j, hj⟩
  constructor
  · intro h
    have hle' : liftGroup X.base.base.H gs ≤ Z := by
      refine sup_le ((Subgroup.closure_le _).2 ?_) fun o ho => ⟨hML (hLS.O_le_M ho),
        cen_of_mem_K hLS (hLS.O_le_K ⟨j, hj⟩ ho)⟩
      rintro x ⟨M, hM, hxM⟩
      have hxm : x ∈ mblk X.base.base.H X.base.flag X.loc :=
        hle (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨M, hM, hxM⟩))
      exact ⟨hML hxm, (hsub.test_spec X M j x hJ hxm hxM hj).1 (List.all_eq_true.1 h M hM)⟩
    intro g hg
    exact (hle' hg).2
  · intro h
    refine List.all_eq_true.2 fun M hM => ?_
    obtain ⟨-, x, -, hxM⟩ := hgs M hM
    have hx : x ∈ liftGroup X.base.base.H gs :=
      Subgroup.mem_sup_left (Subgroup.subset_closure ⟨M, hM, hxM⟩)
    exact (hsub.test_spec X M j x hJ (hle hx) hxM hj).2 (h x hx)

include hsub in
theorem mem_ncOf {s : ℕ} :
    s ∈ ncOf mblkA cenT X ↔ ∃ hs : s < tOf X, NC (setting_of hc₀ hJ) ⟨s, hs⟩ := by
  have hm := hsub.mblk_spec X hJ
  unfold ncOf
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨hs, ?_⟩
    have h' : ¬ cenAll cenT X (mblkA X) s = true := by simpa using h
    rw [cenAll_iff hsub hJ hc₀ hm.1 hm.2.le hs, hm.2] at h'
    push Not at h'
    obtain ⟨g, hg, hc⟩ := h'
    exact ⟨g, hg, hc⟩
  · rintro ⟨hs, g, hg, hc⟩
    refine ⟨hs, ?_⟩
    have : ¬ cenAll cenT X (mblkA X) s = true := by
      rw [cenAll_iff hsub hJ hc₀ hm.1 hm.2.le hs, hm.2]
      exact fun h => hc (h g hg)
    simpa using this

include hsub in
theorem jGens_spec {s : ℕ} (hs : s < tOf X) :
    LiftsOK X.base.base.p X.base.base.d X.base.base.H (jGens mblkA centA X s) ∧
      liftGroup X.base.base.H (jGens mblkA centA X s) = J (setting_of hc₀ hJ) ⟨s, hs⟩ := by
  have hm := hsub.mblk_spec X hJ
  have h := hsub.cent_spec X (mblkA X) [s] hJ hm.1 hm.2.le (by simpa using hs)
  unfold jGens
  refine ⟨h.1, ?_⟩
  ext g
  rw [h.2, hm.2, mem_J]
  simp only [List.mem_singleton, forall_eq]

include hsub in
theorem cen_iff_J {s : ℕ} (hs : s < tOf X) {j : ℕ} (hj : j < tOf X) :
    cenAll cenT X (jGens mblkA centA X s) j = true ↔
      J (setting_of hc₀ hJ) ⟨s, hs⟩ ≤ J (setting_of hc₀ hJ) ⟨j, hj⟩ := by
  have hjg := jGens_spec hsub hc₀ hJ hs
  have hle : liftGroup X.base.base.H (jGens mblkA centA X s) ≤
      mblk X.base.base.H X.base.flag X.loc := hjg.2 ▸ jker_le _
  rw [cenAll_iff hsub hJ hc₀ hjg.1 hle hj, hjg.2]
  constructor
  · intro h g hg
    exact (mem_J _).2 ⟨jker_le _ hg, h g hg⟩
  · intro h g hg
    exact ((mem_J _).1 (h hg)).2

include hsub in
/-- The computed class of a noncentral block `s` is `{j : J j = J s}`. -/
theorem mem_clsOf {s : ℕ} (hs : s < tOf X) (hns : NC (setting_of hc₀ hJ) ⟨s, hs⟩) {j : ℕ} :
    j ∈ clsOf mblkA centA cenT X s ↔
      ∃ hj : j < tOf X, J (setting_of hc₀ hJ) ⟨j, hj⟩ = J (setting_of hc₀ hJ) ⟨s, hs⟩ := by
  unfold clsOf
  rw [List.mem_filter, mem_ncOf hsub hc₀ hJ]
  constructor
  · rintro ⟨⟨hj, hnj⟩, h⟩
    exact ⟨hj, J_eq_of_le _ hns hnj ((cen_iff_J hsub hc₀ hJ hs hj).1 h)⟩
  · rintro ⟨hj, he⟩
    refine ⟨⟨hj, NC_of_J_ne _ (he ▸ J_ne_M _ hns)⟩, ?_⟩
    rw [cen_iff_J hsub hc₀ hJ hs hj, he]

theorem clsOf_sub {s j : ℕ} (h : j ∈ clsOf mblkA centA cenT X s) : j ∈ ncOf mblkA cenT X :=
  (List.mem_filter.1 h).1

include hsub in
theorem clsOf_congr {s s' : ℕ} (hs : s < tOf X) (hs' : s' < tOf X)
    (he : J (setting_of hc₀ hJ) ⟨s, hs⟩ = J (setting_of hc₀ hJ) ⟨s', hs'⟩) :
    clsOf mblkA centA cenT X s = clsOf mblkA centA cenT X s' := by
  unfold clsOf
  refine List.filter_congr fun j hj => ?_
  obtain ⟨hjt, -⟩ := (mem_ncOf hsub hc₀ hJ).1 hj
  rw [Bool.eq_iff_iff, cen_iff_J hsub hc₀ hJ hs hjt, cen_iff_J hsub hc₀ hJ hs' hjt, he]

theorem mem_repsOf {s : ℕ} :
    s ∈ repsOf mblkA centA cenT X ↔
      s ∈ ncOf mblkA cenT X ∧ (clsOf mblkA centA cenT X s).headD 0 = s := by
  unfold repsOf
  rw [List.mem_filter, decide_eq_true_iff]

include hsub in
theorem self_mem_clsOf {s : ℕ} (hs : s < tOf X) (hns : NC (setting_of hc₀ hJ) ⟨s, hs⟩) :
    s ∈ clsOf mblkA centA cenT X s :=
  (mem_clsOf hsub hc₀ hJ hs hns).2 ⟨hs, rfl⟩

include hsub in
theorem rGens_spec {s : ℕ} (hs : s < tOf X) (hns : NC (setting_of hc₀ hJ) ⟨s, hs⟩) :
    LiftsOK X.base.base.p X.base.base.d X.base.base.H (rGens mblkA centA cenT X s) ∧
      liftGroup X.base.base.H (rGens mblkA centA cenT X s) = R (setting_of hc₀ hJ) ⟨s, hs⟩ := by
  have hm := hsub.mblk_spec X hJ
  unfold rGens
  set js := (List.range (tOf X)).filter fun j => !(clsOf mblkA centA cenT X s).contains j
  have hjs : ∀ j ∈ js, j < FlagOut.t X.base.flag := fun j hj =>
    List.mem_range.1 (List.mem_filter.1 hj).1
  have h := hsub.cent_spec X (mblkA X) js hJ hm.1 hm.2.le hjs
  refine ⟨h.1, ?_⟩
  ext g
  show _ ↔ g ∈ jker _ _
  rw [h.2, hm.2, mem_jker]
  refine and_congr_right fun hg => ⟨fun h' j hne => ?_, fun h' j hj => ?_⟩
  · refine h' j (List.mem_filter.2 ⟨List.mem_range.2 j.2, ?_⟩)
    have : ¬ (j : ℕ) ∈ clsOf mblkA centA cenT X s := fun hmem => by
      obtain ⟨hj', he⟩ := (mem_clsOf hsub hc₀ hJ hs hns).1 hmem
      exact hne he
    simpa using this
  · obtain ⟨hjr, hjc⟩ := List.mem_filter.1 hj
    have hjt := List.mem_range.1 hjr
    have hnot : ¬ j ∈ clsOf mblkA centA cenT X s := by simpa using hjc
    by_cases he : J (setting_of hc₀ hJ) ⟨j, hjt⟩ = J (setting_of hc₀ hJ) ⟨s, hs⟩
    · exact absurd ((mem_clsOf hsub hc₀ hJ hs hns).2 ⟨hjt, he⟩) hnot
    · exact h' ⟨j, hjt⟩ he

include hsub in
theorem qGens_spec {s : ℕ} (hs : s < tOf X) (hns : NC (setting_of hc₀ hJ) ⟨s, hs⟩) :
    LiftsOK X.base.base.p X.base.base.d X.base.base.H (qGens mblkA centA derA cenT X s) ∧
      liftGroup X.base.base.H (qGens mblkA centA derA cenT X s) =
        Q (setting_of hc₀ hJ) ⟨s, hs⟩ := by
  have hr := rGens_spec hsub hc₀ hJ hs hns
  have h := hsub.der_spec X.base.base (rGens mblkA centA cenT X s) hJ.1.1 hr.1
  refine ⟨h.1, ?_⟩
  unfold qGens
  rw [h.2, hr.2]

include hsub in
theorem zGens_spec {s : ℕ} (hs : s < tOf X) (hns : NC (setting_of hc₀ hJ) ⟨s, hs⟩) :
    LiftsOK X.base.base.p X.base.base.d X.base.base.H
      (centA ((X, qGens mblkA centA derA cenT X s), clsOf mblkA centA cenT X s)) ∧
    ∀ g, g ∈ liftGroup X.base.base.H
      (centA ((X, qGens mblkA centA derA cenT X s), clsOf mblkA centA cenT X s)) ↔
      g ∈ Q (setting_of hc₀ hJ) ⟨s, hs⟩ ∧ ∀ j ∈ clsOf mblkA centA cenT X s, Cen X j g := by
  have hq := qGens_spec hsub hc₀ hJ hs hns
  have hle : liftGroup X.base.base.H (qGens mblkA centA derA cenT X s) ≤
      mblk X.base.base.H X.base.flag X.loc := hq.2 ▸ Q_le_M _ _
  have hjs : ∀ j ∈ clsOf mblkA centA cenT X s, j < FlagOut.t X.base.flag := fun j hj =>
    ((mem_clsOf hsub hc₀ hJ hs hns).1 hj).1
  have h := hsub.cent_spec X _ _ hJ hq.1 hle hjs
  refine ⟨h.1, fun g => ?_⟩
  rw [h.2, hq.2]

theorem headD_mem_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : l.headD 0 ∈ l := by
  cases l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l => exact List.mem_cons_self

include hsub hc₀ hJ in
/-- **Correctness of the algorithm of `app:matrix-links`**: when the four
sub-algorithms meet their specifications, the output satisfies item 2 of `thm:large-component`
(`FactorSpec`). -/
theorem facAlg_spec :
    FactorSpec X.base.base.H X.base.flag c₀ X.loc (facAlg mblkA centA derA cenT X) := by
  classical
  have hLS := setting_of hc₀ hJ
  have : Fact X.base.base.p.Prime := ⟨hJ.1.1.prime⟩
  have : Finite (Module.End (ZMod X.base.base.p) (Vec X.base.base.p X.base.base.d)) :=
    Module.finite_of_finite (ZMod X.base.base.p)
  have : Finite (GLin (ZMod X.base.base.p) (Vec X.base.base.p X.base.base.d)) :=
    Finite.of_injective _ Units.val_injective
  have hmem : ∀ f ∈ facAlg mblkA centA derA cenT X, ∃ s, ∃ hs : s < tOf X,
      NC hLS ⟨s, hs⟩ ∧ (clsOf mblkA centA cenT X s).headD 0 = s ∧
        f = factorOf mblkA centA derA cenT X s := by
    intro f hf
    obtain ⟨s, hsr, rfl⟩ := List.mem_map.1 hf
    obtain ⟨hsn, hhead⟩ := mem_repsOf.1 hsr
    obtain ⟨hs, hns⟩ := (mem_ncOf hsub hc₀ hJ).1 hsn
    exact ⟨s, hs, hns, hhead, rfl⟩
  have hQ : ∀ s (hs : s < tOf X), NC hLS ⟨s, hs⟩ →
      factorQ X.base.base.H (factorOf mblkA centA derA cenT X s) = Q hLS ⟨s, hs⟩ :=
    fun s hs hns => (qGens_spec hsub hc₀ hJ hs hns).2
  have hnc : ∀ s (hs : s < tOf X), NC hLS ⟨s, hs⟩ → ∀ j ∈ clsOf mblkA centA cenT X s,
      ∃ hj : j < tOf X, NC hLS ⟨j, hj⟩ ∧ J hLS ⟨j, hj⟩ = J hLS ⟨s, hs⟩ := by
    intro s hs hns j hj
    obtain ⟨hjt, he⟩ := (mem_clsOf hsub hc₀ hJ hs hns).1 hj
    exact ⟨hjt, NC_of_J_ne hLS (he ▸ J_ne_M hLS hns), he⟩
  -- on a block of the class, centrality in the local component is centrality in the factor
  have hcen : ∀ s (hs : s < tOf X), NC hLS ⟨s, hs⟩ → ∀ j ∈ clsOf mblkA centA cenT X s,
      ∀ q ∈ Q hLS ⟨s, hs⟩, (Cen X j q ↔ CentralMod (Q hLS ⟨s, hs⟩) (opc X.base.base.H) q) := by
    intro s hs hns j hj q hq
    obtain ⟨hjt, hnj, he⟩ := hnc s hs hns j hj
    exact links_diagonal (Q_quasisimpleMod hLS hns) (hLS.O_le_K ⟨j, hjt⟩)
      (nc_quasisimple hLS hnj) (Q_sup_K hLS hns he) hq
  -- representatives with equal kernels are equal
  have hrep : ∀ s (hs : s < tOf X) s' (hs' : s' < tOf X),
      (clsOf mblkA centA cenT X s).headD 0 = s → (clsOf mblkA centA cenT X s').headD 0 = s' →
      J hLS ⟨s, hs⟩ = J hLS ⟨s', hs'⟩ → s = s' := by
    intro s hs s' hs' h1 h2 he
    rw [← h1, ← h2, clsOf_congr hsub hc₀ hJ hs hs' he]
  have hnodup : (repsOf mblkA centA cenT X).Nodup := by
    unfold repsOf ncOf
    exact (List.nodup_range.filter _).filter _
  -- the central product
  have hC : centralC X.base.base.H (facAlg mblkA centA derA cenT X) =
      opc X.base.base.H ⊔ ⁅mblk X.base.base.H X.base.flag X.loc,
        mblk X.base.base.H X.base.flag X.loc⁆ := by
    rw [← sup_Q hLS]
    unfold centralC
    congr 1
    apply le_antisymm
    · refine iSup₂_le fun f hf => ?_
      obtain ⟨s, hs, hns, -, rfl⟩ := hmem f hf
      rw [hQ s hs hns]
      exact le_iSup₂_of_le (f := fun (s : Fin (tOf X)) (_ : NC hLS s) => Q hLS s) ⟨s, hs⟩ hns
        le_rfl
    · refine iSup₂_le fun s hns => ?_
      have hss : (s : ℕ) ∈ clsOf mblkA centA cenT X s := self_mem_clsOf hsub hc₀ hJ s.2 hns
      have hrm := headD_mem_of_mem hss
      obtain ⟨hrt, hnr, hre⟩ := hnc s s.2 hns _ hrm
      have hcls := clsOf_congr hsub hc₀ hJ hrt s.2 hre
      have hrr : (clsOf mblkA centA cenT X s).headD 0 ∈ repsOf mblkA centA cenT X :=
        mem_repsOf.2 ⟨(mem_ncOf hsub hc₀ hJ).2 ⟨hrt, hnr⟩, by rw [hcls]⟩
      have hf : factorOf mblkA centA derA cenT X ((clsOf mblkA centA cenT X s).headD 0) ∈
          facAlg mblkA centA derA cenT X := List.mem_map.2 ⟨_, hrr, rfl⟩
      refine le_iSup₂_of_le (f := fun f (_ : f ∈ facAlg mblkA centA derA cenT X) =>
        factorQ X.base.base.H f) _ hf ?_
      rw [hQ _ hrt hnr, Q_congr hLS hre]
  refine
    { lifts := ?_, support := ?_, disjoint := ?_, le_nblk := ?_, quasisimple := ?_,
      center := ?_, commute := ?_, supp := ?_, image := ?_, normal := ?_, index := ?_,
      diagonal := ?_ }
  · intro f hf
    obtain ⟨s, hs, hns, -, rfl⟩ := hmem f hf
    exact ⟨(qGens_spec hsub hc₀ hJ hs hns).1, (zGens_spec hsub hc₀ hJ hs hns).1⟩
  · intro f hf
    obtain ⟨s, hs, hns, -, rfl⟩ := hmem f hf
    refine ⟨List.ne_nil_of_mem (self_mem_clsOf hsub hc₀ hJ hs hns),
      ((List.nodup_range.filter _).filter _), fun j hj => ?_⟩
    obtain ⟨hjt, hnj, -⟩ := hnc s hs hns j hj
    refine ⟨hjt, fun hb => ?_⟩
    have hl := hJ.2.2 j hjt
    cases hcase : X.loc.getD j none with
    | none =>
      obtain ⟨m, hm, hmc⟩ := hnj
      apply hmc
      have hLK : localS X.base.base.H X.base.flag X.loc j =
          blockKer X.base.base.H (FlagOut.L _ _ X.base.flag j) (FlagOut.U _ _ X.base.flag j) := by
        unfold localS; rw [hcase]
      have hmK : m ∈ blockKer X.base.base.H (FlagOut.L _ _ X.base.flag j)
          (FlagOut.U _ _ X.base.flag j) := by
        rw [← hLK]; exact hLS.M_le_L ⟨j, hjt⟩ hm
      exact cen_of_mem_K hLS (s := ⟨j, hjt⟩) hmK
    | some sw => rw [hcase] at hl; exact hl.1 hb
  · unfold facAlg
    rw [List.pairwise_map]
    refine hnodup.imp_of_mem fun {s s'} hsr hsr' hne j hj hj' => hne ?_
    obtain ⟨hsn, h1⟩ := mem_repsOf.1 hsr
    obtain ⟨hs, hns⟩ := (mem_ncOf hsub hc₀ hJ).1 hsn
    obtain ⟨hsn', h2⟩ := mem_repsOf.1 hsr'
    obtain ⟨hs', hns'⟩ := (mem_ncOf hsub hc₀ hJ).1 hsn'
    obtain ⟨hjt, -, he⟩ := hnc s hs hns j hj
    obtain ⟨hjt', -, he'⟩ := hnc s' hs' hns' j hj'
    exact hrep s hs s' hs' h1 h2 (he.symm.trans he')
  · intro f hf
    obtain ⟨s, hs, hns, -, rfl⟩ := hmem f hf
    rw [hQ s hs hns]
    exact (Q_le_M hLS _).trans inf_le_left
  · intro f hf
    obtain ⟨s, hs, hns, -, rfl⟩ := hmem f hf
    rw [hQ s hs hns]
    exact Q_quasisimpleMod hLS hns
  · intro f hf
    obtain ⟨s, hs, hns, -, rfl⟩ := hmem f hf
    have hz := (zGens_spec hsub hc₀ hJ hs hns).2
    rw [hQ s hs hns]
    refine ⟨fun z hz' => ((hz z).1 hz').1, fun q hq => ?_⟩
    show q ∈ liftGroup _ (centA ((X, qGens mblkA centA derA cenT X s),
      clsOf mblkA centA cenT X s)) ↔ _
    rw [hz q]
    constructor
    · rintro ⟨-, h⟩
      exact (hcen s hs hns s (self_mem_clsOf hsub hc₀ hJ hs hns) q hq).1
        (h s (self_mem_clsOf hsub hc₀ hJ hs hns))
    · intro h
      exact ⟨hq, fun j hj => (hcen s hs hns j hj q hq).2 h⟩
  · unfold facAlg
    rw [List.pairwise_map]
    refine hnodup.imp_of_mem fun {s s'} hsr hsr' hne q hq r hr => ?_
    obtain ⟨hsn, h1⟩ := mem_repsOf.1 hsr
    obtain ⟨hs, hns⟩ := (mem_ncOf hsub hc₀ hJ).1 hsn
    obtain ⟨hsn', h2⟩ := mem_repsOf.1 hsr'
    obtain ⟨hs', hns'⟩ := (mem_ncOf hsub hc₀ hJ).1 hsn'
    rw [hQ s hs hns] at hq
    rw [hQ s' hs' hns'] at hr
    exact Q_commute hLS (fun he => hne (hrep s hs s' hs' h1 h2 he)) hq hr
  · intro f hf j hj
    obtain ⟨s, hs, hns, -, rfl⟩ := hmem f hf
    show j ∈ clsOf mblkA centA cenT X s ↔ _
    rw [hQ s hs hns, mem_clsOf hsub hc₀ hJ hs hns]
    constructor
    · rintro ⟨hjt, he⟩ hle
      have hnj : NC hLS ⟨j, hjt⟩ := NC_of_J_ne hLS (he ▸ J_ne_M hLS hns)
      obtain ⟨m, hm, hc⟩ := hnj
      have hL := Q_sup_K hLS hns he
      rw [sup_eq_right.2 hle] at hL
      have hmK : m ∈ KsOf X.base ⟨j, hjt⟩ := by
        show m ∈ blockKer _ _ _
        rw [hL]; exact hLS.M_le_L ⟨j, hjt⟩ hm
      exact hc (cen_of_mem_K hLS hmK)
    · intro h
      by_contra hj'
      exact h (Q_le_K hLS (s := ⟨s, hs⟩) (j := ⟨j, hj⟩) fun he => hj' ⟨hj, he⟩)
  · intro f hf j hj
    obtain ⟨s, hs, hns, -, rfl⟩ := hmem f hf
    obtain ⟨hjt, -, he⟩ := hnc s hs hns j hj
    rw [hQ s hs hns]
    have h := Q_sup_K hLS hns he
    exact h
  · rw [hC]
    exact central_normal hc₀ hJ.1 hJ.2.1 hJ.2.2
  · rw [hC]
    exact central_index hc₀ hJ.1 hJ.2.1 hJ.2.2
  · intro f hf j hj j' hj' q hq
    obtain ⟨s, hs, hns, -, rfl⟩ := hmem f hf
    rw [hQ s hs hns] at hq
    exact (hcen s hs hns j hj q hq).trans (hcen s hs hns j' hj' q hq).symm

end Correct

end GroupIso.MatrixGroup.LCLinks
