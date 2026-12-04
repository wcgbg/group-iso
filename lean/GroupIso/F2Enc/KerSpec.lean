import GroupIso.F2Enc.Alg
import GroupIso.F2Enc.SpanSpec
import GroupIso.W4DMisc.LocalSizeSpec

/-!
# The additive kernel of the visible action: correctness

`prelim:homomorphism-kernels` (the kernel identity, [Luks92, Lemma 4.2]) and `transport:local-size` (proof of
`transport:local-size`): for a valid instance `I : QTMTSymInst S` over `F_p`, the list
`basis memb pres I` consists of elements of `K = ker λ` (`λ` the action on `X`,
`GroupIso/F2Enc/Joint.lean`), and every element of `K` lies in the subgroup they generate
(`basis_spec`).

The proof: the relators of the presentation of `J = λ(H)` evaluated on the lifts, and the
corrections of the generators, lie in `K` (`relC_mem`, `corrC_mem`); the closure of their span of
coordinates under conjugation (`kerB_spec`) gives a subgroup `kerSub W ≤ K` normalized by `H`
(`kerSub_normal`); by the kernel identity (`W4DMisc.mem_of_ker`) it contains `K`.
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  GroupIso.W4DMisc GroupIso.F1Deg2 GroupIso.Deg2.R4b

variable {S : GrpEncScheme} {I : QTMTSymInst S} {memb : PermGrp × List ℕ → Option SLP}
  {pres : QuotGrp → ElemsOut × List QuotGrp.Word}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))
  (hpres : ∀ Q : QuotGrp, Q.Valid → Q.PresSpec (pres Q))
  {π : I.H →* GL (Fin I.enc.c) I.enc.ef.K × Equiv.Perm (Fin I.B.m)}
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) (ZMod I.B.field.p)}
  {ch : I.H → Fin I.B.D → ZMod I.B.field.p} [Fact I.B.field.p.Prime] {k : ℕ}
  (hv : I.ValidOver (decFp I.B.field.p) k) (hπ : I.PiOK π) (hρ : I.RepOK (decFp I.B.field.p) ρ)
  (hch : I.CocycleOK (decFp I.B.field.p) ρ ch)
  {η : π.ker →* Multiplicative (Fin I.a → ZMod I.B.field.p)} (hη : I.EtaOK π η)
  (hb1 : I.B.field.p ^ dimSum I.B.dims ≤ I.B.budget)
  (hb2 : I.enc.ef.p ^ (eA (Iaux I)) ≤ (Iaux I).base.budget)

/-! ### The generators -/

omit [Fact I.B.field.p.Prime] in
theorem genHs_length : (genHs I).length = I.gensE.length := by simp [genHs]

omit [Fact I.B.field.p.Prime] in
theorem genHs_getElem {j : ℕ} (hj : j < (genHs I).length) :
    (genHs I)[j] = I.genH j (by rwa [genHs_length] at hj) := by
  simp [genHs]

omit [Fact I.B.field.p.Prime] in
theorem genHs_mem {j : ℕ} (hj : j < I.gensE.length) : I.genH j hj ∈ genHs I := by
  rw [← genHs_getElem (by rwa [genHs_length])]
  exact List.getElem_mem _

omit [Fact I.B.field.p.Prime] in
/-- The generators generate `H`. -/
theorem closure_genHs : Subgroup.closure {g | g ∈ genHs I} = ⊤ := by
  set T : Set I.Γ := {g | ∃ j < I.gensE.length, I.gen j = g}
  have htop : Subgroup.closure (((↑) : I.H → I.Γ) ⁻¹' T) = ⊤ :=
    Subgroup.closure_closure_coe_preimage (k := T)
  rw [← htop]
  congr 1
  ext g
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, T]
  constructor
  · intro hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    rw [genHs_getElem]
    exact ⟨j, by rwa [genHs_length] at hj, rfl⟩
  · rintro ⟨j, hj, hg⟩
    have : g = I.genH j hj := Subtype.ext hg.symm
    rw [this]
    exact genHs_mem hj

include hv hπ hρ hch in
theorem map_lam_genHs :
    (genHs I).map (lam π ρ hb1 hv.ef hb2) = (lamGens I).map (decPerm (mX I)) := by
  refine List.ext_getElem (by simp [genHs_length, lamGens_length, hv.gensE_len]) fun j h1 h2 => ?_
  have hj : j < I.gensE.length := by simpa [genHs_length] using h1
  have hjl : j < (lamGens I).length := by simpa using h2
  rw [List.getElem_map, List.getElem_map, genHs_getElem]
  have := lamGens_rep hb1 hv.ef hb2 hv hπ hρ hch hj
  rw [List.getD_eq_getElem _ _ hjl] at this
  exact (decPerm_eq this).symm

include hv hπ hρ hch hb1 hb2 in
theorem lamGens_perms : PermsOK (mX I) (lamGens I) := by
  intro l hl
  obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hl
  have hj : j < I.gensE.length := by rw [hv.gensE_len, ← lamGens_length I]; exact hjl
  have := lamGens_rep hb1 hv.ef hb2 hv hπ hρ hch hj
  rw [List.getD_eq_getElem _ _ hjl] at this
  exact ⟨_, this⟩

/-- The quotient-group instance `J / 1`. -/
abbrev jQ (I : QTMTSymInst S) : QuotGrp := ⟨mX I, lamGens I, []⟩

include hv hπ hρ hch hb1 hb2 in
theorem jQ_valid : (jQ I).Valid := by
  refine ⟨lamGens_perms hv hπ hρ hch hb1 hb2, fun l hl => by simp at hl, ?_, ?_⟩
  · show genGroup _ [] ≤ _
    rw [genGroup_nil]; exact bot_le
  · intro g _ x hx
    change x ∈ genGroup _ [] at hx
    change _ ∈ genGroup _ []
    rw [genGroup_nil, Subgroup.mem_bot] at hx ⊢
    rw [hx, mul_one, mul_inv_cancel]

/-! ### The lifts and the relators -/

/-- The lifts `e_j ∈ H`. -/
noncomputable def liftHs (pres : QuotGrp → ElemsOut × List QuotGrp.Word) (I : QTMTSymInst S) :
    List I.H := (presO pres I).1.2.eval (genHs I)

include hv hρ hch in
theorem lifts_rel : List.Forall₂ (CRel ρ ch) (lifts pres I) (liftHs pres I) :=
  cEval_rel hv hρ hch (carGens_rel hv hρ hch) _

include hv hπ hρ hch in
theorem liftHs_map : (liftHs pres I).map (lam π ρ hb1 hv.ef hb2) = (jQ I).evalS (presO pres I).1.2 := by
  rw [liftHs, ← SLP.eval_map, map_lam_genHs hv hπ hρ hch hb1 hb2]
  rfl

include hpres hv hπ hρ hch hb1 hb2 in
theorem liftHs_length : (liftHs pres I).length = (presO pres I).1.1.length := by
  obtain ⟨⟨-, hs, hrep, heval⟩, -⟩ := hpres _ (jQ_valid hv hπ hρ hch hb1 hb2)
  rw [← List.length_map (f := lam π ρ hb1 hv.ef hb2), liftHs_map hv hπ hρ hch hb1 hb2]
  change ((pres (jQ I)).1.2.eval ((jQ I).gens.map (decPerm (jQ I).m))).length = _
  rw [heval, ← hrep.length_eq]
  rfl

/-- The lifts, indexed by the generators of the presentation. -/
noncomputable def liftFnS (pres : QuotGrp → ElemsOut × List QuotGrp.Word) (I : QTMTSymInst S) :
    Fin (presO pres I).1.1.length → I.H := fun i => (liftHs pres I).getD i 1

include hv hπ hρ hch in
theorem lam_liftFnS (i : Fin (presO pres I).1.1.length) :
    lam π ρ hb1 hv.ef hb2 (liftFnS pres I i) = ((jQ I).evalS (presO pres I).1.2).getD i 1 := by
  unfold liftFnS
  rw [← liftHs_map hv hπ hρ hch hb1 hb2, ← map_one (lam π ρ hb1 hv.ef hb2), List.getD_map]

include hv hπ hρ hch in
theorem lam_lift (w : FreeGroup (Fin (presO pres I).1.1.length)) :
    lam π ρ hb1 hv.ef hb2 (FreeGroup.lift (liftFnS pres I) w) =
      FreeGroup.lift (fun i : Fin (presO pres I).1.1.length =>
        ((jQ I).evalS (presO pres I).1.2).getD i 1) w := by
  rw [← FreeGroup.lift_unique ((lam π ρ hb1 hv.ef hb2).comp (FreeGroup.lift (liftFnS pres I)))
    (fun i => by simp [lam_liftFnS hv hπ hρ hch hb1 hb2])]
  rfl

include hpres hv hπ hρ hch in
/-- **The relators evaluate into `K`.** -/
theorem relC_mem : ∀ x ∈ relC pres I, ∃ h, CRel ρ ch x h ∧ h ∈ (lam π ρ hb1 hv.ef hb2).ker := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  refine ⟨FreeGroup.lift (liftFnS pres I) (QuotGrp.wordToFree (presO pres I).1.1.length r),
    cWord_rel hv hρ hch (lifts_rel hv hρ hch) (liftHs_length hpres hv hπ hρ hch hb1 hb2) r, ?_⟩
  obtain ⟨-, -, hc, -⟩ := hpres _ (jQ_valid hv hπ hρ hch hb1 hb2)
  rw [MonoidHom.mem_ker, lam_lift hv hπ hρ hch hb1 hb2]
  have h := (hc (QuotGrp.wordToFree (presO pres I).1.1.length r)).2
    (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)
  change _ ∈ genGroup _ [] at h
  rw [genGroup_nil, Subgroup.mem_bot] at h
  exact h

/-! ### The corrections -/

include hpres hv hπ hρ hch hb1 hb2 in
theorem reps_okS : PermsOK (mX I) (presO pres I).1.1 := by
  obtain ⟨⟨-, hs, hrep, -⟩, -⟩ := hpres _ (jQ_valid hv hπ hρ hch hb1 hb2)
  intro l hl
  obtain ⟨σ, -, hσ⟩ := forall₂_exists_left hrep hl
  exact ⟨σ, hσ⟩

include hpres hv hπ hρ hch hb1 hb2 in
theorem reps_mapS :
    (presO pres I).1.1.map (decPerm (mX I)) = (jQ I).evalS (presO pres I).1.2 := by
  obtain ⟨⟨-, hs, hrep, heval⟩, -⟩ := hpres _ (jQ_valid hv hπ hρ hch hb1 hb2)
  change _ = (pres (jQ I)).1.2.eval ((jQ I).gens.map (decPerm (jQ I).m))
  rw [heval]
  exact map_decPerm_of_forall₂ hrep

include hpres hv hπ hρ hch hb1 hb2 in
theorem reps_groupS : genGroup (mX I) (presO pres I).1.1 = genGroup (mX I) (lamGens I) := by
  obtain ⟨-, -, -, hd⟩ := hpres _ (jQ_valid hv hπ hρ hch hb1 hb2)
  change genGroup _ [] ⊔ _ = genGroup _ _ at hd
  rw [genGroup_nil, bot_sup_eq] at hd
  have hmap := reps_mapS hpres hv hπ hρ hch hb1 hb2
  rw [genGroup_eq_closure_decPerm (reps_okS hpres hv hπ hρ hch hb1 hb2), hmap]
  refine Eq.trans ?_ hd
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have hi' : i < (presO pres I).1.1.length := by
      rw [← List.length_map (f := decPerm (mX I)), hmap]; exact hi
    exact ⟨⟨i, hi'⟩, (List.getD_eq_getElem _ _ hi)⟩
  · rintro ⟨i, rfl⟩
    have hi : (i : ℕ) < ((jQ I).evalS (presO pres I).1.2).length := by
      rw [← hmap, List.length_map]; exact i.2
    show ((jQ I).evalS (presO pres I).1.2).getD i 1 ∈ _
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi

include hmemb hpres hv hπ hρ hch in
/-- **The correction of a generator** lies in `K`. -/
theorem corrC_spec {j : ℕ} (hj : j < I.gensE.length) :
    ∃ y ∈ Subgroup.closure (Set.range (liftFnS pres I)),
      CRel ρ ch ((corrC memb pres I).getD j (cOne (par I))) (I.genH j hj * y⁻¹) ∧
      I.genH j hj * y⁻¹ ∈ (lam π ρ hb1 hv.ef hb2).ker := by
  set Λ := lam π ρ hb1 hv.ef hb2
  have hjl : j < (lamGens I).length := by rw [lamGens_length, ← hv.gensE_len]; exact hj
  have hG' : PermGrp.Valid ⟨mX I, (presO pres I).1.1⟩ := reps_okS hpres hv hπ hρ hch hb1 hb2
  have hys : (liftHs pres I).map Λ = (presO pres I).1.1.map (decPerm (mX I)) := by
    rw [liftHs_map hv hπ hρ hch hb1 hb2, reps_mapS hpres hv hπ hρ hch hb1 hb2]
  have hrep := lamGens_rep hb1 hv.ef hb2 hv hπ hρ hch hj
  have hmem : Λ (I.genH j hj) ∈ PermGrp.G ⟨mX I, (presO pres I).1.1⟩ := by
    show _ ∈ genGroup (mX I) (presO pres I).1.1
    rw [reps_groupS hpres hv hπ hρ hch hb1 hb2, List.getD_eq_getElem _ _ hjl] at *
    exact mem_genGroup_of_permRep (List.getElem_mem hjl) hrep
  obtain ⟨y, hy, hψ⟩ := eval_lift hmemb (G' := ⟨mX I, (presO pres I).1.1⟩) hG' Λ hys hrep hmem
  have hE := cEval_rel hv hρ hch (lifts_rel hv hρ hch (pres := pres))
    (slpOf memb ⟨mX I, (presO pres I).1.1⟩ ((lamGens I).getD j []))
  rw [hy] at hE
  obtain ⟨a, ha, har⟩ := forall₂_singleton_right hE
  have hlen : (carGens I).length = I.gensE.length := by simp [carGens]
  have hgen := forall₂_getD' (carGens_rel hv hρ hch) (hlen.symm ▸ hj) (cOne (par I)) 1
  rw [show (genHs I).getD j 1 = I.genH j hj by
    rw [List.getD_eq_getElem _ _ (by rw [genHs_length]; exact hj), genHs_getElem]] at hgen
  refine ⟨y, ?_, ?_, ?_⟩
  · have h1 : y ∈ Subgroup.closure {z | z ∈ liftHs pres I} :=
      SLP.eval_mem_closure _ _ y (by rw [hy]; exact List.mem_singleton_self _)
    refine Subgroup.closure_mono ?_ h1
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    refine ⟨⟨i, by rw [← liftHs_length hpres hv hπ hρ hch hb1 hb2]; exact hi⟩, ?_⟩
    exact List.getD_eq_getElem _ _ hi
  · rw [corrC, List.getD_eq_getElem _ _ (by simpa using hj)]
    simp only [List.getElem_map, List.getElem_range]
    refine cRel_mul hv hρ hch hgen (cRel_inv hv hρ hch ?_)
    show CRel ρ ch ((cEval (par I) (lifts pres I) (slpOf memb ⟨mX I, (presO pres I).1.1⟩
      ((lamGens I).getD j []))).headD (cOne (par I))) y
    rw [ha]
    exact har
  · rw [MonoidHom.mem_ker, map_mul, map_inv, hψ, mul_inv_cancel]

/-! ### The kernel -/

include hmemb hpres hv hπ hρ hch in
theorem K0_mem : ∀ x ∈ relC pres I ++ corrC memb pres I,
    ∃ h, CRel ρ ch x h ∧ h ∈ (lam π ρ hb1 hv.ef hb2).ker := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact relC_mem hpres hv hπ hρ hch hb1 hb2 x hx
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : j < I.gensE.length := by simpa [corrC] using hj
    obtain ⟨y, -, h1, h2⟩ := corrC_spec hmemb hpres hv hπ hρ hch hb1 hb2 hj'
    rw [List.getD_eq_getElem _ _ hj] at h1
    exact ⟨_, h1, h2⟩

include hv hρ hch in
theorem gsPM_rel : List.Forall₂ (CRel ρ ch) (gsPM I) (genHs I ++ (genHs I).map (·⁻¹)) := by
  have h := carGens_rel hv hρ hch
  refine List.rel_append h ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ hab => cRel_inv hv hρ hch hab

include hmemb hpres hv hπ hρ hch hη in
/-- **The basis of the additive kernel** (`transport:local-size`): its elements lie in `K = ker λ`,
and every element of `K` lies in the subgroup they generate. -/
theorem basis_spec :
    (∀ x ∈ basis memb pres I, ∃ h, CRel ρ ch x h ∧ h ∈ (lam π ρ hb1 hv.ef hb2).ker) ∧
      ∀ s : I.H, lam π ρ hb1 hv.ef hb2 s = 1 →
        s ∈ Subgroup.closure (imgS ρ ch (basis memb pres I)) := by
  set Λ := lam π ρ hb1 hv.ef hb2
  have hM : Λ.ker ≤ π.ker := fun h hh => (lam_ker hb1 hv.ef hb2 hh).1
  obtain ⟨hB, hK0W, hfix⟩ := kerB_spec hv hρ hch hη Λ.ker hM hη.1 (gsPM_rel hv hρ hch)
    (K0_mem hmemb hpres hv hπ hρ hch hb1 hb2)
  set W := spanOf π.ker η (imgS ρ ch (basis memb pres I))
  have hsub : imgS ρ ch (basis memb pres I) ⊆ π.ker := by
    rintro h ⟨x, hx, hxh⟩
    obtain ⟨h', hxh', hh'⟩ := hB x hx
    rw [show h = h' from Subtype.ext (hxh.1.symm.trans hxh'.1)]
    exact hM hh'
  have hsubK : imgS ρ ch (basis memb pres I) ⊆ Λ.ker := by
    rintro h ⟨x, hx, hxh⟩
    obtain ⟨h', hxh', hh'⟩ := hB x hx
    rw [show h = h' from Subtype.ext (hxh.1.symm.trans hxh'.1)]
    exact hh'
  have hclK : Subgroup.closure (imgS ρ ch (basis memb pres I)) ≤ Λ.ker :=
    (Subgroup.closure_le _).2 hsubK
  -- the subgroup `kerSub W` lies in `K` and is normalized by `H`
  have hKW : ∀ s ∈ kerSub π.ker η W, s ∈ Subgroup.closure (imgS ρ ch (basis memb pres I)) :=
    fun s hs => mem_closure_of_spanOf hη.1 hsub hs.1 hs.2
  have hnorm := kerSub_normal (N := π.ker) (η := η) hfix
    (fun g hg => by
      rcases List.mem_append.1 hg with hg | hg
      · exact List.mem_append_right _ (List.mem_map_of_mem hg)
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
        rw [inv_inv]; exact List.mem_append_left _ hg')
    (eq_top_iff.2 (closure_genHs (I := I) ▸ Subgroup.closure_mono fun g hg =>
      List.mem_append_left _ hg))
  have hK0in : ∀ h ∈ imgS ρ ch (relC pres I ++ corrC memb pres I), h ∈ kerSub π.ker η W := by
    rintro h ⟨x, hx, hxh⟩
    obtain ⟨h', hxh', hh'⟩ := K0_mem hmemb hpres hv hπ hρ hch hb1 hb2 x hx
    rw [show h = h' from Subtype.ext (hxh.1.symm.trans hxh'.1)]
    exact ⟨hM hh', hK0W (Submodule.subset_span ⟨h', ⟨x, hx, hxh'⟩, rfl⟩)⟩
  refine ⟨hB, fun s hs => hKW s ?_⟩
  -- the kernel identity
  refine mem_of_ker Λ (S := ⊤) (K := kerSub π.ker η W)
    (fun k hk => hclK (hKW k hk)) (fun s _ k hk => hnorm s k hk) (liftFnS pres I)
    (fun _ => Subgroup.mem_top _) ?_ (genHs I) (closure_genHs (I := I)).symm ?_ s
    (Subgroup.mem_top _) hs
  · intro w hw
    obtain ⟨-, -, hc, -⟩ := hpres _ (jQ_valid hv hπ hρ hch hb1 hb2)
    have hx : FreeGroup.lift (fun i : Fin (presO pres I).1.1.length =>
        ((jQ I).evalS (presO pres I).1.2).getD i 1) w = 1 := by
      have e : (fun i : Fin (presO pres I).1.1.length =>
          ((jQ I).evalS (presO pres I).1.2).getD i 1) = fun i => Λ (liftFnS pres I i) :=
        funext fun i => (lam_liftFnS hv hπ hρ hch hb1 hb2 i).symm
      rw [e]
      exact hw
    have hw' : FreeGroup.lift (fun i : Fin (presO pres I).1.1.length =>
        ((jQ I).evalS (presO pres I).1.2).getD i 1) w ∈ (jQ I).K := by
      change _ ∈ genGroup _ []
      rw [genGroup_nil, Subgroup.mem_bot]
      exact hx
    refine lift_mem_of_relators (S := ⊤) (fun s _ k hk => hnorm s k hk) _
      (fun _ => Subgroup.mem_top _) _ ?_ w ((hc w).1 hw')
    rintro _ ⟨r, hr, rfl⟩
    exact hK0in _ ⟨_, List.mem_append_left _ (List.mem_map_of_mem hr),
      cWord_rel hv hρ hch (lifts_rel hv hρ hch) (liftHs_length hpres hv hπ hρ hch hb1 hb2) r⟩
  · intro x hx
    obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hx
    have hj : j < I.gensE.length := by rwa [genHs_length] at hjl
    obtain ⟨y, hy, h1, -⟩ := corrC_spec hmemb hpres hv hπ hρ hch hb1 hb2 hj
    refine ⟨y, hy, ?_⟩
    rw [genHs_getElem]
    refine hK0in _ ⟨_, List.mem_append_right _ ?_, h1⟩
    rw [List.getD_eq_getElem _ _ (by simpa [corrC] using hj)]
    exact List.getElem_mem _

end GroupIso.F2Enc
