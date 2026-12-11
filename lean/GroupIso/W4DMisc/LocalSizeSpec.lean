import GroupIso.W4DMisc.LocalSizeAlg
import GroupIso.W4DMisc.SDLemmas
import GroupIso.W4DMisc.LuksKernel

/-!
# The algorithm of `transport:local-size`: correctness

`transport:local-size`, with the kernel identity of `prelim:homomorphism-kernels`.

For a valid instance and a representation `ρ` with the listed matrices:

* `rhoMat_spec`, `gData_rel`: the data of the generators of `S` are correct.
* `lifts_rel`, `relVecs_mem`, `corrVec_mem`: the lifts `e_j ∈ S`, the relator values and the
  corrections lie in `S ∩ M`.
* `inlSub_eq`: `S ∩ M = span(kerBasis)`, by `spanClose_spec` and the kernel identity
  (`mem_of_ker`).
* `lsAlg_spec`: the outputs satisfy `AffGroupInst.Spec`.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg Matrix

section Spec

variable {memb : PermGrp × List ℕ → Option SLP} {pres : QuotGrp → ElemsOut × List QuotGrp.Word}
  {succ : PermGrp → List ℕ}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))
  (hpres : ∀ Q : QuotGrp, Q.Valid → Q.PresSpec (pres Q))
  (hsucc : ∀ G : PermGrp, G.Valid → G.SuccinctSpec (succ G))
  {I : AffGroupInst} (hv : I.Valid)
  {ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p)} (hρ : I.RepOK ρ)

/-! ### Elements of the listed pairs -/

include hv in
theorem pair_perm {q : FVec × List ℕ} (hq : q ∈ I.eGens ++ I.sGens ++ [I.query]) :
    PermRep I.m q.2 (decPerm I.m q.2) ∧ decPerm I.m q.2 ∈ I.G := by
  obtain ⟨-, σ, h1, h2⟩ := hv.pairs q hq
  rw [decPerm_eq h1]
  exact ⟨h1, h2⟩

include hv in
theorem sGen_perm {q : FVec × List ℕ} (hq : q ∈ I.sGens) :
    PermRep I.m q.2 (decPerm I.m q.2) ∧ decPerm I.m q.2 ∈ I.G :=
  pair_perm hv (List.mem_append_left _ (List.mem_append_right _ hq))

/-- The element `(v, σ)` of `M⁺ ⋊ G` of a listed pair. -/
noncomputable def eltOf (ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p)) (q : FVec × List ℕ)
    (h : decPerm I.m q.2 ∈ I.G) : I.SD ρ :=
  ⟨Multiplicative.ofAdd (decVec (decFp I.p) I.n q.1), ⟨decPerm I.m q.2, h⟩⟩

theorem pairRep_eltOf {q : FVec × List ℕ} (hq : PermRep I.m q.2 (decPerm I.m q.2))
    (h : decPerm I.m q.2 ∈ I.G) : AffGroupInst.PairRep q (eltOf ρ q h) :=
  ⟨rfl, hq⟩

theorem eq_eltOf_of_pairRep {q : FVec × List ℕ} (h : decPerm I.m q.2 ∈ I.G) {x : I.SD ρ}
    (hx : AffGroupInst.PairRep q x) : x = eltOf ρ q h := by
  refine SemidirectProduct.ext ?_ (Subtype.ext ?_)
  · show x.left = Multiplicative.ofAdd _
    rw [← hx.1]; rfl
  · exact (decPerm_eq hx.2).symm

/-- The generators of `S`. -/
noncomputable def sElts (hv : I.Valid) (ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p)) :
    List (I.SD ρ) :=
  I.sGens.attach.map fun q => eltOf ρ q.1 (sGen_perm hv q.2).2

theorem sElts_rep : List.Forall₂ AffGroupInst.PairRep I.sGens (sElts hv ρ) := by
  unfold sElts
  rw [List.forall₂_map_right_iff]
  conv_lhs => rw [← List.attach_map_subtype_val I.sGens]
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_same.2 fun q _ => pairRep_eltOf (sGen_perm hv q.2).1 _

theorem pairGroup_sGens : I.pairGroup ρ I.sGens = Subgroup.closure {x | x ∈ sElts hv ρ} := by
  unfold AffGroupInst.pairGroup
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, sElts, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨q, hq, hx⟩
    exact ⟨q, hq, (eq_eltOf_of_pairRep _ hx).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, pairRep_eltOf (sGen_perm hv hq).1 _⟩

/-- The permutation of an element. -/
noncomputable def permHom (ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p)) :
    I.SD ρ →* Equiv.Perm (Fin I.m) :=
  I.G.subtype.comp SemidirectProduct.rightHom

theorem sElts_map : (sElts hv ρ).map (permHom ρ) = (sPerms I).map (decPerm I.m) := by
  unfold sElts sPerms
  rw [List.map_map, List.map_map]
  conv_rhs => rw [← List.attach_map_subtype_val I.sGens, List.map_map]
  rfl

include hv in
theorem sPerms_ok : PermsOK I.m (sPerms I) := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact ⟨_, (sGen_perm hv hq).1⟩

include hv in
theorem mem_map_rightHom_iff (g : I.G) :
    g ∈ (I.pairGroup ρ I.sGens).map SemidirectProduct.rightHom ↔ g.1 ∈ (sGrp I).G := by
  rw [pairGroup_sGens hv]
  have h1 : ((Subgroup.closure {x | x ∈ sElts hv ρ}).map SemidirectProduct.rightHom).map
      I.G.subtype = (sGrp I).G := by
    rw [Subgroup.map_map, MonoidHom.map_closure]
    show _ = genGroup I.m (sPerms I)
    rw [genGroup_eq_closure_decPerm (sPerms_ok hv), ← sElts_map hv (ρ := ρ)]
    congr 1
    ext σ
    simp [permHom]
  rw [← h1]
  constructor
  · intro h; exact ⟨g, h, rfl⟩
  · rintro ⟨g', hg', hgg'⟩
    rwa [Subtype.ext hgg'] at hg'

/-! ### The data of the generators -/

/-- The generators of `G`, as elements of `G`. -/
noncomputable def gElts (hv : I.Valid) : List I.G :=
  I.gGens.attach.map fun l => ⟨decPerm I.m l.1, by
    obtain ⟨τ, hτ⟩ := hv.perms l.1 l.2
    rw [decPerm_eq hτ]
    exact mem_genGroup_of_permRep l.2 hτ⟩

theorem gElts_map : (gElts hv).map I.G.subtype = I.gGens.map (decPerm I.m) := by
  unfold gElts
  rw [List.map_map]
  conv_rhs => rw [← List.attach_map_subtype_val I.gGens, List.map_map]
  rfl

include hρ in
theorem act_rel : List.Forall₂ (fun X g => decMat (decFp I.p) I.n I.n X = ρ g) I.act (gElts hv) := by
  have hlen : (gElts hv).length = I.gGens.length := by simp [gElts]
  rw [List.forall₂_iff_get]
  refine ⟨by rw [hv.act_len, hlen], fun j h1 h2 => ?_⟩
  have hj : j < I.gGens.length := hlen ▸ h2
  obtain ⟨τ, hτ⟩ := hv.perms _ (List.getElem_mem hj)
  have h := hρ j hj τ hτ
  rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getElem_map] at h
  simp only [List.get_eq_getElem]
  rw [← h]
  congr 1
  apply Subtype.ext
  simp [gElts, decPerm_eq hτ]

include hmemb hv hρ in
/-- **`ρ(σ)` is correct.** -/
theorem rhoMat_spec {σl : List ℕ} {σ : Equiv.Perm (Fin I.m)} (hσ : PermRep I.m σl σ)
    (hσG : σ ∈ I.G) : decMat (decFp I.p) I.n I.n (rhoMat memb I σl) = ρ ⟨σ, hσG⟩ := by
  have := Fact.mk hv.prime
  have hP : (slpOf memb (gGrp I) σl).eval ((gGrp I).gens.map (decPerm (gGrp I).m)) = [σ] :=
    slpOf_eval hmemb (G := gGrp I) hv.perms hσ hσG
  have hP' : (slpOf memb (gGrp I) σl).eval (gElts hv) = [⟨σ, hσG⟩] := by
    refine eval_eq_of_map I.G.subtype Subtype.val_injective ?_
    rw [gElts_map hv]
    exact hP
  have hE := matOps_evalL_spec ρ (act_rel hv hρ) (slpOf memb (gGrp I) σl)
  rw [hP'] at hE
  obtain ⟨X, hX, hXr⟩ := forall₂_singleton_right hE
  unfold rhoMat
  rw [hX]
  exact hXr

include hmemb hv hρ in
theorem genData_rel {q : FVec × List ℕ} (hq : q ∈ I.sGens) :
    AffRel ρ (genData memb I q) (eltOf ρ q (sGen_perm hv hq).2) := by
  have := Fact.mk hv.prime
  exact ⟨by simp [genData, eltOf, decVec_normVecP], rhoMat_spec hmemb hv hρ (sGen_perm hv hq).1 _⟩

include hmemb hv hρ in
theorem gData_rel : List.Forall₂ (AffRel ρ) (gData memb I) (sElts hv ρ) := by
  unfold gData sElts
  rw [List.forall₂_map_right_iff]
  conv_lhs => rw [← List.attach_map_subtype_val I.sGens, List.map_map]
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_same.2 fun q _ => genData_rel hmemb hv hρ q.2

/-! ### The presentation of `π(S)` -/

/-- The quotient-group instance `π(S) / 1`. -/
abbrev presQ (I : AffGroupInst) : QuotGrp := ⟨I.m, sPerms I, []⟩

theorem genGroup_nil (m : ℕ) : genGroup m [] = ⊥ := by
  rw [genGroup, eq_bot_iff, Subgroup.closure_le]
  rintro σ ⟨l, hl, -⟩
  simp at hl

theorem presQ_K : (presQ I).K = ⊥ := genGroup_nil _

include hv in
theorem presQ_valid : (presQ I).Valid := by
  refine ⟨sPerms_ok hv, fun l hl => by simp at hl, ?_, ?_⟩
  · rw [presQ_K]; exact bot_le
  · intro g _ x hx
    rw [presQ_K, Subgroup.mem_bot] at hx ⊢
    rw [hx, mul_one, mul_inv_cancel]

/-- The lifts `e_j`, as elements of `S`. -/
noncomputable def liftElts (hv : I.Valid) (ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p))
    (pres : QuotGrp → ElemsOut × List QuotGrp.Word) : List (I.SD ρ) :=
  (presOut pres I).1.2.eval (sElts hv ρ)

include hmemb hρ in
theorem lifts_rel : List.Forall₂ (AffRel ρ) (lifts memb pres I) (liftElts hv ρ pres) := by
  have := Fact.mk hv.prime
  exact affEval_spec (gData_rel hmemb hv hρ) _

theorem liftElts_map : (liftElts hv ρ pres).map (permHom ρ) = (presQ I).evalS (presOut pres I).1.2 := by
  rw [liftElts, ← SLP.eval_map, sElts_map]
  rfl

theorem liftElts_mem : ∀ y ∈ liftElts hv ρ pres, y ∈ I.pairGroup ρ I.sGens := by
  intro y hy
  rw [pairGroup_sGens hv]
  exact SLP.eval_mem_closure _ _ y hy

include hpres in
theorem liftElts_length : (liftElts hv ρ pres).length = (presOut pres I).1.1.length := by
  obtain ⟨⟨-, hs, hrep, heval⟩, -⟩ := hpres _ (presQ_valid hv)
  rw [show presOut pres I = pres (presQ I) from rfl] at *
  rw [← List.length_map (f := permHom ρ), liftElts_map]
  change ((pres (presQ I)).1.2.eval ((presQ I).gens.map (decPerm (presQ I).m))).length = _
  rw [heval, hrep.length_eq]

/-- The lifts `e_j`, indexed by the generators of the presentation. -/
noncomputable def liftFn (hv : I.Valid) (ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p))
    (pres : QuotGrp → ElemsOut × List QuotGrp.Word) :
    Fin (presOut pres I).1.1.length → I.SD ρ :=
  fun i => (liftElts hv ρ pres).getD i 1

theorem permHom_liftFn (i : Fin (presOut pres I).1.1.length) :
    permHom ρ (liftFn hv ρ pres i) = ((presQ I).evalS (presOut pres I).1.2).getD i 1 := by
  unfold liftFn
  rw [← liftElts_map hv, ← map_one (permHom ρ), List.getD_map]

theorem liftFn_mem (i : Fin (presOut pres I).1.1.length) :
    liftFn hv ρ pres i ∈ I.pairGroup ρ I.sGens := by
  unfold liftFn
  rw [List.getD_eq_getElem?_getD]
  cases h : (liftElts hv ρ pres)[(i : ℕ)]? with
  | none => exact Subgroup.one_mem _
  | some y => exact liftElts_mem hv y (List.mem_of_getElem? h)

theorem lift_liftFn_mem (w : FreeGroup (Fin (presOut pres I).1.1.length)) :
    FreeGroup.lift (liftFn hv ρ pres) w ∈ I.pairGroup ρ I.sGens := by
  have : (FreeGroup.lift (liftFn hv ρ pres)).range ≤ I.pairGroup ρ I.sGens := by
    rw [FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact liftFn_mem hv i
  exact this ⟨w, rfl⟩

theorem permHom_lift (w : FreeGroup (Fin (presOut pres I).1.1.length)) :
    permHom ρ (FreeGroup.lift (liftFn hv ρ pres) w) =
      FreeGroup.lift (fun i : Fin (presOut pres I).1.1.length =>
        ((presQ I).evalS (presOut pres I).1.2).getD i 1) w := by
  rw [← FreeGroup.lift_unique ((permHom ρ).comp (FreeGroup.lift (liftFn hv ρ pres)))
    (fun i => by simp [permHom_liftFn hv])]
  rfl

include hpres in
/-- The relators evaluate to translations. -/
theorem permHom_relator {r : QuotGrp.Word} (hr : r ∈ (presOut pres I).2) :
    permHom ρ (FreeGroup.lift (liftFn hv ρ pres)
      (QuotGrp.wordToFree (presOut pres I).1.1.length r)) = 1 := by
  obtain ⟨-, -, hc, -⟩ := hpres _ (presQ_valid hv)
  rw [permHom_lift]
  have h := (hc (QuotGrp.wordToFree (presOut pres I).1.1.length r)).2
    (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)
  rw [presQ_K, Subgroup.mem_bot] at h
  exact h

include hmemb hρ hpres in
theorem relator_rel (r : QuotGrp.Word) :
    AffRel ρ (affWord (lsPar I) (lifts memb pres I) r)
      (FreeGroup.lift (liftFn hv ρ pres) (QuotGrp.wordToFree (presOut pres I).1.1.length r)) := by
  have := Fact.mk hv.prime
  exact affWord_spec (lifts_rel hmemb hv hρ) (liftElts_length hpres hv) r

theorem right_eq_one_of_permHom {x : I.SD ρ} (h : permHom ρ x = 1) : x.right = 1 :=
  Subtype.ext h

/-! ### The corrections -/

theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem map_decPerm_of_forall₂ {m : ℕ} {ls : List (List ℕ)} {hs : List (Equiv.Perm (Fin m))}
    (h : List.Forall₂ (PermRep m) ls hs) : ls.map (decPerm m) = hs := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, decPerm_eq h, ih]

include hpres hv in
theorem reps_ok : PermsOK I.m (presOut pres I).1.1 := by
  obtain ⟨⟨-, hs, hrep, -⟩, -⟩ := hpres _ (presQ_valid hv)
  intro l hl
  obtain ⟨σ, -, hσ⟩ := forall₂_exists_left hrep hl
  exact ⟨σ, hσ⟩

include hpres hv in
theorem reps_map : (presOut pres I).1.1.map (decPerm I.m) = (presQ I).evalS (presOut pres I).1.2 := by
  obtain ⟨⟨-, hs, hrep, heval⟩, -⟩ := hpres _ (presQ_valid hv)
  change _ = (pres (presQ I)).1.2.eval ((presQ I).gens.map (decPerm (presQ I).m))
  rw [heval]
  exact map_decPerm_of_forall₂ hrep

include hpres hv in
theorem reps_group : genGroup I.m (presOut pres I).1.1 = (presQ I).G := by
  obtain ⟨-, -, -, hd⟩ := hpres _ (presQ_valid hv)
  rw [presQ_K, bot_sup_eq] at hd
  have hmap := reps_map hpres hv
  have hlen : ((presQ I).evalS (presOut pres I).1.2).length = (presOut pres I).1.1.length := by
    rw [← hmap, List.length_map]
  rw [genGroup_eq_closure_decPerm (reps_ok hpres hv), hmap]
  refine Eq.trans ?_ hd
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    exact ⟨⟨i, by show i < (presOut pres I).1.1.length; omega⟩, (List.getD_eq_getElem _ _ hi)⟩
  · rintro ⟨i, rfl⟩
    have hi : (i : ℕ) < ((presQ I).evalS (presOut pres I).1.2).length := by
      have := i.2; change (i : ℕ) < (presOut pres I).1.1.length at this; omega
    show ((presQ I).evalS (presOut pres I).1.2).getD i 1 ∈ _
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi

include hmemb in
/-- A membership program evaluated on listed elements mapping to the generators. -/
theorem eval_lift {G' : PermGrp} (hG' : G'.Valid) {Γ : Type*} [Group Γ]
    (ψ : Γ →* Equiv.Perm (Fin G'.m)) {ys : List Γ} (hys : ys.map ψ = G'.gens.map (decPerm G'.m))
    {σl : List ℕ} {σ : Equiv.Perm (Fin G'.m)} (hσ : PermRep G'.m σl σ) (hmem : σ ∈ G'.G) :
    ∃ y, (slpOf memb G' σl).eval ys = [y] ∧ ψ y = σ := by
  have hP := slpOf_eval hmemb hG' hσ hmem
  rw [← hys, SLP.eval_map, List.map_eq_singleton_iff] at hP
  exact hP

include hmemb hpres hv hρ in
/-- **The correction of a generator** lies in `S ∩ M`. -/
theorem corrVec_spec {q : FVec × List ℕ} (hq : q ∈ I.sGens) :
    ∃ y ∈ Subgroup.closure (Set.range (liftFn hv ρ pres)),
      (eltOf ρ q (sGen_perm hv hq).2 * y⁻¹).right = 1 ∧
      decVec (decFp I.p) I.n (corrVec memb pres I q) =
        Multiplicative.toAdd (eltOf ρ q (sGen_perm hv hq).2 * y⁻¹).left := by
  have := Fact.mk hv.prime
  have hG' : PermGrp.Valid ⟨I.m, (presOut pres I).1.1⟩ := reps_ok hpres hv
  have hys : (liftElts hv ρ pres).map (permHom ρ) =
      (presOut pres I).1.1.map (decPerm I.m) := by
    rw [liftElts_map, reps_map hpres hv]
  have hmem : decPerm I.m q.2 ∈ PermGrp.G ⟨I.m, (presOut pres I).1.1⟩ := by
    show _ ∈ genGroup I.m (presOut pres I).1.1
    rw [reps_group hpres hv]
    exact mem_genGroup_of_permRep (List.mem_map_of_mem hq) (sGen_perm hv hq).1
  obtain ⟨y, hy, hψ⟩ := eval_lift hmemb (G' := ⟨I.m, (presOut pres I).1.1⟩) hG' (permHom ρ) hys
    (sGen_perm hv hq).1 hmem
  have hE := affEval_spec (lifts_rel hmemb hv hρ (pres := pres)) (slpOf memb ⟨I.m, (presOut pres I).1.1⟩ q.2)
  rw [hy] at hE
  obtain ⟨a, ha, har⟩ := forall₂_singleton_right hE
  have hright : (eltOf ρ q (sGen_perm hv hq).2).right = y.right := Subtype.ext hψ.symm
  refine ⟨y, ?_, mul_inv_right hright, ?_⟩
  · have h1 : y ∈ Subgroup.closure {z | z ∈ liftElts hv ρ pres} :=
      SLP.eval_mem_closure _ _ y (by rw [hy]; exact List.mem_singleton_self _)
    refine Subgroup.closure_mono ?_ h1
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    refine ⟨⟨i, by rw [← liftElts_length hpres hv (ρ := ρ)]; exact hi⟩, ?_⟩
    exact List.getD_eq_getElem _ _ hi
  · rw [toAdd_mul_inv_left hright, corrVec, decVec_vecAddP, decVec_vecNegP, ha]
    simp only [List.headD_cons]
    rw [har.1, sub_eq_add_neg]
    rfl

include hmemb hv hρ in
/-- **An element of `S` over a permutation of `π(S)`.** -/
theorem sElem_spec {σl : List ℕ} {σ : Equiv.Perm (Fin I.m)} (hσ : PermRep I.m σl σ)
    (hmem : σ ∈ (sGrp I).G) :
    ∃ y ∈ I.pairGroup ρ I.sGens, permHom ρ y = σ ∧ AffRel ρ (sElem memb I σl) y := by
  have := Fact.mk hv.prime
  obtain ⟨y, hy, hψ⟩ := eval_lift hmemb (G' := sGrp I) (sPerms_ok hv) (permHom ρ)
    (sElts_map hv) hσ hmem
  have hE := affEval_spec (gData_rel hmemb hv hρ) (slpOf memb (sGrp I) σl)
  rw [hy] at hE
  obtain ⟨a, ha, har⟩ := forall₂_singleton_right hE
  refine ⟨y, ?_, hψ, ?_⟩
  · rw [pairGroup_sGens hv]
    exact SLP.eval_mem_closure _ _ y (by rw [hy]; exact List.mem_singleton_self _)
  · change AffRel ρ ((affEval (I.p, I.n) (gData memb I) (slpOf memb (sGrp I) σl)).headD
      (affOne (I.p, I.n))) y
    rw [ha]
    exact har

/-! ### The additive kernel -/

theorem rho_mul_inv {G : Type*} [Group G] {p n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) (ZMod p)}
    (g : G) : ρ g * ρ g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem mem_kerMats {A : FMat} (hA : A ∈ kerMats memb I) :
    ∃ q ∈ I.sGens, A = rhoMat memb I q.2 ∨ A = matInvP I.p I.n (rhoMat memb I q.2) := by
  simp only [kerMats, gData, genData, List.map_map, List.mem_append, List.mem_map,
    Function.comp_apply] at hA
  rcases hA with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact ⟨q, hq, Or.inl rfl⟩
  · exact ⟨q, hq, Or.inr rfl⟩

include hmemb hv hρ in
theorem decMat_kerMats {A : FMat} (hA : A ∈ kerMats memb I) :
    ∃ x ∈ sElts hv ρ, decMat (decFp I.p) I.n I.n A = ρ x.right ∨
      decMat (decFp I.p) I.n I.n A = ρ x.right⁻¹ := by
  have := Fact.mk hv.prime
  obtain ⟨q, hq, hA | hA⟩ := mem_kerMats hA
  · refine ⟨eltOf ρ q (sGen_perm hv hq).2, ?_, Or.inl ?_⟩
    · simp only [sElts, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨q, hq, rfl⟩
    · rw [hA]; exact rhoMat_spec hmemb hv hρ (sGen_perm hv hq).1 _
  · refine ⟨eltOf ρ q (sGen_perm hv hq).2, ?_, Or.inr ?_⟩
    · simp only [sElts, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨q, hq, rfl⟩
    · have h1 := rhoMat_spec hmemb hv hρ (sGen_perm hv hq).1 (sGen_perm hv hq).2
      rw [hA, decMat_matInvP I.n _ (B := ρ (eltOf ρ q (sGen_perm hv hq).2).right⁻¹)
        (by rw [h1]; exact rho_mul_inv _), h1, rho_inv_eq]
      rfl

include hmemb hpres hv hρ in
/-- **Elements of `S` with trivial image in `G` are translations by `span(kerBasis)`**, by the
kernel identity. -/
theorem mem_kerBasis_of_mem {s : I.SD ρ} (hs : s ∈ I.pairGroup ρ I.sGens) (h1 : s.right = 1) :
    Multiplicative.toAdd s.left ∈ spanVecs (decFp I.p) I.n (kerBasis memb pres I) := by
  have := Fact.mk hv.prime
  set W := spanVecs (decFp I.p) I.n (kerBasis memb pres I) with hW
  obtain ⟨-, -, hT, hinv, -⟩ := spanClose_spec (p := I.p) (n := I.n) (kerMats memb I)
    (relVecs memb pres I ++ corrVecs memb pres I)
  -- the images of the generators preserve `W`
  have hgen : ∀ x ∈ sElts hv ρ, (∀ w ∈ W, (ρ x.right).mulVec w ∈ W) ∧
      ∀ w ∈ W, (ρ x.right⁻¹).mulVec w ∈ W := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ : ∃ q, ∃ hq : q ∈ I.sGens, x = eltOf ρ q (sGen_perm hv hq).2 := by
      simp only [sElts, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      exact ⟨q, hq, rfl⟩
    have h1 := rhoMat_spec hmemb hv hρ (sGen_perm hv hq).1 (sGen_perm hv hq).2
    have hA1 : rhoMat memb I q.2 ∈ kerMats memb I := by
      simp only [kerMats, gData, genData, List.map_map, List.mem_append, List.mem_map,
        Function.comp_apply]
      exact Or.inl ⟨q, hq, rfl⟩
    have hA2 : matInvP I.p I.n (rhoMat memb I q.2) ∈ kerMats memb I := by
      simp only [kerMats, gData, genData, List.map_map, List.mem_append, List.mem_map,
        Function.comp_apply]
      exact Or.inr ⟨q, hq, rfl⟩
    have h2 : decMat (decFp I.p) I.n I.n (matInvP I.p I.n (rhoMat memb I q.2)) =
        ρ (eltOf ρ q (sGen_perm hv hq).2).right⁻¹ := by
      rw [decMat_matInvP I.n _ (B := ρ (eltOf ρ q (sGen_perm hv hq).2).right⁻¹)
        (by rw [h1]; exact rho_mul_inv _), h1, rho_inv_eq]
      rfl
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have := hinv _ hA1 w hw
      rwa [h1] at this
    · have := hinv _ hA2 w hw
      rwa [h2] at this
  -- every element of `S` preserves `W`
  have hpresW : ∀ t ∈ I.pairGroup ρ I.sGens, ∀ w ∈ W, (ρ t.right).mulVec w ∈ W := by
    intro t ht
    have hmap : t.right ∈ Subgroup.closure
        (SemidirectProduct.rightHom '' {x | x ∈ sElts hv ρ}) := by
      rw [← MonoidHom.map_closure, ← pairGroup_sGens hv]
      exact ⟨t, ht, rfl⟩
    refine preserves_closure ?_ ?_ _ hmap
    · rintro _ ⟨x, hx, rfl⟩; exact (hgen x hx).1
    · rintro _ ⟨x, hx, rfl⟩; exact (hgen x hx).2
  have hTW : ∀ v ∈ relVecs memb pres I ++ corrVecs memb pres I,
      decVec (decFp I.p) I.n v ∈ W := hT
  refine (mem_transSub.1 (mem_of_ker (S := I.pairGroup ρ I.sGens) (K := transSub W)
    SemidirectProduct.rightHom (fun k hk => hk.1)
    (fun t ht k hk => conj_mem_transSub (hpresW t ht) hk) (liftFn hv ρ pres) (liftFn_mem hv)
    ?_ (sElts hv ρ) (pairGroup_sGens hv) ?_ s hs h1)).2
  · -- the relators
    intro w hw
    obtain ⟨-, -, hc, -⟩ := hpres _ (presQ_valid hv)
    refine lift_mem_of_relators (fun t ht k hk => conj_mem_transSub (hpresW t ht) hk)
      (liftFn hv ρ pres) (liftFn_mem hv)
      {r | ∃ r' ∈ (presOut pres I).2, QuotGrp.wordToFree (presOut pres I).1.1.length r' = r} ?_ w ?_
    · rintro _ ⟨r, hr, rfl⟩
      refine ⟨right_eq_one_of_permHom (permHom_relator hpres hv hr), ?_⟩
      rw [← (relator_rel hmemb hpres hv hρ r).1]
      exact hTW _ (List.mem_append_left _ (List.mem_map_of_mem hr))
    · refine (hc w).1 ?_
      rw [presQ_K, Subgroup.mem_bot]
      have : I.G.subtype (FreeGroup.lift (fun i => SemidirectProduct.rightHom
          (liftFn hv ρ pres i)) w) = FreeGroup.lift (fun i : Fin (presOut pres I).1.1.length =>
            ((presQ I).evalS (presOut pres I).1.2).getD i 1) w := by
        exact FreeGroup.lift_unique (I.G.subtype.comp (FreeGroup.lift (fun i =>
          SemidirectProduct.rightHom (liftFn hv ρ pres i)))) (fun i => by
            simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
            exact permHom_liftFn hv i)
      change FreeGroup.lift (fun i : Fin (presOut pres I).1.1.length =>
        ((presQ I).evalS (presOut pres I).1.2).getD i 1) w = 1
      rw [← this, hw, map_one]
  · -- the corrections
    intro x hx
    obtain ⟨q, hq, rfl⟩ : ∃ q, ∃ hq : q ∈ I.sGens, x = eltOf ρ q (sGen_perm hv hq).2 := by
      simp only [sElts, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      exact ⟨q, hq, rfl⟩
    obtain ⟨y, hy, hr, hd⟩ := corrVec_spec hmemb hpres hv hρ hq
    refine ⟨y, hy, hr, ?_⟩
    rw [← hd]
    exact hTW _ (List.mem_append_right _ (List.mem_map_of_mem hq))

theorem sElts_mem {x : I.SD ρ} (hx : x ∈ sElts hv ρ) : x ∈ I.pairGroup ρ I.sGens := by
  rw [pairGroup_sGens hv]; exact Subgroup.subset_closure hx

include hmemb hpres hv hρ in
/-- **Translations by `span(kerBasis)` lie in `S`.** -/
theorem inl_mem_of_mem_kerBasis {v : Fin I.n → ZMod I.p}
    (hv' : v ∈ spanVecs (decFp I.p) I.n (kerBasis memb pres I)) :
    SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ I.pairGroup ρ I.sGens := by
  have := Fact.mk hv.prime
  obtain ⟨-, -, -, -, hmin⟩ := spanClose_spec (p := I.p) (n := I.n) (kerMats memb I)
    (relVecs memb pres I ++ corrVecs memb pres I)
  refine (mem_inlSub (H := I.pairGroup ρ I.sGens)).1 (hmin _ ?_ ?_ hv')
  · intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu
      rw [mem_inlSub, (relator_rel hmemb hpres hv hρ r).1, ← eq_inl_of_right
        (right_eq_one_of_permHom (permHom_relator hpres hv hr))]
      exact lift_liftFn_mem hv _
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu
      obtain ⟨y, hy, hr, hd⟩ := corrVec_spec hmemb hpres hv hρ hq
      rw [mem_inlSub, hd, ← eq_inl_of_right hr]
      have hyS : y ∈ I.pairGroup ρ I.sGens := by
        refine (Subgroup.closure_le _).2 ?_ hy
        rintro _ ⟨i, rfl⟩
        exact liftFn_mem hv i
      refine Subgroup.mul_mem _ (sElts_mem hv ?_) (Subgroup.inv_mem _ hyS)
      simp only [sElts, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨q, hq, rfl⟩
  · intro A hA u hu
    obtain ⟨x, hx, hAx | hAx⟩ := decMat_kerMats hmemb hv hρ hA
    · rw [hAx, mem_inlSub, ← conj_inl]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (sElts_mem hv hx) hu)
        (Subgroup.inv_mem _ (sElts_mem hv hx))
    · rw [hAx, mem_inlSub, show x.right⁻¹ = (x⁻¹).right from rfl, ← conj_inl]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (sElts_mem hv hx)) hu)
        (Subgroup.inv_mem _ (Subgroup.inv_mem _ (sElts_mem hv hx)))

include hmemb hpres hv hρ in
/-- **`S ∩ M = span(kerBasis)`.** -/
theorem inl_mem_iff (v : Fin I.n → ZMod I.p) :
    SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ I.pairGroup ρ I.sGens ↔
      v ∈ spanVecs (decFp I.p) I.n (kerBasis memb pres I) := by
  refine ⟨fun h => ?_, inl_mem_of_mem_kerBasis hmemb hpres hv hρ⟩
  have := mem_kerBasis_of_mem hmemb hpres hv hρ h (by simp)
  simpa using this

end Spec

end GroupIso.W4DMisc
