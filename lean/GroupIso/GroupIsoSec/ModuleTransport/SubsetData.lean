import GroupIso.GroupIsoSec.ModuleTransport.TypeClosure
import GroupIso.GroupIsoSec.ModuleTransport.SubsetSem

/-!
# The multiplicity data of two sums of simple modules: correctness

`group:matching-sums-simple-modules`, in the proof of `group:module-transport`. Correctness of `subData`
(`TypeClosure.lean`), from the list-free statements of `SubsetSem.lean`:

* a listed simple type `T` is valid for a representation `ψ` (`TyOK`) when its matrices are those
  of `ψ` on the generators of `Q` and its projection is onto a simple summand; then `isoTy` decides
  isomorphism (`isoTy_iff`) and `twistTy` computes the twist (`twistTy_ok`);
* the list of representatives stays pairwise non-isomorphic, hence has at most `|Q|` entries
  (`RepsOK.length_le`, from `card_le_of_pairwise_not_isoSum`), so the cap in `insertTy` is never
  reached and every inserted type is represented (`insertTy_ok`);
* the closure ends with a list closed under the twists by the generators of `Γ` (`closeTy_ok`),
  hence under all of `Γ` (`closed_of_gens`);
* `subsetData_step`: the data form a valid `group:small-subset` instance whose transporter is the
  set of matchable elements of `Γ`.
-/

namespace GroupIso.GroupIsoSec.ModAlg2

open GroupIso.GroupIsoSec.ModAlg Matrix Module Turing.MultiTapeTM GroupIso.CayleyTable

/-! ### Lists -/

theorem length_filter_eq_card {α : Type*} (l : List α) (P : α → Bool) :
    (l.filter P).length = (Finset.univ.filter fun i : Fin l.length => P l[i] = true).card := by
  have h1 : (Finset.univ.filter fun i : Fin l.length => P l[i] = true) =
      ((List.finRange l.length).filter fun i => P l[i]).toFinset := by
    ext i
    simp
  rw [h1, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  conv_lhs => rw [← List.ofFn_getElem (xs := l), List.ofFn_eq_map]
  rw [List.filter_map, List.length_map]
  rfl

theorem length_filter_range_eq_card (N : ℕ) (P : ℕ → Bool) :
    ((List.range N).filter P).length = (Finset.univ.filter fun k : Fin N => P k = true).card := by
  rw [length_filter_eq_card]
  have hN : (List.range N).length = N := List.length_range
  convert (Finset.card_map (Fin.castOrderIso hN).toEmbedding).symm using 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hk
    refine ⟨Fin.cast hN.symm k, by simpa using hk, ?_⟩
    ext; simp
  · rintro ⟨i, hi, rfl⟩
    simpa using hi

theorem flatMap_range_getD (N b : ℕ) (F : ℕ → ℕ → ℕ) {k j : ℕ} (hk : k < N) (hj : j < b) :
    ((List.range N).flatMap fun k => (List.range b).map (F k)).getD (k * b + j) 0 = F k j := by
  induction N with
  | zero => omega
  | succ N ih =>
    have hlen : ((List.range N).flatMap fun k => (List.range b).map (F k)).length = N * b := by
      simp [List.length_flatMap, List.sum_replicate]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith), ih hk]
    · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ (by simpa using hj)]
      simp

theorem length_flatMap_range (N b : ℕ) (F : ℕ → ℕ → ℕ) :
    ((List.range N).flatMap fun k => (List.range b).map (F k)).length = N * b := by
  simp [List.length_flatMap, List.sum_replicate]

/-! ### Valid types -/

theorem normM_dec {p : ℕ} [Fact p.Prime] (a : ℕ) (X : FMat) :
    decMat (decFp p) a a (normM p a X) = decMat (decFp p) a a X := by
  rw [normM, matAddF_dec, zeroMatL_dec, add_zero]

/-- The listed type is the simple summand `T.2` of the representation `ψ`, given on the generators
of `Q` by `T.1`. -/
def TyOK (A : ActedTable) [Fact A.p.Prime] (hQ : IsGroupTable A.Q) (a : ℕ) (T : TyL)
    (ψ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)) : Prop :=
  T.1.length = A.qgens.length ∧ A.QHomOK hQ (T.1.map (decMat (decFp A.p) a a)) ψ ∧
    (letI := hQ.group; SimpleProj ψ (decMat (decFp A.p) a a T.2))

section Valid

variable {A : ActedTable} {hQ : IsGroupTable A.Q} [Fact A.p.Prime] {a : ℕ}

/-- **The isomorphism test** (`group:matching-sums-simple-modules`): two valid types are isomorphic exactly when the
linear system of maps between them has a nonzero solution. -/
theorem isoTy_iff (hgens : A.QGensOK hQ) {T₁ T₂ : TyL}
    {ψ₁ ψ₂ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)}
    (h₁ : TyOK A hQ a T₁ ψ₁) (h₂ : TyOK A hQ a T₂ ψ₂) :
    isoTy A.p a T₁ T₂ = true ↔ (letI := hQ.group;
      IsoSum ψ₁ ψ₂ (decMat (decFp A.p) a a T₁.2) (decMat (decFp A.p) a a T₂.2)) := by
  let := hQ.group
  have hcomm := intertwine_gens_iff hgens h₁.1 h₂.1 h₁.2.1 h₂.2.1
  have h := crossBasis_ne_nil_iff (p := A.p) (a := a) (θ₁ := ψ₁) (θ₂ := ψ₂)
    (e := fun _ : Fin 1 => decMat (decFp A.p) a a T₁.2)
    (f := fun _ : Fin 1 => decMat (decFp A.p) a a T₂.2) hcomm (i := 0) (j := 0) rfl rfl
  rw [← h, isoTy, Bool.not_eq_true', List.isEmpty_eq_false_iff]

theorem isoTy_self (hgens : A.QGensOK hQ) {T : TyL}
    {ψ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)}
    (h : TyOK A hQ a T ψ) : isoTy A.p a T T = true :=
  (isoTy_iff hgens h h).2 (by let := hQ.group; exact isoSum_refl h.2.2)

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))
include hmemb

/-- **The twist by a generator** (`group:matching-sums-simple-modules`): `twistTy` computes `S ∘ β_g⁻¹`. -/
theorem twistTy_ok (hA : A.Valid) {β : A.Γ →* TableAut hQ} (hβ : A.BetaOK hQ β) {r : ℕ}
    (hr : r < A.Γgens.length) {σ : Equiv.Perm (Fin A.m)} (hσ : PermRep A.m A.Γgens[r] σ)
    {T : TyL} {ψ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)}
    (hT : TyOK A hQ a T ψ) :
    TyOK A hQ a (twistTy memb A.p a A.Q A.qgens A.βgens r T)
      (letI := hQ.group; twistHom β ψ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr) hσ⟩) := by
  let := hQ.group
  set g : A.Γ := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr) hσ⟩
  have hrep : PermRep A.Q.length (A.βgens.getD r []) (MulAut.toPerm (TableGroup A.Q) (β g)) := by
    have := hβ r hr σ hσ
    exact ⟨this.1, fun i => this.2 i⟩
  have hinv := CohomAlg.permRep_permInv hrep
  refine ⟨by simp [twistTy], fun j hj h => ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by simp [twistTy, hj]), List.getElem_map]
    simp only [twistTy, List.getElem_map, List.getElem_range]
    rw [normM_dec, List.getD_eq_getElem _ _ hj]
    have e : (CohomAlg.permInv A.Q.length (A.βgens.getD r [])).getD A.qgens[j] 0 =
        (((β g)⁻¹ ⟨A.qgens[j], h⟩ : TableGroup A.Q)).1 := by
      rw [hinv.2 ⟨A.qgens[j], h⟩]
      rfl
    rw [e, thetaAt_spec hmemb hQ hA.gens hT.1 hT.2.1]
    rfl
  · show SimpleProj (twistHom β ψ g) (decMat (decFp A.p) a a (normM A.p a T.2))
    rw [normM_dec]
    exact simpleProj_twist β hT.2.2 g

end Valid

/-! ### The summands -/

section Summands

variable {A : ActedTable} {hQ : IsGroupTable A.Q} [Fact A.p.Prime] {a : ℕ}

/-- **The simple summands** of a sum of simple modules, as valid types (`group:finding-the-socle`). -/
theorem summandTys_ok (hgens : A.QGensOK hQ) {budget : ℕ} (hb : A.p ^ a ≤ budget)
    {gens : List FMat} (hlen : gens.length = A.qgens.length)
    {θ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)}
    (hθ : A.QHomOK hQ (gens.map (decMat (decFp A.p) a a)) θ)
    (hss : letI := hQ.group; socle θ = ⊤) :
    ∃ e : Fin (summandTys A.p a budget A.qgens.length gens).length →
        Matrix (Fin a) (Fin a) (ZMod A.p),
      (letI := hQ.group; Idem θ e) ∧ ∀ i : Fin (summandTys A.p a budget A.qgens.length gens).length,
        TyOK A hQ a (summandTys A.p a budget A.qgens.length gens)[i] θ ∧
          decMat (decFp A.p) a a (summandTys A.p a budget A.qgens.length gens)[i].2 = e i := by
  let := hQ.group
  have hinv := ginv_iff_invariant hgens hlen hθ
  obtain ⟨hD, hlenB, -⟩ := decomp_spec hb θ gens hinv hss
  set st := decomp A.p a budget gens with hst
  have hDD : DecompData a θ st.1 st.2.1 st.2.2 :=
    ⟨hlenB, hD.len.trans hlenB, hD.li, hD.lab, hD.simple⟩
  have hP := hDD.isUnit
  have hn : (summandTys A.p a budget A.qgens.length gens).length = st.2.2 := by
    simp [summandTys, projsL, ← hst]
  have he := idem_of_decomp hDD
  refine ⟨fun i => projs (a := a) st.1 st.2.1 st.2.2 (Fin.cast hn i), ?_, fun i => ?_⟩
  · exact ⟨fun i j => by simpa [Fin.cast_inj] using he.mul (Fin.cast hn i) (Fin.cast hn j),
      by rw [← he.sum]; exact Fintype.sum_equiv (finCongr hn) _ _ fun _ => rfl,
      fun i => he.comm _, fun i => he.simple _⟩
  · have hi : (i : ℕ) < (projsL A.p a st).length := by
      have := i.2; simp only [hn] at this; simpa [projsL] using this
    have hget : (summandTys A.p a budget A.qgens.length gens)[i] =
        (normGens A.p a A.qgens.length gens, normM A.p a (projsL A.p a st)[(i : ℕ)]) := by
      show (summandTys A.p a budget A.qgens.length gens)[(i : ℕ)] = _
      simp only [summandTys, ← hst, List.getElem_map]
    rw [hget]
    have hE : decMat (decFp A.p) a a (normM A.p a (projsL A.p a st)[(i : ℕ)]) =
        projs (a := a) st.1 st.2.1 st.2.2 (Fin.cast hn i) := by
      rw [normM_dec, ← List.getD_eq_getElem _ [] hi, projsL,
        getD_map_range _ _ _ (by simpa [projsL] using hi)]
      exact projL_dec _ _ _ hP (Fin.cast hn i)
    refine ⟨⟨by simp [normGens], fun r hr h => ?_, ?_⟩, hE⟩
    · rw [List.getD_eq_getElem _ _ (by simp [normGens, hr]), List.getElem_map]
      simp only [normGens, List.getElem_map, List.getElem_range]
      rw [normM_dec, hθ r hr h, List.getD_eq_getElem _ _ (by simp [hlen, hr]),
        List.getElem_map, List.getD_eq_getElem _ _ (by simp [hlen, hr])]
    · show SimpleProj θ _
      rw [hE]
      exact he.simpleProj _

end Summands

/-! ### The list of representatives -/

/-- The list of representatives: valid types, pairwise non-isomorphic. -/
def RepsOK (A : ActedTable) [Fact A.p.Prime] (hQ : IsGroupTable A.Q) (a : ℕ) (reps : List TyL) :
    Prop :=
  (∀ T ∈ reps, ∃ ψ, TyOK A hQ a T ψ) ∧ reps.Pairwise (fun R T => isoTy A.p a R T = false)

section Reps

variable {A : ActedTable} {hQ : IsGroupTable A.Q} [Fact A.p.Prime] {a : ℕ} {reps : List TyL}

/-- The representation of the `k`-th representative. -/
noncomputable def repHom (h : RepsOK A hQ a reps) (k : Fin reps.length) :
    letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p) :=
  Classical.choose (h.1 reps[k] (List.getElem_mem _))

theorem repHom_spec (h : RepsOK A hQ a reps) (k : Fin reps.length) :
    TyOK A hQ a reps[k] (repHom h k) :=
  Classical.choose_spec (h.1 reps[k] (List.getElem_mem _))

theorem RepsOK.not_iso (hgens : A.QGensOK hQ) (h : RepsOK A hQ a reps) {k l : Fin reps.length}
    (hkl : k ≠ l) : ¬ (letI := hQ.group; IsoSum (repHom h k) (repHom h l)
      (decMat (decFp A.p) a a reps[k].2) (decMat (decFp A.p) a a reps[l].2)) := by
  let := hQ.group
  have hp := List.pairwise_iff_getElem.1 h.2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with hlt | hlt
  · have := hp k l k.2 l.2 hlt
    rw [← Bool.not_eq_true] at this
    exact fun hi => this ((isoTy_iff hgens (repHom_spec h k) (repHom_spec h l)).2 hi)
  · have := hp l k l.2 k.2 hlt
    rw [← Bool.not_eq_true] at this
    exact fun hi => this ((isoTy_iff hgens (repHom_spec h l) (repHom_spec h k)).2
      (isoSum_symm (repHom_spec h k).2.2 (repHom_spec h l).2.2 hi))

/-- **At most `|Q|` representatives** (`group:matching-sums-simple-modules`). -/
theorem RepsOK.length_le (hgens : A.QGensOK hQ) (h : RepsOK A hQ a reps) :
    reps.length ≤ A.Q.length := by
  let := hQ.group
  have := card_le_of_pairwise_not_isoSum (G := TableGroup A.Q) (repHom h)
    (fun k => decMat (decFp A.p) a a reps[k].2) (fun k => (repHom_spec h k).2.2)
    (fun k l hkl => h.not_iso hgens hkl)
  exact this.trans (Fintype.card_fin _).le

/-- **Inserting a valid type** keeps the representatives valid and represents the type: the cap
`|Q|` is never reached. -/
theorem insertTy_ok (hgens : A.QGensOK hQ) (h : RepsOK A hQ a reps) {T : TyL}
    {ψ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)}
    (hT : TyOK A hQ a T ψ) :
    RepsOK A hQ a (insertTy A.p a A.Q.length reps T) ∧
      ∃ R ∈ insertTy A.p a A.Q.length reps T, isoTy A.p a R T = true := by
  have happ : (∀ R ∈ reps, isoTy A.p a R T = false) → RepsOK A hQ a (reps ++ [T]) :=
    fun hno => ⟨fun R hR => (List.mem_append.1 hR).elim (h.1 R) fun h' => by
        rw [List.mem_singleton.1 h']; exact ⟨ψ, hT⟩,
      List.pairwise_append.2 ⟨h.2, List.pairwise_singleton _ _, fun R hR T' hT' => by
        rw [List.mem_singleton.1 hT']; exact hno R hR⟩⟩
  unfold insertTy
  split
  · next hc =>
    refine ⟨h, ?_⟩
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨R, hR, hRT⟩ | hcap
    · exact ⟨R, hR, hRT⟩
    · by_contra hno
      have hno' : ∀ R ∈ reps, isoTy A.p a R T = false := fun R hR => by
        cases hRT : isoTy A.p a R T
        · rfl
        · exact absurd ⟨R, hR, hRT⟩ hno
      have := (happ hno').length_le hgens
      simp only [List.length_append, List.length_singleton] at this
      omega
  · next hc =>
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, not_or, not_exists,
      not_and, not_le] at hc
    refine ⟨happ fun R hR => ?_, T, by simp, isoTy_self hgens hT⟩
    cases hRT : isoTy A.p a R T
    · rfl
    · exact absurd hRT (hc.1 R hR)

theorem foldl_insertTy_ok (hgens : A.QGensOK hQ) (L : List TyL)
    (hL : ∀ T ∈ L, ∃ ψ, TyOK A hQ a T ψ) (st : List TyL) (h : RepsOK A hQ a st) :
    RepsOK A hQ a (L.foldl (insertTy A.p a A.Q.length) st) ∧
      ∀ T ∈ L, ∃ R ∈ L.foldl (insertTy A.p a A.Q.length) st, isoTy A.p a R T = true := by
  induction L generalizing st with
  | nil => exact ⟨h, by simp⟩
  | cons T L ih =>
    obtain ⟨ψ, hψ⟩ := hL T List.mem_cons_self
    obtain ⟨h1, R, hR, hRT⟩ := insertTy_ok hgens h hψ
    obtain ⟨h2, hcov⟩ := ih (fun T' hT' => hL T' (List.mem_cons_of_mem _ hT')) _ h1
    refine ⟨h2, fun T' hT' => ?_⟩
    rcases List.mem_cons.1 hT' with rfl | hT'
    · obtain ⟨l, he, -⟩ := foldl_insertTy A.p a A.Q.length L (insertTy A.p a A.Q.length st T')
      refine ⟨R, ?_, hRT⟩
      rw [List.foldl_cons, he]
      exact List.mem_append_left _ hR
    · exact hcov T' hT'

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))
  (hA : A.Valid) {β : A.Γ →* TableAut hQ} (hβ : A.BetaOK hQ β)
include hmemb hA hβ

theorem twistsTy_ok (h : RepsOK A hQ a reps) :
    ∀ T ∈ twistsTy memb A.p a A.Q A.qgens A.βgens reps, ∃ ψ, TyOK A hQ a T ψ := by
  intro T hT
  obtain ⟨R, hR, hRT⟩ := List.mem_flatMap.1 hT
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hRT
  rw [List.mem_range, hA.beta_len] at hr
  obtain ⟨σ, hσ⟩ := hA.perms _ (List.getElem_mem hr)
  obtain ⟨ψ, hψ⟩ := h.1 R hR
  exact ⟨_, twistTy_ok hmemb hA hβ hr hσ hψ⟩

/-- **One round of the closure** keeps the representatives valid and represents every twist. -/
theorem roundTy_ok (h : RepsOK A hQ a reps) :
    RepsOK A hQ a (roundTy memb A.p a A.Q A.qgens A.βgens reps) ∧
      ∀ T ∈ twistsTy memb A.p a A.Q A.qgens A.βgens reps,
        ∃ R ∈ roundTy memb A.p a A.Q A.qgens A.βgens reps, isoTy A.p a R T = true :=
  foldl_insertTy_ok hA.gens _ (twistsTy_ok hmemb hA hβ h) reps h

/-- **The closure** (`group:matching-sums-simple-modules`): the final list of representatives is valid, extends the
initial one, and represents the twists of its members by the generators of `Γ`. -/
theorem closeTy_ok (h : RepsOK A hQ a reps) :
    RepsOK A hQ a (closeTy memb A.p a A.Q A.qgens A.βgens reps) ∧
      (∀ R ∈ reps, R ∈ closeTy memb A.p a A.Q A.qgens A.βgens reps) ∧
      ∀ T ∈ twistsTy memb A.p a A.Q A.qgens A.βgens (closeTy memb A.p a A.Q A.qgens A.βgens reps),
        ∃ R ∈ closeTy memb A.p a A.Q A.qgens A.βgens reps, isoTy A.p a R T = true := by
  obtain ⟨⟨hok, hsub⟩, hdone⟩ := loopFuel_done_of_measure
    (done := fun reps => (roundTy memb A.p a A.Q A.qgens A.βgens reps).length == reps.length)
    (step := roundTy memb A.p a A.Q A.qgens A.βgens)
    (fun s => RepsOK A hQ a s ∧ ∀ R ∈ reps, R ∈ s) (fun s => A.Q.length - s.length)
    (fun s ⟨hs, hsub⟩ _ => ⟨(roundTy_ok hmemb hA hβ hs).1, fun R hR => by
      obtain ⟨l, he, -, -⟩ := roundTy_eq_append (memb := memb) A.p a A.Q A.qgens A.βgens s
      rw [he]
      exact List.mem_append_left _ (hsub R hR)⟩)
    (fun s _ hnd => by
      obtain ⟨l, he, -, hl⟩ := roundTy_eq_append (memb := memb) A.p a A.Q A.qgens A.βgens s
      simp only [beq_eq_false_iff_ne, ne_eq] at hnd
      rw [he] at hnd ⊢
      rcases hl with rfl | hl
      · simp at hnd
      · have : 0 < l.length := List.length_pos_iff.2 (by rintro rfl; simp at hnd)
        simp only [List.length_append] at hl ⊢
        omega)
    A.Q.length reps ⟨h, fun R hR => hR⟩ (Nat.sub_le _ _)
  change RepsOK A hQ a (closeTy memb A.p a A.Q A.qgens A.βgens reps) at hok
  change ∀ R ∈ reps, R ∈ closeTy memb A.p a A.Q A.qgens A.βgens reps at hsub
  change ((roundTy memb A.p a A.Q A.qgens A.βgens
    (closeTy memb A.p a A.Q A.qgens A.βgens reps)).length ==
      (closeTy memb A.p a A.Q A.qgens A.βgens reps).length) = true at hdone
  refine ⟨hok, hsub, ?_⟩
  have hS : roundTy memb A.p a A.Q A.qgens A.βgens (closeTy memb A.p a A.Q A.qgens A.βgens reps) =
      closeTy memb A.p a A.Q A.qgens A.βgens reps := by
    obtain ⟨l, he, -, -⟩ := roundTy_eq_append (memb := memb) A.p a A.Q A.qgens A.βgens
      (closeTy memb A.p a A.Q A.qgens A.βgens reps)
    have hd := beq_iff_eq.1 hdone
    rw [he] at hd ⊢
    have : l = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_append] at hd; omega)
    rw [this, List.append_nil]
  have := (roundTy_ok hmemb hA hβ hok).2
  rwa [hS] at this

end Reps

/-! ### The subsets of `Λ` -/

theorem mul_add_inj {k k' j j' b : ℕ} (hj : j < b) (hj' : j' < b) (h : k * b + j = k' * b + j') :
    k = k' ∧ j = j' := by
  rcases lt_trichotomy k k' with hk | rfl | hk
  · exfalso
    have : (k + 1) * b ≤ k' * b := Nat.mul_le_mul_right _ hk
    nlinarith
  · exact ⟨rfl, by omega⟩
  · exfalso
    have : (k' + 1) * b ≤ k * b := Nat.mul_le_mul_right _ hk
    nlinarith

theorem mem_subsetTy {p a : ℕ} {S sums : List TyL} {x : ℕ} :
    x ∈ subsetTy p a S sums ↔ ∃ k < S.length, 0 < multAt p a S sums k ∧
      k * a + (multAt p a S sums k - 1) = x := by
  simp only [subsetTy, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, and_assoc]

section Subsets

variable {p a : ℕ} {S sums : List TyL} {m : Fin S.length → ℕ}
  (hm : ∀ k : Fin S.length, multAt p a S sums k = m k) (hle : ∀ k, m k ≤ a)
include hm hle

theorem mem_subsetTy_iff (k : Fin S.length) (j : Fin a) :
    ((finProdFinEquiv (k, j) : Fin (S.length * a)) : ℕ) ∈ subsetTy p a S sums ↔ m k = j + 1 := by
  have hv : ((finProdFinEquiv (k, j) : Fin (S.length * a)) : ℕ) = k * a + j := by
    show (j : ℕ) + a * k = _
    ring
  rw [hv, mem_subsetTy]
  constructor
  · rintro ⟨k', hk', hpos, heq⟩
    have h1 := hm ⟨k', hk'⟩
    have h2 := hle ⟨k', hk'⟩
    simp only at h1
    obtain ⟨rfl, hj⟩ := mul_add_inj (by omega) j.2 heq
    rw [← hm k]
    omega
  · intro hk
    refine ⟨k, k.2, by rw [hm k]; omega, ?_⟩
    rw [hm k, hk, Nat.add_sub_cancel]

theorem subsetTy_nodup : (subsetTy p a S sums).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) ((List.nodup_range).filter _)
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx hy
  have h1 := hm ⟨x, hx.1⟩
  have h2 := hm ⟨y, hy.1⟩
  have h3 := hle ⟨x, hx.1⟩
  have h4 := hle ⟨y, hy.1⟩
  simp only at h1 h2
  exact (mul_add_inj (by omega) (by omega) hxy).1

theorem lt_of_mem_subsetTy {x : ℕ} (hx : x ∈ subsetTy p a S sums) : x < S.length * a := by
  obtain ⟨k, hk, hpos, rfl⟩ := mem_subsetTy.1 hx
  have h1 := hm ⟨k, hk⟩
  have h2 := hle ⟨k, hk⟩
  simp only at h1
  have : (k + 1) * a ≤ S.length * a := Nat.mul_le_mul_right _ hk
  rw [Nat.add_mul, one_mul] at this
  omega

omit hle in
open Classical in
theorem length_subsetTy :
    (subsetTy p a S sums).length = (Finset.univ.filter fun k => 0 < m k).card := by
  rw [subsetTy, List.length_map, length_filter_range_eq_card]
  congr 1
  ext k
  simp [hm k]

end Subsets

theorem headD_filter_range {N k₀ : ℕ} {P : ℕ → Bool} (hk₀ : k₀ < N)
    (hP : ∀ k < N, P k = true ↔ k = k₀) : ((List.range N).filter P).headD 0 = k₀ := by
  have hmem : k₀ ∈ (List.range N).filter P := by
    simp [hk₀, (hP k₀ hk₀).2 rfl]
  cases hl : (List.range N).filter P with
  | nil => rw [hl] at hmem; simp at hmem
  | cons x t =>
    have hx : x ∈ (List.range N).filter P := by rw [hl]; simp
    simp only [List.mem_filter, List.mem_range] at hx
    simpa using (hP x hx.1).1 hx.2

/-! ### Assembly -/

section Main

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))
include hmemb

/-- **Correctness of the multiplicity data** (`group:matching-sums-simple-modules`), for given `θ, θ', β`: the
action of `Γ` on `Λ` extends the listed generator images, its transporter of the two subsets is
the set of matchable elements, matchable elements force subsets of equal sizes, and the subsets
are duplicate-free subsets of `Λ` with at most `a` elements. -/
theorem subData_main (I : ModuleCompatInst) (hI : I.Valid) (hss : Semisimple I)
    (hQ : IsGroupTable I.base.Q)
    (θ θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p))
    (β : I.base.Γ →* TableAut hQ)
    (hθ : I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ)
    (hθ' : I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ')
    (hβ : I.base.BetaOK hQ β) :
    ∃ φ, (subsetInstOf I (subData memb I)).ActOK φ ∧
      (∀ σ, σ ∈ (subsetInstOf I (subData memb I)).Trans φ ↔ σ ∈ Matchable I hQ θ θ' β) ∧
      (∀ σ ∈ Matchable I hQ θ θ' β,
        (subData memb I).2.2.1.length = (subData memb I).2.2.2.length) ∧
      (subData memb I).2.2.1.Nodup ∧ (subData memb I).2.2.2.Nodup ∧
      (∀ x ∈ (subData memb I).2.2.1 ++ (subData memb I).2.2.2, x < (subData memb I).1) ∧
      (subData memb I).2.2.1.length ≤ I.a := by
  have := Fact.mk hI.base.prime
  let := hQ.group
  have hgens : I.base.QGensOK hQ := hI.base.gens
  obtain ⟨hssθ, hssθ'⟩ := hss hQ θ θ' hθ hθ'
  set s₁ := summandTys I.base.p I.a I.budget I.base.qgens.length I.θ with hs₁def
  set s₂ := summandTys I.base.p I.a I.budget I.base.qgens.length I.θ' with hs₂def
  obtain ⟨e, he, hs₁ok⟩ := summandTys_ok hgens hI.budget hI.theta_len.1 hθ hssθ
  obtain ⟨f, hf, hs₂ok⟩ := summandTys_ok hgens hI.budget hI.theta_len.2 hθ' hssθ'
  have hL : ∀ T ∈ s₁ ++ s₂, ∃ ψ, TyOK I.base hQ I.a T ψ := by
    intro T hT
    rcases List.mem_append.1 hT with hT | hT
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
      exact ⟨θ, (hs₁ok ⟨i, hi⟩).1⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
      exact ⟨θ', (hs₂ok ⟨i, hi⟩).1⟩
  obtain ⟨hinit, hcovinit⟩ := foldl_insertTy_ok hgens (s₁ ++ s₂) hL []
    ⟨by simp, List.Pairwise.nil⟩
  obtain ⟨hS, hsub, hclose⟩ := closeTy_ok hmemb hI.base hβ (reps := initTy I.base.p I.a
    I.base.Q.length s₁ s₂) hinit
  set S := closeTy memb I.base.p I.a I.base.Q I.base.qgens I.base.βgens
    (initTy I.base.p I.a I.base.Q.length s₁ s₂) with hSdef
  -- the representatives
  let ψ := repHom hS
  let E : Fin S.length → Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p) := fun k =>
    decMat (decFp I.base.p) I.a I.a S[k].2
  have hE : ∀ k, SimpleProj (ψ k) (E k) := fun k => (repHom_spec hS k).2.2
  have hne : ∀ k l, k ≠ l → ¬ IsoSum (ψ k) (ψ l) (E k) (E l) := fun k l hkl =>
    hS.not_iso hgens hkl
  -- closure under `Γ`
  have hgen : ∀ g ∈ ((↑) : I.base.Γ → Equiv.Perm (Fin I.base.m)) ⁻¹'
      {σ | ∃ l ∈ I.base.Γgens, PermRep I.base.m l σ},
      ∀ k, ∃ k', IsoSum (twistHom β (ψ k) g) (ψ k') (E k) (E k') := by
    rintro g ⟨l, hl, hσ⟩ k
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    have hg : g = ⟨g.1, mem_genGroup_of_permRep (List.getElem_mem hr) hσ⟩ := rfl
    have hT := twistTy_ok hmemb hI.base hβ hr hσ (repHom_spec hS k)
    have hmem : twistTy memb I.base.p I.a I.base.Q I.base.qgens I.base.βgens r S[k] ∈
        twistsTy memb I.base.p I.a I.base.Q I.base.qgens I.base.βgens S :=
      List.mem_flatMap.2 ⟨S[k], List.getElem_mem _, List.mem_map.2 ⟨r,
        List.mem_range.2 (hI.base.beta_len ▸ hr), rfl⟩⟩
    obtain ⟨R, hR, hRT⟩ := hclose _ hmem
    obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hR
    have hiso := (isoTy_iff hgens (repHom_spec hS ⟨k', hk'⟩) hT).1 hRT
    simp only [twistTy, normM_dec] at hiso
    rw [hg]
    exact ⟨⟨k', hk'⟩, isoSum_symm (hE _) (simpleProj_twist β (hE k) _) hiso⟩
  have hcl : ∀ (g : I.base.Γ) k, ∃ k', IsoSum (twistHom β (ψ k) g) (ψ k') (E k) (E k') :=
    closed_of_closure (Subgroup.closure_closure_coe_preimage) hE hne hgen
  -- coverage of the summands of `θ`
  have hcov : ∀ i, ∃ k, IsoSum (ψ k) θ (E k) (e i) := by
    intro i
    obtain ⟨R, hR, hRT⟩ := hcovinit _ (List.mem_append_left _ (List.getElem_mem i.2))
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hsub R hR)
    have h := (isoTy_iff hgens (repHom_spec hS ⟨k, hk⟩) (hs₁ok i).1).1 hRT
    rw [(hs₁ok i).2] at h
    exact ⟨⟨k, hk⟩, h⟩
  -- the multiplicities
  have hmult : ∀ (sums : List TyL) {n : ℕ} (hn : sums.length = n)
      (ρ : TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p))
      (g : Fin n → Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)),
      (∀ i : Fin sums.length, TyOK I.base hQ I.a sums[i] ρ ∧
        decMat (decFp I.base.p) I.a I.a sums[i].2 = g (Fin.cast hn i)) →
      ∀ k : Fin S.length, multAt I.base.p I.a S sums k = multF (ψ k) ρ (E k) g := by
    intro sums n hn ρ g hok k
    subst hn
    rw [multAt, multTy, List.getD_eq_getElem _ _ k.2, length_filter_eq_card, multF]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := isoTy_iff hgens (repHom_spec hS k) (hok i).1
    rw [(hok i).2] at h1
    exact h1
  have hm₁ := hmult s₁ rfl θ e hs₁ok
  have hm₂ := hmult s₂ rfl θ' f hs₂ok
  have hle₁ : ∀ k, multF (ψ k) θ (E k) e ≤ I.a := fun k => (multF_le _ _ _ _).trans (ModAlg2.Idem.card_le he)
  have hle₂ : ∀ k, multF (ψ k) θ' (E k) f ≤ I.a := fun k => (multF_le _ _ _ _).trans (ModAlg2.Idem.card_le hf)
  -- the transporter condition
  have hcond : ∀ g : I.base.Γ, (∀ i : Fin (S.length * I.a),
      (i : ℕ) ∈ subsetTy I.base.p I.a S s₁ ↔
        (lamAct hE hne hcl I.a g i : ℕ) ∈ subsetTy I.base.p I.a S s₂) ↔
      ∀ k, multF (ψ k) θ (E k) e = multF (ψ (actFn hcl g k)) θ' (E (actFn hcl g k)) f := by
    intro g
    have hA := mem_subsetTy_iff hm₁ hle₁
    have hB := mem_subsetTy_iff hm₂ hle₂
    have hact : ∀ (k : Fin S.length) (j : Fin I.a),
        ((lamAct hE hne hcl I.a g (finProdFinEquiv (k, j)) : Fin (S.length * I.a)) : ℕ) =
          ((finProdFinEquiv (actFn hcl g k, j) : Fin (S.length * I.a)) : ℕ) := fun k j => by
      rw [lamAct_apply]
    constructor
    · intro h k
      rcases hk : multF (ψ k) θ (E k) e with _ | t
      · by_contra hne'
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Ne.symm hne')
        have htle := hle₂ (actFn hcl g k)
        have := (h (finProdFinEquiv (k, ⟨t, by omega⟩))).2
        rw [hact, hA, hB] at this
        have := this ht
        omega
      · have htle := hle₁ k
        have := (h (finProdFinEquiv (k, ⟨t, by omega⟩))).1
        rw [hact, hA, hB] at this
        exact (this hk).symm
    · intro h i
      obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective i
      rw [hact, hA, hB, h k]
  rw [show subData memb I = (S.length * I.a, lamGensTy memb I.base.p I.a I.base.Q I.base.qgens
    I.base.βgens I.base.Γgens.length S, subsetTy I.base.p I.a S s₁, subsetTy I.base.p I.a S s₂)
    from rfl]
  refine ⟨lamAct hE hne hcl I.a, ?_, ?_, ?_, subsetTy_nodup hm₁ hle₁, subsetTy_nodup hm₂ hle₂, ?_,
    ?_⟩
  · -- the listed images are those of the action
    intro r hr σ hσ
    set g : I.base.Γ := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr) hσ⟩
    have himg : ∀ k : Fin S.length, imgAt memb I.base.p I.a I.base.Q I.base.qgens I.base.βgens
        S r k = actFn hcl g k := by
      intro k
      have hT := twistTy_ok hmemb hI.base hβ hr hσ (repHom_spec hS k)
      unfold imgAt idxTy
      rw [List.getD_eq_getElem _ _ k.2]
      refine headD_filter_range (actFn hcl g k).2 fun k' hk' => ?_
      rw [List.getD_eq_getElem _ _ hk']
      have hiff : isoTy I.base.p I.a S[k'] (twistTy memb I.base.p I.a I.base.Q I.base.qgens
          I.base.βgens r S[k]) = true ↔
          IsoSum (ψ ⟨k', hk'⟩) (twistHom β (ψ k) g) (E ⟨k', hk'⟩) (E k) := by
        have h := isoTy_iff hgens (repHom_spec hS ⟨k', hk'⟩) hT
        have h2 : decMat (decFp I.base.p) I.a I.a (twistTy memb I.base.p I.a I.base.Q I.base.qgens
            I.base.βgens r S[k]).2 = E k := normM_dec _ _
        rw [h2] at h
        exact h
      refine hiff.trans ?_
      constructor
      · intro h
        exact congrArg Fin.val (actFn_unique hE hne hcl
          (isoSum_symm (hE _) (simpleProj_twist β (hE k) g) h))
      · intro h
        have e' : (⟨k', hk'⟩ : Fin S.length) = actFn hcl g k := Fin.ext h
        rw [e']
        exact isoSum_symm (simpleProj_twist β (hE k) g) (hE _) (actFn_spec hcl g k)
    show PermRep (S.length * I.a) ((lamGensTy memb I.base.p I.a I.base.Q I.base.qgens I.base.βgens
      I.base.Γgens.length S).getD r []) (lamAct hE hne hcl I.a g)
    rw [lamGensTy, getD_map_range _ _ _ (show r < I.base.Γgens.length from hr)]
    refine ⟨length_flatMap_range _ _ _, fun i => ?_⟩
    obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [lamAct_apply]
    show ((List.range S.length).flatMap fun k => (List.range I.a).map fun j =>
      imgAt memb I.base.p I.a I.base.Q I.base.qgens I.base.βgens S r k * I.a + j).getD
        ((j : ℕ) + I.a * k) 0 = (j : ℕ) + I.a * (actFn hcl g k)
    rw [show (j : ℕ) + I.a * k = k * I.a + j by ring, flatMap_range_getD _ _ _ k.2 j.2, himg k]
    ring
  · -- the transporter
    intro σ
    constructor
    · rintro ⟨g, rfl, hc⟩
      obtain ⟨α, hα⟩ := (compat_iff_mult hE hcl θ θ' he hf hcov g).2 ((hcond g).1 hc)
      exact ⟨α, g.2, hα⟩
    · rintro ⟨α, hg, hα⟩
      exact ⟨⟨σ, hg⟩, rfl, (hcond ⟨σ, hg⟩).2 ((compat_iff_mult hE hcl θ θ' he hf hcov _).1
        ⟨α, hα⟩)⟩
  · -- matchable elements force equal sizes
    rintro σ ⟨α, hg, hα⟩
    have hm := (compat_iff_mult hE hcl θ θ' he hf hcov ⟨σ, hg⟩).1 ⟨α, hα⟩
    rw [length_subsetTy hm₁, length_subsetTy hm₂]
    exact card_mult_pos_eq hE hne hcl θ θ' e f _ hm
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact lt_of_mem_subsetTy hm₁ hle₁ h
    · exact lt_of_mem_subsetTy hm₂ hle₂ h
  · rw [length_subsetTy hm₁]
    exact (card_mult_pos_le hE hne θ he).trans (ModAlg2.Idem.card_le he)

end Main

/-- An action of `Γ` on `Λ` is determined by the images of the generators of `Γ`. -/
theorem actOK_unique (J : SmallSubsetInst) {φ φ' : J.Γ →* Equiv.Perm (Fin J.lam)}
    (h : J.ActOK φ) (h' : J.ActOK φ') : φ = φ' := by
  refine MonoidHom.eq_of_eqOn_dense (Subgroup.closure_closure_coe_preimage
    (k := {σ | ∃ l ∈ J.gens, PermRep J.m l σ})) ?_
  rintro g ⟨l, hl, hσ⟩
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
  exact PermRep.unique (h r hr g.1 hσ) (h' r hr g.1 hσ)

end GroupIso.GroupIsoSec.ModAlg2

namespace GroupIso.GroupIsoSec.ModAlg

open Turing.MultiTapeTM GroupIso.CayleyTable ModAlg2

/-- **The multiplicity data** (`group:matching-sums-simple-modules`). For two sums of simple modules, the closure
`𝒮` of the occurring types under `g[S] = [S ∘ β_g⁻¹]`, the action of `Γ` on
`Λ = 𝒮 × {1, …, a}` on the first coordinate, and the subsets `{([S], m_S)}` of the two modules,
are computable in time `p^{O(a)} · poly(InSize)`. A twist of `M` by `g` is isomorphic to `M'`
exactly when `g` maps the first subset onto the second. When the subsets have the same size the
data form a valid `group:small-subset` instance; otherwise no twist of `M` is isomorphic to `M'`
(`group:matching-sums-simple-modules`, "Reject unequal sizes").

Proof: the algorithm `subData` (`TypeClosure.lean`): simple summands as in the socle
computation, isomorphism tests of simple modules by linear equations (`isoTy_iff`), twisting
along the generators of `Γ` by straight-line programs (`twistTy_ok`, `Cited.sims71_membership`),
and multiplicities by counting isomorphic summands. The types number at most `|Q|`
(`card_le_of_pairwise_not_isoSum`, `group:matching-sums-simple-modules`), which bounds the closure. Correctness by
`subData_main`: the multiplicity of each type is intrinsic and Krull–Schmidt holds for sums of
simple modules (`compat_iff_mult`). -/
theorem subsetData_step : ∃ sub : ModuleCompatInst → SubsetData,
    ComputableInPolyTime sub ModuleCompatInst.enc encSubsetData ∧
    ∀ I, I.Valid → Semisimple I →
      ((sub I).2.2.1.length = (sub I).2.2.2.length → (subsetInstOf I (sub I)).Valid) ∧
      ∀ (hQ : IsGroupTable I.base.Q) θ θ' β,
        I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
        I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
        I.base.BetaOK hQ β →
          ((sub I).2.2.1.length ≠ (sub I).2.2.2.length → ∀ σ, σ ∉ Matchable I hQ θ θ' β) ∧
          ∀ φ, (subsetInstOf I (sub I)).ActOK φ →
            ∀ σ, σ ∈ (subsetInstOf I (sub I)).Trans φ ↔ σ ∈ Matchable I hQ θ θ' β := by
  obtain ⟨memb, hmembP, hmemb⟩ := Cited.sims71_membership
  refine ⟨subData memb, subData_polyTime hmembP, fun I hI hss =>
    ⟨fun hlen => ?_, fun hQ θ θ' β hθ hθ' hβ => ?_⟩⟩
  · obtain ⟨θ, hθ⟩ := hI.theta
    obtain ⟨θ', hθ'⟩ := hI.theta'
    obtain ⟨β, hβ⟩ := hI.base.beta
    obtain ⟨φ, hφ, -, -, hnA, hnB, hsub, hle⟩ :=
      subData_main hmemb I hI hss hI.base.table θ θ' β hθ hθ' hβ
    refine ⟨hI.base.perms, by simp [subsetInstOf, subData, lamGensTy], ⟨φ, hφ⟩, ⟨hnA, hnB⟩,
      hsub, hlen, ?_⟩
    show 2 ^ (subData memb I).2.2.1.length ≤ I.budget
    calc 2 ^ (subData memb I).2.2.1.length ≤ 2 ^ I.a := Nat.pow_le_pow_right (by norm_num) hle
      _ ≤ I.base.p ^ I.a := Nat.pow_le_pow_left hI.base.prime.two_le _
      _ ≤ I.budget := hI.budget
  · obtain ⟨φ, hφ, htrans, hlenEq, -⟩ := subData_main hmemb I hI hss hQ θ θ' β hθ hθ' hβ
    refine ⟨fun hne σ hσ => hne (hlenEq σ hσ), fun φ' hφ' σ => ?_⟩
    rw [actOK_unique _ hφ' hφ]
    exact htrans σ

end GroupIso.GroupIsoSec.ModAlg
