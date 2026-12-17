import GroupIso.Deg2.Enc.Reduce

/-!
# From the original encoding to permutation groups: correctness

The semantics of a `QTMTEncInst` and of its permutation form `redInst` correspond under
`eqvE : H ≃* (redInst I).H` (`prelim:matrix-to-permutation`: the faithful permutation action of a matrix group
on its vectors gives the same transporter problem), and answers for `redInst` read back by `outE`
are answers in the original encoding.
-/

namespace GroupIso.F1Deg2

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  GroupIso.W4DMisc Matrix Turing.MultiTapeTM

noncomputable section

/-! ### Reading back elements -/

section Read

variable {I : QTMTEncInst} (hF : I.ef.Valid) (hb : I.ef.p ^ (eA I) ≤ I.base.budget)

include hb in
/-- **The columns read from a permutation of `F_p'^a ⊔ Ω`.** -/
theorem colsE_spec [Fact I.ef.p.Prime] {perm : List ℕ} {X : GL (Fin (eA I)) (ZMod I.ef.p)}
    {π : Equiv.Perm (Fin I.base.m)}
    (h : PermRep (nV I + I.base.m) perm (pairHomK hb I.base.m (X, π))) {j : ℕ} (hj : j < eA I) :
    decVec (decFp I.ef.p) (eA I) ((colsE I perm).getD j []) = X.val *ᵥ Pi.single ⟨j, hj⟩ 1 := by
  set L := vecsE I with hL
  have hunit : unitV (eA I) j ∈ L := by
    rw [hL, mem_allVecs_iffK hb]
    refine ⟨by simp [unitV], fun e he => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    have hp := (Fact.out : I.ef.p.Prime).one_lt
    by_cases hij : i = j
    · exact ⟨1, hp, by simp [hij]⟩
    · exact ⟨0, by omega, by simp [hij]⟩
  set t := @List.idxOf _ instBEqOfDecidableEq (unitV (eA I) j) L with ht
  have htl : t < L.length := @List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ hunit
  have hLt : L[t]'htl = unitV (eA I) j :=
    @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _ htl
  have hvt : vecEquivK hb ⟨t, htl⟩ = Pi.single ⟨j, hj⟩ 1 := by
    rw [vecEquivK_apply]
    simp only [Fin.getElem_fin]
    rw [hLt, decVec_unitV _ _ hj]
  set t' := (vecEquivK hb).symm (X.val *ᵥ Pi.single ⟨j, hj⟩ 1) with ht'
  have hperm : perm.getD t 0 = (t' : ℕ) := by
    have hlt : t < nV I + I.base.m := by show t < L.length + I.base.m; omega
    have h2 := h.2 ⟨t, hlt⟩
    rw [h2, pairHomK_apply]
    have hs : finSumFinEquiv.symm (⟨t, hlt⟩ : Fin (L.length + I.base.m)) =
        Sum.inl ⟨t, htl⟩ := by
      rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_left]; rfl
    rw [hs, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Equiv.permCongr_apply,
      Equiv.symm_symm, glPermK_apply, hvt]
    rfl
  unfold colsE
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  rw [← ht, hperm, List.getD_eq_getElem _ _ t'.2]
  have := vecEquivK_apply hb t'
  rw [ht', Equiv.apply_symm_apply] at this
  rw [this]
  rfl

omit hb in
include hF in
/-- **Reading back a matrix over `F_{q'}`** from expanded columns. -/
theorem readE_spec {cs : List FVec} {c : Fin I.c → Fin I.c → I.ef.K}
    (hc : ∀ j : Fin I.c, decVec (decFp I.ef.p) (I.c * I.ef.deg)
      (cs.getD (j * I.ef.deg) []) = FqLA.flat hF I.c (c j)) :
    decMat I.ef.dec I.c I.c (readE I cs) = Matrix.of fun i j => c j i := by
  ext i j
  have h := congrFun (FqLA.decVec_collapse hF I.c (cs.getD (j * I.ef.deg) [])) i
  rw [hc j, LinearEquiv.symm_apply_apply] at h
  simp only [decMat, readE, Matrix.of_apply]
  rw [FqLA.getD_map_range _ _ _ i.2, FqLA.getD_map_range _ _ _ j.2]
  exact h

omit hb in
theorem finProdE_zero_eq (j : Fin I.c) :
    (finProdFinEquiv (j, (⟨0, hF.deg_pos⟩ : Fin I.ef.deg)) : ℕ) = j * I.ef.deg := by
  simp [finProdFinEquiv_apply_val, mul_comm]

/-- **An element read back in the original encoding.** -/
theorem eltE_rep {l : List ℕ} {g : I.Γ}
    (h : PermRep (nV I + I.base.m) l (phiE hF hb g)) : I.EltRep (eltE I l) g := by
  have : Fact I.ef.p.Prime := ⟨hF.prime⟩
  have h' : PermRep (nV I + I.base.m) l (pairHomK hb I.base.m ((eGL hF I.c) g.1, g.2)) := h
  refine ⟨?_, projL_rep hb h'⟩
  show decMat I.ef.dec I.c I.c (readE I (colsE I l)) = _
  rw [readE_spec hF (c := fun j => (g.1 : Matrix (Fin I.c) (Fin I.c) I.ef.K) *ᵥ Pi.single j 1)]
  · ext i j
    simp
  · intro j
    have hj : j * I.ef.deg < eA I := by
      have := (finProdFinEquiv (j, (⟨0, hF.deg_pos⟩ : Fin I.ef.deg))).2
      rw [finProdE_zero_eq hF j] at this
      exact this
    rw [colsE_spec hb h' hj]
    have h2 : (Pi.single (⟨j * I.ef.deg, hj⟩ : Fin (eA I)) (1 : ZMod I.ef.p) :
        Fin (eA I) → ZMod I.ef.p) =
        Pi.single (finProdFinEquiv (j, (⟨0, hF.deg_pos⟩ : Fin I.ef.deg))) 1 := by
      congr 1
      exact Fin.ext (finProdE_zero_eq hF j).symm
    rw [h2]
    show (eHom hF I.c (g.1 : Matrix _ _ _) *ᵥ _) = _
    rw [eHom_mulVec, flat_symm_single]

end Read

/-! ### The semantics under `eqvE` -/

section Sem

variable {I : QTMTEncInst} {K : Type*} [CommRing K] {dec : FElt → K} {k : ℕ}
  (hv : I.ValidOver dec k) (hb : I.ef.p ^ (eA I) ≤ I.base.budget)

/-- Representations of the group of `redInst`, pulled back to `H`. -/
def pullRep (ρJ : (i : ℕ) → (redInst I).H →* Matrix (Fin ((redInst I).d i))
    (Fin ((redInst I).d i)) K) (i : ℕ) : I.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) K :=
  (ρJ i).comp (eqvE hv hb).toMonoidHom

/-- Representations of `H`, pushed to the group of `redInst`. -/
def pushRep (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) K) (i : ℕ) :
    (redInst I).H →* Matrix (Fin ((redInst I).d i)) (Fin ((redInst I).d i)) K :=
  (ρ i).comp (eqvE hv hb).symm.toMonoidHom

theorem pull_push (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) K) :
    pullRep hv hb (pushRep hv hb ρ) = ρ := by
  funext i
  ext h : 1
  show ρ i ((eqvE hv hb).symm (eqvE hv hb h)) = ρ i h
  rw [MulEquiv.symm_apply_apply]

/-- Cochains pulled back and pushed forward. -/
def pullCh (chJ : (redInst I).H → Fin (redInst I).D → K) : I.H → Fin I.base.D → K :=
  fun h => chJ (eqvE hv hb h)

def pushCh (ch : I.H → Fin I.base.D → K) : (redInst I).H → Fin (redInst I).D → K :=
  fun h => ch ((eqvE hv hb).symm h)

theorem pullCh_pushCh (ch : I.H → Fin I.base.D → K) : pullCh hv hb (pushCh hv hb ch) = ch := by
  funext h
  simp [pullCh, pushCh]

theorem L_eqvE (ρJ : (i : ℕ) → (redInst I).H →* Matrix (Fin ((redInst I).d i))
    (Fin ((redInst I).d i)) K) (h : I.H) :
    (redInst I).L ρJ (eqvE hv hb h) = I.L (pullRep hv hb ρJ) h := rfl

theorem repOK_iff (ρJ : (i : ℕ) → (redInst I).H →* Matrix (Fin ((redInst I).d i))
    (Fin ((redInst I).d i)) K) :
    (redInst I).RepOK dec ρJ ↔ I.RepOK dec (pullRep hv hb ρJ) := by
  constructor
  · intro h i hi j g hg
    have hj : j < (gensE I).length := by rw [gensE_length]; exact hg.1
    show ρJ i (eqvE hv hb ⟨g, I.gen_mem hg⟩) = _
    rw [eqvE_gen hv hb hg hj (gensE_rep hv.ef hb hg hj)]
    exact h i hi j hj _ (gensE_rep hv.ef hb hg hj)
  · intro h i hi j hj σ hσ
    have hj' : j < I.base.gens.length := gensE_length (I := I) ▸ hj
    obtain ⟨g, hg⟩ := exists_gen hv hj'
    have e := eqvE_gen hv hb hg hj hσ
    have := h i hi j g hg
    exact (congrArg (ρJ i) e).symm.trans this

theorem cocycleOK_iff (ρJ : (i : ℕ) → (redInst I).H →* Matrix (Fin ((redInst I).d i))
    (Fin ((redInst I).d i)) K) (chJ : (redInst I).H → Fin (redInst I).D → K) :
    (redInst I).CocycleOK dec ρJ chJ ↔ I.CocycleOK dec (pullRep hv hb ρJ) (pullCh hv hb chJ) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => h1 _, fun g h => ?_, fun j g hg => ?_⟩
    · have := h2 (eqvE hv hb g) (eqvE hv hb h)
      rw [← map_mul] at this
      exact this
    · have hj : j < (gensE I).length := by rw [gensE_length]; exact hg.1
      show chJ (eqvE hv hb ⟨g, I.gen_mem hg⟩) - _ ∈ _
      rw [eqvE_gen hv hb hg hj (gensE_rep hv.ef hb hg hj)]
      exact h3 j hj _ (gensE_rep hv.ef hb hg hj)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => ?_, fun g h => ?_, fun j hj σ hσ => ?_⟩
    · have := h1 ((eqvE hv hb).symm h)
      simp only [pullCh, MulEquiv.apply_symm_apply] at this
      exact this
    · have := h2 ((eqvE hv hb).symm g) ((eqvE hv hb).symm h)
      simp only [pullCh, map_mul, MulEquiv.apply_symm_apply] at this
      rw [← L_eqvE, MulEquiv.apply_symm_apply] at this
      exact this
    · have hj' : j < I.base.gens.length := gensE_length (I := I) ▸ hj
      obtain ⟨g, hg⟩ := exists_gen hv hj'
      have e := eqvE_gen hv hb hg hj hσ
      have := h3 j g hg
      simp only [pullCh] at this
      have e2 : chJ (eqvE hv hb ⟨g, I.gen_mem hg⟩) = chJ ⟨σ, _⟩ := congrArg chJ e
      rw [e2] at this
      exact this

theorem mem_trans_iff (ρJ : (i : ℕ) → (redInst I).H →* Matrix (Fin ((redInst I).d i))
    (Fin ((redInst I).d i)) K) (chJ : (redInst I).H → Fin (redInst I).D → K) (g : I.Γ) :
    g ∈ I.Trans dec (pullRep hv hb ρJ) (pullCh hv hb chJ) ↔
      phiE hv.ef hb g ∈ (redInst I).Trans dec ρJ chJ := by
  constructor
  · rintro ⟨h, rfl, hT⟩
    exact ⟨eqvE hv hb h, rfl, hT⟩
  · rintro ⟨hJ, hJg, hT⟩
    refine ⟨(eqvE hv hb).symm hJ, ?_, ?_⟩
    · apply phiE_injective hv.ef hb
      rw [← eqvE_val hv hb, MulEquiv.apply_symm_apply, hJg]
    · have e1 : hJ = eqvE hv hb ((eqvE hv hb).symm hJ) := (MulEquiv.apply_symm_apply _ _).symm
      rw [e1] at hT
      exact hT

include hv hb in
/-- **Validity passes to `redInst`.** -/
theorem redInst_validOver : (redInst I).ValidOver dec k := by
  refine
    { perms := fun l hl => ?_
      reps_len := by rw [gensE_length]; exact hv.reps_len
      reps_wf := hv.reps_wf
      rep := ?_
      factors := hv.factors
      degree := hv.degree
      vecs_wf := hv.vecs_wf
      P_le_N := hv.P_le_N
      invariant := fun ρJ hρJ hJ => ?_
      cocycle := fun ρJ hρJ => ?_
      x_mem := hv.x_mem
      y_mem := hv.y_mem
      budget := hv.budget }
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have hj' : j < I.base.gens.length := gensE_length (I := I) ▸ hj
    obtain ⟨g, hg⟩ := exists_gen hv hj'
    exact ⟨_, gensE_rep hv.ef hb hg hj⟩
  · obtain ⟨ρ, hρ⟩ := hv.rep
    refine ⟨pushRep hv hb ρ, (repOK_iff hv hb _).2 ?_⟩
    rw [pull_push]; exact hρ
  · have := hv.invariant (pullRep hv hb ρJ) ((repOK_iff hv hb ρJ).1 hρJ) ((eqvE hv hb).symm hJ)
    rw [← L_eqvE, MulEquiv.apply_symm_apply] at this
    exact this
  · obtain ⟨ch, hch⟩ := hv.cocycle (pullRep hv hb ρJ) ((repOK_iff hv hb ρJ).1 hρJ)
    refine ⟨pushCh hv hb ch, (cocycleOK_iff hv hb ρJ _).2 ?_⟩
    rw [pullCh_pushCh]; exact hch

theorem forall₂_and_mem {α β : Type*} {R : α → β → Prop} {P : β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ b ∈ l₂, P b) →
      List.Forall₂ (fun a b => R a b ∧ P b) l₁ l₂
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hP =>
    .cons ⟨h, hP _ (List.mem_cons_self ..)⟩
      (forall₂_and_mem t fun b hb => hP b (List.mem_cons_of_mem _ hb))

include hv hb in
/-- **Answers for `redInst`, read back, are answers in the original encoding.** -/
theorem specOver_of_red {out : TransOut} (h : (redInst I).SpecOver dec out) :
    I.SpecOver dec (outE I out) := by
  intro ρ hρ ch hch
  have hρJ : (redInst I).RepOK dec (pushRep hv hb ρ) := by
    rw [repOK_iff hv hb, pull_push]; exact hρ
  have hchJ : (redInst I).CocycleOK dec (pushRep hv hb ρ) (pushCh hv hb ch) := by
    rw [cocycleOK_iff hv hb, pull_push, pullCh_pushCh]; exact hch
  have hs := h _ hρJ _ hchJ
  have htr : ∀ g, g ∈ I.Trans dec ρ ch ↔
      phiE hv.ef hb g ∈ (redInst I).Trans dec (pushRep hv hb ρ) (pushCh hv hb ch) := by
    intro g
    rw [← mem_trans_iff hv hb, pull_push, pullCh_pushCh]
  set Φ := phiE hv.ef hb with hΦ
  have hinj : Function.Injective Φ := phiE_injective hv.ef hb
  have hH : ∀ g, Φ g ∈ (redInst I).H ↔ g ∈ I.H := by
    intro g
    rw [redH hv hb, Subgroup.mem_map]
    exact ⟨fun ⟨g', hg', he⟩ => hinj he ▸ hg', fun hg => ⟨g, hg, rfl⟩⟩
  have hrange : ∀ σ ∈ (redInst I).H, ∃ g ∈ I.H, Φ g = σ := by
    intro σ hσ
    rw [redH hv hb, Subgroup.mem_map] at hσ
    exact hσ
  set ψ := Function.invFun Φ with hψ
  have hψΦ : ∀ σ ∈ (redInst I).H, Φ (ψ σ) = σ ∧ ψ σ ∈ I.H := by
    intro σ hσ
    obtain ⟨g, hg, rfl⟩ := hrange σ hσ
    rw [hψ, Function.leftInverse_invFun hinj g]
    exact ⟨rfl, hg⟩
  rcases out with _ | ⟨w, gs⟩
  · intro g hg hT
    exact hs (Φ g) ((hH g).2 hg) ((htr g).1 hT)
  · obtain ⟨w', hw, hwH, hwT, gs', hgs, hgsH, hcl⟩ := hs
    obtain ⟨hw1, hw2⟩ := hψΦ w' hwH
    refine ⟨ψ w', eltE_rep hv.ef hb (hw1.symm ▸ hw), hw2, (htr _).2 (hw1.symm ▸ hwT),
      gs'.map ψ, ?_, ?_, fun g => ?_⟩
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine (forall₂_and_mem hgs hgsH).imp fun a b hab => ?_
      have := (hψΦ b hab.2).1
      exact eltE_rep hv.ef hb (this.symm ▸ hab.1)
    · intro g hg
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hg
      exact (hψΦ σ (hgsH σ hσ)).2
    · have hcl' : (Subgroup.closure {x | x ∈ gs'.map ψ}).map Φ = Subgroup.closure {x | x ∈ gs'} := by
        rw [MonoidHom.map_closure]
        congr 1
        ext σ
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hx
          rw [(hψΦ τ (hgsH τ hτ)).1]
          exact hτ
        · intro hσ
          exact ⟨ψ σ, List.mem_map_of_mem hσ, (hψΦ σ (hgsH σ hσ)).1⟩
      have key : g ∈ Subgroup.closure {x | x ∈ gs'.map ψ} ↔ Φ g ∈ Subgroup.closure {x | x ∈ gs'} := by
        rw [← hcl', Subgroup.mem_map]
        exact ⟨fun hg => ⟨g, hg, rfl⟩, fun ⟨g', hg', he⟩ => hinj he ▸ hg'⟩
      rw [key, hcl (Φ g), hH, htr, map_mul, hw1]

end Sem

end

end GroupIso.F1Deg2
