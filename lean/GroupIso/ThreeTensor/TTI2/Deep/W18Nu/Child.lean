import GroupIso.ThreeTensor.TTI2.Deep.W18Nu.Occ

/-!
# The restricted comparisons of a family of candidate cosets

For the bound on the measure `ν` at a restricted comparison (`(tensor:restricted-call)`, `tensor:the-tensor-reductions`): the comparison `W11DeepT.qT g gs u` in the coset `u ⟨gs⟩` has the arguments of `g`
and the restricted actions.

* `qT_rep_entry`: the representations of `qT g gs u` on its three arguments are those of `g`
  restricted to `⟨gs⟩` (entrywise, the dimensions being equal, `W11DeepT.qT_d`).

Not a numbered environment.
-/

namespace GroupIso.W18Nu

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf genGroup_le)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.GroupIsoSec.CohomAlg (mv mv_fin)
open GroupIso.Deg2.Alg3 (compF mv_compF)
open GroupIso.W11DeepT (qT CoverOK hinvI triI)

variable {R : TRoot}

/-- **The representations of a restricted comparison are the restrictions** (entrywise). -/
theorem qT_rep_entry {g : CallSt} (hg : TInv R g) {us gs : List (List ℕ)}
    (hc : CoverOK R g us gs) {u : List ℕ} (hu : u ∈ us) [Fact (pOf g).Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ)
    {ρc : (i : ℕ) → (qT g gs u).1.H →* Matrix (Fin ((qT g gs u).1.d i))
      (Fin ((qT g gs u).1.d i)) (ZMod (pOf g))}
    (hρc : (qT g gs u).1.RepOK (decFp (pOf g)) ρc) {k : ℕ} (hk : k < 3)
    (h : (qT g gs u).1.H) (a b : ℕ) :
    mv (ρc k h) a b = mv (ρ k ⟨h.1, genGroup_le hc.gsH h.2⟩) a b := by
  obtain ⟨u', hu', huH⟩ := hc.reps u hu
  have hv := hg.ok.1.2.2
  have hfield : g.1.field = FieldPres.prime (pOf g) := hg.ok.1.2.1
  have hF := GroupIso.W5Deep.fibIn_rCall hg hu' huH hc.perms hc.gsH
  have hρJ := GroupIso.Deg2.Alg2.resRep_ok hv hfield GroupIso.W4Deep.membA_spec hF hρ
  have hr := GroupIso.W5Deep.tinv_rCall hg hu' huH hc.perms hc.gsH hc.len
  have hJ := GroupIso.W4Deep.parOK_of_tinv hr
  let J : QTMTInst := GroupIso.Deg2.Alg2.fibInst GroupIso.W4Deep.membA g.1 g.1.N u gs
  have hbox : J.d 0 + 0 ≤ J.d 0 := le_rfl
  have hmode : 0 + J.d 0 = J.d 0 := zero_add _
  let ρJ := GroupIso.Deg2.Alg2.resRep (GroupIso.Deg2.Alg2.fibInst_H_le (memb := GroupIso.W4Deep.membA) hF) ρ
  have hrep := GroupIso.W4Deep.repOK_rhoC (p := pOf g) (J := J) (k := 0) (off := 0)
    (mk := J.d 0) (B := GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))
    (Bi := GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0)) rfl hJ.valid.reps_len hJ.mods
    (by norm_num) hbox (GroupIso.W4Deep.mode_top hmode) (hinvI _) (triI J ρJ) hρJ
  have key : ∀ h' : J.H, mv (GroupIso.W4Deep.rhoC (by norm_num : (0 : ℕ) < 3) hbox
      (GroupIso.W4Deep.mode_top hmode) (hinvI _) ρJ (triI J ρJ) k h') a b =
      mv (ρ k ⟨h'.1, GroupIso.Deg2.Alg2.fibInst_H_le (memb := GroupIso.W4Deep.membA) hF h'.2⟩) a b := by
    intro h'
    erw [GroupIso.W4Deep.rhoC_lt _ _ _ _ _ _ hk]
    have hd : (GroupIso.W4Deep.childInst J 0 0 (J.d 0) (GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))
        (GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))).d k = g.1.d k := by
      rw [GroupIso.W4Deep.childInst_d _ _ _ _ _ _ hk]
      unfold GroupIso.W4Deep.cdim
      split_ifs with h0
      · subst h0; rfl
      · rfl
    by_cases hab : a < (GroupIso.W4Deep.childInst J 0 0 (J.d 0)
        (GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))
        (GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))).d k ∧ b < (GroupIso.W4Deep.childInst J 0 0
        (J.d 0) (GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))
        (GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))).d k
    · rw [mv_compF _ _ hab.1 hab.2]
      have hco : GroupIso.W4Deep.coff 0 0 k = 0 := by simp [GroupIso.W4Deep.coff]
      simp only [hco, add_zero]
      rcases eq_or_ne k 0 with rfl | hk0
      · erw [GroupIso.W4Deep.rho1_k]
        simp only [GroupIso.GroupIsoSec.ModAlg.idMatL_dec, one_mul, mul_one]
        rfl
      · erw [GroupIso.W4Deep.rho1_ne _ _ hk0]
        rfl
    · have h1 : ¬ (a < g.1.d k ∧ b < g.1.d k) := by rwa [hd] at hab
      simp only [mv]
      rw [dite_eq_right hab, dite_eq_right h1]
  have e := GroupIso.Deg2.Alg.rep_unique hρc hrep
  subst e
  exact key h

/-- `mv` of a transpose. -/
theorem mv_transpose {K : Type*} [Zero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i j : ℕ) :
    mv Aᵀ i j = mv A j i := by
  unfold mv
  by_cases h : i < n ∧ j < n
  · rw [dite_eq_left h, dite_eq_left ⟨h.2, h.1⟩]; rfl
  · rw [dite_eq_right h, dite_eq_right fun h' => h ⟨h'.2, h'.1⟩]

/-- **Matrices with the same entries act alike after the identification of the coordinates.** -/
theorem mulVec_cast {K : Type*} [CommRing K] {n m : ℕ} (hnm : n = m)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin m) K)
    (hAB : ∀ i j : ℕ, mv A i j = mv B i j) (v : Fin n → K) :
    LinearEquiv.funCongrLeft K K (finCongr hnm.symm) (A *ᵥ v) =
      B *ᵥ LinearEquiv.funCongrLeft K K (finCongr hnm.symm) v := by
  subst hnm
  have : A = B := by
    ext i j
    simpa using hAB i j
  subst this
  ext t
  simp

/-- The identification of the coordinates of the occurrence `a` of `qT g gs u` with those of
`g`. -/
noncomputable def cE {g : CallSt} {gs : List (List ℕ)} {u : List ℕ} (a : Fin 6) :
    (Fin ((qT g gs u).1.d (GroupIso.W14Run.occIdx a)) → ZMod (pOf g)) ≃ₗ[ZMod (pOf g)]
      (Fin (g.1.d (GroupIso.W14Run.occIdx a)) → ZMod (pOf g)) :=
  LinearEquiv.funCongrLeft _ _
    (finCongr (GroupIso.W11DeepT.qT_d u (GroupIso.W17Nu.occIdx_lt a)).symm)

/-- **The occurrences of a restricted comparison are those of the call, restricted.** -/
theorem occ_cast {g : CallSt} (hg : TInv R g) {us gs : List (List ℕ)}
    (hc : CoverOK R g us gs) {u : List ℕ} (hu : u ∈ us) [Fact (pOf g).Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ)
    {ρc : (i : ℕ) → (qT g gs u).1.H →* Matrix (Fin ((qT g gs u).1.d i))
      (Fin ((qT g gs u).1.d i)) (ZMod (pOf g))}
    (hρc : (qT g gs u).1.RepOK (decFp (pOf g)) ρc) (a : Fin 6) (h : (qT g gs u).1.H)
    (v : Fin ((qT g gs u).1.d (GroupIso.W14Run.occIdx a)) → ZMod (pOf g)) :
    cE a (GroupIso.W14Run.occMat (qT g gs u) ρc a h *ᵥ v) =
      GroupIso.W14Run.occMat g ρ a ⟨h.1, genGroup_le hc.gsH h.2⟩ *ᵥ cE a v := by
  have hk := GroupIso.W17Nu.occIdx_lt a
  unfold cE GroupIso.W14Run.occMat
  by_cases ha : a.val < 3
  · rw [ite_eq_left ha, ite_eq_left ha]
    exact mulVec_cast (GroupIso.W11DeepT.qT_d u hk) _ _ (qT_rep_entry hg hc hu hρ hρc hk h) v
  · rw [ite_eq_right ha, ite_eq_right ha]
    refine mulVec_cast (GroupIso.W11DeepT.qT_d u hk) _ _ (fun i j => ?_) v
    refine (mv_transpose _ i j).trans ?_
    refine (qT_rep_entry hg hc hu hρ hρc hk h⁻¹ j i).trans ?_
    exact (mv_transpose _ i j).symm

end GroupIso.W18Nu
