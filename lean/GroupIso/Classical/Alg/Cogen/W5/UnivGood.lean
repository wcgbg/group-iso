import GroupIso.Classical.Alg.Cogen.W5.UnivScal

/-!
# The odd-characteristic cogenerator: the denominator of the universal model is good

Helpers for `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`, `family:odd-target-models`), namespace
`GroupIso.Classical.W5Cogen`. Every listed denominator vector of `I` lies in the numerator, is
fixed by `D`, and is carried by `v ↦ unflat (toModel v)` to scalar matrices in the first copies
(`univPI_le_good`); its image is the relation subspace of the model (`univ_hPR`).
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.MatrixGroup.Alg GroupIso.W4Cogen GroupIso.MatrixGroup

variable (I : ReprRedInst) [Fact I.p.Prime] (hI : I.Valid)

include hI in
theorem univ_hchar (j : Fin (univM I).s) : ((univM I).S j).field.p = I.p :=
  (univ_basic I hI j).char

include hI in
theorem univ_hkind (j : Fin (univM I).s) : ((univM I).S j).kind = 0 := (univ_basic I hI j).kind

/-- The matrix `toModel` of the universal model. -/
abbrev univTm : FMat := toModelL I.p I.dims (shapeT I.shape) (fieldData I)

/-- The denominator of `I`. -/
abbrev univPI : AddSubgroup (Fin (shapeDim I.d (extZ I)) → ZMod I.p) :=
  (spanVecs (decFp I.p) (shapeDim I.d (extZ I))
    (denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget)).toAddSubgroup

section Inst

variable [∀ j, Fact ((univM I).S j).field.p.Prime] [∀ j, Fact (Irreducible ((univM I).S j).field.toPoly)]

/-- The coordinate map of the universal model. -/
noncomputable abbrev fU : (Fin (shapeDim I.d (extZ I)) → ZMod I.p) →+ (univM I).Amb :=
  fModel I (extZ I) (univM I) (univTm I) (univ_hchar I hI)

theorem fU_apply (x : Fin (shapeDim I.d (extZ I)) → ZMod I.p) (j : Fin (univM I).s) :
    fU I hI x j = psiS I ((univM I).S j) _ (univTb I j) (blkV (extZ I) j (extZ_idx I j) x) :=
  univ_hT I hI x j

omit [∀ j, Fact ((univM I).S j).field.p.Prime]
    [∀ j, Fact (Irreducible ((univM I).S j).field.toPoly)] in
theorem psiS_zero (S : SumPres) (n : ℕ) (T : FMat) : psiS I S n T 0 = 0 := by
  rw [psiS, Matrix.mulVec_zero, SumPres.unflat_zero']

theorem scalar_mem_scalarSub {L : Type*} [CommRing L] (n : ℕ) (c : L) :
    c • (1 : Matrix (Fin n) (Fin n) L) ∈ scalarSub (L := L) n n := by
  simp only [scalarSub]
  refine ⟨c, ?_⟩
  ext x y
  simp [scalarRectHom, scalarRect, Matrix.one_apply, Fin.ext_iff]

/-- The block map of a placed matrix with a scalar matrix over `L_i`. -/
theorem placedX_scalar {m : ℕ} (hm : m < 2 * I.t) {i : ℕ} (hi : m % I.t = i) (hit : i < I.t)
    (X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) (c : (coordField I.p (iPoly I i)).K)
    (hX : ∀ [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)],
      (coordOK I hI hit).linMat X = c • 1) (j : Fin (univM I).s) :
    fU I hI (placedX I hm i X) j ∈
      (scalarSub (L := ((univM I).S j).L) ((univM I).S j).a ((univM I).S j).b).prod ⊥ := by
  rw [fU_apply]
  by_cases hjj : j = jm I hm
  · subst hjj
    simp only [placedX]
    rw [blkV_placeV_self]
    have hS : (univM I).S (jm I hm) = ⟨coordField I.p (iPoly I i), iN I i, iN I i, some (i, false),
        iE I i, some (i, true), iE' I i, 0, []⟩ := by
      rw [univS_chain I _ hm rfl, hi, chainSumL_eq I hit]
    have hT : univTb I (jm I hm) = chainBlk I i := by
      rw [univTb_chain I _ hm rfl, hi, chainTL_eq I hit]
    have hn : compDim I.d (univComp I (jm I hm)) = I.d i * I.d i := by rw [compDim_jm, hi]
    have key : ∀ S : SumPres, S = ⟨coordField I.p (iPoly I i), iN I i, iN I i, some (i, false),
        iE I i, some (i, true), iE' I i, 0, []⟩ → ∀ [Fact (Irreducible S.field.toPoly)]
        (T : FMat), T = chainBlk I i → ∀ (n : ℕ), n = I.d i * I.d i →
        ∀ u : Fin n → ZMod I.p, unvecM I (I.d i) u = X →
          psiS I S n T u ∈ (scalarSub (L := S.L) S.a S.b).prod ⊥ := by
      rintro S rfl hirr T rfl n hn u hu
      have : Fact (Irreducible (coordField I.p (iPoly I i)).toPoly) := hirr
      rw [psiS_chain I hI hit n hn, hu, hX]
      exact AddSubgroup.mem_prod.2 ⟨scalar_mem_scalarSub _ _, AddSubgroup.zero_mem _⟩
    exact key _ hS _ hT _ hn _ (unvecM_vecU I _ _ hn.ge X)
  · have hne : (j : ℕ) ≠ (jm I hm : ℕ) := fun h => hjj (Fin.ext h)
    simp only [placedX]
    rw [blkV_placeV_ne _ _ _ hne, psiS_zero]
    exact zero_mem _

/-- The good vectors: in the numerator, fixed by `D`, with scalar images, and zero on `M`. -/
def goodSub : AddSubgroup (Fin (shapeDim I.d (extZ I)) → ZMod I.p) where
  carrier := {x | x ∈ univNI I ∧ (∀ g : I.grp, ((rhoN I _ rfl g : GL _ _) :
      Matrix (Fin (shapeDim I.d (extZ I))) (Fin (shapeDim I.d (extZ I))) (ZMod I.p)) *ᵥ x = x) ∧
    (∀ j, fU I hI x j ∈ (scalarSub (L := ((univM I).S j).L) ((univM I).S j).a
      ((univM I).S j).b).prod ⊥) ∧ ∀ k : Fin (shapeDim I.d (extZ I)), (k : ℕ) < I.D → x k = 0}
  zero_mem' := ⟨zero_mem _, fun g => Matrix.mulVec_zero _, fun j => by rw [map_zero]; exact zero_mem _,
    fun k _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3, hx4⟩ ⟨hy1, hy2, hy3, hy4⟩
    refine ⟨add_mem hx1 hy1, fun g => by rw [Matrix.mulVec_add, hx2, hy2], fun j => ?_,
      fun k hk => by rw [Pi.add_apply, hx4 k hk, hy4 k hk, add_zero]⟩
    rw [map_add]; exact add_mem (hx3 j) (hy3 j)
  neg_mem' := by
    rintro x ⟨hx1, hx2, hx3, hx4⟩
    refine ⟨neg_mem hx1, fun g => by rw [Matrix.mulVec_neg, hx2], fun j => ?_,
      fun k hk => by rw [Pi.neg_apply, hx4 k hk, neg_zero]⟩
    rw [map_neg]; exact neg_mem (hx3 j)

omit [Fact I.p.Prime] [∀ j, Fact ((univM I).S j).field.p.Prime]
    [∀ j, Fact (Irreducible ((univM I).S j).field.toPoly)] in
theorem compOff_extZ_shape : compOff I.d (extZ I) I.shape.length = I.D := by
  simp [compOff, extZ, ReprRedInst.D, shapeDim]

omit [∀ j, Fact ((univM I).S j).field.p.Prime]
    [∀ j, Fact (Irreducible ((univM I).S j).field.toPoly)] in
theorem placedX_zero_M {m : ℕ} (hm : m < 2 * I.t) (i : ℕ)
    (X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) (k : Fin (shapeDim I.d (extZ I)))
    (hk : (k : ℕ) < I.D) : placedX I hm i X k = 0 := by
  have h1 : I.D ≤ compOff I.d (extZ I) (jm I hm) := by
    rw [← compOff_extZ_shape I]; exact compOff_mono _ (by simp [jm])
  simp only [placedX, placeV]
  rw [ite_eq_right (by omega)]

theorem placedX_good {m : ℕ} (hm : m < 2 * I.t) {i : ℕ} (hi : m % I.t = i) (hit : i < I.t)
    (X : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    (hXθ : decMat (decFp I.p) _ _ (iθ I i) * X = X * decMat (decFp I.p) _ _ (iθ I i))
    (hXG : ∀ g : I.grp, ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) * X =
      X * ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)))
    (c : (coordField I.p (iPoly I i)).K)
    (hX : ∀ [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)],
      (coordOK I hI hit).linMat X = c • 1) :
    placedX I hm i X ∈ goodSub I hI :=
  ⟨placedX_mem I hI hm hi X hXθ, placedX_fixed I hm hi X hXG, placedX_scalar I hI hm hi hit X c hX,
    placedX_zero_M I hm i X⟩

include hI in
omit [∀ j, Fact ((univM I).S j).field.p.Prime]
    [∀ j, Fact (Irreducible ((univM I).S j).field.toPoly)] in
theorem theta_commute {i : ℕ} (hit : i < I.t) (g : I.grp) :
    Commute ((I.natGL i g : GL _ _) : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
      (decMat (decFp I.p) (I.d i) (I.d i) (iθ I i)) := theta_comm I hI hit g

include hI in
omit [Fact I.p.Prime] [∀ j, Fact ((univM I).S j).field.p.Prime]
    [∀ j, Fact (Irreducible ((univM I).S j).field.toPoly)] in
/-- A listed denominator vector placed in the chain component `m`. -/
theorem decVec_placed {m : ℕ} (hm : m < 2 * I.t) (w : FVec)
    (hw : w.length = I.d (m % I.t) * I.d (m % I.t)) :
    decVec (decFp I.p) (shapeDim I.d (extZ I))
      (placeL (colOffL I.dims (extShape I.dims.length (shapeT I.shape))
        ((shapeT I.shape).length + m)) w) =
      placeV (extZ I) (jm I hm) (extZ_idx I _) (fun c => decFp I.p (w.getD c [])) := by
  have hl : (shapeT I.shape).length = I.shape.length := by simp [shapeT]
  rw [hl, extShape_eq, colOffL_eq I hI]
  exact placeL_decVec I (extZ_idx I (jm I hm)) w (by rw [hw, ← compDim_jm I hm])

theorem den_good {v : FVec} (hv : v ∈ denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget) :
    decVec (decFp I.p) (shapeDim I.d (extZ I)) v ∈ goodSub I hI := by
  simp only [denVecsL, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hv
  rcases hv with (⟨m, hm, hv⟩ | ⟨i, hi, hv⟩) | ⟨i, hi, rfl⟩
  · -- `θ_m^s` in the chain component `m`
    simp only [den1L, powVecsL, List.mem_map, List.mem_range, Bool.false_eq_true, ite_false] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    have hm' : m < I.t := hm
    have hm2 : m < 2 * I.t := by omega
    have hmod : m % I.t = m := Nat.mod_eq_of_lt hm'
    have hlen : (vecPowL I.p (I.d m) (thetaL I.p I.dims I.gens I.budget m) s).length =
        I.d (m % I.t) * I.d (m % I.t) := by rw [hmod]; simp [vecPowL]
    rw [decVec_placed I hI hm2 _ hlen]
    have e : placeV (extZ I) (jm I hm2) (extZ_idx I _)
        (fun c => decFp I.p ((vecPowL I.p (I.d m) (thetaL I.p I.dims I.gens I.budget m) s).getD c [])) =
        placedX I hm2 m (decMat (decFp I.p) (I.d m) (I.d m) (iθ I m) ^ s) := by
      simp only [placedX]
      congr 1
      exact decode_vecPowL I _ _ (by rw [compDim_jm, hmod]) _ s
    rw [e]
    refine placedX_good I hI hm2 hmod hm' _ ((Commute.self_pow _ s).eq)
      (fun g => ((theta_commute I hI hm' g).pow_right s).eq) _ (linMat_pow I hI hm' s)
  · -- `θ_i^s - (θ_i^s)_{00} I` in the chain component `t + i`
    simp only [den2L, powVecsL, List.mem_map, List.mem_range, ite_true] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    have hi' : i < I.t := hi
    have hm2 : I.t + i < 2 * I.t := by omega
    have hmod : (I.t + i) % I.t = i := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi']
    have hd : 0 < I.d i := by change 0 < I.dims.getD i 0; omega
    have hlen : (vecPowCL I.p (I.d i) (thetaL I.p I.dims I.gens I.budget i) s).length =
        I.d ((I.t + i) % I.t) * I.d ((I.t + i) % I.t) := by rw [hmod]; simp [vecPowCL]
    have := decVec_placed I hI hm2 _ hlen
    rw [show (shapeT I.shape).length + (I.t + i) = (shapeT I.shape).length + I.dims.length + i by
      simp [ReprRedInst.t]; omega] at this
    rw [this]
    have e : placeV (extZ I) (jm I hm2) (extZ_idx I _)
        (fun c => decFp I.p ((vecPowCL I.p (I.d i) (thetaL I.p I.dims I.gens I.budget i) s).getD
          c [])) = placedX I hm2 i (decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ s -
            (decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ s) ⟨0, hd⟩ ⟨0, hd⟩ •
              (1 : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))) := by
      simp only [placedX]
      congr 1
      exact decode_vecPowCL I _ _ (by rw [compDim_jm, hmod]) _ s hd
    rw [e]
    have hc : ∀ {M A : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)} (c : ZMod I.p),
        Commute M A → Commute M (A - c • 1) :=
      fun c h => h.sub_right ((Commute.one_right _).smul_right c)
    refine placedX_good I hI hm2 hmod hi' _ (hc _ (Commute.self_pow _ s)).eq
      (fun g => (hc _ ((theta_commute I hI hi' g).pow_right s)).eq)
      (AdjoinRoot.root (coordField I.p (iPoly I i)).toPoly ^ s -
        algebraMap (ZMod I.p) _ ((decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ s) ⟨0, hd⟩ ⟨0, hd⟩))
      ?_
    intro _
    rw [linMat_sub I hI hi', linMat_pow I hI hi' s, linMat_smul_one I hI hi', sub_smul]
  · -- `I` in the chain component `t + i + 1` and `-I` in the chain component `t`
    have hi' : i + 1 < I.t := by change i < I.dims.length - 1 at hi; change _ < I.dims.length; omega
    have ht0 : 0 < I.t := by omega
    have hm1 : I.t + (i + 1) < 2 * I.t := by omega
    have hm0 : I.t + 0 < 2 * I.t := by omega
    have hmod1 : (I.t + (i + 1)) % I.t = i + 1 := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi']
    have hmod0 : (I.t + 0) % I.t = 0 := by simp
    have hlen1 : (vecScalL (I.dims.getD (i + 1) 0) 1).length =
        I.d ((I.t + (i + 1)) % I.t) * I.d ((I.t + (i + 1)) % I.t) := by rw [hmod1]; simp [vecScalL]
    have hlen0 : (vecScalL (I.dims.getD 0 0) (I.p - 1)).length =
        I.d ((I.t + 0) % I.t) * I.d ((I.t + 0) % I.t) := by rw [hmod0]; simp [vecScalL]
    have h1 := decVec_placed I hI hm1 _ hlen1
    have h0 := decVec_placed I hI hm0 _ hlen0
    rw [show (shapeT I.shape).length + (I.t + (i + 1)) =
      (shapeT I.shape).length + I.dims.length + (i + 1) by simp [ReprRedInst.t]; omega] at h1
    rw [show (shapeT I.shape).length + (I.t + 0) =
      (shapeT I.shape).length + I.dims.length by simp [ReprRedInst.t]] at h0
    simp only [den3L]
    rw [dimIL_eq I hI, decVec_addVL, h1, h0]
    have e1 : placeV (extZ I) (jm I hm1) (extZ_idx I _)
        (fun c => decFp I.p ((vecScalL (I.dims.getD (i + 1) 0) 1).getD c []))
        = placedX I hm1 (i + 1) (((1 : ℕ) : ZMod I.p) • 1) := by
      simp only [placedX]
      congr 1
      exact decode_vecScalL I _ _ (by rw [compDim_jm, hmod1]) 1
    have e0 : placeV (extZ I) (jm I hm0) (extZ_idx I _)
        (fun c => decFp I.p ((vecScalL (I.dims.getD 0 0) (I.p - 1)).getD c []))
        = placedX I hm0 0 (((I.p - 1 : ℕ) : ZMod I.p) • 1) := by
      simp only [placedX]
      congr 1
      exact decode_vecScalL I _ _ (by rw [compDim_jm, hmod0]) (I.p - 1)
    rw [e1, e0]
    refine add_mem (placedX_good I hI hm1 hmod1 hi' _ (by simp) (fun g => by simp) _
      (linMat_smul_one I hI hi' _)) (placedX_good I hI hm0 hmod0 ht0 _ (by simp)
      (fun g => by simp) _ (linMat_smul_one I hI ht0 _))

theorem univPI_le_good : univPI I ≤ goodSub I hI := by
  refine span_le_addSubgroup _ _ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact den_good I hI hv

end Inst

end GroupIso.Classical.W5Cogen
