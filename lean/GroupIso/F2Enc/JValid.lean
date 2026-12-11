import GroupIso.F2Enc.KerGens

/-!
# The instance for the visible image is valid

`prelim:translations-from-linear-kernel` (`transport:translation-kernel`: "The affine action on `W/E` factors through
`J`"). For a valid instance `I` over `F_p`, the instance `Jinst` (the group `J = λ(H) ≤ Sym(X)`,
the same tensor data, the denominator `W' = P + E`) is a valid permutation-group instance
(`jinst_validFp`): the representations and the translations factor through `λ` modulo `W'`
(`rhoJ`, `chJ`), and `W'` is invariant (`L_mem_Wp`).

* `liftJ`: a preimage in `H` of an element of `J`;
* `rhoJ_unique`: every family of representations of `J` with the listed values is `ρ ∘ liftJ`;
* `ch_sub_mem_Wp`: elements with the same image in `J` have translations congruent modulo `W'`.
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  GroupIso.W4DMisc GroupIso.F1Deg2 GroupIso.Deg2.R4b

variable {S : GrpEncScheme} {I : QTMTSymInst S}
  {memb : PermGrp × List ℕ → Option SLP} {pres : QuotGrp → ElemsOut × List QuotGrp.Word}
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
  (hb2 : I.enc.ef.p ^ eA (Iaux I) ≤ (Iaux I).base.budget)

local notation "Λ" => lam π ρ hb1 hv.ef hb2

include hπ hρ hch in
theorem jinst_H_range : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range :=
  jGroup_eq_range hb1 hv.ef hb2 hv hπ hρ hch

theorem mem_range_of (hR : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range)
    (j : (Jinst memb pres I).H) : ∃ h, lam π ρ hb1 hv.ef hb2 h = j.1 :=
  (SetLike.ext_iff.1 hR j.1).1 j.2

/-- A preimage in `H` of an element of `J`. -/
noncomputable def liftJ (hR : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range)
    (j : (Jinst memb pres I).H) : I.H :=
  Classical.choose (mem_range_of hv hb1 hb2 hR j)

theorem liftJ_spec (hR : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range)
    (j : (Jinst memb pres I).H) : Λ (liftJ hv hb1 hb2 hR j) = j.1 :=
  Classical.choose_spec (mem_range_of hv hb1 hb2 hR j)

theorem lam_mem (hR : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range) (h : I.H) :
    Λ h ∈ (Jinst memb pres I).H :=
  (SetLike.ext_iff.1 hR _).2 ⟨h, rfl⟩

/-- `λ` as a homomorphism onto `J`. -/
noncomputable def lamJ (hR : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range) :
    I.H →* (Jinst memb pres I).H :=
  (lam π ρ hb1 hv.ef hb2).codRestrict _ (lam_mem hv hb1 hb2 hR)

/-- **The representations of `J`**: `ρ ∘ liftJ`. -/
noncomputable def rhoJ (hR : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range) (i : ℕ) :
    (Jinst memb pres I).H →* Matrix (Fin ((Jinst memb pres I).d i)) (Fin ((Jinst memb pres I).d i))
      (ZMod I.B.field.p) where
  toFun j := ρ i (liftJ hv hb1 hb2 hR j)
  map_one' := by
    rw [rho_eq_of_lam hv hb1 hb2 (h' := 1) (by rw [liftJ_spec, map_one]; rfl), map_one]
    rfl
  map_mul' j j' :=
    (rho_eq_of_lam hv hb1 hb2 (by rw [liftJ_spec, map_mul, liftJ_spec, liftJ_spec]; rfl) i).trans
      (map_mul (ρ i) _ _)

/-- **The translations on `J`**: `ĉ ∘ liftJ`. -/
noncomputable def chJ (hR : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range)
    (j : (Jinst memb pres I).H) : Fin I.B.D → ZMod I.B.field.p := ch (liftJ hv hb1 hb2 hR j)

/-- The basis of the additive kernel is correct (`basis_spec`). -/
def BasisOK (hv : I.ValidOver (decFp I.B.field.p) k)
    (hb1 : I.B.field.p ^ dimSum I.B.dims ≤ I.B.budget)
    (hb2 : I.enc.ef.p ^ eA (Iaux I) ≤ (Iaux I).base.budget) : Prop :=
  (∀ x ∈ basis memb pres I, ∃ h, CRel ρ ch x h ∧ h ∈ (lam π ρ hb1 hv.ef hb2).ker) ∧
    ∀ s : I.H, lam π ρ hb1 hv.ef hb2 s = 1 → s ∈ Subgroup.closure (imgS ρ ch (basis memb pres I))

theorem imgS_sub_ker (hB : BasisOK (memb := memb) (pres := pres) (π := π) (ρ := ρ) (ch := ch)
    hv hb1 hb2) : imgS ρ ch (basis memb pres I) ⊆ (lam π ρ hb1 hv.ef hb2).ker := by
  rintro h ⟨x, hx, hxh⟩
  obtain ⟨h', hxh', hh'⟩ := hB.1 x hx
  rw [show h = h' from Subtype.ext (hxh.1.symm.trans hxh'.1)]
  exact hh'

include hch in
/-- The translations of `K` lie in `W'`. -/
theorem chK_mem' (hB : BasisOK (memb := memb) (pres := pres) (π := π) (ρ := ρ) (ch := ch)
    hv hb1 hb2) {s : I.H} (hs : Λ s = 1) : ch s ∈ Wp memb pres I :=
  (chK_mem hv hch hb1 hb2 (hB.2 s hs) (imgS_sub_ker hv hb1 hb2 hB)).1

include hρ hch in
/-- **`W' = P + E` is invariant** (`prelim:translations-from-linear-kernel`: `E` is an `L(G)`-invariant subspace). -/
theorem L_mem_Wp (hB : BasisOK (memb := memb) (pres := pres) (π := π) (ρ := ρ) (ch := ch)
    hv hb1 hb2) (g : I.H) {v : Fin I.B.D → ZMod I.B.field.p} (hv' : v ∈ Wp memb pres I) :
    (I.L ρ g).mulVec v ∈ Wp memb pres I := by
  have hP : ∀ u ∈ I.B.Psp (decFp I.B.field.p), (I.L ρ g).mulVec u ∈ I.B.Psp (decFp I.B.field.p) :=
    fun u hu => (hv.invariant ρ hρ g).2 ⟨u, hu, by rw [Matrix.toLin'_apply]⟩
  have hle : Wp memb pres I ≤ (Wp memb pres I).comap (Matrix.toLin' (I.L ρ g)) := by
    have hWp : Wp memb pres I = spanVecs (decFp I.B.field.p) I.B.D I.B.P ⊔
        spanVecs (decFp I.B.field.p) I.B.D (vB memb pres I) := by
      unfold Wp; rw [GroupIso.W4DMisc.spanVecs_append]
    nth_rewrite 1 [hWp]
    rw [sup_le_iff]
    constructor
    · intro (u : Fin I.B.D → ZMod I.B.field.p) hu
      rw [Submodule.mem_comap, Matrix.toLin'_apply]
      exact P_le_Wp (hP u hu)
    · rw [spanVecs, Submodule.span_le]
      rintro _ ⟨vb, hvb, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hvb
      obtain ⟨b, hxb, hbK⟩ := hB.1 x hx
      rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.toLin'_apply]
      have hbK' : Λ b = 1 := hbK
      have hgb : Λ (g * b * g⁻¹) = 1 := by
        rw [map_mul, map_mul, hbK', mul_one, ← map_mul, mul_inv_cancel, map_one]
      have c1 := hch.2.1 g (b * g⁻¹)
      have c2 := hch.2.1 b g⁻¹
      rw [L_ker hv hb1 hb2 hbK', Matrix.one_mulVec] at c2
      have c3 := hch.2.1 g g⁻¹
      rw [mul_inv_cancel] at c3
      have h1 := ch_one_memS hch
      have hc2 := hP _ c2
      have hP2 := hP _ hxb.2.2.2
      rw [Matrix.mulVec_sub, Matrix.mulVec_add] at hc2
      rw [Matrix.mulVec_sub] at hP2
      have hK := chK_mem' hv hch hb1 hb2 hB hgb
      have e : (I.L ρ g).mulVec (decVec (decFp I.B.field.p) I.B.D x.2.2.2) =
          ((I.L ρ g).mulVec (decVec (decFp I.B.field.p) I.B.D x.2.2.2) - (I.L ρ g).mulVec (ch b)) +
          ch (g * b * g⁻¹) - ch 1 - ((ch (g * (b * g⁻¹)) - (ch g + (I.L ρ g).mulVec (ch (b * g⁻¹)))) +
            ((I.L ρ g).mulVec (ch (b * g⁻¹)) - ((I.L ρ g).mulVec (ch b) + (I.L ρ g).mulVec
              (ch g⁻¹))) - (ch 1 - (ch g + (I.L ρ g).mulVec (ch g⁻¹)))) := by
        rw [← mul_assoc]; abel
      rw [e]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (P_le_Wp hP2) hK)
        (P_le_Wp h1)) (P_le_Wp (Submodule.sub_mem _ (Submodule.add_mem _ c1 hc2) c3))
  exact hle hv'

include hρ hch in
/-- Elements with the same image in `J` have translations congruent modulo `W'`. -/
theorem ch_sub_mem_Wp (hB : BasisOK (memb := memb) (pres := pres) (π := π) (ρ := ρ) (ch := ch)
    hv hb1 hb2) {h h' : I.H} (e : Λ h = Λ h') : ch h - ch h' ∈ Wp memb pres I := by
  have hk : Λ (h'⁻¹ * h) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  have c := hch.2.1 h' (h'⁻¹ * h)
  rw [mul_inv_cancel_left] at c
  have h1 := L_mem_Wp hv hρ hch hb1 hb2 hB h' (chK_mem' hv hch hb1 hb2 hB hk)
  have e2 : ch h - ch h' = (ch h - (ch h' + (I.L ρ h').mulVec (ch (h'⁻¹ * h)))) +
      (I.L ρ h').mulVec (ch (h'⁻¹ * h)) := by abel
  rw [e2]
  exact Submodule.add_mem _ (P_le_Wp c) h1

theorem lamGens_getD_rep (hπ : I.PiOK π) (hρ : I.RepOK (decFp I.B.field.p) ρ)
    (hch : I.CocycleOK (decFp I.B.field.p) ρ ch) {j : ℕ} (hj : j < (lamGens I).length)
    {σ : Equiv.Perm (Fin (mX I))} (hσ : PermRep (mX I) (lamGens I)[j] σ) :
    ∃ hj' : j < I.gensE.length, σ = Λ (I.genH j hj') := by
  have hj' : j < I.gensE.length := by rw [hv.gensE_len, ← lamGens_length I]; exact hj
  refine ⟨hj', PermRep.unique hσ ?_⟩
  have := lamGens_rep hb1 hv.ef hb2 hv hπ hρ hch hj'
  rwa [List.getD_eq_getElem _ _ hj] at this

include hv in
theorem reps_getD {i j : ℕ} (hj : j < I.gensE.length) :
    (I.B.reps.map fun r => decMat (decFp I.B.field.p) (I.B.d i) (I.B.d i) (r.getD i [])).getD j 1 =
      decMat (decFp I.B.field.p) (I.B.d i) (I.B.d i) ((I.B.reps.getD j []).getD i []) := by
  have hj' : j < I.B.reps.length := by rw [hv.reps_len, ← hv.gensE_len]; exact hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
    List.getD_eq_getElem _ _ hj']

include hπ hρ hch in
/-- The representations `ρ ∘ liftJ` of `J` have the listed values. -/
theorem rhoJ_repOK (hR : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range) :
    (Jinst memb pres I).RepOK (decFp I.B.field.p) (rhoJ hv hb1 hb2 hR) := by
  intro i hi j hj σ hσ
  obtain ⟨hj', hσe⟩ := lamGens_getD_rep hv hb1 hb2 hπ hρ hch hj hσ
  show ρ i (liftJ hv hb1 hb2 hR ⟨σ, _⟩) = _
  rw [rho_eq_of_lam hv hb1 hb2 (h' := I.genH j hj') (by rw [liftJ_spec]; exact hσe),
    hρ i hi j hj']
  exact (reps_getD hv hj').symm

include hπ hρ hch in
/-- **Uniqueness of the representations of `J`.** -/
theorem rhoJ_unique (hR : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range)
    {ρ' : (i : ℕ) → (Jinst memb pres I).H →* Matrix (Fin ((Jinst memb pres I).d i))
      (Fin ((Jinst memb pres I).d i)) (ZMod I.B.field.p)}
    (hρ' : (Jinst memb pres I).RepOK (decFp I.B.field.p) ρ') (i : ℕ) (h : I.H) :
    ρ' i (lamJ hv hb1 hb2 hR h) = ρ i h := by
  by_cases hi : i < I.B.dims.length
  · have key : (ρ' i).comp (lamJ hv hb1 hb2 hR) = ρ i := by
      refine MonoidHom.eq_of_eqOn_dense (closure_genHs (I := I)) fun g hg => ?_
      obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hg
      have hj : j < I.gensE.length := by rwa [genHs_length] at hjl
      rw [genHs_getElem]
      have hjL : j < (lamGens I).length := by rw [lamGens_length, ← hv.gensE_len]; exact hj
      have hrep := lamGens_rep hb1 hv.ef hb2 hv hπ hρ hch hj
      rw [List.getD_eq_getElem _ _ hjL] at hrep
      have h1 := hρ' i hi j hjL _ hrep
      show ρ' i (lamJ hv hb1 hb2 hR (I.genH j hj)) = ρ i (I.genH j hj)
      rw [hρ i hi j hj, ← reps_getD hv hj]
      exact h1
    exact DFunLike.congr_fun key h
  · have h0 : I.B.d i = 0 := by
      rw [QTMTInst.d]; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hi)
    exact matrix_subsingleton' h0 _ _

include hπ hρ hch in
theorem L_J (hR : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range)
    {ρ' : (i : ℕ) → (Jinst memb pres I).H →* Matrix (Fin ((Jinst memb pres I).d i))
      (Fin ((Jinst memb pres I).d i)) (ZMod I.B.field.p)}
    (hρ' : (Jinst memb pres I).RepOK (decFp I.B.field.p) ρ') (j : (Jinst memb pres I).H) :
    (Jinst memb pres I).L ρ' j = I.L ρ (liftJ hv hb1 hb2 hR j) := by
  have hj : j = lamJ hv hb1 hb2 hR (liftJ hv hb1 hb2 hR j) :=
    Subtype.ext (liftJ_spec hv hb1 hb2 hR j).symm
  unfold QTMTInst.L QTMTSymInst.L
  congr 1
  funext i
  conv_lhs => rw [hj]
  exact rhoJ_unique hv hπ hρ hch hb1 hb2 hR hρ' i _

include hπ hρ hch in
/-- The translations `ĉ ∘ liftJ` form a cocycle of `J` modulo `W'`, with the listed values. -/
theorem chJ_cocycleOK (hR : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range)
    (hB : BasisOK (memb := memb) (pres := pres) (π := π) (ρ := ρ) (ch := ch) hv hb1 hb2)
    {ρ' : (i : ℕ) → (Jinst memb pres I).H →* Matrix (Fin ((Jinst memb pres I).d i))
      (Fin ((Jinst memb pres I).d i)) (ZMod I.B.field.p)}
    (hρ' : (Jinst memb pres I).RepOK (decFp I.B.field.p) ρ') :
    (Jinst memb pres I).CocycleOK (decFp I.B.field.p) ρ' (chJ (ch := ch) hv hb1 hb2 hR) := by
  refine ⟨fun j => hch.1 _, fun j j' => ?_, fun j hj σ hσ => ?_⟩
  · rw [L_J hv hπ hρ hch hb1 hb2 hR hρ' j]
    set a := liftJ hv hb1 hb2 hR j
    set b := liftJ hv hb1 hb2 hR j'
    have hc : Λ (liftJ hv hb1 hb2 hR (j * j')) = Λ (a * b) := by
      rw [liftJ_spec, map_mul, liftJ_spec, liftJ_spec]; rfl
    have h1 := ch_sub_mem_Wp hv hρ hch hb1 hb2 hB hc
    have h2 := P_le_Wp (memb := memb) (pres := pres) (hch.2.1 a b)
    show ch (liftJ hv hb1 hb2 hR (j * j')) - (ch a + (I.L ρ a).mulVec (ch b)) ∈ Wp memb pres I
    have e : ch (liftJ hv hb1 hb2 hR (j * j')) - (ch a + (I.L ρ a).mulVec (ch b)) =
        (ch (liftJ hv hb1 hb2 hR (j * j')) - ch (a * b)) + (ch (a * b) - (ch a + (I.L ρ a).mulVec
          (ch b))) := by abel
    rw [e]
    exact Submodule.add_mem _ h1 h2
  · obtain ⟨hj', hσe⟩ := lamGens_getD_rep hv hb1 hb2 hπ hρ hch hj hσ
    have h1 := ch_sub_mem_Wp hv hρ hch hb1 hb2 hB
      (h := liftJ hv hb1 hb2 hR ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩)
      (h' := I.genH j hj') (by rw [liftJ_spec]; exact hσe)
    have h2 := P_le_Wp (memb := memb) (pres := pres) (hch.2.2 j hj')
    show ch (liftJ hv hb1 hb2 hR ⟨σ, _⟩) - decVec (decFp I.B.field.p) I.B.D (I.B.c.getD j []) ∈
      Wp memb pres I
    have e : ch (liftJ hv hb1 hb2 hR ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) -
        decVec (decFp I.B.field.p) I.B.D (I.B.c.getD j []) =
        (ch (liftJ hv hb1 hb2 hR ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) -
          ch (I.genH j hj')) + (ch (I.genH j hj') - decVec (decFp I.B.field.p) I.B.D
            (I.B.c.getD j [])) := by abel
    rw [e]
    exact Submodule.add_mem _ h1 h2

include hπ hρ hch in
/-- **The instance for `J` is valid.** -/
theorem jinst_validOver (hR : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range)
    (hB : BasisOK (memb := memb) (pres := pres) (π := π) (ρ := ρ) (ch := ch) hv hb1 hb2)
    (hdeg : I.B.field.deg = 1) :
    (Jinst memb pres I).ValidOver (decFp I.B.field.p) k where
  perms := lamGens_perms hv hπ hρ hch hb1 hb2
  reps_len := hv.reps_len.trans (lamGens_length I).symm
  reps_wf := hv.reps_wf
  rep := ⟨rhoJ hv hb1 hb2 hR, rhoJ_repOK hv hπ hρ hch hb1 hb2 hR⟩
  factors := hv.factors
  degree := hv.degree
  vecs_wf := by
    intro v hv'
    have hJ : (Jinst memb pres I).P = I.B.P ++ vB memb pres I := rfl
    rw [hJ] at hv'
    simp only [List.mem_append] at hv'
    have hmem : ∀ w, w ∈ I.B.P ∨ w ∈ I.B.N ∨ w ∈ I.B.c ∨ w = I.B.x ∨ w = I.B.y →
        WellFormedVec I.B.field.p I.B.field.deg I.B.D w := fun w hw =>
      hv.vecs_wf w (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    rcases hv' with ((((hv' | hv') | hv') | hv') | hv')
    · exact hmem v (Or.inl hv')
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv'
      obtain ⟨b, hxb, -⟩ := hB.1 x hx
      have := hxb.2.2.1
      rw [show (Jinst memb pres I).field.deg = 1 from hdeg]
      exact this
    · exact hmem v (Or.inr (Or.inl hv'))
    · exact hmem v (Or.inr (Or.inr (Or.inl hv')))
    · have hv'' : v = I.B.x ∨ v = I.B.y := by
        have : v ∈ [I.B.x, I.B.y] := hv'
        simpa using this
      exact hmem v (Or.inr (Or.inr (Or.inr hv'')))
  P_le_N := by
    show Wp memb pres I ≤ I.B.Nsp (decFp I.B.field.p)
    unfold Wp
    rw [GroupIso.W4DMisc.spanVecs_append, sup_le_iff]
    refine ⟨hv.P_le_N, ?_⟩
    rw [spanVecs, Submodule.span_le]
    rintro _ ⟨vb, hvb, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hvb
    obtain ⟨b, hxb, -⟩ := hB.1 x hx
    have e : decVec (decFp I.B.field.p) I.B.D x.2.2.2 =
        (decVec (decFp I.B.field.p) I.B.D x.2.2.2 - ch b) + ch b := by abel
    rw [SetLike.mem_coe, e]
    exact Submodule.add_mem _ (hv.P_le_N hxb.2.2.2) (hch.1 b)
  invariant := by
    intro ρ' hρ' j
    rw [L_J hv hπ hρ hch hb1 hb2 hR hρ' j]
    refine ⟨(hv.invariant ρ hρ _).1, ?_⟩
    rintro _ ⟨v, hv', rfl⟩
    exact L_mem_Wp hv hρ hch hb1 hb2 hB _ hv'
  cocycle := fun ρ' hρ' =>
    ⟨chJ (ch := ch) hv hb1 hb2 hR, chJ_cocycleOK hv hπ hρ hch hb1 hb2 hR hB hρ'⟩
  x_mem := hv.x_mem
  y_mem := hv.y_mem
  budget := hv.budget

end GroupIso.F2Enc
