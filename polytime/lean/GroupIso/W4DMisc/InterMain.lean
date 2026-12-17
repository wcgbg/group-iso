import GroupIso.W4DMisc.InterSpec
import GroupIso.W4DMisc.InterPT
import GroupIso.Deg2.Alg.Main

/-!
# `transport:intersection` from `thm:deg2`

`transport:intersection` (proof of `transport:intersection`). `trans_iff` is the equivalence of `transport:intersection`,
`outConv_spec` the reading back of `transport:intersection`, and `intersection_alg` the algorithm:
build `qInst`, run the algorithm of `thm:deg2` (`Alg.thm_deg2_alg`), read back with `outConv`.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg Matrix
  Turing.MultiTapeTM

section Main

variable {I : IntersectInst} (hv : I.Valid) [Fact I.field.p.Prime]

local notation "ψ" => psi I (iBudget hv) hv.field

/-- `u` and `v` as elements of `GL`. -/
noncomputable abbrev uGL : GL (Fin I.n) I.field.K := toGL (unitU hv)
noncomputable abbrev vGL : GL (Fin I.n) I.field.K := toGL (unitVv hv)

omit [Fact I.field.p.Prime] in
theorem eHom_val (g : GL (Fin I.n) I.field.K) :
    eHom hv.field I.n (g : Matrix (Fin I.n) (Fin I.n) I.field.K) = (eGL hv.field I.n g).val := rfl

theorem key_eq (x : GL (Fin I.n) I.field.K × GL (Fin I.n) I.field.K) :
    eHom hv.field I.n x.1.val * 1 * (eHom hv.field I.n x.2.val)⁻¹ =
        (eHom hv.field I.n (uGL hv).val)⁻¹ * eHom hv.field I.n (vGL hv).val ↔
      uGL hv * x.1 = vGL hv * x.2 := by
  rw [Matrix.mul_one, eHom_val hv, eHom_val hv, eHom_val hv, eHom_val hv, ← Matrix.coe_units_inv,
    ← Matrix.coe_units_inv, ← Units.val_mul, ← Units.val_mul, Units.val_inj,
    ← (eGL_injective hv.field I.n).eq_iff, map_mul, map_mul]
  constructor
  · intro h
    calc eGL hv.field I.n (uGL hv) * eGL hv.field I.n x.1
        = eGL hv.field I.n (uGL hv) * (eGL hv.field I.n x.1 * (eGL hv.field I.n x.2)⁻¹) *
          eGL hv.field I.n x.2 := by group
      _ = eGL hv.field I.n (vGL hv) * eGL hv.field I.n x.2 := by rw [h]; group
  · intro h
    calc eGL hv.field I.n x.1 * (eGL hv.field I.n x.2)⁻¹
        = (eGL hv.field I.n (uGL hv))⁻¹ * (eGL hv.field I.n (uGL hv) * eGL hv.field I.n x.1) *
          (eGL hv.field I.n x.2)⁻¹ := by group
      _ = (eGL hv.field I.n (uGL hv))⁻¹ * eGL hv.field I.n (vGL hv) := by rw [h]; group

theorem decX : decVec (decFp (qInst I).field.p) (qInst I).D (qInst I).x =
    vecZ (1 : Matrix (Fin (iA I)) (Fin (iA I)) (ZMod I.field.p)) := by
  show decVec (decFp I.field.p) (iA I * (iA I * 1) + 0) (vecL I.field.p (iA I) _) = _
  rw [decVec_vecL, decMat_idMatP]

theorem decY : decVec (decFp (qInst I).field.p) (qInst I).D (qInst I).y =
    vecZ ((eHom hv.field I.n (uGL hv).val)⁻¹ * eHom hv.field I.n (vGL hv).val) := by
  have hB : decMat (decFp I.field.p) (iA I) (iA I) (eMat I I.u) *
      eHom hv.field I.n ((uGL hv)⁻¹).val = 1 := by
    rw [eMat_dec hv, ← toGL_val (unitU hv), eHom_val hv, eHom_val hv, ← Units.val_mul, ← map_mul,
      mul_inv_cancel, map_one, Units.val_one]
  show decVec (decFp I.field.p) (iA I * (iA I * 1) + 0) (vecL I.field.p (iA I) _) = _
  rw [decVec_vecL, decMat_matMulP, decMat_matInvP (iA I) _ hB, eMat_dec hv, eMat_dec hv,
    toGL_val, toGL_val]

theorem mem_qH {x : GL (Fin I.n) I.field.K × GL (Fin I.n) I.field.K} :
    ψ x ∈ (qInst I).H ↔ x ∈ I.G1.prod I.G2 := by
  rw [qH_eq hv]
  exact ⟨fun ⟨y, hy, h⟩ => psi_injective I (iBudget hv) hv.field h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

/-- **The equation of the instance** (`transport:intersection`): `ψ(g₁, g₂)` maps `x = I` to
`y = u⁻¹ v` exactly when `u g₁ = v g₂`. -/
theorem trans_iff {x : GL (Fin I.n) I.field.K × GL (Fin I.n) I.field.K}
    (hx : x ∈ I.G1.prod I.G2) :
    ψ x ∈ (qInst I).Trans (decFp (qInst I).field.p) (rho0 hv) (fun _ => 0) ↔
      uGL hv * x.1 = vGL hv * x.2 := by
  rw [← key_eq hv]
  constructor
  · rintro ⟨h, hh, hT⟩
    rw [qP_bot, Submodule.mem_bot, add_zero, sub_eq_zero] at hT
    have hL := shapeMat_vecZ (p := (qInst I).field.p) (d := (qInst I).d)
      (fun i => rho0 hv i h) (1 : Matrix (Fin (iA I)) (Fin (iA I)) (ZMod I.field.p))
    have hE : (qInst I).L (rho0 hv) h *ᵥ decVec (decFp (qInst I).field.p) (qInst I).D (qInst I).x =
        vecZ ((eHom hv.field I.n x.1.val) * 1 * (eHom hv.field I.n x.2.val)⁻¹) := by
      rw [decX]
      refine hL.trans ?_
      rw [rho0_zero' hv hh, rho0_one' hv hh]
      rfl
    exact vecZ_injective (hE.symm.trans (hT.trans (decY hv)))
  · intro heq
    refine ⟨⟨ψ x, (mem_qH hv).2 hx⟩, rfl, ?_⟩
    rw [qP_bot, Submodule.mem_bot, add_zero, sub_eq_zero]
    have hL := shapeMat_vecZ (p := (qInst I).field.p) (d := (qInst I).d)
      (fun i => rho0 hv i ⟨ψ x, (mem_qH hv).2 hx⟩)
      (1 : Matrix (Fin (iA I)) (Fin (iA I)) (ZMod I.field.p))
    rw [decX, decY hv]
    refine hL.trans ?_
    rw [rho0_zero' hv rfl, rho0_one' hv rfl]
    exact congrArg vecZ heq

/-- The preimage under `ψ` of a permutation in its range. -/
noncomputable def pre (σ : Equiv.Perm (Fin ((allVecs I.field.p (iA I + iA I) I.budget).length + 0))) :
    GL (Fin I.n) I.field.K × GL (Fin I.n) I.field.K :=
  open _root_.Classical in
  if h : σ ∈ (ψ).range then (MonoidHom.ofInjective (psi_injective I (iBudget hv) hv.field)).symm
    ⟨σ, h⟩ else 1

theorem psi_pre {σ} (h : σ ∈ (ψ).range) : ψ (pre hv σ) = σ := by
  unfold pre
  simp only [h, ↓reduceDIte]
  exact congrArg Subtype.val ((MonoidHom.ofInjective (psi_injective I (iBudget hv)
    hv.field)).apply_symm_apply ⟨σ, h⟩)

theorem wCols_first {perm : List ℕ} {g : GL (Fin I.n) I.field.K × GL (Fin I.n) I.field.K}
    (h : PermRep ((allVecs I.field.p (iA I + iA I) I.budget).length + 0) perm (ψ g))
    (j : Fin I.n) :
    decVec (decFp I.field.p) (I.n * I.field.deg) ((wCols I perm).getD (j * I.field.deg) []) =
      FqLA.flat hv.field I.n (((uGL hv) * g.1 : GL (Fin I.n) I.field.K).val *ᵥ Pi.single j 1) := by
  have hj : j * I.field.deg < (colsP I perm).length := by
    have := (finProdFinEquiv (j, (⟨0, hv.field.deg_pos⟩ : Fin I.field.deg))).2
    rw [finProd_zero_eq I hv.field j] at this
    simpa [colsP] using this
  have hc := colsP_first I (iBudget hv) hv.field h j
  unfold wCols
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  rw [← List.getD_eq_getElem _ _ hj]
  show decVec (decFp I.field.p) (iA I) (matVecP I.field.p (iA I) (eMat I I.u) _) = _
  rw [decVec_matVecP, eMat_dec hv]
  have hc' : decVec (decFp I.field.p) (iA I) ((colsP I perm).getD (j * I.field.deg) []) =
      FqLA.flat hv.field I.n ((g.1 : Matrix (Fin I.n) (Fin I.n) I.field.K) *ᵥ Pi.single j 1) := hc
  rw [hc', eHom_mulVec, LinearEquiv.symm_apply_apply, Units.val_mul, ← Matrix.mulVec_mulVec,
    ← toGL_val (unitU hv)]

omit [Fact I.field.p.Prime] in
theorem readQ_mat {cs : List FVec} {A : GL (Fin I.n) I.field.K}
    (hc : ∀ j : Fin I.n, decVec (decFp I.field.p) (I.n * I.field.deg)
      (cs.getD (j * I.field.deg) []) = FqLA.flat hv.field I.n (A.val *ᵥ Pi.single j 1)) :
    decMat I.field.dec I.n I.n (readQ I cs) = A.val := by
  rw [readQ_spec I hv.field hc]
  ext i j
  simp [Matrix.mulVec_single]

omit [Fact I.field.p.Prime] in
theorem forall₂_imp_mem {α β : Type*} {R S : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (H : ∀ a b, b ∈ l₂ → R a b → S a b) : List.Forall₂ S l₁ l₂ := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons (H _ _ (List.mem_cons_self ..) hab)
      (ih fun a b hb h => H a b (List.mem_cons_of_mem _ hb) h)

omit [Fact I.field.p.Prime] in
theorem decGL_iff (As : List FMat) (gs : List (GL (Fin I.n) I.field.K)) :
    I.DecGL As gs ↔
      List.Forall₂ (fun (A : FMat) (g : GL (Fin I.n) I.field.K) =>
        decMat I.field.dec I.n I.n A = g.val) As gs := by
  unfold IntersectInst.DecGL
  simp only [bind_pure_comp, List.map_eq_map, List.forall₂_map_right_iff]

/-- **Reading back the answer** (`transport:intersection`). -/
theorem outConv_spec (out : TransOut)
    (hout : TransOutSpec (qInst I).H
      ((qInst I).Trans (decFp (qInst I).field.p) (rho0 hv) (fun _ => 0)) out) :
    I.Spec (outConv I out) := by
  have hu : ∀ u' : GL (Fin I.n) I.field.K, decMat I.field.dec I.n I.n I.u = u'.val →
      u' = uGL hv := fun u' h => Units.ext (h.symm.trans (toGL_val (unitU hv)).symm)
  have hv' : ∀ v' : GL (Fin I.n) I.field.K, decMat I.field.dec I.n I.n I.v = v'.val →
      v' = vGL hv := fun v' h => Units.ext (h.symm.trans (toGL_val (unitVv hv)).symm)
  rcases out with _ | ⟨w, gs⟩
  · intro u' v' hu' hv'' g₁ hg₁ g₂ hg₂ heq
    rw [hu u' hu', hv' v' hv''] at heq
    have hx : (g₁, g₂) ∈ I.G1.prod I.G2 := ⟨hg₁, hg₂⟩
    exact hout _ ((mem_qH hv).2 hx) ((trans_iff hv hx).2 heq)
  · obtain ⟨w', hw, hwH, hwT, gs', hgs, hgsH, hcl⟩ := hout
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ I.G1.prod I.G2, ψ a = w' := by
      rw [qH_eq hv] at hwH; exact hwH
    have hua := (trans_iff hv ha).1 hwT
    -- the stabilizer generators
    have hδ : ∀ σ ∈ gs', σ ∈ (ψ).range := fun σ hσ => by
      have := hgsH σ hσ; rw [qH_eq hv] at this
      obtain ⟨b, -, hb⟩ := this; exact ⟨b, hb⟩
    let δ : GL (Fin I.n) I.field.K →* Equiv.Perm (Fin ((allVecs I.field.p (iA I + iA I)
      I.budget).length + 0)) := (ψ).comp ((MonoidHom.id _).prod (MonoidHom.id _))
    have hδinj : Function.Injective δ := fun x y h => by
      have := psi_injective I (iBudget hv) hv.field h
      exact congrArg Prod.fst this
    -- membership in the source stabilizer
    have hstab : ∀ b ∈ I.G1.prod I.G2, ψ a * ψ b ∈ (qInst I).Trans (decFp (qInst I).field.p)
        (rho0 hv) (fun _ => 0) ↔ b.1 = b.2 := by
      intro b hb
      rw [← map_mul, trans_iff hv (Subgroup.mul_mem _ ha hb)]
      simp only [Prod.fst_mul, Prod.snd_mul]
      rw [← mul_assoc, ← mul_assoc, hua]
      exact mul_left_cancel_iff
    have hset : ∀ σ, σ ∈ Subgroup.closure {g | g ∈ gs'} ↔ σ ∈ (I.G1 ⊓ I.G2).map δ := by
      intro σ
      rw [hcl]
      constructor
      · rintro ⟨hσH, hσT⟩
        rw [qH_eq hv] at hσH
        obtain ⟨b, hb, rfl⟩ := hσH
        have h12 := (hstab b hb).1 hσT
        refine ⟨b.1, ⟨hb.1, h12 ▸ hb.2⟩, ?_⟩
        show ψ (b.1, b.1) = ψ b
        exact congrArg _ (Prod.ext rfl h12)
      · rintro ⟨c, ⟨hc1, hc2⟩, rfl⟩
        have hcc : (c, c) ∈ I.G1.prod I.G2 := ⟨hc1, hc2⟩
        exact ⟨(mem_qH hv).2 hcc, (hstab (c, c) hcc).2 rfl⟩
    have hgsδ : ∀ σ ∈ gs', σ = δ (pre hv σ).1 := by
      intro σ hσ
      have hmem := (hset σ).1 (Subgroup.subset_closure hσ)
      obtain ⟨c, -, hc⟩ := hmem
      have hpre := psi_pre hv (hδ σ hσ)
      have : pre hv σ = (c, c) := psi_injective I (iBudget hv) hv.field (hpre.trans hc.symm)
      rw [this]
      exact hc.symm
    refine fun u' v' hu' hv'' => ⟨uGL hv * a.1, ?_, ⟨a.1, ha.1, by rw [hu u' hu']⟩,
      ⟨a.2, ha.2, by rw [hv' v' hv'', ← hua]⟩, gs'.map fun σ => (pre hv σ).1, ?_, ?_⟩
    · exact readQ_mat hv (wCols_first hv hw)
    · rw [decGL_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine forall₂_imp_mem hgs fun l σ hσ hrep => ?_
      have hpre := psi_pre hv (hδ σ hσ)
      rw [← hpre] at hrep
      exact readQ_mat hv (colsP_first I (iBudget hv) hv.field hrep)
    · apply Subgroup.map_injective hδinj
      rw [MonoidHom.map_closure]
      have : δ '' {g | g ∈ gs'.map fun σ => (pre hv σ).1} = {g | g ∈ gs'} := by
        ext σ
        simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
          rw [← hgsδ τ hτ]; exact hτ
        · intro hσ
          exact ⟨_, ⟨σ, hσ, rfl⟩, (hgsδ σ hσ).symm⟩
      rw [this]
      ext σ
      exact hset σ

end Main

/-- **`transport:intersection`** (proof of `transport:intersection`), from `thm:deg2`. -/
theorem intersection_alg : ∃ alg : IntersectInst → IntersectInst.Out,
    ComputableInPolyTime alg IntersectInst.enc IntersectInst.encOut ∧
      ∀ I : IntersectInst, I.Valid → I.Spec (alg I) := by
  obtain ⟨thm, hpt, hspec⟩ := Alg.thm_deg2_alg
  refine ⟨fun I => outConv I (thm (qInst I)), ?_, fun I hv => ?_⟩
  · exact outConv_polyTime.comp (g := fun I : IntersectInst => (I, thm (qInst I)))
      ((ComputableInPolyTime.id' (encIn := IntersectInst.enc)).prod (hpt.comp qInst_polyTime))
  · have := Fact.mk hv.field.prime
    exact outConv_spec hv _ (hspec _ (qInst_valid hv) (rho0 hv) (rho0_repOK hv) _
      (zero_cocycle (rho0 hv)))

end GroupIso.W4DMisc
