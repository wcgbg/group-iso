import GroupIso.MTC.Leaves.W8.GenAlg

/-!
# Generators of the isometry groups of the normal forms: correctness

For `GroupIso.W8MTC.normal_gens` (`lem:semisimple-quotient`).

* `gensNL_spec`: the form `N'` of `formNL` is invertible, `σt`-symmetric and has the normal form
  of `B`, and the listed matrices of `gensNL` are isometries of `N'` generating its isometry group
  (`GenHyp.gen_hypT`, `GenHyp.gen_hypE`);
* `ngAlg_spec`: conjugated by `P` with `P^{σt} N' P = nfMat σ B` (`form_normal`), they are
  isometries of `nfMat σ B` generating its isometry group.
-/

namespace GroupIso.W8MTC

open GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.FqLA Matrix

variable {ronU : AlgInst → List FMat}

/-- The isometry group of `N'`. -/
theorem gensNL_spec (hronS : ∀ I : AlgInst, I.Valid → I.UnitsSpec (ronU I)) {x : HermInst}
    (hx : x.Valid) {σ : x.F.K →+* x.F.K} (hσ : x.SigOK σ) :
    haveI := Fact.mk hx.2.1.prime
    haveI := Fact.mk hx.2.1.irreducible
    IsUnit (x.dM (formNL x)) ∧ conjT σ (x.dM (formNL x)) = x.dM (formNL x) ∧
      nfMat σ (x.dM (formNL x)) = nfMat σ (x.dM x.B) ∧
      (∀ A ∈ gensNL ronU x, IsIsom σ (x.dM (formNL x)) (x.dM A)) ∧
      ∀ g : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ, IsIsom σ (x.dM (formNL x)) (g : Matrix _ _ _) →
        g ∈ Subgroup.closure {u : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ |
          ∃ A ∈ gensNL ronU x, x.dM A = (u : Matrix _ _ _)} := by
  have := Fact.mk hx.2.1.prime
  have := Fact.mk hx.2.1.irreducible
  have hF := hx.2.1
  have h2 := HermInst.two_eq_zero hx
  have hσσ := hσ.1
  have hsig : ∀ l < x.F.deg, x.F.dec ((sigN x).getD l []) =
      σ (AdjoinRoot.root x.F.toPoly ^ l) := fun l hl => by
    rw [sigN, dec_getD_map_rd hF, hσ.2 l hl]
  have hsl : ∀ e ∈ sigN x, e.length ≤ x.F.deg := fun e he => by
    obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
    exact (length_rd _).le
  obtain ⟨hkg, hAs⟩ := kgL_spec hronS hF (F := x.F)
  have hkg' : ∀ q ∈ kgL ronU x.p x.poly, x.F.dec q.1 * x.F.dec q.2 = 1 := hkg
  have hCs := closure_thetaSet hF (F := x.F)
  have hsid : sigIdL x.F x.sig = true ↔ σ = RingHom.id x.F.K := sigIdL_iff hF x.sig σ hσ.2
  have halt : altL x x.B = true ↔ IsAltF σ (x.dM x.B) := altL_iff hx hσ x.B
  have _ : Fintype x.F.K := Fintype.ofEquiv _ (coord hF).symm.toEquiv
  -- the norm is onto the fixed field
  have hN : ∀ c ≠ 0, c + σ c = 0 → ∃ a ≠ 0, a * σ a = c := by
    intro c hc hcσ
    by_cases hid : σ = RingHom.id x.F.K
    · obtain ⟨a, ha⟩ := exists_mul_self_eq h2 c
      refine ⟨a, fun h => hc (by rw [← ha, h, zero_mul]), ?_⟩
      rw [hid]; exact ha
    · let σe : x.F.K ≃+* x.F.K :=
        { toFun := σ, invFun := σ, left_inv := hσσ, right_inv := hσσ, map_mul' := map_mul σ,
          map_add' := map_add σ }
      have hσe : σe ≠ RingEquiv.refl x.F.K := fun h =>
        hid (RingHom.ext fun a => by simpa [σe] using congrArg (fun e : x.F.K ≃+* x.F.K => e a) h)
      have hσc : σ c = c := by linear_combination hcσ - c * h2
      obtain ⟨l, hl⟩ := GroupIso.Classical.P6UGen.norm_onto σe hσe hσσ hc hσc
      exact ⟨l, fun h => hc (by rw [← hl, h, zero_mul]), hl⟩
  have hgenset : ∀ (S : Set (Matrix (Fin x.r) (Fin x.r) x.F.K)),
      (∀ M ∈ S, ∃ A ∈ gensNL ronU x, x.dM A = M) →
      Subgroup.closure {u : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ | (u : Matrix _ _ _) ∈ S} ≤
        Subgroup.closure {u : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ |
          ∃ A ∈ gensNL ronU x, x.dM A = (u : Matrix _ _ _)} := by
    intro S hS
    refine Subgroup.closure_mono fun u hu => ?_
    obtain ⟨A, hA, e⟩ := hS _ hu
    exact ⟨A, hA, e⟩
  by_cases hoe : oeB x = true
  · -- the nonalternating symmetric case with even `r`
    simp only [oeB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hoe
    obtain ⟨⟨hs, ha⟩, hr⟩ := hoe
    have hid := hsid.1 hs
    have hna : ¬IsAltF σ (x.dM x.B) := fun h => by rw [← halt] at h; rw [h] at ha; exact absurd ha (by simp)
    have hr2 : 2 ≤ x.r := by
      by_contra hlt
      exact hna ⟨hid, fun i => absurd i.isLt (by omega)⟩
    have hformE : formNL x = hypEL x.r := by simp [formNL, oeB, hs, ha, hr]
    have hgensE : gensNL ronU x = gsEL x.F (sigN x) (kgL ronU x.p x.poly) (t0L x.F (sigN x)) x.r := by
      simp [gensNL, oeB, hs, ha, hr]
    have hdN : x.dM (formNL x) = hypE x.r := by rw [hformE]; exact decMat_hypEL x.r
    have hyp : GenHyp σ (kgSet x.F (kgL ronU x.p x.poly)) (thetaSet x.F)
        (x.F.dec (t0L x.F (sigN x))) true :=
      ⟨hσσ, h2, hAs, hCs, hN, Or.inl ⟨rfl, fun a => by rw [hid]; rfl⟩⟩
    have hgE := hyp.gen_hypE' (fun a => by rw [hid]; rfl) hr hr2
    rw [hdN]
    refine ⟨isUnit_hypE' hr hr2, conjT_hypE _, ?_, fun A hA => ?_, fun g hg => ?_⟩
    · have hnaE : ¬IsAltF σ (hypE (K := x.F.K) x.r) := fun h => by
        have := h.2 ⟨1, by omega⟩
        simp [hypE] at this
      rw [nfMat, nfMat, ite_eq_right hnaE, ite_eq_right hna]
    · rw [hgensE] at hA
      exact hgE.1 _ (gsEL_sub hF hsig hsl h2 hkg' _ _ A hA)
    · refine hgenset _ ?_ (hgE.2 g hg)
      intro M hM
      obtain ⟨A, hA, e⟩ := gsEL_sup hF hsig hsl h2 _ _ M hM
      exact ⟨A, by rw [hgensE]; exact hA, e⟩
  · -- `N' = hypT r`
    have hformT : formNL x = hypTL x.r := by rw [formNL, ite_eq_right hoe]
    have hgensT : gensNL ronU x = gensL x.F (sigN x) (kgL ronU x.p x.poly) (t0L x.F (sigN x))
        (sigIdL x.F x.sig) x.r 0 := by rw [gensNL, ite_eq_right hoe]
    have hdN : x.dM (formNL x) = hypT x.r := by rw [hformT]; exact decMat_hypTL x.r
    have hmode : (sigIdL x.F x.sig = true ∧ ∀ a, σ a = a) ∨
        (sigIdL x.F x.sig = false ∧ x.F.dec (t0L x.F (sigN x)) + σ (x.F.dec (t0L x.F (sigN x))) = 1) := by
      cases hex : sigIdL x.F x.sig
      · refine Or.inr ⟨rfl, t0L_spec hF hx.1 h2 hσσ hsig hsl fun h => ?_⟩
        rw [← hsid, hex] at h
        exact absurd h (by simp)
      · exact Or.inl ⟨rfl, fun a => by rw [hsid.1 hex]; rfl⟩
    have hyp : GenHyp σ (kgSet x.F (kgL ronU x.p x.poly)) (thetaSet x.F)
        (x.F.dec (t0L x.F (sigN x))) (sigIdL x.F x.sig) := ⟨hσσ, h2, hAs, hCs, hN, hmode⟩
    rw [hdN]
    refine ⟨isUnit_hypT _, conjT_hypT _, ?_, fun A hA => ?_, fun g hg => ?_⟩
    · by_cases hB : IsAltF σ (x.dM x.B)
      · have hreven : x.r % 2 = 0 := by
          obtain ⟨hPu, hPN⟩ := nfAlg_spec hx hσ
          have hBu := (HermInst.forms hx hσ).1
          have hcu : IsUnit (conjT σ (x.dM (nfAlg x))) := by
            obtain ⟨u, hu⟩ := hPu
            refine ⟨⟨conjT σ u, conjT σ (↑u⁻¹ : Matrix _ _ _), ?_, ?_⟩, ?_⟩
            · rw [← conjT_mul, Units.inv_mul, conjT_one]
            · rw [← conjT_mul, Units.mul_inv, conjT_one]
            · rw [← hu]
          have : IsUnit (nfMat σ (x.dM x.B)) := by
            rw [← hPN]; exact (hcu.mul hBu).mul hPu
          rw [nfMat, ite_eq_left hB] at this
          exact even_of_isUnit_hypMat this
        have hTalt : IsAltF σ (hypT (K := x.F.K) x.r) := ⟨hB.1, fun i => by
          simp only [hypT, of_apply, hTN]
          rw [ite_eq_right]; omega⟩
        rw [nfMat, nfMat, ite_eq_left hTalt, ite_eq_left hB]
      · have hTna : ¬IsAltF σ (hypT (K := x.F.K) x.r) := by
          rintro ⟨hid, hd⟩
          have hs : sigIdL x.F x.sig = true := hsid.2 hid
          have hra : altL x x.B = false := by
            cases h : altL x x.B
            · rfl
            · exact absurd (halt.1 h) hB
          have hr : x.r % 2 = 1 := by
            by_contra hr'
            apply hoe
            simp only [oeB, hs, hra, Bool.not_false, Bool.and_true, Bool.true_and, beq_iff_eq]
            omega
          have := hd ⟨x.r - 1, by omega⟩
          simp only [hypT, of_apply] at this
          rw [ite_eq_left ((hTN_self _).2 ⟨by omega, hr⟩)] at this
          exact one_ne_zero this
        rw [nfMat, nfMat, ite_eq_right hTna, ite_eq_right hB]
    · rw [hgensT] at hA
      exact hyp.gsk_isom x.r _ (gensL_sub hF hsig hsl h2 hkg' _ _ _ _ A hA)
    · refine hgenset _ ?_ (hyp.gen_hypT x.r g hg)
      intro M hM
      obtain ⟨A, hA, e⟩ := gensL_sup hF hsig hsl h2 _ _ _ _ M hM
      exact ⟨A, by rw [hgensT]; exact hA, e⟩

theorem withB_valid {x : HermInst} (hx : x.Valid) {σ : x.F.K →+* x.F.K} (hσ : x.SigOK σ)
    {N : FMat} (hNu : IsUnit (x.dM N)) (hNs : conjT σ (x.dM N) = x.dM N) : (withB x N).Valid := by
  obtain ⟨-, hB'u, -, hB's⟩ := HermInst.forms hx hσ
  exact ⟨hx.1, hx.2.1, σ, hσ, hNu, hB'u, hNs, hB's⟩

/-- **Correctness of `ngAlg`**: the specification of `normal_gens`. -/
theorem ngAlg_spec (hronS : ∀ I : AlgInst, I.Valid → I.UnitsSpec (ronU I)) (x : HermInst)
    (hx : x.Valid) (σ : x.F.K →+* x.F.K) (hσ : x.SigOK σ) :
    ∃ gs : List (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ,
      List.Forall₂
        (fun (A : FMat) (g : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ) => x.dM A = g) (ngAlg ronU x) gs ∧
      (∀ g ∈ gs, conjT σ (g : Matrix _ _ _) * nfMat σ (x.dM x.B) * (g : Matrix _ _ _) =
        nfMat σ (x.dM x.B)) ∧
      ∀ g : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ,
        conjT σ (g : Matrix _ _ _) * nfMat σ (x.dM x.B) * (g : Matrix _ _ _) =
          nfMat σ (x.dM x.B) → g ∈ Subgroup.closure {v | v ∈ gs} := by
  have := Fact.mk hx.2.1.prime
  have := Fact.mk hx.2.1.irreducible
  have hF := hx.2.1
  obtain ⟨hNu, hNs, hNN, hiso, hgen⟩ := gensNL_spec hronS hx hσ
  set N' := x.dM (formNL x)
  set N0 := nfMat σ (x.dM x.B)
  -- `P^{σt} N' P = N0`
  have hv := withB_valid hx hσ (N := formNL x) hNu hNs
  obtain ⟨hPu, hPN⟩ := nfAlg_spec hv (σ := σ) hσ
  set P := nfAlg (withB x (formNL x))
  change IsUnit (x.dM P) at hPu
  change conjT σ (x.dM P) * N' * x.dM P = nfMat σ N' at hPN
  rw [hNN] at hPN
  have hPd := (Matrix.isUnit_iff_isUnit_det _).1 hPu
  set Pu : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ := hPu.unit
  have hPuv : (Pu : Matrix _ _ _) = x.dM P := rfl
  have hPui : ((Pu⁻¹ : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ) : Matrix _ _ _) = (x.dM P)⁻¹ := by
    rw [Matrix.coe_units_inv, hPuv]
  -- the listed isometries of `N'` as units
  classical
  let mkU : Matrix (Fin x.r) (Fin x.r) x.F.K → (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ :=
    fun M => if h : IsUnit M then h.unit else 1
  have hmkU : ∀ A ∈ gensNL ronU x, (mkU (x.dM A) : Matrix _ _ _) = x.dM A := fun A hA => by
    simp only [mkU, dite_eq_left (isUnit_of_isIsom σ hNu (hiso A hA))]
    rfl
  -- `P^{σt} N' P = N0` turns isometries of `N'` into isometries of `N0`
  have hconj : ∀ g : Matrix (Fin x.r) (Fin x.r) x.F.K,
      IsIsom σ N' (x.dM P * g * (x.dM P)⁻¹) ↔ IsIsom σ N0 g :=
    fun g => conj_isom_iff hPd hPN g
  refine ⟨(gensNL ronU x).map fun A => Pu⁻¹ * mkU (x.dM A) * Pu, ?_, ?_, ?_⟩
  · rw [ngAlg, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun A hA => ?_
    have hdec : x.dM (conjIL x.F x.r P A) = (x.dM P)⁻¹ * x.dM A * x.dM P := by
      unfold conjIL HermInst.dM
      rw [decMat_matMul hF, decMat_matMul hF,
        decMat_invMat hF x.r P (B := (decMat x.F.dec x.r x.r P)⁻¹) (Matrix.mul_nonsing_inv _ hPd)]
    rw [hdec, Units.val_mul, Units.val_mul, hPui, hmkU A hA, hPuv]
  · intro g hg
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hg
    refine (hconj _).1 ?_
    rw [Units.val_mul, Units.val_mul, hPui, hmkU A hA, hPuv]
    have e : x.dM P * ((x.dM P)⁻¹ * x.dM A * x.dM P) * (x.dM P)⁻¹ = x.dM A := by
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv _ hPd, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hPd, Matrix.mul_one]
    rw [e]
    exact hiso A hA
  · intro g hg
    have hg' : IsIsom σ N' ((Pu * g * Pu⁻¹ : (Matrix (Fin x.r) (Fin x.r) x.F.K)ˣ) : Matrix _ _ _) := by
      rw [Units.val_mul, Units.val_mul, hPui, hPuv]
      exact (hconj _).2 hg
    have hmem := hgen _ hg'
    have hmap := Subgroup.mem_map_of_mem (MulAut.conj Pu⁻¹).toMonoidHom hmem
    rw [MonoidHom.map_closure] at hmap
    have e1 : (MulAut.conj Pu⁻¹).toMonoidHom (Pu * g * Pu⁻¹) = g := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    rw [e1] at hmap
    refine Subgroup.closure_mono ?_ hmap
    rintro _ ⟨u, ⟨A, hA, hAu⟩, rfl⟩
    refine List.mem_map.2 ⟨A, hA, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    congr 1
    congr 1
    exact Units.ext ((hmkU A hA).trans hAu)

end GroupIso.W8MTC
