import GroupIso.F2Enc.Spec

/-!
# Transporters in the original encoding with an additive kernel: the correctness theorem

`symAlg_specFp`: for a correct algorithm `A` for the permutation-group form of the transporter
problem of degree at most `k` over `F_p`, the reduction `symAlg` (`GroupIso/F2Enc/Alg.lean`)
answers every valid instance in the original encoding with an additive kernel (`prelim:group-encoding`, `prelim:translations-from-linear-kernel`, `transport:local-size`).
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  GroupIso.W4DMisc GroupIso.F1Deg2 GroupIso.Deg2.R4b

variable {S : GrpEncScheme} {memb : PermGrp × List ℕ → Option SLP}
  {pres : QuotGrp → ElemsOut × List QuotGrp.Word} {A : QTMTInst → TransOut} {k : ℕ}

theorem forall₂_eq_map {α β : Type*} {f : β → α} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ (fun a b => a = f b) l₁ l₂ → l₁ = l₂.map f
  | _, _, List.Forall₂.nil => rfl
  | _, _, List.Forall₂.cons h t => by rw [List.map_cons, h, forall₂_eq_map t]

/-- **Correctness of the reduction** (`prelim:translations-from-linear-kernel` with `prelim:group-encoding`). -/
theorem symAlg_specFp
    (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
      G.MembSpec σ (memb (G, σ)))
    (hpres : ∀ Q : QuotGrp, Q.Valid → Q.PresSpec (pres Q))
    (hs : ∀ J : QTMTInst, J.ValidFp k → J.SpecFp (A J)) (I : QTMTSymInst S) (hI : I.ValidFp k) :
    I.SpecFp (symAlg memb pres A I) := by
  obtain ⟨hp, hfield, hv⟩ := hI
  have : Fact I.B.field.p.Prime := ⟨hp⟩
  have hdeg : I.B.field.deg = 1 := by rw [hfield]; rfl
  intro ρ hρ ch hch
  obtain ⟨π, hπ⟩ := hv.pi
  obtain ⟨η, hη⟩ := hv.eta π hπ
  have hb1 : I.B.field.p ^ dimSum I.B.dims ≤ I.B.budget := by
    have := hv.budget
    rwa [hdeg, one_mul, ← dimSum_eq] at this
  have hb2 : I.enc.ef.p ^ eA (Iaux I) ≤ (Iaux I).base.budget := by
    have := hv.encBudget
    rwa [mul_comm] at this
  set Λ := lam π ρ hb1 hv.ef hb2
  have hR : (Jinst memb pres I).H = Λ.range := jinst_H_range hv hπ hρ hch hb1 hb2
  have hbs : BasisOK (memb := memb) (pres := pres) (π := π) (ρ := ρ) (ch := ch) hv hb1 hb2 :=
    basis_spec hmemb hpres hv hπ hρ hch hη hb1 hb2
  have hJv : (Jinst memb pres I).ValidFp k :=
    ⟨hp, hfield, jinst_validOver hv hπ hρ hch hb1 hb2 hR hbs hdeg⟩
  have hrepJ := rhoJ_repOK hv hπ hρ hch hb1 hb2 hR (memb := memb) (pres := pres)
  have hJs := hs _ hJv (rhoJ hv hb1 hb2 hR) hrepJ (chJ (ch := ch) hv hb1 hb2 hR)
    (chJ_cocycleOK hv hπ hρ hch hb1 hb2 hR hbs hrepJ)
  -- the basis as elements of `H`
  obtain ⟨bH, hbH⟩ := exists_forall₂_of_forall (basis memb pres I) (R := fun x h =>
    CRel ρ ch x h ∧ h ∈ Λ.ker) hbs.1
  have hB : List.Forall₂ (CRel ρ ch) (basis memb pres I) bH := hbH.imp fun _ _ h => h.1
  have hBK : ∀ b ∈ bH, Λ b = 1 := fun b hb => by
    obtain ⟨x, -, hx⟩ := forall₂_mem_right'' hbH hb
    exact hx.2
  have hπK : ∀ b ∈ bH, b ∈ π.ker := fun b hb => (lam_ker hb1 hv.ef hb2 (hBK b hb)).1
  have hspan : ∀ s : I.H, Λ s = 1 → s ∈ Subgroup.closure {b | b ∈ bH} := fun s hs' => by
    have := hbs.2 s hs'
    rwa [imgS_eq hB] at this
  obtain ⟨gH, hgHrel, hgHprop, hgHcompl⟩ :=
    kerGensC_spec hv hρ hch hb1 hb2 hB hBK hπK hη.1 hspan
  have hPinv : ∀ (g : I.H) (v : Fin I.B.D → ZMod I.B.field.p), v ∈ I.B.Psp (decFp I.B.field.p) →
      (I.L ρ g).mulVec v ∈ I.B.Psp (decFp I.B.field.p) :=
    fun g v hv' => (hv.invariant ρ hρ g).2 ⟨v, hv', by rw [Matrix.toLin'_apply]⟩
  have hWinv : ∀ (g : I.H) (v : Fin I.B.D → ZMod I.B.field.p), v ∈ Wp memb pres I →
      (I.L ρ g).mulVec v ∈ Wp memb pres I := fun g v hv' => L_mem_Wp hv hρ hch hb1 hb2 hbs g hv'
  unfold symAlg
  rcases hA : A (Jinst memb pres I) with _ | ⟨w, gs⟩
  · -- emptiness
    rw [hA] at hJs
    intro g hg hgT
    obtain ⟨h, rfl, hhP⟩ := hgT
    exact hJs _ (lam_mem hv hb1 hb2 hR h)
      ((memTJ hv hρ hch hπ hb1 hb2 hR hbs h).2 (P_le_Wp hhP))
  · rw [hA] at hJs
    obtain ⟨w', hw'rep, hw'H, hw'T, gs', hgs'rep, hgs'H, hiff⟩ := hJs
    -- the witness
    obtain ⟨hw, hwrel, hwΛ⟩ := liftE_spec hv hρ hch hπ hb1 hb2 hmemb hw'rep hw'H
    have hwW : (I.L ρ hw).mulVec (decVec (decFp I.B.field.p) I.B.D I.B.x) + ch hw -
        decVec (decFp I.B.field.p) I.B.D I.B.y ∈ Wp memb pres I :=
      (memTJ hv hρ hch hπ hb1 hb2 hR hbs hw).1 (by rw [hwΛ]; exact hw'T)
    obtain ⟨g0, hg0rel, hg0Λ, hg0P⟩ := fixE_spec hv hρ hch hb1 hb2 hB hBK hwrel I.B.x I.B.y hwW
    -- the stabilizer generators of `J`, lifted and corrected
    have hgen : ∀ σl ∈ gs, ∃ g : I.H, CRel ρ ch (fixE memb pres I (liftE memb I σl) I.B.x I.B.x) g ∧
        PermRep (mX I) σl (Λ g) ∧ g ∈ stabS hv hρ hch := by
      intro σl hσl
      obtain ⟨σ', hσ'mem, hσ'rep⟩ := forall₂_mem_left'' hgs'rep hσl
      have hσ'J : σ' ∈ (Jinst memb pres I).H := hgs'H σ' hσ'mem
      have hσ'T := ((hiff σ').1 (Subgroup.subset_closure hσ'mem)).2
      obtain ⟨hσ, hσrel, hσΛ⟩ := liftE_spec hv hρ hch hπ hb1 hb2 hmemb hσ'rep hσ'J
      have hprod : (I.L ρ (hw * hσ)).mulVec (decVec (decFp I.B.field.p) I.B.D I.B.x) +
          ch (hw * hσ) - decVec (decFp I.B.field.p) I.B.D I.B.y ∈ Wp memb pres I :=
        (memTJ hv hρ hch hπ hb1 hb2 hR hbs (hw * hσ)).1
          (by rw [map_mul, hwΛ, hσΛ]; exact hσ'T)
      have hσW := (prod_iff hch (Wp memb pres I) P_le_Wp hWinv hwW).1 hprod
      obtain ⟨g, hgrel, hgΛ, hgP⟩ := fixE_spec hv hρ hch hb1 hb2 hB hBK hσrel I.B.x I.B.x hσW
      exact ⟨g, hgrel, by rw [hgΛ, hσΛ]; exact hσ'rep, hgP⟩
    obtain ⟨GS, hGS⟩ := exists_forall₂_of_forall gs hgen
    have hgs'GS : gs' = GS.map Λ := by
      refine forall₂_eq_map ?_
      exact forall₂_comp (R := fun σ' σl => PermRep (mX I) σl σ')
        (fun a b c h1 h2 => PermRep.unique h1 h2.2.1) hgs'rep.flip hGS
    have hGSstab : ∀ g ∈ GS, g ∈ stabS hv hρ hch := fun g hg => by
      obtain ⟨_, -, h⟩ := forall₂_mem_right'' hGS hg
      exact h.2.2
    have hgHstab : ∀ g ∈ gH, g ∈ stabS hv hρ hch := fun g hg => by
      obtain ⟨h1, h2⟩ := hgHprop g hg
      show (I.L ρ g).mulVec (decVec (decFp I.B.field.p) I.B.D I.B.x) + ch g -
        decVec (decFp I.B.field.p) I.B.D I.B.x ∈ I.B.Psp (decFp I.B.field.p)
      rw [L_ker hv hb1 hb2 h1, Matrix.one_mulVec, add_sub_cancel_left]
      exact h2
    -- the closure of the outputs is the source stabilizer
    have hcl : Subgroup.closure {g | g ∈ GS ++ gH} = stabS hv hρ hch := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · exact hGSstab g hg
        · exact hgHstab g hg
      · intro s hsS
        have hg0s : (I.L ρ (g0 * s)).mulVec (decVec (decFp I.B.field.p) I.B.D I.B.x) +
            ch (g0 * s) - decVec (decFp I.B.field.p) I.B.D I.B.y ∈ I.B.Psp (decFp I.B.field.p) :=
          (prod_iff hch _ le_rfl hPinv hg0P).2 hsS
        have hT := (memTJ hv hρ hch hπ hb1 hb2 hR hbs (g0 * s)).2 (P_le_Wp hg0s)
        rw [map_mul, hg0Λ, hwΛ] at hT
        have hcl' := (hiff (Λ s)).2 ⟨lam_mem hv hb1 hb2 hR s, hT⟩
        have hmap : Subgroup.closure {σ | σ ∈ gs'} = (Subgroup.closure {g | g ∈ GS}).map Λ := by
          rw [MonoidHom.map_closure, hgs'GS]
          congr 1
          ext σ
          show σ ∈ List.map Λ GS ↔ σ ∈ Λ '' {g | g ∈ GS}
          constructor
          · intro hσ
            obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hσ
            exact ⟨g, hg, rfl⟩
          · rintro ⟨g, hg, rfl⟩
            exact List.mem_map_of_mem hg
        rw [hmap] at hcl'
        obtain ⟨s', hs'cl, hs'Λ⟩ := hcl'
        have hs'S : s' ∈ stabS hv hρ hch :=
          ((Subgroup.closure_le _).2 fun g hg => hGSstab g hg) hs'cl
        have hk : Λ (s'⁻¹ * s) = 1 := by rw [map_mul, map_inv, hs'Λ, inv_mul_cancel]
        have hkS : s'⁻¹ * s ∈ stabS hv hρ hch :=
          (stabS hv hρ hch).mul_mem ((stabS hv hρ hch).inv_mem hs'S) hsS
        have hkP : ch (s'⁻¹ * s) ∈ I.B.Psp (decFp I.B.field.p) := by
          have := hkS
          change (I.L ρ (s'⁻¹ * s)).mulVec (decVec (decFp I.B.field.p) I.B.D I.B.x) +
            ch (s'⁻¹ * s) - decVec (decFp I.B.field.p) I.B.D I.B.x ∈
              I.B.Psp (decFp I.B.field.p) at this
          rwa [L_ker hv hb1 hb2 hk, Matrix.one_mulVec, add_sub_cancel_left] at this
        have hkcl := hgHcompl _ hk hkP
        have e : s = s' * (s'⁻¹ * s) := by group
        rw [e]
        refine Subgroup.mul_mem _ (Subgroup.closure_mono ?_ hs'cl) (Subgroup.closure_mono ?_ hkcl)
        · intro g hg; exact List.mem_append_left _ hg
        · intro g hg; exact List.mem_append_right _ hg
    -- the outputs decode to `GS ++ gH`
    have hdec : List.Forall₂ (fun e (g : I.H) => I.de e = g.1)
        (gs.map (fun σ => (fixE memb pres I (liftE memb I σ) I.B.x I.B.x).1) ++
          (kerGensC memb pres I).map Prod.fst) (GS ++ gH) := by
      refine List.rel_append ?_ ?_
      · rw [List.forall₂_map_left_iff]
        exact hGS.imp fun _ _ h => h.1.1
      · rw [List.forall₂_map_left_iff]
        exact hgHrel.imp fun _ _ h => h.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show I.de (fixE memb pres I (liftE memb I w) I.B.x I.B.y).1 ∈ I.H
      rw [hg0rel.1]; exact g0.2
    · exact ⟨g0, hg0rel.1.symm, hg0P⟩
    · intro e he
      obtain ⟨g, -, hg⟩ := forall₂_mem_left'' hdec he
      rw [hg]; exact g.2
    · intro h
      have hset : {g | ∃ e ∈ gs.map (fun σ => (fixE memb pres I (liftE memb I σ) I.B.x I.B.x).1) ++
          (kerGensC memb pres I).map Prod.fst, I.de e = g} =
          I.H.subtype '' {g | g ∈ GS ++ gH} := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨e, he, rfl⟩
          obtain ⟨g', hg', hgg⟩ := forall₂_mem_left'' hdec he
          exact ⟨g', hg', hgg.symm⟩
        · rintro ⟨g', hg', rfl⟩
          obtain ⟨e, he, hgg⟩ := forall₂_mem_right'' hdec hg'
          exact ⟨e, he, hgg⟩
      rw [hset, ← MonoidHom.map_closure, hcl]
      show (∃ s, s ∈ stabS hv hρ hch ∧ s.1 = h) ↔ _
      constructor
      · rintro ⟨s, hsS, rfl⟩
        refine ⟨s.2, g0 * s, (congrArg (· * s.1) hg0rel.1).symm, ?_⟩
        exact (prod_iff hch _ le_rfl hPinv hg0P).2 hsS
      · rintro ⟨hH, h', hh', hP⟩
        refine ⟨⟨h, hH⟩, ?_, rfl⟩
        have e : h' = g0 * ⟨h, hH⟩ := Subtype.ext (by rw [hh']; exact congrArg (· * h) hg0rel.1)
        rw [e] at hP
        exact (prod_iff hch _ le_rfl hPinv hg0P).1 hP

end GroupIso.F2Enc
