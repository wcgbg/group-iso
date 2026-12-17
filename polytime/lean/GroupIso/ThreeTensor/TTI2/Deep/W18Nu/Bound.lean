import GroupIso.ThreeTensor.TTI2.Deep.W18Nu.Child

/-!
# The measure `ν` after restricting to the stabilizer of an equivariant map

`tensor:g7-offdiagonal-progress` (proof of `tensor:g7-offdiagonal-progress`, with the subgroup `L` of
the proof of `tensor:g7-centralizer-progress`), in the form used for Step T1:
let `g` be an input of the tensor reductions and `qT g gs u` a restricted comparison in a coset of
`K = ⟨gs⟩`. If an `F_p`-linear map `ψ` from the occurrence `a` to the occurrence `b` of `g`, of
different types, commutes with the action of every element of `K`, then
`W14G7P.nuSel C (qT g gs u) + rank ψ ≤ W14Run.nu C g`.

Proof. The selected classical product `D'` of the restricted comparison is `E O` with
`E = [[D', D'], [D', D']]` and `O = O_p` (`selD_perf`); `O` acts trivially on the simple
subquotients (`pgroup_triv`), so the distinct simple constituents for `D'` are distinct simple
constituents for `E` (`typeSum_le_of_sub`). The elements of `E` lie in the second derived subgroup
of `H`, so they keep the isomorphisms between occurrences of the same type for the old product
(`sameType_derived`), and they keep `ψ`. Hence the Jordan–Hölder count of
`sum_le_of_decomp` bounds the distinct constituents by `Σ_{types} dim - rank ψ = ν(g) - rank ψ`.

Not a numbered environment.
-/

namespace GroupIso.W18Nu

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf genGroup_le)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.MatrixGroup (GLin Vec liftGroup opc)
open GroupIso.W9Deep GroupIso.W10Deep
open GroupIso.W14Run (occIdx occMat SameType reps nu occDim)
open GroupIso.W14G7P (nuSel selD withDual typeSum IsoSQ)
open GroupIso.W12Cubic (Dh)
open GroupIso.W11DeepT (qT CoverOK)
open GroupIso.W17Nu (occEmb occPrj occDecomp occ_equivariant occIdx_lt)

/-- **The contragredient action on `V ⊕ V^*` as a homomorphism.** -/
noncomputable def wdHom {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] :
    GLin K V →* Module.End K (V × Module.Dual K V) where
  toFun g := withDual g
  map_one' := by
    refine LinearMap.ext fun x => Prod.ext rfl (LinearMap.ext fun w => rfl)
  map_mul' g h := by
    refine LinearMap.ext fun x => Prod.ext rfl (LinearMap.ext fun w => rfl)

/-- **Having the same type is an equivalence relation on the occurrences.** -/
theorem sameType_equiv (C : ℕ) (f : CallSt) : Equivalence (SameType C f) where
  refl _ := fun _ _ _ => ⟨LinearEquiv.refl _ _, fun _ _ _ => rfl⟩
  symm {a b} h := fun hp ρ hρ => by
    obtain ⟨e, he⟩ := h hp ρ hρ
    refine ⟨e.symm, fun x hx v => ?_⟩
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he x hx, LinearEquiv.apply_symm_apply]
  trans {a b c} h1 h2 := fun hp ρ hρ => by
    obtain ⟨e1, he1⟩ := h1 hp ρ hρ
    obtain ⟨e2, he2⟩ := h2 hp ρ hρ
    exact ⟨e1.trans e2, fun x hx v => by simp [he1 x hx, he2 x hx]⟩

theorem repsT_sameType (C : ℕ) (f : CallSt) : repsT (SameType C f) = reps C f := by
  ext a
  simp [repsT, GroupIso.W14Run.mem_reps]

/-- The second derived subgroup of a subgroup of `⟨gs⟩ ≤ H` lies in that of `H`. -/
theorem derived_incl {G : Type*} [Group G] {K H : Subgroup G} (hKH : K ≤ H) {D : Subgroup K}
    {h : K} (hh : h ∈ ⁅⁅D, D⁆, ⁅D, D⁆⁆) :
    (⟨h.1, hKH h.2⟩ : H) ∈ ⁅⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆,
      ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆⁆ := by
  have h1 : ⁅⁅D, D⁆, ⁅D, D⁆⁆.map (Subgroup.inclusion hKH) ≤
      ⁅⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆, ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆⁆ := by
    simp only [Subgroup.map_commutator]
    exact Subgroup.commutator_mono (Subgroup.commutator_mono le_top le_top)
      (Subgroup.commutator_mono le_top le_top)
  exact h1 ⟨h, hh, rfl⟩

variable {R : TRoot} {C : ℕ}

/-- **The bound on `ν` at a restricted comparison keeping an equivariant map between two
occurrences of different types** (`tensor:g7-offdiagonal-progress`, proof of `tensor:g7-offdiagonal-progress`). -/
theorem nuSel_qT_le {g : CallSt} (hT : GroupIso.W12Glue.TIn R C g) (hC : lcC1 ≤ C)
    {us gs : List (List ℕ)} (hc : CoverOK R g us gs) {u : List ℕ} (hu : u ∈ us)
    [Fact (pOf g).Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {a b : Fin 6} (hab : ¬ SameType C g a b)
    (ψ : (Fin (g.1.d (occIdx a)) → ZMod (pOf g)) →ₗ[ZMod (pOf g)]
      (Fin (g.1.d (occIdx b)) → ZMod (pOf g)))
    (hψ : ∀ h : g.1.H, h.1 ∈ genGroup g.1.m gs →
      ∀ v, ψ (occMat g ρ a h *ᵥ v) = occMat g ρ b h *ᵥ ψ v) :
    nuSel C (qT g gs u) + finrank (ZMod (pOf g)) (LinearMap.range ψ) ≤ nu C g := by
  classical
  set c := qT g gs u with hcd
  have hcT : TInv R c := GroupIso.W11DeepT.tinv_qT hT.tinv hT.init hc hu
  have hpc : Fact c.1.field.p.Prime := ‹Fact (pOf g).Prime›
  have hvc := hcT.ok.1.2.2
  obtain ⟨ρc, hρc⟩ := hvc.rep
  set S := liftGroup (GJ c.1) (dG C c.1) with hSd
  -- the action of the selected classical product of `c`
  let σ : S →* Module.End (ZMod c.1.field.p) (GroupIso.W17Nu.WW c.1) := wdHom.comp S.subtype
  have hnu : nuSel C c = typeSum (fun γ : S => σ γ) := rfl
  let E : Subgroup S := (⁅⁅S, S⁆, ⁅S, S⁆⁆).subgroupOf S
  let O : Subgroup S := (opc (GJ c.1)).subgroupOf S
  have hcS : ∀ A B : Subgroup (GLin (ZMod c.1.field.p) (Vec c.1.field.p (jDim c.1))),
      A ≤ S → B ≤ S → ⁅A, B⁆ ≤ S := fun A B hA hB => Subgroup.commutator_le.2
    fun a ha b hb => by
      rw [commutatorElement_def]
      exact S.mul_mem (S.mul_mem (S.mul_mem (hA ha) (hB hb)) (S.inv_mem (hA ha)))
        (S.inv_mem (hB hb))
  have hD2S : ⁅⁅S, S⁆, ⁅S, S⁆⁆ ≤ S :=
    hcS _ _ (hcS _ _ le_rfl le_rfl) (hcS _ _ le_rfl le_rfl)
  have hEO : ∀ γ : S, ∃ e ∈ E, ∃ o ∈ O, γ = e * o := by
    intro γ
    obtain ⟨d, hd, n, hn, he⟩ := selD_perf hcT hC γ.1 γ.2
    have hnS : n ∈ S := by
      have : n = d⁻¹ * γ.1 := by rw [he]; group
      rw [this]; exact S.mul_mem (S.inv_mem (hD2S hd)) γ.2
    exact ⟨⟨d, hD2S hd⟩, hd, ⟨n, hnS⟩, hn, Subtype.ext he⟩
  have hOn : O.Normal := ⟨fun n hn γ => opc_conj (GroupIso.W17Nu.liftGroup_le_GJ hcT hC γ.2) hn⟩
  have hOp : IsPGroup c.1.field.p O := isPGroup_opc.comap_of_injective S.subtype S.subtype_injective
  -- the preimage of the second derived subgroup
  have hmap : (Dh C c ρc).map (rhoJ ρc) = S := by
    refine Subgroup.map_comap_eq_self fun s hs => ?_
    obtain ⟨h, rfl⟩ := (mem_jInst_iff hρc hvc.reps_len hvc.perms (dims3 hcT) s).1
      (GroupIso.W17Nu.liftGroup_le_GJ hcT hC hs)
    exact ⟨h, rfl⟩
  have hpick : ∀ e : E, ∃ h : c.1.H, h ∈ ⁅⁅Dh C c ρc, Dh C c ρc⁆, ⁅Dh C c ρc, Dh C c ρc⁆⁆ ∧
      rhoJ ρc h = ((e : S) : GLin (ZMod c.1.field.p) (Vec c.1.field.p (jDim c.1))) := by
    intro e
    have he : ((e : S) : GLin (ZMod c.1.field.p) (Vec c.1.field.p (jDim c.1))) ∈
        ⁅⁅S, S⁆, ⁅S, S⁆⁆ := e.2
    have he2 : ((e : S) : GLin (ZMod c.1.field.p) (Vec c.1.field.p (jDim c.1))) ∈
        (⁅⁅Dh C c ρc, Dh C c ρc⁆, ⁅Dh C c ρc, Dh C c ρc⁆⁆).map (rhoJ ρc) := by
      rw [Subgroup.map_commutator, Subgroup.map_commutator, hmap]; exact he
    obtain ⟨h, hh, he'⟩ := he2
    exact ⟨h, hh, he'⟩
  choose pick hpickD hpickE using hpick
  -- the actions of `E` on the occurrences of `c`
  let τ : ∀ a : Fin 6, E → ((Fin (c.1.d (occIdx a)) → ZMod c.1.field.p) →ₗ[ZMod c.1.field.p]
      (Fin (c.1.d (occIdx a)) → ZMod c.1.field.p)) :=
    fun a e => Matrix.toLin' (occMat c ρc a (pick e))
  have heq : ∀ a (e : E) v, (fun e : E => σ e) e (occEmb c.1 a v) = occEmb c.1 a (τ a e v) := by
    intro a e v
    show withDual ((e : S) : GLin _ _) (occEmb c.1 a v) = _
    rw [← hpickE e]
    exact occ_equivariant ρc a (pick e) v
  have hgen : ∀ e : E, (pick e).1 ∈ genGroup g.1.m gs := fun e => (pick e).2
  -- the isomorphisms between occurrences of the same type for the old product
  have hTe : ∀ a' b', SameType C g a' b' →
      ∃ e' : (Fin (c.1.d (occIdx a')) → ZMod c.1.field.p) ≃ₗ[ZMod c.1.field.p]
        (Fin (c.1.d (occIdx b')) → ZMod c.1.field.p), ∀ i v, e' (τ a' i v) = τ b' i (e' v) := by
    intro a' b' hs
    obtain ⟨eg, heg⟩ := sameType_derived hT hC hρ hs
    let eg' : (Fin (g.1.d (occIdx a')) → ZMod c.1.field.p) ≃ₗ[ZMod c.1.field.p]
        (Fin (g.1.d (occIdx b')) → ZMod c.1.field.p) := eg
    let ca : (Fin (c.1.d (occIdx a')) → ZMod c.1.field.p) ≃ₗ[ZMod c.1.field.p]
        (Fin (g.1.d (occIdx a')) → ZMod c.1.field.p) := cE (g := g) (gs := gs) (u := u) a'
    let cb : (Fin (c.1.d (occIdx b')) → ZMod c.1.field.p) ≃ₗ[ZMod c.1.field.p]
        (Fin (g.1.d (occIdx b')) → ZMod c.1.field.p) := cE (g := g) (gs := gs) (u := u) b'
    refine ⟨ca.trans (eg'.trans cb.symm), fun i v => ?_⟩
    have hD := derived_incl (K := genGroup g.1.m gs) (genGroup_le hc.gsH) (hpickD i)
    have k1 : ∀ w, ca (occMat c ρc a' (pick i) *ᵥ w) =
        occMat g ρ a' ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ ca w :=
      fun w => occ_cast hT.tinv hc hu hρ hρc a' (pick i) w
    have k2 : ∀ w, cb (occMat c ρc b' (pick i) *ᵥ w) =
        occMat g ρ b' ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ cb w :=
      fun w => occ_cast hT.tinv hc hu hρ hρc b' (pick i) w
    have k3 : ∀ w, eg' (occMat g ρ a' ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ w) =
        occMat g ρ b' ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ eg' w :=
      fun w => heg _ hD w
    apply cb.injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, τ, Matrix.toLin'_apply]
    rw [k1]
    refine (k3 (ca v)).trans ?_
    refine Eq.trans ?_ (k2 _).symm
    rw [LinearEquiv.apply_symm_apply]
  -- the map `ψ` in the coordinates of `c`
  let ca : (Fin (c.1.d (occIdx a)) → ZMod c.1.field.p) ≃ₗ[ZMod c.1.field.p]
      (Fin (g.1.d (occIdx a)) → ZMod c.1.field.p) := cE (g := g) (gs := gs) (u := u) a
  let cb : (Fin (c.1.d (occIdx b)) → ZMod c.1.field.p) ≃ₗ[ZMod c.1.field.p]
      (Fin (g.1.d (occIdx b)) → ZMod c.1.field.p) := cE (g := g) (gs := gs) (u := u) b
  let ψ' : (Fin (g.1.d (occIdx a)) → ZMod c.1.field.p) →ₗ[ZMod c.1.field.p]
      (Fin (g.1.d (occIdx b)) → ZMod c.1.field.p) := ψ
  let ψc := cb.symm.toLinearMap ∘ₗ ψ' ∘ₗ ca.toLinearMap
  have hψc : ∀ i v, ψc (τ a i v) = τ b i (ψc v) := by
    intro i v
    have k1 : ∀ w, ca (occMat c ρc a (pick i) *ᵥ w) =
        occMat g ρ a ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ ca w :=
      fun w => occ_cast hT.tinv hc hu hρ hρc a (pick i) w
    have k2 : ∀ w, cb (occMat c ρc b (pick i) *ᵥ w) =
        occMat g ρ b ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ cb w :=
      fun w => occ_cast hT.tinv hc hu hρ hρc b (pick i) w
    have k3 : ∀ w, ψ' (occMat g ρ a ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ w) =
        occMat g ρ b ⟨(pick i).1, genGroup_le hc.gsH (pick i).2⟩ *ᵥ ψ' w :=
      fun w => hψ _ (hgen i) w
    apply cb.injective
    simp only [ψc, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, τ,
      Matrix.toLin'_apply]
    rw [k1]
    refine (k3 (ca v)).trans ?_
    refine Eq.trans ?_ (k2 _).symm
    rw [LinearEquiv.apply_symm_apply]
  have hrank : finrank (ZMod c.1.field.p) (LinearMap.range ψc) =
      finrank (ZMod (pOf g)) (LinearMap.range ψ) := by
    have e1 : LinearMap.range ψc = (LinearMap.range ψ').map cb.symm.toLinearMap := by
      simp only [ψc, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    rw [e1, LinearEquiv.finrank_map_eq]
    rfl
  have hbound : ∀ (k : ℕ) (L U : Fin k → Submodule (ZMod c.1.field.p) (GroupIso.W17Nu.WW c.1)),
      (∀ j, SSQ (fun e : E => σ e) (L j) (U j)) →
      (∀ j j', IsoSQ (fun e : E => σ e) (L j) (U j) (L j') (U j') → j = j') →
      ∑ j, (finrank (ZMod c.1.field.p) (U j) - finrank (ZMod c.1.field.p) (L j)) +
        finrank (ZMod (pOf g)) (LinearMap.range ψ) ≤ nu C g := by
    intro k L U hs hd
    have := sum_le_of_decomp (occDecomp c.1) heq (sameType_equiv C g) hTe hab ψc hψc L U hs hd
    rw [repsT_sameType, hrank] at this
    refine le_trans this (le_of_eq (Finset.sum_congr rfl fun a' _ => ?_))
    rw [Module.finrank_fin_fun]
    exact GroupIso.W11DeepT.qT_d u (occIdx_lt a')
  have h0 := hbound 0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h0
  have hle := typeSum_le_of_sub σ E O hEO (fun L U h => pgroup_triv σ hOn hOp h)
    (nu C g - finrank (ZMod (pOf g)) (LinearMap.range ψ)) fun k L U hs hd => by
      have := hbound k L U hs hd
      omega
  rw [hnu]
  omega

end GroupIso.W18Nu
