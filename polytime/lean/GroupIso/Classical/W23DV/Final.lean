import GroupIso.Classical.W23DV.Pair

/-!
# Display (tensor:sp-functor) (wave 23, key DV)

Proof of display (tensor:sp-functor), `tensor:sp-cubic-cohomology`, giving the dimension bound for
`tensor:sp-cubic-cohomology`:
`dim Ext¹(K[Λ²], I_a ⊗ I_b ⊗ I_c) ≤ Σ_{i eligible} dim Ext¹(K[Λ²], I_{a_i})`, the sum over the
positions `i` whose other two twists agree on `K` (`tensor_sp_functor_le`).

After the reduction to nine variables (`extNine`, `tensor:sp-cubic-cohomology`) a class is the sum of its
parts over the slot choices `τ` (`tensor:sp-cubic-cohomology`). Non-involutions vanish (`coh_nonInv`), the
identity vanishes (the triple-singleton term, `cob_triple`), and the part of the transposition
fixing `i` vanishes as soon as its image `Φ_i` in `Ext¹(K[Λ²], I_{a_i})` vanishes (`cob_pair`);
`Φ_i = 0` if the position `i` is not eligible (`Apiece_one_inelig`). So
`Ext¹(K[Λ²], I_a ⊗ I_b ⊗ I_c) → ⊕_{i eligible} Ext¹(K[Λ²], I_{a_i})` is injective.
-/

namespace GroupIso.W23DV

open CategoryTheory

variable {K : Type} [Field K] [CharP K 2]

section IsoT

variable (σ : Fin 3 ≃ Option (Fin 2)) (tw : Fin 3 → ℕ)

omit [CharP K 2] in
/-- Coordinates of `Ycp(U, p₀)`: only the active one is free. -/
def eT (U : FinV K) : (Fin 1 → U.α) ≃ (∀ o, (Zof U (p0 (K := K)) o).α) where
  toFun x o := Option.rec (motive := fun o => (Zof U (p0 (K := K)) o).α) (x 0)
    (fun _ => (0 : Fin 1)) o
  invFun y _ := y none
  left_inv x := by
    funext j
    rw [Subsingleton.elim j 0]
  right_inv y := by
    funext o
    cases o with
    | none => rfl
    | some k => exact Subsingleton.elim (α := Fin 1) _ _

/-- **The target at `p₀` is `I_{a_r}`.** -/
noncomputable def isoT :
    NatIso ((Ycp (K := K) σ tw).comp (insC p0)) (twT K ![tw (σ.symm none)]) :=
  NatIso.ofHom ⟨fun U => (LinearEquiv.funCongrLeft K K (eT U)).toLinearMap, fun {U U'} f => by
    refine LinearMap.ext fun v => funext fun y => ?_
    have e1 : ((twT K ![tw (σ.symm none)]).map f ∘ₗ
        (LinearEquiv.funCongrLeft K K (eT U)).toLinearMap) v y =
        ∑ x, twEnt K ![tw (σ.symm none)] (FinV.mat f) y x * v (eT U x) := rfl
    have e2 : ((LinearEquiv.funCongrLeft K K (eT U')).toLinearMap ∘ₗ
        ((Ycp σ tw).comp (insC p0)).map f) v y =
        (Ycp σ tw).map (prodHom f (𝟙 p0)) v (eT U' y) := rfl
    refine e1.trans (Eq.trans ?_ e2.symm)
    refine Eq.trans ?_ (Ycp_map_apply (K := K) σ tw (d := (U, p0)) (d' := (U', p0))
      (prodHom f (𝟙 p0)) v (eT U' y)).symm
    refine Eq.trans ?_ ((eT U).sum_comp _)
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    simp only [Fintype.prod_option]
    show (∏ j : Fin 1, FinV.mat f (y j) (x j) ^ 2 ^ (![tw (σ.symm none)] j)) =
      FinV.mat f (y 0) (x 0) ^ 2 ^ tw (σ.symm none) *
        ∏ k : Fin 2, (1 : Matrix (Fin 1) (Fin 1) K) 0 0 ^ 2 ^ (tw (σ.symm (some k)))
    simp⟩
    (fun U => (LinearEquiv.funCongrLeft K K (eT U).symm).toLinearMap)
    (fun U v => by
      funext x
      exact congrArg v ((eT U).apply_symm_apply x))
    (fun U v => by
      funext x
      exact congrArg v ((eT U).symm_apply_apply x))

end IsoT

omit [CharP K 2] in
/-- Pushing along a natural isomorphism detects inner derivations. -/
theorem cob_of_push_iso {D : Type*} [Category D] {X Y Y' : KFun K D} (e : NatIso Y Y')
    {c : Cochain X Y} (h : push X e.hom c ∈ LinearMap.range (cob X Y')) :
    c ∈ LinearMap.range (cob X Y) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨fun d => e.inv.app d ∘ₗ k d, ?_⟩
  rw [← push_cob e.inv k, hk]
  funext d d' f
  refine LinearMap.ext fun x => ?_
  exact e.hom_inv _ _

section Phi

variable (τ : Fin 3 → Fin 3) (σ : Fin 3 ≃ Option (Fin 2)) (tw : Fin 3 → ℕ)

/-- The target transport on the product category. -/
noncomputable abbrev isoCP := (iso3 (K := K) τ σ tw).comp E'

/-- A derivation on nine variables, restricted to the chosen slots of `τ` and moved to the
product category. -/
noncomputable def toCP :
    Cochain (X9 K) (Y9 (K := K) tw) →ₗ[K] Cochain ((Scp (K := K) τ σ).lin K) (Ycp σ tw) :=
  push _ (isoCP τ σ tw).hom ∘ₗ restr (Ecp σ) _ _ ∘ₗ restr (G3 τ) _ _

theorem toCP_der {c : Cochain (X9 K) (Y9 (K := K) tw)} (hc : c ∈ Der (X9 K) (Y9 tw)) :
    toCP τ σ tw c ∈ Der _ _ :=
  push_der _ (restr_der _ (restr_der _ hc))

theorem toCP_cob (h : Cochain0 (X9 K) (Y9 (K := K) tw)) :
    toCP τ σ tw (cob _ _ h) ∈ LinearMap.range (cob ((Scp (K := K) τ σ).lin K) (Ycp σ tw)) := by
  show push _ (isoCP τ σ tw).hom (restr (Ecp σ) _ _ (restr (G3 τ) _ _ (cob _ _ h))) ∈ _
  rw [restr_cob, restr_cob]
  exact push_cob_mem _ _

/-- **From the product category back to nine variables.** -/
theorem coh_of_toCP {c : Cochain (X9 K) (Y9 (K := K) tw)} (hc : c ∈ Der (X9 K) (Y9 tw))
    (h : toCP τ σ tw c ∈ LinearMap.range (cob ((Scp (K := K) τ σ).lin K) (Ycp σ tw))) :
    Coh (X9 K) (Y9 tw) (push (X9 K) ((Y9 tw).endo (scE (projW τ))) c) 0 :=
  coh_proj_zero τ tw hc (cob_of_restrE σ (restr_der _ hc) (cob_of_push_iso _ h))

include σ in
/-- **The triple-singleton term** (`tensor:sp-cubic-cohomology`). -/
theorem coh_triple (hτ : ∀ i, τ i = i)
    {c : Cochain (X9 K) (Y9 (K := K) tw)} (hc : c ∈ Der (X9 K) (Y9 tw)) :
    Coh (X9 K) (Y9 tw) (push (X9 K) ((Y9 tw).endo (scE (projW τ))) c) 0 :=
  coh_of_toCP τ σ tw hc (cob_triple τ σ tw hτ (toCP_der τ σ tw hc))

variable (hτr : τ (σ.symm none) = σ.symm none) (hτp : τ (σ.symm (some 0)) = σ.symm (some 1))
  (hτq : τ (σ.symm (some 1)) = σ.symm (some 0)) (hpq : σ.symm (some 0) < σ.symm (some 1))

/-- The cochain map underlying `Φ`. -/
noncomputable def phiC :
    Cochain (X9 K) (Y9 (K := K) tw) →ₗ[K] Cochain (altA K) (twT K ![tw (σ.symm none)]) :=
  push _ (isoT σ tw).hom ∘ₗ
    pull (linNat (S := (Scp τ σ).comp (insC p0)) (ιP τ σ 1)
      (fun f M => ιP_natural τ σ hτr hτp hτq hpq 1 f M)) ((Ycp σ tw).comp (insC p0)) ∘ₗ
    restr (insC p0) _ _ ∘ₗ toCP τ σ tw

theorem phiC_apply (c : Cochain (X9 K) (Y9 (K := K) tw)) :
    phiC τ σ tw hτr hτp hτq hpq c =
      push _ (isoT σ tw).hom (Apiece τ σ tw hτr hτp hτq hpq 1 (toCP τ σ tw c)) := rfl

theorem phiC_der {c : Cochain (X9 K) (Y9 (K := K) tw)} (hc : c ∈ Der (X9 K) (Y9 tw)) :
    phiC τ σ tw hτr hτp hτq hpq c ∈ Der (altA K) (twT K ![tw (σ.symm none)]) :=
  push_der _ (pull_der _ (restr_der _ (toCP_der τ σ tw hc)))

theorem phiC_cob (h : Cochain0 (X9 K) (Y9 (K := K) tw)) :
    phiC τ σ tw hτr hτp hτq hpq (cob _ _ h) ∈
      LinearMap.range (cob (altA K) (twT K ![tw (σ.symm none)])) := by
  show phiC τ σ tw hτr hτp hτq hpq (cob _ _ h) ∈
    LinearMap.range (cob ((altS K).lin K) (twT K ![tw (σ.symm none)]))
  obtain ⟨k, hk⟩ := toCP_cob τ σ tw h
  have h2 : restr (insC p0) _ _ (toCP τ σ tw (cob _ _ h)) ∈ LinearMap.range
      (cob (((Scp τ σ).lin K).comp (insC p0)) ((Ycp σ tw).comp (insC p0))) := by
    rw [← hk]
    exact restr_cob_mem _ _ _ k
  obtain ⟨k3, hk3⟩ := h2
  have h3 := pull_cob_mem (linNat (S := (Scp τ σ).comp (insC p0)) (ιP τ σ 1)
    (fun f M => ιP_natural τ σ hτr hτp hτq hpq 1 f M)) k3
  rw [hk3] at h3
  obtain ⟨k4, hk4⟩ := h3
  exact ⟨_, (push_cob (isoT σ tw).hom k4).symm.trans (by rw [hk4]; rfl)⟩

/-- **The map `Φ_r : Ext¹(K[S9], Y9) → Ext¹(K[Λ²], I_{a_r})`** for the transposition fixing `r`
(`tensor:sp-cubic-cohomology`). -/
noncomputable def Phi :
    Ext1 (X9 K) (Y9 (K := K) tw) →ₗ[K] Ext1 (altA K) (twT K ![tw (σ.symm none)]) :=
  Ext1.map (phiC τ σ tw hτr hτp hτq hpq) (fun _ hc => phiC_der τ σ tw hτr hτp hτq hpq hc)
    (phiC_cob τ σ tw hτr hτp hτq hpq)

theorem coh_of_Phi {c : Cochain (X9 K) (Y9 (K := K) tw)} (hc : c ∈ Der (X9 K) (Y9 tw))
    (h : Phi τ σ tw hτr hτp hτq hpq (Ext1.mk c hc) = 0) :
    Coh (X9 K) (Y9 tw) (push (X9 K) ((Y9 tw).endo (scE (projW τ))) c) 0 := by
  rw [Phi, Ext1.map_mk, Ext1.mk_eq_zero_iff, phiC_apply] at h
  exact coh_of_toCP τ σ tw hc (cob_pair τ σ tw hτr hτp hτq hpq (toCP_der τ σ tw hc)
    (coh_zero_iff.2 (cob_of_push_iso _ h)))

theorem Phi_inelig
    (hne : ¬ ∀ x : K, x ^ 2 ^ tw (σ.symm (some 0)) = x ^ 2 ^ tw (σ.symm (some 1))) :
    Phi (K := K) τ σ tw hτr hτp hτq hpq = 0 := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨c, hc, rfl⟩ := Ext1.mk_surjective z
  rw [Phi, Ext1.map_mk, LinearMap.zero_apply, Ext1.mk_eq_zero_iff, phiC_apply]
  obtain ⟨k, hk⟩ := coh_zero_iff.1
    (Apiece_one_inelig τ σ tw hτr hτp hτq hpq (toCP_der τ σ tw hc) hne)
  rw [← hk]
  exact push_cob_mem _ _

end Phi

section Main

/-- The transposition fixing `0`. -/
def τ0 : Fin 3 → Fin 3 := ![0, 2, 1]
/-- The transposition fixing `1`. -/
def τ1 : Fin 3 → Fin 3 := ![2, 1, 0]
/-- The transposition fixing `2`. -/
def τ2 : Fin 3 → Fin 3 := ![1, 0, 2]

theorem invol_cases : ∀ τ : Fin 3 → Fin 3, (∀ p, τ (τ p) = p) →
    τ = ![0, 1, 2] ∨ τ = τ0 ∨ τ = τ1 ∨ τ = τ2 := by
  unfold τ0 τ1 τ2
  decide

variable (a b c : ℕ)

/-- `Φ_0 : Ext¹(K[S9], Y9) → Ext¹(K[Λ²], I_a)`. -/
noncomputable abbrev Phi0 :
    Ext1 (X9 K) (Y9 (K := K) ![a, b, c]) →ₗ[K] Ext1 (altA K) (twT K ![a]) :=
  Phi τ0 (finSuccEquiv' 0) ![a, b, c] (by decide) (by decide) (by decide) (by decide)

/-- `Φ_1 : Ext¹(K[S9], Y9) → Ext¹(K[Λ²], I_b)`. -/
noncomputable abbrev Phi1 :
    Ext1 (X9 K) (Y9 (K := K) ![a, b, c]) →ₗ[K] Ext1 (altA K) (twT K ![b]) :=
  Phi τ1 (finSuccEquiv' 1) ![a, b, c] (by decide) (by decide) (by decide) (by decide)

/-- `Φ_2 : Ext¹(K[S9], Y9) → Ext¹(K[Λ²], I_c)`. -/
noncomputable abbrev Phi2 :
    Ext1 (X9 K) (Y9 (K := K) ![a, b, c]) →ₗ[K] Ext1 (altA K) (twT K ![c]) :=
  Phi τ2 (finSuccEquiv' 2) ![a, b, c] (by decide) (by decide) (by decide) (by decide)

/-- **Injectivity**: a class in nine variables vanishes if its three images `Φ_i` vanish. -/
theorem eq_zero_of_Phi (z : Ext1 (X9 K) (Y9 (K := K) ![a, b, c])) (h0 : Phi0 a b c z = 0)
    (h1 : Phi1 a b c z = 0) (h2 : Phi2 a b c z = 0) : z = 0 := by
  obtain ⟨d, hd, rfl⟩ := Ext1.mk_surjective z
  rw [Ext1.mk_eq_zero_iff, ← coh_zero_iff, ← sum_push_proj ![a, b, c] (c := d)]
  refine coh_zero_sum _ _ fun τ _ => ?_
  by_cases hinv : ∀ p, τ (τ p) = p
  · rcases invol_cases τ hinv with rfl | rfl | rfl | rfl
    · exact coh_triple ![0, 1, 2] (finSuccEquiv' 0) ![a, b, c] (by decide) hd
    · exact coh_of_Phi τ0 (finSuccEquiv' 0) ![a, b, c] _ _ _ _ hd h0
    · exact coh_of_Phi τ1 (finSuccEquiv' 1) ![a, b, c] _ _ _ _ hd h1
    · exact coh_of_Phi τ2 (finSuccEquiv' 2) ![a, b, c] _ _ _ _ hd h2
  · push Not at hinv
    obtain ⟨p, hp⟩ := hinv
    exact coh_nonInv ![a, b, c] τ p hp hd

omit [CharP K 2] in
theorem finrank_ite_top_bot {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (P : Prop) [Decidable P] :
    Module.finrank K ↥(if P then (⊤ : Submodule K V) else ⊥) =
      if P then Module.finrank K V else 0 := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left h, finrank_top]
  · rw [ite_eq_right h, ite_eq_right h, finrank_bot]

open _root_.Classical in
/-- **Display (tensor:sp-functor)** (`tensor:sp-cubic-cohomology`), the dimension bound from the injection used at
`tensor:sp-cubic-cohomology`: `dim Ext¹(K[Λ²], I_a ⊗ I_b ⊗ I_c) ≤ Σ_i dim Ext¹(K[Λ²], I_{a_i})`, the sum
over the positions `i` whose other two twists agree on `K`. (The `Ext¹(K[Λ²], I_{a_i})` are
finite-dimensional; this is used for `finrank`.) -/
theorem tensor_sp_functor_le [FiniteDimensional K (Ext1 (altA K) (twT K ![a]))]
    [FiniteDimensional K (Ext1 (altA K) (twT K ![b]))]
    [FiniteDimensional K (Ext1 (altA K) (twT K ![c]))] :
    Module.finrank K (Ext1 (altA K) (twT K ![a, b, c])) ≤
      (if ∀ x : K, x ^ 2 ^ b = x ^ 2 ^ c then
        Module.finrank K (Ext1 (altA K) (twT K ![a])) else 0) +
      (if ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ c then
        Module.finrank K (Ext1 (altA K) (twT K ![b])) else 0) +
      (if ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ b then
        Module.finrank K (Ext1 (altA K) (twT K ![c])) else 0) := by
  set F0 : Submodule K (Ext1 (altA K) (twT K ![a])) :=
    if ∀ x : K, x ^ 2 ^ b = x ^ 2 ^ c then ⊤ else ⊥
  set F1 : Submodule K (Ext1 (altA K) (twT K ![b])) :=
    if ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ c then ⊤ else ⊥
  set F2 : Submodule K (Ext1 (altA K) (twT K ![c])) :=
    if ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ b then ⊤ else ⊥
  have hF0 : ∀ z, Phi0 a b c z ∈ F0 := by
    intro z
    by_cases h : ∀ x : K, x ^ 2 ^ b = x ^ 2 ^ c
    · simp only [F0]
      rw [ite_eq_left h]
      exact Submodule.mem_top
    · simp only [F0]
      rw [ite_eq_right h]
      exact (Submodule.mem_bot K).2
        (LinearMap.congr_fun (Phi_inelig (K := K) τ0 (finSuccEquiv' 0) ![a, b, c] _ _ _ _ h) z)
  have hF1 : ∀ z, Phi1 a b c z ∈ F1 := by
    intro z
    by_cases h : ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ c
    · simp only [F1]
      rw [ite_eq_left h]
      exact Submodule.mem_top
    · simp only [F1]
      rw [ite_eq_right h]
      exact (Submodule.mem_bot K).2
        (LinearMap.congr_fun (Phi_inelig (K := K) τ1 (finSuccEquiv' 1) ![a, b, c] _ _ _ _ h) z)
  have hF2 : ∀ z, Phi2 a b c z ∈ F2 := by
    intro z
    by_cases h : ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ b
    · simp only [F2]
      rw [ite_eq_left h]
      exact Submodule.mem_top
    · simp only [F2]
      rw [ite_eq_right h]
      exact (Submodule.mem_bot K).2
        (LinearMap.congr_fun (Phi_inelig (K := K) τ2 (finSuccEquiv' 2) ![a, b, c] _ _ _ _ h) z)
  set Ψ := (((Phi0 a b c).codRestrict F0 hF0).prod
    (((Phi1 a b c).codRestrict F1 hF1).prod ((Phi2 a b c).codRestrict F2 hF2))) ∘ₗ
      (extNine (K := K) ![a, b, c]).toLinearMap
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have e := congrArg (fun w => (w.1 : Ext1 (altA K) (twT K ![a]))) hz
    have e1 := congrArg (fun w => (w.2.1 : Ext1 (altA K) (twT K ![b]))) hz
    have e2 := congrArg (fun w => (w.2.2 : Ext1 (altA K) (twT K ![c]))) hz
    simp only [Ψ, LinearMap.comp_apply, LinearMap.prod_apply,
      Prod.fst_zero, Prod.snd_zero] at e e1 e2
    have := eq_zero_of_Phi a b c _ e e1 e2
    exact (extNine (K := K) ![a, b, c]).map_eq_zero_iff.1 this
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_prod] at hle
  refine hle.trans (le_of_eq ?_)
  rw [add_assoc]
  congr 1
  · simp only [F0]
    exact finrank_ite_top_bot _
  · congr 1
    · simp only [F1]
      exact finrank_ite_top_bot _
    · simp only [F2]
      exact finrank_ite_top_bot _

end Main

end GroupIso.W23DV
