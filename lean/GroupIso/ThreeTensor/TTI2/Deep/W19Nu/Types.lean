import GroupIso.ThreeTensor.TTI2.Deep.W19Nu.Merge
import GroupIso.ThreeTensor.TTI2.Deep.W18Nu.Occ

/-!
# Types only merge under restriction

The path argument of `tensor:g7-image-budget`: "Follow these unique
constituents through restrictions. Two previously isomorphic occurrences remain isomorphic after
restriction and selection of their unique large constituents. Here types mean types for the
selected classical product: when that product changes, use the subgroup mapping onto the new
product and lying in the old product's full preimage [...]. The old intertwiners commute with
this subgroup and pass to its simple constituents."

* `Restr f g`: the call `g` is a restriction of the call `f` (`(tensor:restricted-call)`, `tensor:the-tensor-reductions`, and the layers of Step G1, `tensor:G1`): the same prime, a homomorphism `ι` from the
  group of `g` to that of `f` (the inclusion of a subgroup), and for every two representations
  with the listed matrices each argument of `g` is a subquotient of the same argument of `f`, with
  the action of `ι σ` inducing that of `σ` (`SubPres`).
* `Restr.refl`, `Restr.trans`: restriction is reflexive and transitive.
* `Occ7 R C f`: the facts about a call reaching Step G6 used for the occurrences (the invariant,
  irreducible primitive arguments with a large classical component, `G2Exit`, of multiplicity
  one).
* `sameType_restr`: if `g` is a restriction of `f`, both satisfy `Occ7`, and every argument of `g`
  has more than half the dimension of the same argument of `f`, then two occurrences of the same
  type at `f` have the same type at `g`.

Instead of the subgroup `L` of `tensor:g7-centralizer-progress`, the proof uses, as
`W18Nu.t1_progress_of`, the second derived subgroup `E` of the preimage `D̂_g` of the new selected
product: `D̂_g = E · O` with `O` acting trivially on the occurrences of `g` (`W18Nu.Dh_perf`,
`W18Nu.occ_opc`), and `ι(E)` lies in the second derived subgroup of the group of `f`, which keeps
the old intertwiners (`W18Nu.kappa`). The occurrences of `g` are simple for `E` and are
subquotients of those of `f` of more than half the dimension, so by `W19Nu.merge` two old isomorphic
occurrences give isomorphic new ones.

Not a numbered environment.
-/

namespace GroupIso.W19Nu

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.MatrixGroup (GLin Vec liftGroup opc)
open GroupIso.W9Deep GroupIso.W10Deep
open GroupIso.W14Run (occIdx occMat SameType)
open GroupIso.W12Cubic (Dh)
open GroupIso.W17Nu (Inv)

/-! ### Occurrence matrices over a given prime -/

section Occ

variable {G : Type*} [Group G] {p : ℕ} {d : ℕ → ℕ}

/-- The matrix of `σ` on the occurrence `a`, for a family of representations over `F_p`. -/
def occM (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) (a : Fin 6) (σ : G) :
    Matrix (Fin (d (occIdx a))) (Fin (d (occIdx a))) (ZMod p) :=
  if a.val < 3 then ρ (occIdx a) σ else (ρ (occIdx a) σ⁻¹)ᵀ

theorem occM_mul (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) (a : Fin 6)
    (σ τ : G) : occM ρ a (σ * τ) = occM ρ a σ * occM ρ a τ := by
  by_cases ha : a.val < 3 <;> simp [occM, ha, Matrix.transpose_mul]

theorem occMat_eq (f : CallSt)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))) :
    occMat f ρ = occM ρ := rfl

end Occ

/-! ### The facts at a call reaching Step G6 -/

/-- **The facts about a call reaching Step G6 used for its occurrences**: the invariant, an
initialized call with `N ≠ 0`, irreducible primitive arguments, each with a large classical
component (`W11Deep.G2Exit`) of multiplicity one (no `W7Deep.G5Paper`). -/
structure Occ7 (R : TRoot) (C : ℕ) (f : CallSt) : Prop where
  tinv : TInv R f
  init : Initialized f
  nz : ¬ ZeroN f
  irr : ∀ k < 3, IrredArg f k
  prim : ∀ k < 3, PrimArg f k
  exit : GroupIso.W11Deep.G2Exit C f
  np : ∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k

section Facts

variable {R : TRoot} {C : ℕ} {g : CallSt} (hT : Occ7 R C g) (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ)
include hT hC hρ

/-- The arguments are irreducible and nontrivial under `D̂` (`W13Cover.arg_D`). -/
theorem arg_D7 {k : ℕ} (hk : k < 3) :
    (∀ W : Submodule (ZMod g.1.field.p) (Fin (g.1.d k) → ZMod g.1.field.p),
      (∀ h, h ∈ Dh C g ρ → ∀ v ∈ W, ρ k h *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∃ h, h ∈ Dh C g ρ ∧ ∃ v, ρ k h *ᵥ v ≠ v := by
  have hmult : ∀ sg w, GroupIso.W6Deep.locK g.1 k = some (sg, w) → w.length < 2 := by
    intro sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hT.exit k hk
    exact hT.np k hk ⟨sg, w, hloc, hcls, hbig, by omega⟩
  exact GroupIso.W13Cover.arg_D hT.tinv hk (hT.irr k hk) (hT.prim k hk) hC hT.init
    (hT.exit k hk) hmult hρ

/-- **Every occurrence is irreducible under `D̂`.** -/
theorem occ_irr7 (a : Fin 6) :
    ∀ N : Submodule (ZMod (pOf g)) (Fin (g.1.d (occIdx a)) → ZMod (pOf g)),
      (∀ d ∈ Dh C g ρ, ∀ v ∈ N, occM ρ a d *ᵥ v ∈ N) → N = ⊥ ∨ N = ⊤ := by
  intro N hN
  have hA := (arg_D7 hT hC hρ (GroupIso.W17Nu.occIdx_lt a)).1
  by_cases ha : a.val < 3
  · refine hA N fun h hh v hv => ?_
    have := hN h hh v hv
    rwa [occM, ite_eq_left_of_eq_true _ _ (eq_true ha)] at this
  · refine GroupIso.W17Nu.dual_irr (fun j : Dh C g ρ => ρ (occIdx a) j.1)
      (fun j : Dh C g ρ => (ρ (occIdx a) j.1⁻¹)ᵀ)
      (fun j => ⟨⟨j.1⁻¹, (Dh C g ρ).inv_mem j.2⟩, by simp⟩)
      (fun W hW => hA W fun h hh v hv => hW ⟨h, hh⟩ v hv) N fun j v hv => ?_
    have := hN j.1 j.2 v hv
    rwa [occM, ite_eq_right_of_eq_false _ _ (eq_false ha)] at this

omit hC in
/-- **The elements acting jointly in `O_p` act trivially on the occurrences.** -/
theorem occ_opc7 {n : g.1.H} (hn : rhoJ ρ n ∈ opc (GJ g.1)) (a : Fin 6) : occM ρ a n = 1 := by
  have hv := hT.tinv.ok.1.2.2
  have hirr : ∀ k < 3, ∀ W : Submodule (ZMod g.1.field.p) (Fin (g.1.d k) → ZMod g.1.field.p),
      (∀ h : g.1.H, W.map (Matrix.toLin' (ρ k h)) ≤ W) → W = ⊥ ∨ W = ⊤ :=
    fun k hk => hT.irr k hk ρ hρ
  have hn' : rhoJ ρ n⁻¹ ∈ opc (GJ g.1) := by rw [map_inv]; exact (opc (GJ g.1)).inv_mem hn
  have h1 : ∀ {z : g.1.H}, rhoJ ρ z ∈ opc (GJ g.1) → ρ (occIdx a) z = 1 := fun hz =>
    opc_blocks hρ hv.reps_len hv.perms (dims3 hT.tinv) (GroupIso.W17Nu.occIdx_lt a)
      (hirr _ (GroupIso.W17Nu.occIdx_lt a)) hz
  by_cases ha : a.val < 3
  · rw [occM, ite_eq_left_of_eq_true _ _ (eq_true ha)]; exact h1 hn
  · rw [occM, ite_eq_right_of_eq_false _ _ (eq_false ha), h1 hn', Matrix.transpose_one]

end Facts

/-- **An isomorphism of two occurrences of the same type intertwines the second derived subgroup
of `H`** (`W18Nu.kappa`), for representations over any `F_p` with `p` the prime of the call. -/
theorem sameType_derived7 {R : TRoot} {C : ℕ} {g : CallSt} (hT : Occ7 R C g) (hC : lcC1 ≤ C)
    {a b : Fin 6} (hab : SameType C g a b) (p : ℕ) [Fact p.Prime] (hp : pOf g = p)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod p)}
    (hρ : g.1.RepOK (decFp p) ρ) :
    ∃ e : (Fin (g.1.d (occIdx a)) → ZMod p) ≃ₗ[ZMod p] (Fin (g.1.d (occIdx b)) → ZMod p),
      ∀ h : g.1.H, h ∈ ⁅⁅(⊤ : Subgroup g.1.H), (⊤ : Subgroup g.1.H)⁆,
          ⁅(⊤ : Subgroup g.1.H), (⊤ : Subgroup g.1.H)⁆⁆ →
        ∀ v, e (occM ρ a h *ᵥ v) = occM ρ b h *ᵥ e v := by
  subst hp
  obtain ⟨e, he⟩ := hab inferInstance ρ hρ
  refine ⟨e, fun h hh v => ?_⟩
  have := GroupIso.W18Nu.kappa (GroupIso.W18Nu.occHom g ρ a) (GroupIso.W18Nu.occHom g ρ b)
    (Dh C g ρ) (GroupIso.W18Nu.Dh_normal hT.tinv hC hρ)
    (fun N hN => occ_irr7 hT hC hρ b N fun d hd v hv => by
      have := hN d hd v hv
      rwa [GroupIso.W18Nu.occHom_apply] at this) e (fun d hd v => by
      rw [GroupIso.W18Nu.occHom_apply, GroupIso.W18Nu.occHom_apply]; exact he d hd v) h hh v
  rwa [GroupIso.W18Nu.occHom_apply, GroupIso.W18Nu.occHom_apply] at this

/-- The listed representations of a call satisfying the invariant exist over `F_p`, `p` its
prime. -/
theorem exists_rep {R : TRoot} {f : CallSt} (hf : TInv R f) (p : ℕ) (hp : pOf f = p) :
    ∃ ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod p),
      f.1.RepOK (decFp p) ρ := by
  subst hp
  exact hf.ok.1.2.2.rep

/-! ### Restrictions -/

/-- **The call `g` is a restriction of the call `f`** (`(tensor:restricted-call)`, `tensor:the-tensor-reductions`, and the layer comparisons of Step G1, `tensor:G1`): the same prime, and a homomorphism
`ι` from the group of `g` to that of `f` such that, for every two representations over `F_p` with
the listed matrices, every argument `V_k(g)` is a subquotient of `V_k(f)`: an invariant subspace
`U` of `V_k(f)` for the elements `ι σ`, mapped onto `V_k(g)` by `π` with
`π (ρ_f(ι σ) u) = ρ_g(σ) (π u)` on `U`. -/
def Restr (f g : CallSt) : Prop :=
  pOf g = pOf f ∧ ∃ ι : g.1.H →* f.1.H, ∀ (p : ℕ) [Fact p.Prime], pOf f = p →
    ∀ ρf : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod p),
      f.1.RepOK (decFp p) ρf →
    ∀ ρg : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod p),
      g.1.RepOK (decFp p) ρg →
    ∀ k < 3, ∃ (U : Submodule (ZMod p) (Fin (f.1.d k) → ZMod p))
      (π : (Fin (f.1.d k) → ZMod p) →ₗ[ZMod p] (Fin (g.1.d k) → ZMod p)),
      SubPres (fun σ : g.1.H => toLin' (ρf k (ι σ))) (fun σ => toLin' (ρg k σ)) U π

/-- Restriction is reflexive. -/
theorem Restr.refl (f : CallSt) : Restr f f := by
  refine ⟨rfl, MonoidHom.id _, fun p _ _ ρf hρf ρg hρg k _ => ?_⟩
  have e : ρf = ρg := GroupIso.Deg2.Alg.rep_unique hρf hρg
  subst e
  exact ⟨⊤, LinearMap.id, fun _ _ _ => Submodule.mem_top, fun x => ⟨x, Submodule.mem_top, rfl⟩,
    fun _ _ _ => rfl⟩

/-- Restriction is transitive (through a call with listed representations). -/
theorem Restr.trans {R : TRoot} {f g q : CallSt} (hg : TInv R g) (h1 : Restr f g)
    (h2 : Restr g q) : Restr f q := by
  obtain ⟨hp1, ι₁, H1⟩ := h1
  obtain ⟨hp2, ι₂, H2⟩ := h2
  refine ⟨hp2.trans hp1, ι₁.comp ι₂, fun p _ hp ρf hρf ρq hρq k hk => ?_⟩
  obtain ⟨ρg, hρg⟩ := exists_rep hg p (hp1.trans hp)
  obtain ⟨U₁, π₁, s1⟩ := H1 p hp ρf hρf ρg hρg k hk
  obtain ⟨U₂, π₂, s2⟩ := H2 p (hp1.trans hp) ρg hρg ρq hρq k hk
  refine ⟨U₁ ⊓ U₂.comap π₁, π₂.comp π₁, ⟨fun σ u hu => ⟨s1.inv (ι₂ σ) u hu.1, ?_⟩,
    fun x => ?_, fun σ u hu => ?_⟩⟩
  · show π₁ (toLin' (ρf k (ι₁ (ι₂ σ))) u) ∈ U₂
    rw [s1.equiv (ι₂ σ) u hu.1]
    exact s2.inv σ _ hu.2
  · obtain ⟨u₂, hu₂, rfl⟩ := s2.surj x
    obtain ⟨u₁, hu₁, rfl⟩ := s1.surj u₂
    exact ⟨u₁, ⟨hu₁, hu₂⟩, rfl⟩
  · simp only [LinearMap.comp_apply, MonoidHom.comp_apply]
    rw [s1.equiv (ι₂ σ) u hu.1, s2.equiv σ _ hu.2]

/-- Reindexing a presentation. -/
theorem SubPres.comp {K W X ι κ : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup X]
    [Module K X] {σ : ι → (W →ₗ[K] W)} {τ : ι → (X →ₗ[K] X)} {U : Submodule K W}
    {π : W →ₗ[K] X} (h : SubPres σ τ U π) (f : κ → ι) :
    SubPres (fun j => σ (f j)) (fun j => τ (f j)) U π :=
  ⟨fun j => h.inv (f j), h.surj, fun j => h.equiv (f j)⟩

/-- **Every occurrence of a restriction is a subquotient of the same occurrence**: for an argument
directly, for a formal dual by `SubPres.dual`. -/
theorem Restr.occ {f g : CallSt} {ι : g.1.H →* f.1.H} {p : ℕ} [Fact p.Prime]
    {ρf : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod p)}
    {ρg : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod p)}
    (H : ∀ k < 3, ∃ (U : Submodule (ZMod p) (Fin (f.1.d k) → ZMod p))
      (π : (Fin (f.1.d k) → ZMod p) →ₗ[ZMod p] (Fin (g.1.d k) → ZMod p)),
      SubPres (fun σ : g.1.H => toLin' (ρf k (ι σ))) (fun σ => toLin' (ρg k σ)) U π)
    (a : Fin 6) :
    ∃ (U : Submodule (ZMod p) (Fin (f.1.d (occIdx a)) → ZMod p))
      (π : (Fin (f.1.d (occIdx a)) → ZMod p) →ₗ[ZMod p] (Fin (g.1.d (occIdx a)) → ZMod p)),
      SubPres (fun σ : g.1.H => toLin' (occM ρf a (ι σ))) (fun σ => toLin' (occM ρg a σ)) U π := by
  obtain ⟨U, π, s⟩ := H (occIdx a) (GroupIso.W17Nu.occIdx_lt a)
  by_cases ha : a.val < 3
  · refine ⟨U, π, ?_⟩
    simpa only [occM, ite_eq_left_of_eq_true _ _ (eq_true ha)] using s
  · have s' := s.comp (fun σ : g.1.H => σ⁻¹)
    obtain ⟨π', s''⟩ := SubPres.dual (A := fun σ : g.1.H => ρf (occIdx a) (ι σ⁻¹))
      (B := fun σ : g.1.H => ρg (occIdx a) σ⁻¹) s'
    refine ⟨annL U π, π', ?_⟩
    simpa only [occM, ite_eq_right_of_eq_false _ _ (eq_false ha), map_inv] using s''

/-! ### Types merge -/

/-- **Types only merge under restriction** (`tensor:g7-image-budget`): if `g` is a restriction of `f`
(`Restr`), both satisfy `Occ7`, and every argument of `g` has more than half the dimension of the
same argument of `f`, then two occurrences of the same type at `f` (for the selected classical
product of `f`) have the same type at `g` (for the selected classical product of `g`). -/
theorem sameType_restr {R : TRoot} {C : ℕ} {f g : CallSt} (hC : lcC1 ≤ C) (hf : Occ7 R C f)
    (hg : Occ7 R C g) (hr : Restr f g) (hd : ∀ k < 3, f.1.d k < 2 * g.1.d k) {a b : Fin 6}
    (hab : SameType C f a b) : SameType C g a b := by
  intro _ ρg hρg
  obtain ⟨hp, ι, H⟩ := hr
  obtain ⟨ρf, hρf⟩ := exists_rep hf.tinv (pOf g) hp.symm
  have HR := H (pOf g) hp.symm ρf hρf ρg hρg
  obtain ⟨Ua, πa, sa⟩ := Restr.occ HR a
  obtain ⟨Ub, πb, sb⟩ := Restr.occ HR b
  obtain ⟨e, he⟩ := sameType_derived7 hf hC hab (pOf g) hp.symm hρf
  set D := Dh C g ρg with hD
  set E : Subgroup g.1.H := ⁅⁅D, D⁆, ⁅D, D⁆⁆ with hE
  -- `ι` maps `E` into the second derived subgroup of the group of `f`
  have hιE : ∀ γ : E, ι γ.1 ∈ ⁅⁅(⊤ : Subgroup f.1.H), (⊤ : Subgroup f.1.H)⁆,
      ⁅(⊤ : Subgroup f.1.H), (⊤ : Subgroup f.1.H)⁆⁆ := by
    intro γ
    have h1 : E.map ι ≤ ⁅⁅(⊤ : Subgroup f.1.H), (⊤ : Subgroup f.1.H)⁆,
        ⁅(⊤ : Subgroup f.1.H), (⊤ : Subgroup f.1.H)⁆⁆ := by
      simp only [hE, Subgroup.map_commutator]
      exact Subgroup.commutator_mono (Subgroup.commutator_mono le_top le_top)
        (Subgroup.commutator_mono le_top le_top)
    exact h1 ⟨γ.1, γ.2, rfl⟩
  -- every element of `D̂_g` acts on the occurrences as an element of `E`
  have hperf := GroupIso.W18Nu.Dh_perf hg.tinv hC hρg
  have hact : ∀ x ∈ D, ∃ y : E, ∀ c : Fin 6, occM ρg c x = occM ρg c y.1 := by
    intro x hx
    obtain ⟨y, hy, n, hn, rfl⟩ := hperf x hx
    exact ⟨⟨y, hy⟩, fun c => by rw [occM_mul, occ_opc7 hg hρg hn, Matrix.mul_one]⟩
  -- the occurrences of `g` are simple for `E`
  have hsimp : ∀ c : Fin 6, ∀ N : Submodule (ZMod (pOf g)) (Fin (g.1.d (occIdx c)) → ZMod (pOf g)),
      Inv (fun γ : E => toLin' (occM ρg c γ.1)) N → N = ⊥ ∨ N = ⊤ := by
    intro c N hN
    refine occ_irr7 hg hC hρg c N fun x hx v hv => ?_
    obtain ⟨y, hy⟩ := hact x hx
    rw [hy c]
    exact hN y v hv
  have hpos : ∀ c : Fin 6, 0 < g.1.d (occIdx c) := fun c =>
    GroupIso.W4Deep.dims_pos' hg.tinv hg.nz _ (GroupIso.W17Nu.occIdx_lt c)
  have hnt : ∀ c : Fin 6, Nontrivial (Fin (g.1.d (occIdx c)) → ZMod (pOf g)) := fun c => by
    have : Nonempty (Fin (g.1.d (occIdx c))) := ⟨⟨0, hpos c⟩⟩
    infer_instance
  have hfab : f.1.d (occIdx a) = f.1.d (occIdx b) := by
    have := e.finrank_eq
    simpa using this
  have d1 : Module.finrank (ZMod (pOf g)) (Fin (f.1.d (occIdx b)) → ZMod (pOf g)) <
      2 * Module.finrank (ZMod (pOf g)) (Fin (g.1.d (occIdx a)) → ZMod (pOf g)) := by
    simp only [Module.finrank_fin_fun]
    rw [← hfab]; exact hd _ (GroupIso.W17Nu.occIdx_lt a)
  have d2 : Module.finrank (ZMod (pOf g)) (Fin (f.1.d (occIdx b)) → ZMod (pOf g)) <
      2 * Module.finrank (ZMod (pOf g)) (Fin (g.1.d (occIdx b)) → ZMod (pOf g)) := by
    simp only [Module.finrank_fin_fun]
    exact hd _ (GroupIso.W17Nu.occIdx_lt b)
  have := hnt a
  have := hnt b
  obtain ⟨e', he'⟩ := merge (ι := E) (σ := fun γ : E => toLin' (occM ρf b (ι γ.1)))
    (ς := fun γ : E => toLin' (occM ρf a (ι γ.1))) e
    (fun γ v => by simp only [toLin'_apply]; exact he _ (hιE γ) v)
    (sa.comp (fun γ : E => γ.1)) (sb.comp (fun γ : E => γ.1)) (hsimp a) (hsimp b) d1 d2
  refine ⟨e', fun x hx v => ?_⟩
  obtain ⟨y, hy⟩ := hact x hx
  have := he' y v
  simp only [toLin'_apply] at this
  show e' (occM ρg a x *ᵥ v) = occM ρg b x *ᵥ e' v
  rw [hy a, hy b]
  exact this

end GroupIso.W19Nu
