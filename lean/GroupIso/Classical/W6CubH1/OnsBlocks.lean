import GroupIso.Classical.W6CubH1.OddComm
import GroupIso.Classical.W6CubH1.OnsLevi

/-!
# Three-block modules over the Levi subgroup `L₀ × S` of the nonsplit orthogonal parabolic
(wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab_nonsplit` (`tensor:omega-cubic-cohomology`), namespace
`GroupIso.W6CubH1`. In nonsplit type `V = A ⊕ Z ⊕ A^*` with `Z` an anisotropic plane, and the Levi
subgroup is `L ≅ GL(m, K) × S`, `S ≤ SO(Z)` (`tensor:omega-cubic-cohomology`). Here `L = L₀ × S` with
`SL_m(K) ≤ L₀ ≤ GL_m(K)` and `S` a commutative group acting on `Z = K²` through `ν : S → GL₂(K)`;
every factor `V_i` splits as `A^{[a_i]} ⊕ Z^{[a_i]} ⊕ (A^{[b_i]})^*` (`IsBlockZ`), the blocks
`A` through `L₀` (`bA`) and `Z` through `S` (`bZ`). A fixed element `s₀ ∈ S` acts on every twist
of `Z` without fixed vectors (an element of the nontrivial `S`-characters of `tensor:omega-cubic-cohomology`).

* `bas_h0_1`, `bas_h0_3`, `bas_h1_1`, `triv_h1`: `tensor:gl-cohomology` (odd invariants) and
  `family:finite-gl` (i) for `L₀`;
* restriction to `L₀` (`res_h0`, `infl_h1`), on which the `Z`-blocks are trivial and drop out
  (`trivL_iso`, `trivR_iso`), and the central element `(1, s₀)` (`kill_h0`, `kill_h1`, `kill_h2`);
* `levi_h1_ons`, `levi_h2_ons` (`tensor:omega-cubic-cohomology`), `pairWt2_ons` (`tensor:omega-cubic-cohomology`),
  `cen_h0_ons`, `cen_h1_ons` (`tensor:omega-cubic-cohomology`), `quo_h1_ons`, `quo_h0_ons` (`tensor:omega-cubic-cohomology`).

All proved; no cited axiom (the inputs of `tensor:gl-cohomology` are hypotheses).
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

/-! ## Trivial factors drop out -/

section Drop

variable {K L : Type} [Field K] [Group L] {W : Type} [AddCommGroup W] [Module K W]

/-- `(Fin 2 → K) ⊗ W ≅ W × W`. -/
noncomputable def eL (K W : Type) [Field K] [AddCommGroup W] [Module K W] :
    (Fin 2 → K) ⊗[K] W ≃ₗ[K] W × W :=
  (TensorProduct.congr (LinearEquiv.finTwoArrow K K) (LinearEquiv.refl K W)).trans
    ((TensorProduct.prodLeft K K K K W).trans
      (LinearEquiv.prodCongr (TensorProduct.lid K W) (TensorProduct.lid K W)))

/-- `W ⊗ (Fin 2 → K) ≅ W × W`. -/
noncomputable def eR (K W : Type) [Field K] [AddCommGroup W] [Module K W] :
    W ⊗[K] (Fin 2 → K) ≃ₗ[K] W × W :=
  (TensorProduct.comm K W (Fin 2 → K)).trans (eL K W)

theorem eL_tmul (v : Fin 2 → K) (w : W) : eL K W (v ⊗ₜ w) = (v 0 • w, v 1 • w) := by
  simp [eL]

theorem eR_tmul (v : Fin 2 → K) (w : W) : eR K W (w ⊗ₜ v) = (v 0 • w, v 1 • w) := by
  simp [eR, eL]

/-- A trivial factor `Fin 2 → K` on the left of a tensor product splits off. -/
theorem trivL_iso (τ : Representation K L (Fin 2 → K)) (hτ : ∀ g, τ g = 1)
    (σ : Representation K L W) : IsProdEquiv (tp τ σ) σ σ (eL K W) := by
  intro g z
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    rw [tp_apply, TensorProduct.map_tmul, hτ, one_apply_eq_self, eL_tmul, eL_tmul]
    simp [Representation.prod]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A trivial factor `Fin 2 → K` on the right of a tensor product splits off. -/
theorem trivR_iso (τ : Representation K L (Fin 2 → K)) (hτ : ∀ g, τ g = 1)
    (σ : Representation K L W) : IsProdEquiv (tp σ τ) σ σ (eR K W) := by
  intro g z
  induction z using TensorProduct.inductionOn with
  | tmul w v =>
    rw [tp_apply, TensorProduct.map_tmul, hτ, one_apply_eq_self, eR_tmul, eR_tmul]
    simp [Representation.prod]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A trivial representation on `Fin 2 → K` is a product of two trivial lines. -/
theorem triv2_iso (τ : Representation K L (Fin 2 → K)) (hτ : ∀ g, τ g = 1) :
    IsProdEquiv τ (Representation.trivial K L K) (Representation.trivial K L K)
      (LinearEquiv.finTwoArrow K K) := by
  intro g v
  rw [hτ]
  rfl

end Drop

/-! ## Kill by a central element: tensor products -/

section KillTp

variable {K L : Type} [Field K] [Group L] {V W : Type} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem bij_lTensor {f : W →ₗ[K] W} (hf : Function.Bijective f) :
    Function.Bijective (LinearMap.lTensor V f) := by
  have : LinearMap.lTensor V f = (LinearEquiv.lTensor V (LinearEquiv.ofBijective f hf)).toLinearMap :=
    rfl
  rw [this]
  exact LinearEquiv.bijective _

theorem bij_rTensor {f : V →ₗ[K] V} (hf : Function.Bijective f) :
    Function.Bijective (LinearMap.rTensor W f) := by
  have : LinearMap.rTensor W f = (LinearEquiv.rTensor W (LinearEquiv.ofBijective f hf)).toLinearMap :=
    rfl
  rw [this]
  exact LinearEquiv.bijective _

theorem tp_kill_l (ρ : Representation K L V) (σ : Representation K L W) (z : L) (hρ : ρ z = 1)
    (hσ : Function.Bijective (σ z - (1 : W →ₗ[K] W))) :
    Function.Bijective (tp ρ σ z - (1 : V ⊗[K] W →ₗ[K] V ⊗[K] W)) := by
  have : tp ρ σ z - 1 = LinearMap.lTensor V (σ z - 1) := by
    apply TensorProduct.ext'
    intro x y
    simp [tp_apply, hρ]
  rw [this]
  exact bij_lTensor hσ

theorem tp_kill_r (ρ : Representation K L V) (σ : Representation K L W) (z : L)
    (hρ : Function.Bijective (ρ z - (1 : V →ₗ[K] V))) (hσ : σ z = 1) :
    Function.Bijective (tp ρ σ z - (1 : V ⊗[K] W →ₗ[K] V ⊗[K] W)) := by
  have : tp ρ σ z - 1 = LinearMap.rTensor W (ρ z - 1) := by
    apply TensorProduct.ext'
    intro x y
    simp [tp_apply, hσ]
  rw [this]
  exact bij_rTensor hρ

theorem tp_one (ρ : Representation K L V) (σ : Representation K L W) (z : L) (hρ : ρ z = 1)
    (hσ : σ z = 1) : tp ρ σ z = 1 := by
  rw [tp_apply, hρ, hσ]
  exact TensorProduct.map_one

end KillTp

/-! ## The blocks over `L₀ × S` -/

section Blocks

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

/-- The action of `L₀ × S` on `A` through `L₀`. -/
noncomputable abbrev φA (L₀ : Subgroup (GL (Fin m) K)) (S : Type) [Group S] :
    (L₀ × S) →* GL (Fin m) K :=
  L₀.subtype.comp (MonoidHom.fst L₀ S)

/-- The action of `L₀ × S` on `Z` through `S`. -/
noncomputable abbrev φZ (L₀ : Subgroup (GL (Fin m) K)) {S : Type} [Group S]
    (ν : S →* GL (Fin 2) K) : (L₀ × S) →* GL (Fin 2) K :=
  ν.comp (MonoidHom.snd L₀ S)

variable (L₀ : Subgroup (GL (Fin m) K)) {S : Type} [CommGroup S] (ν : S →* GL (Fin 2) K)

/-- The basic modules of `A` over `L₀ × S`. -/
noncomputable abbrev bA (s : ℕ × Bool) : Representation K (L₀ × S) (Fin m → K) :=
  basic 2 (φA L₀ S) s

/-- The basic modules of `Z` over `L₀ × S`. -/
noncomputable abbrev bZ (s : ℕ × Bool) : Representation K (L₀ × S) (Fin 2 → K) :=
  basic 2 (φZ L₀ ν) s

/-- `V` is `A^{[a]} ⊕ Z^{[a]} ⊕ (A^{[b]})^*` over `L₀ × S`. -/
def IsBlockZ {V : Type} [AddCommGroup V] [Module K V] (ρ : Representation K (L₀ × S) V)
    (e : V ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K))) (a b : ℕ) : Prop :=
  IsProdEquiv ρ (bA L₀ (S := S) (a, false)) ((bZ L₀ ν (a, false)).prod (bA L₀ (S := S) (b, true))) e

variable {L₀ ν}

omit [Fintype K] [CharP K 2] in
theorem tp_comp {L L' V W : Type} [Group L] [Group L'] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (ρ : Representation K L V) (σ : Representation K L W)
    (f : L' →* L) : (tp ρ σ).comp f = tp (ρ.comp f) (σ.comp f) := rfl

omit [Fintype K] in
theorem bZ_inl (s : ℕ × Bool) (A : L₀) : ((bZ L₀ ν s).comp (MonoidHom.inl L₀ S)) A = 1 := by
  change matRep (twistDualHom 2 2 s.1 s.2) (ν 1) = 1
  simp

omit [Fintype K] in
theorem bZ_A (s : ℕ × Bool) (A : L₀) : bZ L₀ ν s (A, 1) = 1 := bZ_inl s A

omit [Fintype K] in
theorem bA_S (s : ℕ × Bool) (t : S) : bA L₀ (S := S) s (1, t) = 1 := by
  change matRep (twistDualHom 2 m s.1 s.2) ((1 : L₀) : GL (Fin m) K) = 1
  simp

omit [Fintype K] [CharP K 2] in
theorem central (t : S) (g : L₀ × S) : ((1, t) : L₀ × S) * g = g * (1, t) :=
  Prod.ext (by simp) (mul_comm _ _)

end Blocks

/-! ## Leaves -/

section Leaves

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}
  {L₀ : Subgroup (GL (Fin m) K)}

omit [Fintype K] in
theorem bas_h0_1 (hGL : GLInputs L₀) (s : ℕ × Bool) : H0Zero (bas L₀ s) := by
  obtain ⟨e, he⟩ := one_glTensor_equiv (p := 2) L₀.subtype s
  exact (rpH0 K L₀).equiv _ _ _ _ e he (hGL.h0 (comp1 s) (by simp [comp1]) (by simp [comp1]))

omit [Fintype K] in
theorem bas_h0_3 (hGL : GLInputs L₀) (s₁ s₂ s₃ : ℕ × Bool) :
    H0Zero (tp (bas L₀ s₁) (tp (bas L₀ s₂) (bas L₀ s₃))) := by
  obtain ⟨e, he⟩ := cube_glTensor_equiv (p := 2) L₀.subtype s₁ s₂ s₃
  exact (rpH0 K L₀).equiv _ _ _ _ e he
    (hGL.h0 (comp3 s₁ s₂ s₃) (by simp [comp3]; decide) (by simp [comp3]))

theorem bas_h1_1 (hm : 8 ≤ m) (hSL : slG K m ≤ L₀) (s : ℕ × Bool) : H1Zero (bas L₀ s) := by
  obtain ⟨e, he⟩ := one_glTensor_equiv (p := 2) L₀.subtype s
  exact (rpH1 K L₀).equiv _ _ _ _ e he
    ((family_finite_gl (p := 2) m hm L₀ hSL).1 _ (by simp [comp1]))

theorem triv_h1 (hm : 8 ≤ m) (hSL : slG K m ≤ L₀) : H1Zero (triv K L₀) := by
  obtain ⟨e, he⟩ := nil_glTensor_equiv (K := K) (n := m) L₀.subtype
  exact (rpH1 K L₀).equiv _ _ _ _ e he ((family_finite_gl (p := 2) m hm L₀ hSL).1 [] (by simp))

theorem triv2_h1 (hm : 8 ≤ m) (hSL : slG K m ≤ L₀) (τ : Representation K L₀ (Fin 2 → K))
    (hτ : ∀ g, τ g = 1) : H1Zero τ :=
  (rpH1 K L₀).of_prodEquiv (triv2_iso τ hτ) (triv_h1 hm hSL) (triv_h1 hm hSL)

end Leaves

/-! ## Dropping trivial factors in context -/

section DropCtx

variable {K L : Type} [Field K] [Group L] {P X Y : Type} [AddCommGroup P] [Module K P]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] (H : RepProp K L)
  (π : Representation K L P) (ξ : Representation K L X) (υ : Representation K L Y)
  {τ τ' τ'' : Representation K L (Fin 2 → K)} (hτ : ∀ g, τ g = 1) (hτ' : ∀ g, τ' g = 1)
  (hτ'' : ∀ g, τ'' g = 1)

include hτ hτ' in
theorem drop_azz (h : H.P _ ξ) : H.P _ (tp ξ (tp τ τ')) :=
  H.of_prodEquiv (prodEquiv_right (trivL_iso τ hτ τ') ξ)
    (H.of_prodEquiv (trivR_iso τ' hτ' ξ) h h) (H.of_prodEquiv (trivR_iso τ' hτ' ξ) h h)

include hτ hτ' in
theorem drop_zaz (h : H.P _ ξ) : H.P _ (tp τ (tp ξ τ')) :=
  H.of_prodEquiv (trivL_iso τ hτ _)
    (H.of_prodEquiv (trivR_iso τ' hτ' ξ) h h) (H.of_prodEquiv (trivR_iso τ' hτ' ξ) h h)

include hτ hτ' in
theorem drop_zza (h : H.P _ ξ) : H.P _ (tp τ (tp τ' ξ)) :=
  H.of_prodEquiv (trivL_iso τ hτ _)
    (H.of_prodEquiv (trivL_iso τ' hτ' ξ) h h) (H.of_prodEquiv (trivL_iso τ' hτ' ξ) h h)

include hτ hτ' in
theorem drop_zzz (h : H.P _ τ'') : H.P _ (tp τ (tp τ' τ'')) :=
  drop_zza H τ'' hτ hτ' h

include hτ in
theorem dropP_z (h : H.P _ (tp π (tp ξ υ))) : H.P _ (tp π (tp τ (tp ξ υ))) :=
  H.of_prodEquiv (prodEquiv_right (trivL_iso τ hτ _) π) h h

include hτ in
theorem dropP_m (h : H.P _ (tp π (tp ξ υ))) : H.P _ (tp π (tp ξ (tp τ υ))) :=
  H.of_prodEquiv (prodEquiv_right (prodEquiv_right (trivL_iso τ hτ υ) ξ) π) h h

include hτ in
theorem dropP_r (h : H.P _ (tp π (tp ξ υ))) : H.P _ (tp π (tp ξ (tp υ τ))) :=
  H.of_prodEquiv (prodEquiv_right (prodEquiv_right (trivR_iso τ hτ υ) ξ) π) h h

include hτ hτ' in
theorem dropP_azz (h : H.P _ (tp π ξ)) : H.P _ (tp π (tp ξ (tp τ τ'))) :=
  H.of_prodEquiv (prodEquiv_right (prodEquiv_right (trivL_iso τ hτ τ') ξ) π)
    (H.of_prodEquiv (prodEquiv_right (trivR_iso τ' hτ' ξ) π) h h)
    (H.of_prodEquiv (prodEquiv_right (trivR_iso τ' hτ' ξ) π) h h)

include hτ hτ' in
theorem dropP_zaz (h : H.P _ (tp π ξ)) : H.P _ (tp π (tp τ (tp ξ τ'))) :=
  H.of_prodEquiv (prodEquiv_right (trivL_iso τ hτ _) π)
    (H.of_prodEquiv (prodEquiv_right (trivR_iso τ' hτ' ξ) π) h h)
    (H.of_prodEquiv (prodEquiv_right (trivR_iso τ' hτ' ξ) π) h h)

include hτ hτ' in
theorem dropP_zza (h : H.P _ (tp π ξ)) : H.P _ (tp π (tp τ (tp τ' ξ))) :=
  H.of_prodEquiv (prodEquiv_right (trivL_iso τ hτ _) π)
    (H.of_prodEquiv (prodEquiv_right (trivL_iso τ' hτ' ξ) π) h h)
    (H.of_prodEquiv (prodEquiv_right (trivL_iso τ' hτ' ξ) π) h h)

include hτ hτ' hτ'' in
theorem dropP_zzz (h : H.P _ π) : H.P _ (tp π (tp τ (tp τ' τ''))) := by
  have h1 : H.P _ (tp π τ'') := H.of_prodEquiv (trivR_iso τ'' hτ'' π) h h
  exact dropP_zza H π τ'' hτ hτ' h1

include hτ in
theorem dropQ (h : H.P _ (tp π ξ)) : H.P _ (tp (tp π τ) ξ) :=
  H.of_prodEquiv (prodEquiv_left (trivR_iso τ hτ π) ξ) h h

end DropCtx

/-! ## The facts used by the core -/

section Facts

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ} {L₀ : Subgroup (GL (Fin m) K)}
  {S : Type} [CommGroup S] {ν : S →* GL (Fin 2) K} {s₀ : S}
  (hν : ∀ s : ℕ × Bool,
    Function.Bijective (basic 2 ν s s₀ - (1 : (Fin 2 → K) →ₗ[K] (Fin 2 → K))))

omit [Fintype K] in
include hν in
theorem kZ (s : ℕ × Bool) : Function.Bijective (bZ L₀ ν s ((1 : L₀), s₀) - (1 : (Fin 2 → K) →ₗ[K] (Fin 2 → K))) := hν s

omit [Fintype K] in
theorem oA (s : ℕ × Bool) : bA L₀ (S := S) s ((1 : L₀), s₀) = 1 := bA_S s s₀

omit [Fintype K] in
theorem zr (s : ℕ × Bool) : ∀ g, ((bZ L₀ ν s).comp (MonoidHom.inl L₀ S)) g = 1 := bZ_inl s

variable (hm : 12 ≤ m) (hSL : slG K m ≤ L₀) (hGL : GLInputs L₀)

section LeviLeaves

variable (s₁ s₂ s₃ : ℕ × Bool)

include hGL in
omit [Fintype K] in
theorem fl_aaa : H1Zero (tp (bA L₀ (S := S) s₁) (tp (bA L₀ s₂) (bA L₀ s₃))) :=
  infl_h1 _ (by rw [tp_comp, tp_comp]; exact bas_cube_h1 hGL _ _ _)
    (by rw [tp_comp, tp_comp]; exact bas_h0_3 hGL _ _ _)

include hν in
omit [Fintype K] in
theorem fl_zaa : H1Zero (tp (bZ L₀ ν s₁) (tp (bA L₀ s₂) (bA L₀ s₃))) :=
  kill_h1 _ ((1 : L₀), s₀) (central s₀) (tp_kill_r _ _ _ (kZ hν _) (tp_one _ _ _ (oA _) (oA _)))

include hν in
omit [Fintype K] in
theorem fl_aza : H1Zero (tp (bA L₀ s₁) (tp (bZ L₀ ν s₂) (bA L₀ s₃))) :=
  kill_h1 _ ((1 : L₀), s₀) (central s₀) (tp_kill_l _ _ _ (oA _) (tp_kill_r _ _ _ (kZ hν _) (oA _)))

include hν in
omit [Fintype K] in
theorem fl_aaz : H1Zero (tp (bA L₀ s₁) (tp (bA L₀ s₂) (bZ L₀ ν s₃))) :=
  kill_h1 _ ((1 : L₀), s₀) (central s₀) (tp_kill_l _ _ _ (oA _) (tp_kill_l _ _ _ (oA _) (kZ hν _)))

include hm hSL hGL in
theorem fl_azz : H1Zero (tp (bA L₀ s₁) (tp (bZ L₀ ν s₂) (bZ L₀ ν s₃))) :=
  infl_h1 _ (by rw [tp_comp, tp_comp]; exact drop_azz (rpH1 K _) _ (zr _) (zr _) (bas_h1_1 (by omega) hSL _))
    (by rw [tp_comp, tp_comp]; exact drop_azz (rpH0 K _) _ (zr _) (zr _) (bas_h0_1 hGL _))

include hm hSL hGL in
theorem fl_zaz : H1Zero (tp (bZ L₀ ν s₁) (tp (bA L₀ s₂) (bZ L₀ ν s₃))) :=
  infl_h1 _ (by rw [tp_comp, tp_comp]; exact drop_zaz (rpH1 K _) _ (zr _) (zr _) (bas_h1_1 (by omega) hSL _))
    (by rw [tp_comp, tp_comp]; exact drop_zaz (rpH0 K _) _ (zr _) (zr _) (bas_h0_1 hGL _))

include hm hSL hGL in
theorem fl_zza : H1Zero (tp (bZ L₀ ν s₁) (tp (bZ L₀ ν s₂) (bA L₀ s₃))) :=
  infl_h1 _ (by rw [tp_comp, tp_comp]; exact drop_zza (rpH1 K _) _ (zr _) (zr _) (bas_h1_1 (by omega) hSL _))
    (by rw [tp_comp, tp_comp]; exact drop_zza (rpH0 K _) _ (zr _) (zr _) (bas_h0_1 hGL _))

include hm hSL in
theorem fl_zzz [Finite S] (hS : IsUnit (Nat.card S : K)) :
    H1Zero (tp (bZ L₀ ν s₁) (tp (bZ L₀ ν s₂) (bZ L₀ ν s₃))) :=
  infl_h1_triv _ (fun A => tp_one _ _ _ (bZ_A _ A) (tp_one _ _ _ (bZ_A _ A) (bZ_A _ A)))
    (by rw [tp_comp, tp_comp]; exact drop_zzz (rpH1 K _) (zr _) (zr _) (triv2_h1 (by omega) hSL _ (zr _)))
    (h1_of_card _ hS)

end LeviLeaves

variable {V V₁ V₂ V₃ : Type} [AddCommGroup V] [Module K V] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]

include hν hm hSL hGL in
/-- **Levi `H^1` of `T`** (`tensor:omega-cubic-cohomology`): "A summand with three `A` or `A^*` factors uses
cubic `H^1`. With two such factors and one `Z` factor, its nontrivial `S`-character kills
cohomology. With one `A` or `A^*` factor, use natural `H^1` when the character of the two `Z`
factors is trivial. With three `Z` factors, use the absence of homomorphisms from `GL(m, K)` to an
additive characteristic-2 group." Here the `S`-characters are replaced by the central element
`(1, s₀)` and by `|S|` invertible. -/
theorem levi_h1_ons [Finite S] (hS : IsUnit (Nat.card S : K))
    {ρ₁ : Representation K (L₀ × S) V₁} {ρ₂ : Representation K (L₀ × S) V₂}
    {ρ₃ : Representation K (L₀ × S) V₃} {e₁ e₂ e₃} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (h₁ : IsBlockZ L₀ ν ρ₁ e₁ a₁ b₁) (h₂ : IsBlockZ L₀ ν ρ₂ e₂ a₂ b₂)
    (h₃ : IsBlockZ L₀ ν ρ₃ e₃ a₃ b₃) : H1Zero (tp ρ₁ (tp ρ₂ ρ₃)) := by
  refine split₁ (rpH1 K _) h₁ _ ?_ ?_ ?_ <;> refine split₂ (rpH1 K _) h₂ _ _ ?_ ?_ ?_ <;>
    refine split₃ (rpH1 K _) h₃ _ _ ?_ ?_ ?_ <;>
    first
    | exact fl_aaa hGL _ _ _
    | exact fl_zaa hν _ _ _
    | exact fl_aza hν _ _ _
    | exact fl_aaz hν _ _ _
    | exact fl_azz hm hSL hGL _ _ _
    | exact fl_zaz hm hSL hGL _ _ _
    | exact fl_zza hm hSL hGL _ _ _
    | exact fl_zzz hm hSL _ _ _ hS

omit [Fintype K] in
include hν hGL in
/-- **Levi `H^2` of a factor** (`tensor:omega-cubic-cohomology`): "`H^2(L, J(T)) = 0`: the `A` and `A^*`
constituents of `J(T)` are natural or dual modules ..., and its `Z` constituents have nontrivial
`S`-character." -/
theorem levi_h2_ons [Finite S] (hS : IsUnit (Nat.card S : K)) {ρ : Representation K (L₀ × S) V}
    {e} {a b : ℕ} (h : IsBlockZ L₀ ν ρ e a b) : H2Zero ρ :=
  split₀ (rpH2 K _) h (infl_h2 hS _ (bas_h2 hGL _)) (kill_h2 _ ((1 : L₀), s₀) (central s₀) (kZ hν _))
    (infl_h2 hS _ (bas_h2 hGL _))


/-! ### Blocks of a three-block module -/

section BlkZ

variable {ρ : Representation K (L₀ × S) V} {e : V ≃ₗ[K] (Fin m → K) × ((Fin 2 → K) × (Fin m → K))}
  {a b : ℕ}

/-- The upper block `A^{[a]}`. -/
noncomputable def blkUZ (h : IsBlockZ L₀ ν ρ e a b) : BlkD ρ where
  B := Fin m → K
  σ := bA L₀ (a, false)
  p := LinearMap.fst K _ _ ∘ₗ e.toLinearMap
  i := e.symm.toLinearMap ∘ₗ LinearMap.inl K _ _
  hp g v := congrArg Prod.fst (h g v)

/-- The middle block `Z^{[a]}`. -/
noncomputable def blkMZ (h : IsBlockZ L₀ ν ρ e a b) : BlkD ρ where
  B := Fin 2 → K
  σ := bZ L₀ ν (a, false)
  p := LinearMap.fst K _ _ ∘ₗ LinearMap.snd K _ _ ∘ₗ e.toLinearMap
  i := e.symm.toLinearMap ∘ₗ LinearMap.inr K _ _ ∘ₗ LinearMap.inl K _ _
  hp g v := congrArg (fun x => x.2.1) (h g v)

/-- The lower block `(A^{[b]})^*`. -/
noncomputable def blkLZ (h : IsBlockZ L₀ ν ρ e a b) : BlkD ρ where
  B := Fin m → K
  σ := bA L₀ (b, true)
  p := LinearMap.snd K _ _ ∘ₗ LinearMap.snd K _ _ ∘ₗ e.toLinearMap
  i := e.symm.toLinearMap ∘ₗ LinearMap.inr K _ _ ∘ₗ LinearMap.inr K _ _
  hp g v := congrArg (fun x => x.2.2) (h g v)

/-- The block of weight `c`. -/
noncomputable def blkOfZ (h : IsBlockZ L₀ ν ρ e a b) : Fin 3 → BlkD ρ :=
  ![blkLZ h, blkMZ h, blkUZ h]

omit [Fintype K] in
theorem blkOfZ_bq (h : IsBlockZ L₀ ν ρ e a b) (c : Fin 3) :
    (blkOfZ h c).i ∘ₗ (blkOfZ h c).p = bq3 e c := by
  ext v
  fin_cases c <;> rfl

omit [Fintype K] in
theorem bq3_comm_Z (h : IsBlockZ L₀ ν ρ e a b) (g : L₀ × S) (c : Fin 3) :
    bq3 e c ∘ₗ ρ g = ρ g ∘ₗ bq3 e c :=
  bq3_comm e (ρ g) (bA L₀ (a, false) g) (bZ L₀ ν (a, false) g) (bA L₀ (b, true) g)
    (fun v => h g v) c

end BlkZ

include hν hm hSL in
/-- **Invariant tensors of two factors have weight two** (`tensor:omega-cubic-cohomology`: "a pairing has
weight two"): their components in `A ⊗ A`, `A^* ⊗ A^*` (no `SL_m`-invariants) and in a product of
an `A`-block with a `Z`-block (the element `(1, s₀)`) vanish. -/
theorem pairWt2_ons {Vi Vj : Type} [AddCommGroup Vi] [Module K Vi] [AddCommGroup Vj] [Module K Vj]
    {ρi : Representation K (L₀ × S) Vi} {ρj : Representation K (L₀ × S) Vj} {ei ej}
    {ai bi aj bj : ℕ} (hi : IsBlockZ L₀ ν ρi ei ai bi) (hj : IsBlockZ L₀ ν ρj ej aj bj)
    (η : Vi ⊗[K] Vj) (hη : ∀ g, tp ρi ρj g η = η) : PairWt2 ei ej η := by
  intro ci cj hc
  rw [← blkOfZ_bq hi ci, ← blkOfZ_bq hj cj]
  refine map_blk_zero _ _ ?_ η hη
  fin_cases ci <;> fin_cases cj <;> simp at hc
  · exact res_h0 _ (MonoidHom.inl _ _) (pair_h0 hSL (by omega) bi bj true)
  · exact kill_h0 _ ((1 : L₀), s₀) (tp_kill_l _ _ _ (oA _) (kZ hν _)).1
  · exact kill_h0 _ ((1 : L₀), s₀) (tp_kill_r _ _ _ (kZ hν _) (oA _)).1
  · exact kill_h0 _ ((1 : L₀), s₀) (tp_kill_r _ _ _ (kZ hν _) (oA _)).1
  · exact kill_h0 _ ((1 : L₀), s₀) (tp_kill_l _ _ _ (oA _) (kZ hν _)).1
  · exact res_h0 _ (MonoidHom.inl _ _) (pair_h0 hSL (by omega) ai aj false)

/-! ### The center -/

section CenterLeaves

variable (a b : ℕ) (s₁ s₂ s₃ : ℕ × Bool)

include hGL in
omit [Fintype K] in
theorem fc_aaa : H0Zero (tp (tp (bA L₀ (S := S) (a, true)) (bA L₀ (b, true)))
    (tp (bA L₀ s₁) (tp (bA L₀ s₂) (bA L₀ s₃)))) :=
  res_h0 _ (MonoidHom.inl _ _) (by
    simp only [tp_comp]
    exact (rpH0 K _).assoc _ _ _ (bas_quint_h0 hGL _ _ _ _ _))

include hν in
omit [Fintype K] in
theorem fc_zaa : H0Zero (tp (tp (bA L₀ (a, true)) (bA L₀ (b, true)))
    (tp (bZ L₀ ν s₁) (tp (bA L₀ s₂) (bA L₀ s₃)))) :=
  kill_h0 _ ((1 : L₀), s₀) (tp_kill_l _ _ _ (tp_one _ _ _ (oA _) (oA _))
    (tp_kill_r _ _ _ (kZ hν _) (tp_one _ _ _ (oA _) (oA _)))).1

include hν in
omit [Fintype K] in
theorem fc_aza : H0Zero (tp (tp (bA L₀ (a, true)) (bA L₀ (b, true)))
    (tp (bA L₀ s₁) (tp (bZ L₀ ν s₂) (bA L₀ s₃)))) :=
  kill_h0 _ ((1 : L₀), s₀) (tp_kill_l _ _ _ (tp_one _ _ _ (oA _) (oA _))
    (tp_kill_l _ _ _ (oA _) (tp_kill_r _ _ _ (kZ hν _) (oA _)))).1

include hν in
omit [Fintype K] in
theorem fc_aaz : H0Zero (tp (tp (bA L₀ (a, true)) (bA L₀ (b, true)))
    (tp (bA L₀ s₁) (tp (bA L₀ s₂) (bZ L₀ ν s₃)))) :=
  kill_h0 _ ((1 : L₀), s₀) (tp_kill_l _ _ _ (tp_one _ _ _ (oA _) (oA _))
    (tp_kill_l _ _ _ (oA _) (tp_kill_l _ _ _ (oA _) (kZ hν _)))).1

include hGL in
omit [Fintype K] in
theorem fc_azz : H0Zero (tp (tp (bA L₀ (a, true)) (bA L₀ (b, true)))
    (tp (bA L₀ s₁) (tp (bZ L₀ ν s₂) (bZ L₀ ν s₃)))) :=
  res_h0 _ (MonoidHom.inl _ _) (by
    simp only [tp_comp]
    exact dropP_azz (rpH0 K _) _ _ (zr _) (zr _) ((rpH0 K _).assoc _ _ _ (bas_h0_3 hGL _ _ _)))

include hGL in
omit [Fintype K] in
theorem fc_zaz : H0Zero (tp (tp (bA L₀ (a, true)) (bA L₀ (b, true)))
    (tp (bZ L₀ ν s₁) (tp (bA L₀ s₂) (bZ L₀ ν s₃)))) :=
  res_h0 _ (MonoidHom.inl _ _) (by
    simp only [tp_comp]
    exact dropP_zaz (rpH0 K _) _ _ (zr _) (zr _) ((rpH0 K _).assoc _ _ _ (bas_h0_3 hGL _ _ _)))

include hGL in
omit [Fintype K] in
theorem fc_zza : H0Zero (tp (tp (bA L₀ (a, true)) (bA L₀ (b, true)))
    (tp (bZ L₀ ν s₁) (tp (bZ L₀ ν s₂) (bA L₀ s₃)))) :=
  res_h0 _ (MonoidHom.inl _ _) (by
    simp only [tp_comp]
    exact dropP_zza (rpH0 K _) _ _ (zr _) (zr _) ((rpH0 K _).assoc _ _ _ (bas_h0_3 hGL _ _ _)))

include hm hSL in
theorem fc_zzz : H0Zero (tp (tp (bA L₀ (a, true)) (bA L₀ (b, true)))
    (tp (bZ L₀ ν s₁) (tp (bZ L₀ ν s₂) (bZ L₀ ν s₃)))) :=
  res_h0 _ (MonoidHom.inl _ _) (by
    simp only [tp_comp]
    exact dropP_zzz (rpH0 K _) _ (zr _) (zr _) (zr _) (pair_h0 hSL (by omega) a b true))

end CenterLeaves

include hν hm hSL hGL in
/-- **No invariant maps from the exterior-square center to the cubic module** (`tensor:omega-cubic-cohomology`): "three `A` or `A^*` factors give length-five odd invariants. Two such factors give a
nontrivial character from the remaining `Z` factor; one gives length-three odd invariants ...;
three `Z` factors give a tensor product of two dual natural modules." -/
theorem cen_h0_ons (a b : ℕ) {ρ₁ : Representation K (L₀ × S) V₁}
    {ρ₂ : Representation K (L₀ × S) V₂} {ρ₃ : Representation K (L₀ × S) V₃} {e₁ e₂ e₃}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} (h₁ : IsBlockZ L₀ ν ρ₁ e₁ a₁ b₁) (h₂ : IsBlockZ L₀ ν ρ₂ e₂ a₂ b₂)
    (h₃ : IsBlockZ L₀ ν ρ₃ e₃ a₃ b₃) :
    H0Zero (tp (tp (bA L₀ (a, true)) (bA L₀ (b, true))) (tp ρ₁ (tp ρ₂ ρ₃))) := by
  refine splitP₁ (rpH0 K _) h₁ _ _ ?_ ?_ ?_ <;> refine splitP₂ (rpH0 K _) h₂ _ _ _ ?_ ?_ ?_ <;>
    refine splitP₃ (rpH0 K _) h₃ _ _ _ ?_ ?_ ?_ <;>
    first
    | exact fc_aaa hGL a b _ _ _
    | exact fc_zaa hν a b _ _ _
    | exact fc_aza hν a b _ _ _
    | exact fc_aaz hν a b _ _ _
    | exact fc_azz hGL a b _ _ _
    | exact fc_zaz hGL a b _ _ _
    | exact fc_zza hGL a b _ _ _
    | exact fc_zzz hm hSL a b _ _ _

include hν hGL in
omit [Fintype K] in
/-- **`H^1` of the dual center parameters with one factor** (`tensor:omega-cubic-cohomology`: "For Ext into
`J(T)`, an `A` or `A^*` constituent gives cubic `H^1`, and a `Z` constituent has nontrivial
`S`-character"). -/
theorem cen_h1_ons (a b : ℕ) {ρ : Representation K (L₀ × S) V} {e} {a₀ b₀ : ℕ}
    (h : IsBlockZ L₀ ν ρ e a₀ b₀) :
    H1Zero (tp (tp (bA L₀ (a, true)) (bA L₀ (b, true))) ρ) :=
  splitP (rpH1 K _) h _
    (infl_h1 _ (by simp only [tp_comp]; exact (rpH1 K _).assoc _ _ _ (bas_cube_h1 hGL _ _ _))
      (by simp only [tp_comp]; exact (rpH0 K _).assoc _ _ _ (bas_h0_3 hGL _ _ _)))
    (kill_h1 _ ((1 : L₀), s₀) (central s₀) (tp_kill_l _ _ _ (tp_one _ _ _ (oA _) (oA _))
      (kZ hν _)))
    (infl_h1 _ (by simp only [tp_comp]; exact (rpH1 K _).assoc _ _ _ (bas_cube_h1 hGL _ _ _))
      (by simp only [tp_comp]; exact (rpH0 K _).assoc _ _ _ (bas_h0_3 hGL _ _ _)))

/-! ### The quotient of the radical -/

/-- The dual of the quotient radical parameters `W_a = (A ⊗ Z^*)^{[a]}`: `A^{[a]*} ⊗ Z^{[a]}`. -/
noncomputable abbrev parQ (L₀ : Subgroup (GL (Fin m) K)) (ν : S →* GL (Fin 2) K) (a : ℕ) :
    Representation K (L₀ × S) ((Fin m → K) ⊗[K] (Fin 2 → K)) :=
  tp (bA L₀ (a, true)) (bZ L₀ ν (a, false))

omit [Fintype K] in
include hν in
theorem parQ_kill (a : ℕ) :
    Function.Bijective (parQ L₀ ν a ((1 : L₀), s₀) -
      (1 : (Fin m → K) ⊗[K] (Fin 2 → K) →ₗ[K] (Fin m → K) ⊗[K] (Fin 2 → K))) :=
  tp_kill_l _ _ _ (oA _) (kZ hν _)

include hν hm hSL hGL in
/-- **`H^1` of `W_a^*` with one factor** (`tensor:omega-cubic-cohomology`: "an `A` or `A^*` target leaves the
nontrivial `S`-character of `W_a`; a `Z` target leaves a natural dual coefficient"). -/
theorem quo_h1_ons (a : ℕ) {ρ : Representation K (L₀ × S) V} {e} {a₀ b₀ : ℕ}
    (h : IsBlockZ L₀ ν ρ e a₀ b₀) : H1Zero (tp (parQ L₀ ν a) ρ) :=
  splitP (rpH1 K _) h _
    (kill_h1 _ ((1 : L₀), s₀) (central s₀) (tp_kill_r _ _ _ (parQ_kill hν a) (oA _)))
    (infl_h1 _ (by
        simp only [tp_comp]
        exact dropQ (rpH1 K _) _ _ (zr _) ((rpH1 K _).of_prodEquiv (trivR_iso _ (zr _) _)
          (bas_h1_1 (by omega) hSL _) (bas_h1_1 (by omega) hSL _)))
      (by
        simp only [tp_comp]
        exact dropQ (rpH0 K _) _ _ (zr _) ((rpH0 K _).of_prodEquiv (trivR_iso _ (zr _) _)
          (bas_h0_1 hGL _) (bas_h0_1 hGL _))))
    (kill_h1 _ ((1 : L₀), s₀) (central s₀) (tp_kill_r _ _ _ (parQ_kill hν a) (oA _)))

section QuoLeaves

variable (a : ℕ) (s₁ s₂ s₃ : ℕ × Bool)

include hν in
omit [Fintype K] in
theorem fq_aaa : H0Zero (tp (parQ L₀ ν a) (tp (bA L₀ s₁) (tp (bA L₀ s₂) (bA L₀ s₃)))) :=
  kill_h0 _ ((1 : L₀), s₀) (tp_kill_r _ _ _ (parQ_kill hν a)
    (tp_one _ _ _ (oA _) (tp_one _ _ _ (oA _) (oA _)))).1

include hGL in
omit [Fintype K] in
theorem fq_zaa : H0Zero (tp (parQ L₀ ν a) (tp (bZ L₀ ν s₁) (tp (bA L₀ s₂) (bA L₀ s₃)))) :=
  res_h0 _ (MonoidHom.inl _ _) (by
    simp only [tp_comp]
    exact dropQ (rpH0 K _) _ _ (zr _) (dropP_z (rpH0 K _) _ _ _ (zr _) (bas_h0_3 hGL _ _ _)))

include hGL in
omit [Fintype K] in
theorem fq_aza : H0Zero (tp (parQ L₀ ν a) (tp (bA L₀ s₁) (tp (bZ L₀ ν s₂) (bA L₀ s₃)))) :=
  res_h0 _ (MonoidHom.inl _ _) (by
    simp only [tp_comp]
    exact dropQ (rpH0 K _) _ _ (zr _) (dropP_m (rpH0 K _) _ _ _ (zr _) (bas_h0_3 hGL _ _ _)))

include hGL in
omit [Fintype K] in
theorem fq_aaz : H0Zero (tp (parQ L₀ ν a) (tp (bA L₀ s₁) (tp (bA L₀ s₂) (bZ L₀ ν s₃)))) :=
  res_h0 _ (MonoidHom.inl _ _) (by
    simp only [tp_comp]
    exact dropQ (rpH0 K _) _ _ (zr _) (dropP_r (rpH0 K _) _ _ _ (zr _) (bas_h0_3 hGL _ _ _)))

include hm hSL in
theorem fq_azz (b : ℕ) :
    H0Zero (tp (parQ L₀ ν a) (tp (bA L₀ (b, true)) (tp (bZ L₀ ν s₂) (bZ L₀ ν s₃)))) :=
  res_h0 _ (MonoidHom.inl _ _) (by
    simp only [tp_comp]
    exact dropQ (rpH0 K _) _ _ (zr _)
      (dropP_azz (rpH0 K _) _ _ (zr _) (zr _) (pair_h0 hSL (by omega) a b true)))

include hm hSL in
theorem fq_zaz (b : ℕ) :
    H0Zero (tp (parQ L₀ ν a) (tp (bZ L₀ ν s₁) (tp (bA L₀ (b, true)) (bZ L₀ ν s₃)))) :=
  res_h0 _ (MonoidHom.inl _ _) (by
    simp only [tp_comp]
    exact dropQ (rpH0 K _) _ _ (zr _)
      (dropP_zaz (rpH0 K _) _ _ (zr _) (zr _) (pair_h0 hSL (by omega) a b true)))

include hm hSL in
theorem fq_zza (b : ℕ) :
    H0Zero (tp (parQ L₀ ν a) (tp (bZ L₀ ν s₁) (tp (bZ L₀ ν s₂) (bA L₀ (b, true))))) :=
  res_h0 _ (MonoidHom.inl _ _) (by
    simp only [tp_comp]
    exact dropQ (rpH0 K _) _ _ (zr _)
      (dropP_zza (rpH0 K _) _ _ (zr _) (zr _) (pair_h0 hSL (by omega) a b true)))

include hGL in
omit [Fintype K] in
theorem fq_zzz : H0Zero (tp (parQ L₀ ν a) (tp (bZ L₀ ν s₁) (tp (bZ L₀ ν s₂) (bZ L₀ ν s₃)))) :=
  res_h0 _ (MonoidHom.inl _ _) (by
    simp only [tp_comp]
    exact dropQ (rpH0 K _) _ _ (zr _)
      (dropP_zzz (rpH0 K _) _ (zr _) (zr _) (zr _) (bas_h0_1 hGL _)))

end QuoLeaves

include hν hm hSL hGL in
/-- **No Levi maps from `W_a` to a product of blocks other than the special ones** (`tensor:omega-cubic-cohomology`: "The only possible maps into `T_d` have one matching `A` factor and two `Z` factors,
in weight four"): `Hom_L(W_a, T_β) = 0` unless `β` has one upper block and two middle blocks. -/
theorem quo_h0_ons (a : ℕ) {ρ₁ : Representation K (L₀ × S) V₁}
    {ρ₂ : Representation K (L₀ × S) V₂} {ρ₃ : Representation K (L₀ × S) V₃} {e₁ e₂ e₃}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} (h₁ : IsBlockZ L₀ ν ρ₁ e₁ a₁ b₁) (h₂ : IsBlockZ L₀ ν ρ₂ e₂ a₂ b₂)
    (h₃ : IsBlockZ L₀ ν ρ₃ e₃ a₃ b₃) (β : Fin 3 × Fin 3 × Fin 3) (hβ : ¬ SpecialB β) :
    H0Zero (tp (parQ L₀ ν a) (tp (blkOfZ h₁ β.1).σ
      (tp (blkOfZ h₂ β.2.1).σ (blkOfZ h₃ β.2.2).σ))) := by
  obtain ⟨c₁, c₂, c₃⟩ := β
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃
  · exact fq_aaa hν a _ _ _
  · exact fq_aaz hGL a _ _ _
  · exact fq_aaa hν a _ _ _
  · exact fq_aza hGL a _ _ _
  · exact fq_azz hm hSL a _ _ b₁
  · exact fq_aza hGL a _ _ _
  · exact fq_aaa hν a _ _ _
  · exact fq_aaz hGL a _ _ _
  · exact fq_aaa hν a _ _ _
  · exact fq_zaa hGL a _ _ _
  · exact fq_zaz hm hSL a _ _ b₂
  · exact fq_zaa hGL a _ _ _
  · exact fq_zza hm hSL a _ _ b₃
  · exact fq_zzz hGL a _ _ _
  · exact (hβ (by decide)).elim
  · exact fq_zaa hGL a _ _ _
  · exact (hβ (by decide)).elim
  · exact fq_zaa hGL a _ _ _
  · exact fq_aaa hν a _ _ _
  · exact fq_aaz hGL a _ _ _
  · exact fq_aaa hν a _ _ _
  · exact fq_aza hGL a _ _ _
  · exact (hβ (by decide)).elim
  · exact fq_aza hGL a _ _ _
  · exact fq_aaa hν a _ _ _
  · exact fq_aaz hGL a _ _ _
  · exact fq_aaa hν a _ _ _

end Facts

end GroupIso.W6CubH1
