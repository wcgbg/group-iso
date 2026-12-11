import GroupIso.ThreeTensor.Alg3.W8Cubic.KDetect
import GroupIso.ThreeTensor.Alg3.W6Cubic.Descent

/-!
# Prime-field descent of the detection, for one classical factor

A step of `GroupIso.W4Cubic.target_simple_detect` (`cubic:detection`, `cubic:field-descent`). In
the setting of `GroupIso.W6Cubic.triMap`: `F_p`-representations `V₁, V₂, V₃` of a group `G`,
identified additively with `K^n` (`|K| = p^f`) so that their Frobenius twists are given
`K`-representations `τ_i(r)`. The prime-field cubic module `T = V₁ ⊗ V₂ ⊗ V₃` decomposes, with its
pairing submodule `J(T)`, into the twisted components `T_{r,s} = K^n ⊗_K K^n ⊗_K K^n` of
`τ₁(0) ⊗ τ₂(r) ⊗ τ₃(s)` (`triMap_bijective`, `triMap_equivariant`, `mem_pairingSub_iff`).

* `fp_descent`: if every nonzero `K`-simple subquotient of a component not annihilated by `c`
  embeds in `T_{r,s}/J(T_{r,s})`, then every nonzero `F_p`-simple subquotient of `T` not
  annihilated by `c` embeds in `T/J(T)`. A simple `F_p`-subquotient of the `K`-space
  `⊕ T_{r,s}` is a constituent of the restriction of a `K`-simple subquotient
  (`sq_restrict`), which is isomorphic to one of a single component (`sq_of_iSup`); a nonzero map
  from that `K`-simple subquotient is injective, so it stays nonzero on the constituent
  (`cubic:field-descent`).
* `kill_single`, `kill_pair`, `kill_tprod_one`, `kill_one_tprod`, `kill_one_one`: an element of
  `F_p[G]` annihilating the prime-field modules `V`, `V ⊗ V'` annihilates their twisted
  components `K^n[a]`, `K^n[a] ⊗_K K^n[b]` (through `W6Cubic.pairMap`) and their products with
  the trivial line.
-/

namespace GroupIso.W8Cubic

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W6Cubic
open scoped TensorProduct

section Scalars

variable {p : ℕ} [Fact p.Prime] {K G : Type} [Field K] [Algebra (ZMod p) K]

/-- The coefficients of `c ∈ F_p[G]` in `K`. -/
noncomputable def cK (c : G →₀ ZMod p) : G →₀ K :=
  Finsupp.mapRange (algebraMap (ZMod p) K) (map_zero _) c

theorem gact_cK {V : Type} [AddCommGroup V] [Module K V] [Module (ZMod p) V]
    [IsScalarTower (ZMod p) K V] (A : G → V →ₗ[K] V) (c : G →₀ ZMod p) (x : V) :
    gact (resA (F := ZMod p) A) c x = gact A (cK c) x := by
  unfold gact cK
  rw [Finsupp.sum_mapRange_index (h := fun g a => a • A g x) (fun _ => zero_smul K _)]
  simp only [resA_apply, algebraMap_smul]

theorem addHom_zmod_smul {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y]
    [Module (ZMod p) Y] (Ψ : X →+ Y) (r : ZMod p) (x : X) : Ψ (r • x) = r • Ψ x := by
  rw [zmod_smul_eq, zmod_smul_eq, map_nsmul]

/-- `gact` commutes with an equivariant additive map. -/
theorem gact_addHom {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y]
    [Module (ZMod p) Y] (A : G → X →ₗ[ZMod p] X) (B : G → Y →ₗ[ZMod p] Y) (Θ : X →+ Y)
    (h : ∀ g x, Θ (A g x) = B g (Θ x)) (c : G →₀ ZMod p) (x : X) :
    gact B c (Θ x) = Θ (gact A c x) := by
  unfold gact
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [addHom_zmod_smul, h]

theorem gact_add {F V : Type} [Field F] [AddCommGroup V] [Module F V] (A : G → V →ₗ[F] V)
    (c : G →₀ F) (x y : V) : gact A c (x + y) = gact A c x + gact A c y := by
  unfold gact
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [map_add, smul_add]

theorem gact_zero {F V : Type} [Field F] [AddCommGroup V] [Module F V] (A : G → V →ₗ[F] V)
    (c : G →₀ F) : gact A c 0 = 0 := by
  unfold gact
  simp

end Scalars

section Kill

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Algebra (ZMod p) K]
  [Fintype K] {f n : ℕ} {G : Type} [Group G] {X Y : Type} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup Y] [Module (ZMod p) Y]

omit [Algebra (ZMod p) K] in
theorem fr_mod (hK : Fintype.card K = p ^ f) (r : ℕ) (x : K) : fr p r x = fr p (r % f) x := by
  rw [fr_apply, fr_apply]
  conv_lhs => rw [← Nat.mod_add_div r f, pow_add, pow_mul, pow_mul, ← hK]
  rw [FiniteField.pow_card_pow]

omit [Algebra (ZMod p) K] in
theorem fv_mod (hK : Fintype.card K = p ^ f) (r : ℕ) (v : Fin n → K) :
    fv p r v = fv p (r % f) v := by
  funext i
  exact fr_mod hK r (v i)

/-- The twisted coordinates `x ↦ e(x)^{[a]}`, as an additive map. -/
noncomputable def twAdd (eX : X ≃+ (Fin n → K)) (a : ℕ) : X →+ (Fin n → K) where
  toFun x := fv p a (eX x)
  map_zero' := by funext i; simp [fv]
  map_add' x y := by rw [map_add, fv_add]

/-- **Twisted components of a natural module.** If `c ∈ F_p[G]` annihilates `X`, it annihilates
the twisted component `K^n[a]` of `τ_X(a)`. -/
theorem kill_single (eX : X ≃+ (Fin n → K)) (ρX : Representation (ZMod p) G X)
    (τX : ℕ → Representation K G (Fin n → K))
    (hX : ∀ r g x, fv p r (eX (ρX g x)) = τX r g (fv p r (eX x))) (c : G →₀ ZMod p)
    (hc : ∀ x, gact (fun g => ρX g) c x = 0) (a : ℕ) (w : Fin n → K) :
    gact (fun g => τX a g) (cK c) w = 0 := by
  obtain ⟨v, rfl⟩ := fv_surjective (K := K) (n := n) a w
  obtain ⟨x, rfl⟩ := eX.surjective v
  rw [← gact_cK]
  have := gact_addHom (fun g => ρX g) (resA (F := ZMod p) fun g => τX a g) (twAdd eX a)
    (fun g x => hX a g x) c x
  exact this.trans (by rw [hc x]; exact map_zero _)

/-- **Twisted components of a product of two natural modules** (through `W6Cubic.pairMap`). If
`c ∈ F_p[G]` annihilates `X ⊗_{F_p} Y`, it annihilates `K^n[a] ⊗_K K^n[b]`. -/
theorem kill_pair (hK : Fintype.card K = p ^ f) (hf : 0 < f) (eX : X ≃+ (Fin n → K))
    (eY : Y ≃+ (Fin n → K)) (ρX : Representation (ZMod p) G X)
    (ρY : Representation (ZMod p) G Y) (τX τY : ℕ → Representation K G (Fin n → K))
    (hX : ∀ r g x, fv p r (eX (ρX g x)) = τX r g (fv p r (eX x)))
    (hY : ∀ r g y, fv p r (eY (ρY g y)) = τY r g (fv p r (eY y))) (c : G →₀ ZMod p)
    (hc : ∀ η, gact (fun g => (ρX.tprod ρY) g) c η = 0) (a b : ℕ)
    (w : (Fin n → K) ⊗[K] (Fin n → K)) :
    gact (fun g => ((τX a).tprod (τY b)) g) (cK c) w = 0 := by
  set i : Fin f := ⟨b % f, Nat.mod_lt _ hf⟩
  let Θ : X ⊗[ZMod p] Y →+ (Fin n → K) ⊗[K] (Fin n → K) :=
    (Pi.evalAddMonoidHom (fun _ : Fin f => (Fin n → K) ⊗[K] (Fin n → K)) i).comp
      (pairMap f eX eY a)
  have hΘ : ∀ g η, Θ ((ρX.tprod ρY) g η) = ((τX a).tprod (τY b)) g (Θ η) := by
    intro g η
    induction η using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y =>
      show pairMap f eX eY a ((ρX.tprod ρY) g (x ⊗ₜ y)) i =
        ((τX a).tprod (τY b)) g (pairMap f eX eY a (x ⊗ₜ y) i)
      rw [Representation.tprod_apply, TensorProduct.map_tmul, pairMap_tmul, pairMap_tmul,
        Representation.tprod_apply, TensorProduct.map_tmul]
      show fv p a (eX (ρX g x)) ⊗ₜ fv p (b % f) (eY (ρY g y)) =
        τX a g (fv p a (eX x)) ⊗ₜ τY b g (fv p (b % f) (eY y))
      rw [← fv_mod hK, ← fv_mod hK, hX, hY]
  obtain ⟨η, hη⟩ := (pairMap_bijective (f := f) eX eY hK a).2 (Pi.single i w)
  have hw : Θ η = w := by
    show pairMap f eX eY a η i = w
    rw [hη, Pi.single_eq_same]
  rw [← hw, ← gact_cK]
  have := gact_addHom (fun g => (ρX.tprod ρY) g)
    (resA (F := ZMod p) fun g => ((τX a).tprod (τY b)) g) Θ hΘ c η
  exact this.trans (by rw [hc η]; exact map_zero _)

end Kill

section KillOne

variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]

theorem kill_tprod_one (ρ : Representation K G V) (c : G →₀ K)
    (hc : ∀ v, gact (fun g => ρ g) c v = 0) (w : V ⊗[K] (Fin 1 → K)) :
    gact (fun g => (ρ.tprod (1 : Representation K G (Fin 1 → K))) g) c w = 0 := by
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => rw [gact_add, hu, hv, add_zero]
  | tmul v t =>
    have : gact (fun g => (ρ.tprod (1 : Representation K G (Fin 1 → K))) g) c (v ⊗ₜ t) =
        (TensorProduct.mk K V (Fin 1 → K)).flip t (gact (fun g => ρ g) c v) := by
      unfold gact
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun g _ => ?_
      simp [Representation.tprod_apply, TensorProduct.smul_tmul']
    rw [this, hc, map_zero]

theorem kill_one_tprod (ρ : Representation K G V) (c : G →₀ K)
    (hc : ∀ v, gact (fun g => ρ g) c v = 0) (w : (Fin 1 → K) ⊗[K] V) :
    gact (fun g => ((1 : Representation K G (Fin 1 → K)).tprod ρ) g) c w = 0 := by
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => rw [gact_add, hu, hv, add_zero]
  | tmul t v =>
    have : gact (fun g => ((1 : Representation K G (Fin 1 → K)).tprod ρ) g) c (t ⊗ₜ v) =
        (TensorProduct.mk K (Fin 1 → K) V) t (gact (fun g => ρ g) c v) := by
      unfold gact
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun g _ => ?_
      simp [Representation.tprod_apply]
    rw [this, hc, map_zero]

theorem kill_one_one (c : G →₀ K) (hc : c.sum (fun _ a => a) = 0)
    (w : (Fin 1 → K) ⊗[K] (Fin 1 → K)) :
    gact (fun g => ((1 : Representation K G (Fin 1 → K)).tprod
      (1 : Representation K G (Fin 1 → K))) g) c w = 0 := by
  have h1 : ∀ g, ((1 : Representation K G (Fin 1 → K)).tprod
      (1 : Representation K G (Fin 1 → K))) g w = w := fun g => by
    simp [Representation.tprod_apply]
  have : gact (fun g => ((1 : Representation K G (Fin 1 → K)).tprod
      (1 : Representation K G (Fin 1 → K))) g) c w = (c.sum fun _ a => a) • w := by
    unfold gact
    simp only [h1]
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
  rw [this, hc, zero_smul]

end KillOne

section Descent

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Algebra (ZMod p) K]
  [Fintype K] {f n : ℕ} {G : Type} [Group G] {V₁ V₂ V₃ : Type} [AddCommGroup V₁]
  [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂] [AddCommGroup V₃]
  [Module (ZMod p) V₃]

/-- The direct sum `⊕_{r,s} T_{r,s}` of the twisted components. -/
abbrev Comps (K : Type) [Field K] (f n : ℕ) : Type := Fin f × Fin f → Tgt K n

variable (τ₁ τ₂ τ₃ : ℕ → Representation K G (Fin n → K))

/-- The action on `⊕_{r,s} T_{r,s}`: `τ₁(0) ⊗ τ₂(r) ⊗ τ₃(s)` on the component `(r, s)`. -/
noncomputable def compsA (g : G) : Comps K f n →ₗ[K] Comps K f n :=
  LinearMap.pi fun rs => (cubeRep (τ₁ 0) (τ₂ rs.1) (τ₃ rs.2) g).comp (LinearMap.proj rs)

/-- The pairing submodules of the components. -/
noncomputable def compsJ : Submodule K (Comps K f n) :=
  Submodule.pi Set.univ fun rs => pairingSub (τ₁ 0) (τ₂ rs.1) (τ₃ rs.2)

variable {τ₁ τ₂ τ₃}

omit [CharP K p] [Algebra (ZMod p) K] [Fintype K] in
theorem pairingSub_inv {k : Type} [Field k] {W₁ W₂ W₃ : Type} [AddCommGroup W₁] [Module k W₁]
    [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃]
    (σ₁ : Representation k G W₁) (σ₂ : Representation k G W₂) (σ₃ : Representation k G W₃) :
    Inv (fun g => cubeRep σ₁ σ₂ σ₃ g) (pairingSub σ₁ σ₂ σ₃) := by
  intro g x hx
  obtain ⟨w, rfl⟩ := hx
  exact ⟨paramRep _ _ _ g w, by rw [← LinearMap.comp_apply, pairingMap_equivariant]; rfl⟩

omit [CharP K p] [Algebra (ZMod p) K] [Fintype K] in
theorem compsJ_inv : Inv (fun g => compsA (f := f) τ₁ τ₂ τ₃ g) (compsJ τ₁ τ₂ τ₃) := by
  intro g x hx rs _
  exact pairingSub_inv _ _ _ g _ (hx rs (Set.mem_univ _))

omit [Fintype K] in
/-- **Detection on the direct sum of the components**: from detection on each component. -/
theorem comps_detect (c : G →₀ K)
    (hcomp : ∀ (r s : Fin f) (N P : Submodule K (Tgt K n)),
      SQ (fun g => cubeRep (τ₁ 0) (τ₂ r) (τ₃ s) g) N P → N ≠ P →
      (∃ x ∈ N, gact (fun g => cubeRep (τ₁ 0) (τ₂ r) (τ₃ s) g) c x ∉ P) →
      ∃ φ, Emb (fun g => cubeRep (τ₁ 0) (τ₂ r) (τ₃ s) g)
        (fun g => cubeRep (τ₁ 0) (τ₂ r) (τ₃ s) g) N P (pairingSub (τ₁ 0) (τ₂ r) (τ₃ s)) φ)
    {N P : Submodule K (Comps K f n)} (hs : SQ (fun g => compsA τ₁ τ₂ τ₃ g) N P) (hne : N ≠ P)
    (hcN : ∃ x ∈ N, gact (fun g => compsA τ₁ τ₂ τ₃ g) c x ∉ P) :
    ∃ φ, Emb (fun g => compsA τ₁ τ₂ τ₃ g) (fun g => compsA τ₁ τ₂ τ₃ g) N P
      (compsJ (f := f) τ₁ τ₂ τ₃) φ := by
  classical
  let W : Fin f × Fin f → Submodule K (Comps K f n) := fun rs =>
    LinearMap.range (LinearMap.single K (fun _ : Fin f × Fin f => Tgt K n) rs)
  have hsingle : ∀ (rs : Fin f × Fin f) g (w : Tgt K n), compsA τ₁ τ₂ τ₃ g (Pi.single rs w) =
      Pi.single rs (cubeRep (τ₁ 0) (τ₂ rs.1) (τ₃ rs.2) g w) := by
    intro rs g w
    funext rs'
    by_cases h : rs' = rs
    · subst h; simp [compsA]
    · simp [compsA, h]
  have hW : ∀ rs, Inv (fun g => compsA τ₁ τ₂ τ₃ g) (W rs) := by
    rintro rs g _ ⟨w, rfl⟩
    exact ⟨_, (hsingle rs g w).symm⟩
  have hbot : Inv (fun g => compsA τ₁ τ₂ τ₃ g) (⊥ : Submodule K (Comps K f n)) := by
    intro g x hx
    rw [(Submodule.mem_bot K).1 hx, map_zero]
    exact Submodule.zero_mem _
  have hle : N ≤ ⊥ ⊔ ⨆ rs ∈ (Finset.univ : Finset (Fin f × Fin f)), W rs := by
    intro x _
    refine Submodule.mem_sup_right ?_
    rw [show x = ∑ rs, Pi.single rs (x rs) from (Finset.univ_sum_single x).symm]
    exact Submodule.sum_mem _ fun rs _ => Submodule.mem_iSup_of_mem rs
      (Submodule.mem_iSup_of_mem (Finset.mem_univ _) ⟨x rs, rfl⟩)
  obtain ⟨rs, -, N₁, P₁, -, hN₁W, hs₁, hne₁, hiso₁⟩ :=
    sq_of_iSup W hW hbot Finset.univ (fun _ _ => bot_le) N P hs hne bot_le hle
  -- the projection to the component
  set π := LinearMap.proj (R := K) (φ := fun _ : Fin f × Fin f => Tgt K n) rs
  have hπ : ∀ g x, π (compsA τ₁ τ₂ τ₃ g x) = cubeRep (τ₁ 0) (τ₂ rs.1) (τ₃ rs.2) g (π x) :=
    fun g x => rfl
  have hWπ : ∀ x ∈ W rs, x = Pi.single rs (π x) := by
    rintro _ ⟨w, rfl⟩
    simp [π]
  have hiso₂ : SQIso (fun g => compsA τ₁ τ₂ τ₃ g) N₁ P₁
      (fun g => cubeRep (τ₁ 0) (τ₂ rs.1) (τ₃ rs.2) g) (N₁.map π) (P₁.map π) := by
    refine ⟨π, fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨?_, fun h => ⟨x, h, rfl⟩⟩,
      fun y hy => ?_, fun g x _ => by rw [hπ, sub_self]; exact Submodule.zero_mem _⟩
    · rintro ⟨q, hq, he⟩
      have hx' := hWπ x (hN₁W hx)
      have hq' := hWπ q (hN₁W (hs₁.le hq))
      rw [hx', ← he, ← hq']
      exact hq
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, by rw [sub_self]; exact Submodule.zero_mem _⟩
  have hs₂ : SQ (fun g => cubeRep (τ₁ 0) (τ₂ rs.1) (τ₃ rs.2) g) (N₁.map π) (P₁.map π) :=
    hs₁.of_sqIso hiso₂ (Submodule.map_mono hs₁.le) (inv_map π hπ hs₁.invN)
      (inv_map π hπ hs₁.invP)
  have hiso := sqIso_trans hs₁.le hiso₁ hiso₂
  obtain ⟨φ₀, hφ₀⟩ := hcomp rs.1 rs.2 _ _ hs₂ (ne_of_sqIso hs hne hiso)
    (gact_sqIso hs.invN hiso c hcN)
  obtain ⟨φ₁, hφ₁⟩ := emb_of_sqIso hs.le hiso hφ₀
  refine ⟨_, emb_post (LinearMap.single K (fun _ : Fin f × Fin f => Tgt K n) rs)
    (fun g w => (hsingle rs g w).symm) (fun w => ⟨fun h => ?_, fun h => ?_⟩) hφ₁⟩
  · have := h rs (Set.mem_univ _)
    simpa using this
  · intro rs' _
    by_cases hr : rs' = rs
    · subst hr; simpa using h
    · simp [hr]

variable (e₁ : V₁ ≃+ (Fin n → K)) (e₂ : V₂ ≃+ (Fin n → K)) (e₃ : V₃ ≃+ (Fin n → K))
  {ρ₁ : Representation (ZMod p) G V₁} {ρ₂ : Representation (ZMod p) G V₂}
  {ρ₃ : Representation (ZMod p) G V₃}

/-- **Prime-field descent of the detection, one factor** (`cubic:field-descent`). If every nonzero
`K`-simple subquotient of a twisted component not annihilated by `c` embeds in the quotient of the
component by its pairing submodule, then every nonzero `F_p`-simple subquotient of
`T = V₁ ⊗ V₂ ⊗ V₃` not annihilated by `c` embeds in `T/J(T)`. -/
theorem fp_descent (hK : Fintype.card K = p ^ f) (hτ : TwistOK e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ τ₁ τ₂ τ₃)
    (c : G →₀ ZMod p)
    (hcomp : ∀ (r s : Fin f) (N P : Submodule K (Tgt K n)),
      SQ (fun g => cubeRep (τ₁ 0) (τ₂ r) (τ₃ s) g) N P → N ≠ P →
      (∃ x ∈ N, gact (fun g => cubeRep (τ₁ 0) (τ₂ r) (τ₃ s) g) (cK c) x ∉ P) →
      ∃ φ, Emb (fun g => cubeRep (τ₁ 0) (τ₂ r) (τ₃ s) g)
        (fun g => cubeRep (τ₁ 0) (τ₂ r) (τ₃ s) g) N P (pairingSub (τ₁ 0) (τ₂ r) (τ₃ s)) φ)
    {N P : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃))}
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) N P) (hne : N ≠ P)
    (hcN : ∃ x ∈ N, gact (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) c x ∉ P) :
    ∃ φ, Emb (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) N P
      (pairingSub ρ₁ ρ₂ ρ₃) φ := by
  classical
  have : Finite (Tgt K n) := Module.finite_of_finite K
  have : Finite (Comps K f n) := Pi.finite
  have : FiniteDimensional (ZMod p) (Comps K f n) := Module.Finite.of_finite
  -- the decomposition
  let Φa : V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃) ≃+ Comps K f n :=
    AddEquiv.ofBijective (triMap f e₁ e₂ e₃) (triMap_bijective e₁ e₂ e₃ hK)
  let Φ : V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃) ≃ₗ[ZMod p] Comps K f n :=
    Φa.toLinearEquiv fun r x => addHom_zmod_smul Φa.toAddMonoidHom r x
  have hΦ : ∀ t, Φ t = triMap f e₁ e₂ e₃ t := fun t => rfl
  have hΦe : ∀ g t, Φ (cubeRep ρ₁ ρ₂ ρ₃ g t) =
      resA (F := ZMod p) (fun g => compsA τ₁ τ₂ τ₃ g) g (Φ t) := by
    intro g t
    funext rs
    rw [hΦ, resA_apply, hΦ]
    exact triMap_equivariant hτ g t rs.1 rs.2
  have hΦJ : ∀ t, Φ t ∈ compsJ τ₁ τ₂ τ₃ ↔ t ∈ pairingSub ρ₁ ρ₂ ρ₃ := by
    intro t
    rw [mem_pairingSub_iff hK hτ]
    exact ⟨fun h r s => h (r, s) (Set.mem_univ _), fun h rs _ => h rs.1 rs.2⟩
  -- transport to the components
  have hiso₁ := sqIso_of_equiv Φ hΦe N P
  have hs₁ := hs.of_sqIso hiso₁ (Submodule.map_mono hs.le) (inv_map_equiv Φ hΦe hs.invN)
    (inv_map_equiv Φ hΦe hs.invP)
  have hne₁ := ne_of_sqIso hs hne hiso₁
  have hc₁ := gact_sqIso hs.invN hiso₁ c hcN
  -- a `K`-simple subquotient containing the constituent
  obtain ⟨N', P', Y, hsK, hneK, hPY, hYN, hsY, hisoY⟩ :=
    sq_restrict (A := fun g => compsA τ₁ τ₂ τ₃ g) hs₁ hne₁
  have hcY := gact_sqIso hs₁.invN hisoY c hc₁
  have hcK : ∃ x ∈ N', gact (fun g => compsA τ₁ τ₂ τ₃ g) (cK c) x ∉ P' := by
    obtain ⟨y, hy, hcy⟩ := hcY
    exact ⟨y, hYN hy, by rw [← gact_cK]; exact hcy⟩
  obtain ⟨φM, h1, h2, h3⟩ := comps_detect (cK c) hcomp hsK hneK hcK
  -- the map stays nonzero on the constituent
  have hEY : Emb (resA (F := ZMod p) fun g => compsA τ₁ τ₂ τ₃ g)
      (resA (F := ZMod p) fun g => compsA τ₁ τ₂ τ₃ g) Y (P'.restrictScalars (ZMod p))
      ((compsJ τ₁ τ₂ τ₃).restrictScalars (ZMod p)) (φM.restrictScalars (ZMod p)) := by
    refine ⟨fun x hx => h1 x hx, fun g x hx => h2 g x (hYN hx), ?_⟩
    let X : Submodule K (Comps K f n) := N' ⊓ (compsJ τ₁ τ₂ τ₃).comap φM
    have hX : Inv (fun g => compsA τ₁ τ₂ τ₃ g) X := by
      intro g x hx
      refine ⟨hsK.invN g x hx.1, ?_⟩
      show φM (compsA τ₁ τ₂ τ₃ g x) ∈ compsJ τ₁ τ₂ τ₃
      have e : φM (compsA τ₁ τ₂ τ₃ g x) = (φM (compsA τ₁ τ₂ τ₃ g x) -
          compsA τ₁ τ₂ τ₃ g (φM x)) + compsA τ₁ τ₂ τ₃ g (φM x) := by abel
      rw [e]
      exact Submodule.add_mem _ (h2 g x hx.1) (compsJ_inv g _ hx.2)
    rcases hsK.simple X (le_inf hsK.le fun x hx => h1 x hx) inf_le_left hX with hXP | hXN
    · obtain ⟨y, hy, hyP⟩ := IsConcreteLE.exists_of_lt hPY
      refine ⟨y, hy, fun hyJ => hyP ?_⟩
      show y ∈ P'
      rw [← hXP]
      exact ⟨hYN hy, hyJ⟩
    · exfalso
      obtain ⟨x, hx, hxJ⟩ := h3
      exact hxJ (hXN ▸ hx : x ∈ X).2
  obtain ⟨φ₁, hφ₁⟩ := emb_of_sqIso hs₁.le hisoY hEY
  obtain ⟨φ₂, hφ₂⟩ := emb_of_sqIso hs.le hiso₁ hφ₁
  refine ⟨_, emb_post Φ.symm.toLinearMap (fun g w => ?_) (fun w => ?_) hφ₂⟩
  · show Φ.symm _ = _
    apply Φ.injective
    rw [LinearEquiv.apply_symm_apply, hΦe]
    simp
  · show Φ.symm w ∈ _ ↔ _
    rw [← hΦJ, LinearEquiv.apply_symm_apply]
    rfl

end Descent

end GroupIso.W8Cubic
