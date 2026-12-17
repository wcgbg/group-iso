import GroupIso.ThreeTensor.Alg3.W10Ax.Low
import GroupIso.Cited.Structural.SteinbergSquare

/-!
# Actual submodules with one type outside degree two, partition `2 + 1`

`cubic_witness_two_one` (`cubic:socle-witness`, `cubic:detection`, `cubic:field-descent`; the step of
`cubic:detection` used by `GroupIso.W9Cubic.two_one_detect`): for the prime-field cubic module
`T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃` of the cover of an explicit central product, with two positions on
one factor `G_j` and the third on another factor `G_k`, every simple subquotient `N/P` of `T` not
occurring in degree at most two lies in an actual submodule `Q ≤ T` all of whose simple
subquotients occur in degree at most two or are isomorphic to `N/P`. In wave 9 this was the
derived-form axiom `Cited.steinberg_cubic_witness_two_one`; it is now proved from
`W10Ax.square_witness` (the cited `Cited.steinberg_square_witness_eqTwist` and
`Cited.steinberg_twistProduct_absIrred`: the square constituents and their absolute irreducibility, [GuralnickTiep2005, §3.2] with [SteinbergLectures, Thms 41, 43], over the
defining field `K = K_j`).

Proof (the paper's argument, `cubic:detection`, `cubic:field-descent`, over `K_j` instead of an
algebraic closure). Write `A = V_a ⊗ V_b` for the two positions on `G_j` and `B` for the third.
Over `K`, `A` is the sum of the twisted squares `S_s = V^{[0]} ⊗_K V^{[s]}` (`W6Cubic.pairMap`),
so `T ≅ (⊕_s S_s) ⊗_K (K ⊗_{F_p} B)` (`cbEquiv`). `witness_K` applies `witness_core`:

* `h_ax`: a type of `S_s` outside degree one is absolutely irreducible and lies in an actual
  square submodule with no other such type (`W10Ax.square_witness`);
* `h_low`: a constituent of a layer `(N_U/P_U) ⊗ C` of a trivial or twisted natural type is a
  constituent of `B` (`trivial_tensor`) or of `V_j ⊗_{F_p} B` (through the Frobenius coordinate
  map `fv r`), hence occurs in degree at most two (`hdegB`, `hdegN`).

`witness_concrete` supplies the data for a factor of a central product; `cubic_witness_two_one`
treats the three arrangements of the positions.
-/

namespace GroupIso.W10Ax

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.W5Cubic GroupIso.W6Cubic
  GroupIso.Deg2 Matrix
open scoped TensorProduct

section KLevel

variable {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Fintype K] [CharP K q]
  [Algebra (ZMod q) K] {n f : ℕ}

/-- **The witness over the defining field of the repeated factor** (`cubic:socle-witness`, `cubic:detection`, `cubic:field-descent`). `F` is a stable classical form over `K` (`|K| = q^f`), `π` maps the
group onto `F.derived`, `V_a`, `V_b` are prime-field representations identified with `K^n` so that
their Frobenius twists are the twisted modules `V^{[r]}` (or duals) through `π`, `B` is a simple
prime-field representation, and the group acts on `T ≅ (V_a ⊗ V_b) ⊗ B` through elements acting
on one side only (`hsplit`). If every simple subquotient of `T` isomorphic to a simple
subquotient of `B` or of a twisted natural or dual module tensored with `B` has `Deg`, then
every simple subquotient of `T` without `Deg` lies in an actual submodule `Q` all of whose simple
subquotients have `Deg` or are isomorphic to it. -/
theorem witness_K (hK : Fintype.card K = q ^ f) (F : ClForm K n) (hV : F.Valid)
    (hS : F.Stable) {G : Type} [Group G] (π : G →* F.derived) (hπ : Function.Surjective π)
    {Va Vb B T : Type} [AddCommGroup Va] [Module (ZMod q) Va] [AddCommGroup Vb]
    [Module (ZMod q) Vb] [AddCommGroup B] [Module (ZMod q) B] [FiniteDimensional (ZMod q) B]
    [Nontrivial B] [AddCommGroup T] [Module (ZMod q) T]
    (ρa : Representation (ZMod q) G Va) (ρb : Representation (ZMod q) G Vb)
    (ρB : Representation (ZMod q) G B) (ρT : Representation (ZMod q) G T)
    (ea : Va ≃+ (Fin n → K)) (eb : Vb ≃+ (Fin n → K)) (ba bb : Bool)
    (twa : ∀ r x v, fv q r (ea (ρa x v)) = ((oneRep q F (r, ba)).comp π) x (fv q r (ea v)))
    (twb : ∀ r x v, fv q r (eb (ρb x v)) = ((oneRep q F (r, bb)).comp π) x (fv q r (eb v)))
    (hB : ∀ U : Submodule (ZMod q) B, (∀ g, ∀ x ∈ U, ρB g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hsplit : ∀ g, ∃ g₁ g₂, π g₁ = π g ∧ ρB g₁ = 1 ∧ π g₂ = 1 ∧ ρB g₂ = ρB g)
    (e : (Va ⊗[ZMod q] Vb) ⊗[ZMod q] B ≃ₗ[ZMod q] T)
    (he : ∀ x t, e (TensorProduct.map ((ρa.tprod ρb) x) (ρB x) t) = ρT x (e t))
    (Deg : Submodule (ZMod q) T → Submodule (ZMod q) T → Prop)
    (hdegB : ∀ N₃ P₃ : Submodule (ZMod q) T, SQ (fun g => ρT g) N₃ P₃ →
      ∀ N' P' : Submodule (ZMod q) B, SQ (fun g => ρB g) N' P' → N' ≠ P' →
        SQIso (fun g => ρT g) N₃ P₃ (fun g => ρB g) N' P' → Deg N₃ P₃)
    (hdegN : ∀ (r : ℕ) (d : Bool) (N₃ P₃ : Submodule (ZMod q) T), SQ (fun g => ρT g) N₃ P₃ →
      ∀ N' P' : Submodule (ZMod q) ((Fin n → K) ⊗[ZMod q] B),
        SQ (fun g => TensorProduct.map ((oneRep q F (r, d) (π g)).restrictScalars (ZMod q))
          (ρB g)) N' P' → N' ≠ P' →
        SQIso (fun g => ρT g) N₃ P₃ (fun g => TensorProduct.map
          ((oneRep q F (r, d) (π g)).restrictScalars (ZMod q)) (ρB g)) N' P' → Deg N₃ P₃)
    (N P : Submodule (ZMod q) T) (hs : SQ (fun g => ρT g) N P) (hne : N ≠ P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule (ZMod q) T, Inv (fun g => ρT g) Q ∧
      (∃ N' P', N' ≤ Q ∧ SQ (fun g => ρT g) N' P' ∧ N' ≠ P' ∧
        SQIso (fun g => ρT g) N' P' (fun g => ρT g) N P) ∧
      ∀ N' P', N' ≤ Q → SQ (fun g => ρT g) N' P' → N' ≠ P' →
        Deg N' P' ∨ SQIso (fun g => ρT g) N' P' (fun g => ρT g) N P := by
  classical
  have : Module.Finite (ZMod q) K := Module.Finite.of_finite
  -- the twisted squares
  let AS : Fin f → G → (Fin n → K) ⊗[K] (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] (Fin n → K) :=
    fun s g => ((oneRep q F ((0 : ℕ), ba)).tprod (oneRep q F ((s : ℕ), bb))) (π g)
  -- `A ≅ ⊕_s S_s`
  let Φa : Va ⊗[ZMod q] Vb ≃+ (Fin f → (Fin n → K) ⊗[K] (Fin n → K)) :=
    AddEquiv.ofBijective (pairMap f ea eb 0) (pairMap_bijective ea eb hK 0)
  let Φ₁ : Va ⊗[ZMod q] Vb ≃ₗ[ZMod q] (Fin f → (Fin n → K) ⊗[K] (Fin n → K)) :=
    Φa.toLinearEquiv fun r x => addHom_zmod_smul Φa.toAddMonoidHom r x
  have hΦ₁ : ∀ g η, Φ₁ ((ρa.tprod ρb) g η) = piFam AS g (Φ₁ η) := by
    intro g η
    funext s
    exact pairMap_equivariant (p := q) ea eb ρa ρb (fun r => (oneRep q F (r, ba)).comp π)
      (fun r => (oneRep q F (r, bb)).comp π) twa twb 0 g η s
  -- `T ≅ (⊕_s S_s) ⊗_K (K ⊗ B)`
  let Ψ : T ≃ₗ[ZMod q] (Fin f → (Fin n → K) ⊗[K] (Fin n → K)) ⊗[K] (K ⊗[ZMod q] B) :=
    (e.symm.trans (LinearEquiv.rTensor B Φ₁)).trans
      (cbEquiv K (Fin f → (Fin n → K) ⊗[K] (Fin n → K)) B).symm
  have hΨ : ∀ g t, Ψ (ρT g t) = tfam (piFam AS) (bfam K fun g => ρB g) g (Ψ t) := by
    intro g t
    apply (cbEquiv K (Fin f → (Fin n → K) ⊗[K] (Fin n → K)) B).injective
    rw [cbEquiv_equivariant]
    simp only [Ψ, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    obtain ⟨y, rfl⟩ := e.surjective t
    rw [← he, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.map_tmul, LinearEquiv.rTensor_tmul, LinearEquiv.rTensor_tmul,
        TensorProduct.map_tmul, hΦ₁]
      rfl
    | add y y' hy hy' => simp only [map_add, hy, hy']
  -- the splitting of the action
  have hsplitS : ∀ s g, ∃ g₁ g₂, AS s g₁ = AS s g ∧ ρB g₁ = 1 ∧ AS s g₂ = 1 ∧ ρB g₂ = ρB g := by
    intro s g
    obtain ⟨g₁, g₂, h1, h2, h3, h4⟩ := hsplit g
    refine ⟨g₁, g₂, ?_, h2, ?_, h4⟩
    · show ((oneRep q F ((0 : ℕ), ba)).tprod (oneRep q F ((s : ℕ), bb))) (π g₁) = _
      rw [h1]
    · show ((oneRep q F ((0 : ℕ), ba)).tprod (oneRep q F ((s : ℕ), bb))) (π g₂) = 1
      rw [h3, map_one]
  -- the low types
  let Low : Fin f → Submodule K ((Fin n → K) ⊗[K] (Fin n → K)) →
      Submodule K ((Fin n → K) ⊗[K] (Fin n → K)) → Prop := fun s N₀ P₀ =>
    ∃ (u : Option (ℕ × Bool)) (N' P' : Submodule K (Fin (u.elim 1 fun _ => n) → K)),
      SQ (fun g => Cited.lineRep q F u (π g)) N' P' ∧ N' ≠ P' ∧
        SQIso (AS s) N₀ P₀ (fun g => Cited.lineRep q F u (π g)) N' P'
  -- the square axiom
  have h_ax : ∀ s (N₀ P₀ : Submodule K ((Fin n → K) ⊗[K] (Fin n → K))), SQ (AS s) N₀ P₀ →
      N₀ ≠ P₀ → ¬Low s N₀ P₀ →
      (∀ φ : Module.End K ((Fin n → K) ⊗[K] (Fin n → K)), (∀ x ∈ N₀, φ x ∈ N₀) →
        (∀ x ∈ P₀, φ x ∈ P₀) →
        ∃ a ∈ Submodule.span K (Set.range (AS s)), ∀ x ∈ N₀, a x - φ x ∈ P₀) ∧
      ∃ M' : Submodule K ((Fin n → K) ⊗[K] (Fin n → K)), Inv (AS s) M' ∧
        (∃ N' P', N' ≤ M' ∧ SQ (AS s) N' P' ∧ N' ≠ P' ∧ SQIso (AS s) N' P' (AS s) N₀ P₀) ∧
        ∀ N' P', N' ≤ M' → SQ (AS s) N' P' → N' ≠ P' →
          Low s N' P' ∨ SQIso (AS s) N' P' (AS s) N₀ P₀ := by
    intro s N₀ P₀ hs₀ hne₀ hlow
    let ρD := (Cited.lineRep q F (some ((0 : ℕ), ba))).tprod
      (Cited.lineRep q F (some ((s : ℕ), bb)))
    have hsD : IsSimpleSubquot ρD N₀ P₀ :=
      (isSimpleSubquot_iff ρD N₀ P₀).2 ⟨(sq_comp_iff ρD hπ N₀ P₀).1 hs₀, hne₀⟩
    have hnd1 : ¬Cited.OccursDeg1 q F ρD N₀ P₀ := by
      rintro ⟨u, N', P', hsq, hiso⟩
      obtain ⟨hsq', hne'⟩ := (isSimpleSubquot_iff _ N' P').1 hsq
      exact hlow ⟨u, N', P', (sq_comp_iff _ hπ N' P').2 hsq', hne', sqIso_comp ρD _ π hiso⟩
    obtain ⟨habs, M', hM', ⟨NX, PX, hNX, hsX, hisoX⟩, hone⟩ :=
      square_witness F hV hS ((0 : ℕ), ba) ((s : ℕ), bb) N₀ P₀ hsD hnd1
    have hrange : Set.range (AS s) = Set.range ρD := hπ.range_comp ρD
    refine ⟨fun φ h1 h2 => ?_, M', fun g x hx => hM' (π g) x hx, ?_, fun N' P' hN' hs' hne' => ?_⟩
    · obtain ⟨a, ha, haφ⟩ := habs.2.2.2 φ h1 h2
      exact ⟨a, hrange ▸ ha, haφ⟩
    · obtain ⟨hsX', hneX⟩ := (isSimpleSubquot_iff _ _ _).1 hsX
      exact ⟨NX, PX, hNX, (sq_comp_iff ρD hπ _ _).2 hsX', hneX, sqIso_comp ρD ρD π hisoX⟩
    · rcases hone N' P' hN' ((isSimpleSubquot_iff _ _ _).2 ⟨(sq_comp_iff ρD hπ _ _).1 hs', hne'⟩)
        with h | h
      · obtain ⟨u, N'', P'', hsq, hiso⟩ := h
        obtain ⟨hsq', hne''⟩ := (isSimpleSubquot_iff _ _ _).1 hsq
        exact Or.inl ⟨u, N'', P'', (sq_comp_iff _ hπ _ _).2 hsq', hne'', sqIso_comp ρD _ π hiso⟩
      · exact Or.inr (sqIso_comp ρD ρD π h)
  -- the low layers
  have h_low : ∀ s (C : Submodule K (K ⊗[ZMod q] B)) (hC : Inv (bfam K fun g => ρB g) C)
      (N₀ P₀ : Submodule K ((Fin n → K) ⊗[K] (Fin n → K))), SQ (AS s) N₀ P₀ → N₀ ≠ P₀ →
      Low s N₀ P₀ → ∀ Y PY : Submodule (ZMod q) (((Fin n → K) ⊗[K] (Fin n → K)) ⊗[K] C),
        SQ (resA (F := ZMod q) (tfam (AS s) (cfam (fun g => ρB g) hC))) Y PY → Y ≠ PY →
        (tsub C P₀).restrictScalars (ZMod q) ≤ PY → Y ≤ (tsub C N₀).restrictScalars (ZMod q) →
        ∀ N₃ P₃ : Submodule (ZMod q) T, SQ (fun g => ρT g) N₃ P₃ →
          SQIso (fun g => ρT g) N₃ P₃ (resA (F := ZMod q) (tfam (AS s)
            (cfam (fun g => ρB g) hC))) Y PY → Deg N₃ P₃ := by
    intro s C hC N₀ P₀ hs₀ hne₀ hlow Y PY hsY hneY hPY hYN N₃ P₃ hs₃ hiso₃
    obtain ⟨u, NU, PU, hsU, hneU, hisoU⟩ := hlow
    obtain ⟨Y', PY', hsY', hneY', -, -, hisoY'⟩ :=
      tsub_transfer (F := ZMod q) hisoU hsU.invP hsU.le hsY hneY hPY hYN
    obtain ⟨Y'', PY'', hsY'', hneY'', hisoY''⟩ :=
      low_to_tensor (p := q) (fun g => Cited.lineRep q F u (π g)) (fun g => ρB g) hC hsY' hneY'
    have hiso := sqIso_trans hsY.le hiso₃ (sqIso_trans hsY'.le hisoY' hisoY'')
    rcases u with _ | ⟨r, d⟩
    · obtain ⟨N', P', hsB, hneB, hisoB⟩ := trivial_tensor
        (fun g => (Cited.lineRep q F none (π g)).restrictScalars (ZMod q))
        (fun g => LinearMap.ext fun x => rfl) (fun g => ρB g) hsY'' hneY''
      exact hdegB N₃ P₃ hs₃ N' P' hsB hneB (sqIso_trans hsY''.le hiso hisoB)
    · exact hdegN r d N₃ P₃ hs₃ Y'' PY'' hsY'' hneY'' hiso
  exact witness_core (p := q) (K := K) (f := f) AS (fun g => ρB g) hB hsplitS
    (fun g => ρT g) Ψ hΨ Deg Low h_ax h_low N P hs hne hnd

end KLevel

section Twist

variable {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Fintype K] [CharP K q]
  [Algebra (ZMod q) K] {n : ℕ}

variable (q K n) in
/-- The Frobenius coordinate map `v ↦ v^{[r]}` on `K^n`, as an `F_p`-linear equivalence. -/
noncomputable def fvE (r : ℕ) : (Fin n → K) ≃ₗ[ZMod q] (Fin n → K) :=
  let e : (Fin n → K) ≃+ (Fin n → K) := AddEquiv.ofBijective
    (AddMonoidHom.mk' (fv q r) (fv_add r))
    ⟨fun _ _ h => funext fun i => (fr_bijective (K := K) r).1 (congr_fun h i), fv_surjective r⟩
  e.toLinearEquiv fun c x => addHom_zmod_smul e.toAddMonoidHom c x

@[simp] theorem fvE_apply (r : ℕ) (v : Fin n → K) : fvE q K n r v = fv q r v := rfl

/-- **A twisted natural module is the prime-field natural module** (`tensor:cubic-targets-semisimple-comparison`: the
twists "are coordinate identifications on the original prime-field spaces"). If the Frobenius
coordinate map `fv r` intertwines a prime-field representation `ρX` on `K^n` with a `K`-linear
action `A_U`, every nonzero simple subquotient of `K^n ⊗_{F_p} B` for `A_U ⊗ ρB` is isomorphic to
a simple subquotient of `ρX ⊗ ρB`. -/
theorem twist_tensor_sq {G B : Type} [Group G] [AddCommGroup B] [Module (ZMod q) B]
    (ρX : Representation (ZMod q) G (Fin n → K)) (ρB : Representation (ZMod q) G B)
    (AU : G → (Fin n → K) →ₗ[K] (Fin n → K)) (r : ℕ)
    (h : ∀ x v, fv q r (ρX x v) = AU x (fv q r v))
    {N' P' : Submodule (ZMod q) ((Fin n → K) ⊗[ZMod q] B)}
    (hs : SQ (fun g => TensorProduct.map ((AU g).restrictScalars (ZMod q)) (ρB g)) N' P')
    (hne : N' ≠ P') :
    ∃ N'' P'' : Submodule (ZMod q) ((Fin n → K) ⊗[ZMod q] B), IsSimpleSubquot (ρX.tprod ρB) N'' P'' ∧
      SQIso (fun g => TensorProduct.map ((AU g).restrictScalars (ZMod q)) (ρB g)) N' P'
        (fun g => (ρX.tprod ρB) g) N'' P'' := by
  let Φ := LinearEquiv.rTensor B (fvE q K n r).symm
  have hΦ : ∀ g z, Φ (TensorProduct.map ((AU g).restrictScalars (ZMod q)) (ρB g) z) =
      (ρX.tprod ρB) g (Φ z) := by
    intro g z
    induction z using TensorProduct.inductionOn with
    | tmul v b =>
      simp only [Φ, TensorProduct.map_tmul, LinearEquiv.rTensor_tmul,
        Representation.tprod_apply, LinearMap.restrictScalars_apply]
      congr 1
      apply (fvE q K n r).injective
      rw [LinearEquiv.apply_symm_apply, fvE_apply, h, ← fvE_apply (q := q), LinearEquiv.apply_symm_apply]
    | add z z' hz hz' => simp only [map_add, hz, hz']
  have hiso := sqIso_of_equiv Φ hΦ N' P'
  have hs2 := hs.of_sqIso hiso (Submodule.map_mono hs.le) (inv_map_equiv Φ hΦ hs.invN)
    (inv_map_equiv Φ hΦ hs.invP)
  exact ⟨_, _, (isSimpleSubquot_iff _ _ _).2 ⟨hs2, ne_of_sqIso hs hne hiso⟩, hiso⟩

end Twist

end GroupIso.W10Ax
