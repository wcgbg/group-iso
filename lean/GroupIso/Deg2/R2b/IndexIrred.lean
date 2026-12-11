import GroupIso.Deg2.R2b.IndexModule
import GroupIso.Deg2.R2b.IndexIrredSU
import GroupIso.Deg2.R2b.IndexIrredOmega
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Natural and dual modules of the classical groups

The constituents of the selected classical product, for `GroupIso.Deg2.R2b.selected_index`
(`lem:multiplicity-bound`: "Each `X_j` is a natural constituent, or one of its specified duals, for a
selected classical factor"; `thm:large-component`: "The natural modules are absolutely irreducible").

* `natRep dual`: the natural action `g ↦ g` or the dual action `g ↦ (g⁻¹)ᵀ` of `GL(a, K)`, a
  homomorphism into the matrices (the action of `GroupIso.Deg2.R2b.natMatB`).
* `classical_natural_irreducible`: the natural module `K^a` of a classical group in natural
  coordinates in the stable range is irreducible (one case per family, in `IndexIrredBasic`
  (`SL`, `Sp`), `IndexIrredSU` and `IndexIrredOmega`).
* `natRep_irreducible`: so is the dual module (the orthogonal complement of an invariant subspace
  for the dual action is invariant for the natural action).
* `summand_mem_sSup`: a natural or dual module `K^a`, embedded additively and
  equivariantly in an `F_p`-module `V` on which a group `Γ` acts through `τ : Γ ↠ T`, lies in the
  span of the simple `Γ`-submodules of `V` on which `Γ` takes at least `|T/Z(T)|` values. The
  `F_p`-simple submodules of `K^a` span it because their span is closed under multiplication by
  `K` (`app:matrix-factor-cover`), and a nonzero invariant subspace is moved by a non-central element
  (a proper normal subgroup of the quasisimple `T` is central).

All proved.
-/

namespace GroupIso.Deg2.R2bIndex

open Module GroupIso.MatrixGroup Matrix

/-! ### The natural and dual actions -/

section NatRep

variable {K : Type*} [CommRing K] {a : ℕ}

/-- The natural action `g ↦ g` (`dual = false`) or the dual action `g ↦ (g⁻¹)ᵀ`
(`dual = true`) of `GL(a, K)`, as matrices. -/
def natRep (dual : Bool) : GL (Fin a) K →* Matrix (Fin a) (Fin a) K where
  toFun g := if dual then (((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ
    else (g : Matrix (Fin a) (Fin a) K)
  map_one' := by cases dual <;> simp
  map_mul' g h := by cases dual <;> simp [Matrix.transpose_mul]

theorem natRep_apply (dual : Bool) (g : GL (Fin a) K) :
    natRep dual g = if dual then (((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))ᵀ
      else (g : Matrix (Fin a) (Fin a) K) := rfl

/-- The natural and dual actions are faithful. -/
theorem natRep_eq_one {dual : Bool} {g : GL (Fin a) K} (h : natRep dual g = 1) : g = 1 := by
  cases dual
  · exact Units.ext h
  · have h' : ((g⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) = 1 := by
      have := congrArg Matrix.transpose h
      simpa [natRep_apply] using this
    have : g⁻¹ = 1 := Units.ext h'
    exact inv_eq_one.1 this

end NatRep

/-! ### Irreducibility -/

/-- The Witt-index bound of `IsClassicalMatrixGroup` can be lowered. -/
theorem isClassicalMatrixGroup_le {K : Type*} [CommRing K] {a : ℕ} {a₀ w w' : ℕ} (hw : w' ≤ w)
    {T : Subgroup (GL (Fin a) K)} (hT : IsClassicalMatrixGroup a₀ w T) :
    IsClassicalMatrixGroup a₀ w' T := by
  obtain ⟨ha, h⟩ := hT
  refine ⟨ha, ?_⟩
  rcases h with h | ⟨B, h1, h2, h3, ⟨U, hU, hU'⟩, h4⟩ | ⟨σ, h1, h2, B, h3, h4, ⟨U, hU, hU'⟩, h5⟩ |
    ⟨Q, h1, ⟨U, hU, hU'⟩, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨B, h1, h2, h3, ⟨U, hw.trans hU, hU'⟩, h4⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨σ, h1, h2, B, h3, h4, ⟨U, hw.trans hU, hU'⟩, h5⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Q, h1, ⟨U, hw.trans hU, hU'⟩, h2⟩))

/-- **The natural module of a classical group is irreducible** (used at `thm:large-component`, "The
natural modules are absolutely irreducible", and `lem:multiplicity-bound`, where the constituents
`X_j` of the selected product are its natural modules and their duals): a classical group
`T ≤ GL(a, K)` in natural coordinates in the stable range (`IsClassicalMatrixGroup 64 32`:
`SL_a(K)`, `Sp_a(K, B)`, `SU_a(K, B)` or `Ω_a(K, Q)`, `a ≥ 64`) over a finite field leaves no
subspace of `K^a` other than `0` and `K^a` invariant.

The paper states this without proof. The Lean proof uses root elements of `T`: a root element
`g` with `g x = x + c v`, `c ≠ 0`, for some `x ∈ U` puts `v` into `U`.
* `SL` (`sl_irreducible`): the elementary transvections give every standard basis vector.
* `Sp` (`sp_irreducible`): the symplectic transvections `x ↦ x + B(v, x) v` give every `v` with
  `B(v, u) ≠ 0` for a fixed `0 ≠ u ∈ U`, and every other `v` is a difference of two such.
* `SU` (`su_irreducible`): the unitary transvections `x ↦ x + c h(v, x) v` along isotropic `v`
  (`σ(c) = -c ≠ 0`), applied to a hyperbolic family `e_j`, `f_j` and to the isotropic vectors
  `f_k + t e_k + z`, `z` orthogonal to the family.
* `Ω` (`omega_irreducible`): the Siegel transformations `x ↦ x + β(e_j, x) e_i - β(e_i, x) e_j` of
  totally singular families, which are commutators in `O(Q)`
  (`GroupIso.Deg2.R2b.omega_elem_mem`), applied to a hyperbolic family and to the families
  `(e_1, f_0 - Q(z) e_0 + z, e_2)`.
In each case `U` contains a hyperbolic family, then every vector orthogonal to it, hence
everything. No citation is needed. -/
theorem classical_natural_irreducible {K : Type} [Field K] [Fintype K] {a : ℕ}
    {T : Subgroup (GL (Fin a) K)} (hT : IsClassicalMatrixGroup 64 32 T)
    (U : Submodule K (Fin a → K))
    (hU : ∀ g ∈ T, ∀ v ∈ U, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  obtain ⟨ha, h⟩ := hT
  rcases h with hSL | ⟨B, hBu, hskew, hdiag, -, hSp⟩ | ⟨σ, hσ1, hσ2, B, hBu, hBh, hiso, hSU⟩ |
    ⟨Q, hQu, ⟨W, hW, hWQ⟩, hΩ⟩
  · exact sl_irreducible (by omega) hSL U hU
  · exact sp_irreducible hBu hskew hdiag hSp U hU
  · exact su_irreducible hσ1 hσ2 hBu hBh (by norm_num) hiso hSU U hU
  · exact omega_irreducible hQu ⟨W, by omega, hWQ⟩ hΩ U hU

/-- **The natural and dual modules are irreducible.** For the dual action `v ↦ (g⁻¹)ᵀ v`: if `U`
is invariant, its orthogonal complement `U^⊥ = {w : w · u = 0 for u ∈ U}` is invariant under the
natural action (`(g w) · u = w · (gᵀ u)` and `gᵀ = ((g⁻¹)⁻¹)ᵀ`), so `U^⊥ = 0` (then `U = K^a`: a
proper subspace lies in the kernel of a nonzero functional `u ↦ w · u`) or `U^⊥ = K^a` (then
`U = 0`). -/
theorem natRep_irreducible {K : Type} [Field K] [Fintype K] {a : ℕ}
    {T : Subgroup (GL (Fin a) K)} (hT : IsClassicalMatrixGroup 64 32 T) (dual : Bool)
    (U : Submodule K (Fin a → K))
    (hU : ∀ g ∈ T, ∀ v ∈ U, natRep dual g *ᵥ v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  cases dual
  · exact classical_natural_irreducible hT U hU
  · -- the orthogonal complement
    let Uperp : Submodule K (Fin a → K) :=
      { carrier := {w | ∀ u ∈ U, w ⬝ᵥ u = 0}
        add_mem' := fun {w w'} hw hw' u hu => by rw [add_dotProduct, hw u hu, hw' u hu, add_zero]
        zero_mem' := fun u _ => zero_dotProduct u
        smul_mem' := fun c w hw u hu => by rw [smul_dotProduct, hw u hu, smul_zero] }
    have hperp : ∀ g ∈ T, ∀ w ∈ Uperp, (g : Matrix (Fin a) (Fin a) K) *ᵥ w ∈ Uperp := by
      intro g hg w hw u hu
      have hgu : (g : Matrix (Fin a) (Fin a) K)ᵀ *ᵥ u ∈ U := by
        have := hU g⁻¹ (T.inv_mem hg) u hu
        simpa [natRep_apply] using this
      rw [← vecMul_transpose, ← dotProduct_mulVec]
      exact hw _ hgu
    rcases classical_natural_irreducible hT Uperp hperp with h | h
    · right
      by_contra hne
      obtain ⟨f, hf0, hUf⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.2 hne)
      let w : Fin a → K := fun i => f fun j => if i = j then 1 else 0
      have hw : ∀ u, w ⬝ᵥ u = f u := fun u => by
        rw [LinearMap.pi_apply_eq_sum_univ f u, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul, mul_comm]
      have hwU : w ∈ Uperp := fun u hu => by rw [hw]; exact hUf hu
      rw [h] at hwU
      have hw0 : w = 0 := (Submodule.mem_bot K).1 hwU
      apply hf0
      apply LinearMap.ext
      intro u
      rw [← hw, hw0, zero_dotProduct, LinearMap.zero_apply]
    · left
      rw [eq_bot_iff]
      intro u hu
      rw [Submodule.mem_bot]
      funext i
      have : (Pi.single i 1 : Fin a → K) ∈ Uperp := h ▸ Submodule.mem_top
      have h1 := this u hu
      rw [single_one_dotProduct] at h1
      exact h1

/-! ### Simple `F_p`-submodules of a natural module -/

section Summand

variable {K : Type} [Field K] [Fintype K] {a : ℕ} {T : Subgroup (GL (Fin a) K)} {dual : Bool}

/-- An additive subgroup of `K^a` invariant under the natural or dual action of `T`. -/
def InvY (T : Subgroup (GL (Fin a) K)) (dual : Bool) (X : AddSubgroup (Fin a → K)) : Prop :=
  ∀ g ∈ T, ∀ y ∈ X, natRep dual g *ᵥ y ∈ X

/-- The simple invariant additive subgroups of `K^a`. -/
def SimpleY (T : Subgroup (GL (Fin a) K)) (dual : Bool) : Set (AddSubgroup (Fin a → K)) :=
  {X | InvY T dual X ∧ X ≠ ⊥ ∧ ∀ W : AddSubgroup (Fin a → K), InvY T dual W → W ≤ X → W = ⊥ ∨ W = X}

omit [Fintype K] in
/-- Multiplying a simple invariant subgroup by a nonzero scalar gives a simple invariant
subgroup (the scalars commute with the action). -/
theorem smul_mem_simpleY {X : AddSubgroup (Fin a → K)} (hX : X ∈ SimpleY T dual) {c : K}
    (hc : c ≠ 0) : X.map (DistribSMul.toAddMonoidHom (Fin a → K) c) ∈ SimpleY T dual := by
  set φ := DistribSMul.toAddMonoidHom (Fin a → K) c
  set ψ := DistribSMul.toAddMonoidHom (Fin a → K) c⁻¹
  have hψφ : ∀ y, ψ (φ y) = y := fun y => by
    simp [φ, ψ, smul_smul, inv_mul_cancel₀ hc]
  have hφψ : ∀ y, φ (ψ y) = y := fun y => by
    simp [φ, ψ, smul_smul, mul_inv_cancel₀ hc]
  have hcomm : ∀ (M : Matrix (Fin a) (Fin a) K) (c' : K) (y : Fin a → K),
      M *ᵥ (c' • y) = c' • (M *ᵥ y) := fun M c' y => mulVec_smul M c' y
  refine ⟨?_, ?_, ?_⟩
  · rintro g hg _ ⟨y, hy, rfl⟩
    exact ⟨natRep dual g *ᵥ y, hX.1 g hg y hy, (hcomm _ c y).symm⟩
  · intro h
    apply hX.2.1
    rw [eq_bot_iff]
    intro y hy
    have : φ y ∈ X.map φ := ⟨y, hy, rfl⟩
    rw [h, AddSubgroup.mem_bot] at this
    rw [AddSubgroup.mem_bot, ← hψφ y, this, map_zero]
  · intro W hW hWX
    have hWX' : W.map ψ ≤ X := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hWX hw
      rw [hψφ]; exact hy
    have hWinv : InvY T dual (W.map ψ) := by
      rintro g hg _ ⟨w, hw, rfl⟩
      exact ⟨natRep dual g *ᵥ w, hW g hg w hw, (hcomm _ c⁻¹ w).symm⟩
    have hback : (W.map ψ).map φ = W := by
      rw [AddSubgroup.map_map]
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa [hφψ] using hw
      · intro hy
        exact ⟨y, hy, hφψ y⟩
    rcases hX.2.2 _ hWinv hWX' with h | h
    · left
      rw [← hback, h, AddSubgroup.map_bot]
    · right
      rw [← hback, h]

/-- **The simple `F_p`-submodules of a natural module span it** (`app:matrix-factor-cover`). Their
span is closed under multiplication by `K` (`smul_mem_simpleY`), hence a `T`-invariant
`K`-subspace, nonzero, so everything (`natRep_irreducible`). -/
theorem sSup_simpleY (hT : IsClassicalMatrixGroup 64 32 T) : sSup (SimpleY T dual) = ⊤ := by
  classical
  set S := sSup (SimpleY T dual) with hSdef
  have hinvS : ∀ g ∈ T, ∀ y ∈ S, natRep dual g *ᵥ y ∈ S := by
    intro g hg y hy
    have hle : S ≤ S.comap (Matrix.mulVecLin (natRep dual g)).toAddMonoidHom :=
      sSup_le fun X hX x hx => (le_sSup hX : X ≤ S) (hX.1 g hg x hx)
    exact hle hy
  have hsmulS : ∀ (c : K), ∀ y ∈ S, c • y ∈ S := by
    intro c y hy
    by_cases hc : c = 0
    · rw [hc, zero_smul]; exact S.zero_mem
    have hle : S ≤ S.comap (DistribSMul.toAddMonoidHom (Fin a → K) c) :=
      sSup_le fun X hX x hx => (le_sSup (smul_mem_simpleY hX hc) : _ ≤ S) ⟨x, hx, rfl⟩
    exact hle hy
  let U : Submodule K (Fin a → K) :=
    { carrier := S
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      smul_mem' := hsmulS }
  -- a simple invariant subgroup exists
  have hne : (SimpleY T dual).Nonempty := by
    have : Finite (AddSubgroup (Fin a → K)) :=
      Finite.of_injective (fun H : AddSubgroup (Fin a → K) => (H : Set (Fin a → K)))
        SetLike.coe_injective
    have ha : 0 < a := lt_of_lt_of_le (by norm_num) hT.1
    have hnt : (⊤ : AddSubgroup (Fin a → K)) ≠ ⊥ := by
      intro h
      have : (Pi.single ⟨0, ha⟩ 1 : Fin a → K) ∈ (⊥ : AddSubgroup (Fin a → K)) :=
        h ▸ AddSubgroup.mem_top _
      rw [AddSubgroup.mem_bot] at this
      have := congrFun this ⟨0, ha⟩
      simp at this
    obtain ⟨X, ⟨hXinv, hXne⟩, hmin⟩ := (wellFounded_lt (α := AddSubgroup (Fin a → K))).has_min
      {X | InvY T dual X ∧ X ≠ ⊥} ⟨⊤, fun _ _ _ _ => AddSubgroup.mem_top _, hnt⟩
    refine ⟨X, hXinv, hXne, fun W hW hWX => ?_⟩
    by_cases hWb : W = ⊥
    · exact Or.inl hWb
    · right
      by_contra hWne
      exact hmin W ⟨hW, hWb⟩ (lt_of_le_of_ne hWX hWne)
  obtain ⟨X₀, hX₀⟩ := hne
  have hUne : U ≠ ⊥ := by
    intro h
    apply hX₀.2.1
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ U := (le_sSup hX₀ : X₀ ≤ S) hx
    rw [h, Submodule.mem_bot] at this
    rw [AddSubgroup.mem_bot]; exact this
  rcases natRep_irreducible hT dual U hinvS with h | h
  · exact absurd h hUne
  · rw [eq_top_iff]
    intro y _
    have : y ∈ U := h ▸ Submodule.mem_top
    exact this

/-- **A nonzero invariant subgroup is moved by a non-central element**: for a quasisimple
classical `T` and a nonzero invariant subgroup `X`, the elements acting trivially on `X` form a
proper normal subgroup (the fixed vectors of `T` form an invariant subspace, which is not
everything as the action is faithful and `T ≠ 1`), hence a central one. -/
theorem fixer_le_center (hT : IsClassicalMatrixGroup 64 32 T) (hTq : IsQuasisimple T)
    {X : AddSubgroup (Fin a → K)} (hX : InvY T dual X) (hX0 : X ≠ ⊥) (g : T)
    (hg : ∀ x ∈ X, natRep dual (g : GL (Fin a) K) *ᵥ x = x) : g ∈ Subgroup.center T := by
  let N : Subgroup T :=
    { carrier := {g | ∀ x ∈ X, natRep dual (g : GL (Fin a) K) *ᵥ x = x}
      one_mem' := fun x _ => by simp
      mul_mem' := fun {g h} hg hh x hx => by
        simp only [Subgroup.coe_mul, map_mul, ← mulVec_mulVec]
        rw [hh x hx, hg x hx]
      inv_mem' := fun {g} hg x hx => by
        have h1 : natRep dual (g : GL (Fin a) K) *ᵥ
            (natRep dual ((g⁻¹ : T) : GL (Fin a) K) *ᵥ x) = x := by
          rw [mulVec_mulVec, ← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one, one_mulVec]
        have h2 := hg _ (hX _ (g⁻¹ : T).2 x hx)
        rw [h2] at h1
        show natRep dual ((g⁻¹ : T) : GL (Fin a) K) *ᵥ x = x
        exact h1 }
  have hNn : N.Normal := ⟨fun n hn h x hx => by
    have hx' : natRep dual ((h⁻¹ : T) : GL (Fin a) K) *ᵥ x ∈ X := hX _ (h⁻¹ : T).2 x hx
    show natRep dual ((h * n * h⁻¹ : T) : GL (Fin a) K) *ᵥ x = x
    simp only [Subgroup.coe_mul, map_mul, ← mulVec_mulVec]
    rw [hn _ hx', mulVec_mulVec, ← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one,
      one_mulVec]⟩
  have hNtop : N ≠ ⊤ := by
    intro htop
    -- the fixed vectors form an invariant subspace containing `X`
    let F : Submodule K (Fin a → K) :=
      { carrier := {v | ∀ g ∈ T, natRep dual g *ᵥ v = v}
        add_mem' := fun {v w} hv hw g hg => by rw [mulVec_add, hv g hg, hw g hg]
        zero_mem' := fun g _ => mulVec_zero _
        smul_mem' := fun c v hv g hg => by rw [mulVec_smul, hv g hg] }
    have hF : ∀ g ∈ T, ∀ v ∈ F, natRep dual g *ᵥ v ∈ F := fun g hg v hv h hh => by
      rw [hv g hg]; exact hv h hh
    have hXF : ∀ x ∈ X, x ∈ F := fun x hx g hg => by
      have : (⟨g, hg⟩ : T) ∈ N := htop ▸ Subgroup.mem_top _
      exact this x hx
    rcases natRep_irreducible hT dual F hF with h | h
    · apply hX0
      rw [eq_bot_iff]
      intro x hx
      have := hXF x hx
      rw [h, Submodule.mem_bot] at this
      rw [AddSubgroup.mem_bot]; exact this
    · -- every element of `T` is trivial
      have htriv : ∀ g : T, g = 1 := fun g => by
        apply Subtype.ext
        apply natRep_eq_one (dual := dual)
        apply Matrix.ext_iff_mulVec.2
        intro v
        have : v ∈ F := h ▸ Submodule.mem_top
        rw [this g g.2, one_mulVec]
      obtain ⟨⟨x, y, hxy⟩⟩ := hTq.2.toNontrivial
      apply hxy
      induction x using QuotientGroup.induction_on with
      | H x =>
      induction y using QuotientGroup.induction_on with
      | H y => rw [htriv x, htriv y]
  exact hTq.le_center_of_normal hNn hNtop hg

/-- **The constituents of a natural or dual module** (`app:matrix-factor-cover`, `lem:multiplicity-bound`). Let `Γ` act
on a finite-dimensional `F_p`-space `V` through `σ`, let `τ : Γ → T` be surjective onto a
quasisimple classical group `T` in the stable range, and let `j : K^a → V` be an injective
additive map with `σ(γ) j(y) = j(α(τ γ) y)`, `α` the natural or dual action. If
`B < |T/Z(T)|`, then the image of `j` lies in the span of the simple `Γ`-submodules `X` of `V` on
which `Γ` takes more than `B` values. The images of the simple invariant subgroups of `K^a`
(`SimpleY`) are such submodules (`fixer_le_center`: an element acting trivially on one is central),
and they span `K^a` (`sSup_simpleY`). -/
theorem summand_mem_sSup (hT : IsClassicalMatrixGroup 64 32 T) (hTq : IsQuasisimple T)
    {p : ℕ} [Fact p.Prime] {V Γ : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (σ : Γ → Module.End (ZMod p) V) (τ : Γ → T)
    (hτ : Function.Surjective τ) (j : (Fin a → K) →+ V) (hj : Function.Injective j)
    (hσj : ∀ γ y, σ γ (j y) = j (natRep dual (τ γ : GL (Fin a) K) *ᵥ y))
    (B : ℕ) (hB : B < Nat.card (↥T ⧸ Subgroup.center ↥T)) (y : Fin a → K) :
    j y ∈ sSup {X : Submodule (ZMod p) V | SimpleSub σ X ∧
      B < Nat.card (Set.range fun γ => fun v : X => σ γ v)} := by
  classical
  set 𝒮V := {X : Submodule (ZMod p) V | SimpleSub σ X ∧
      B < Nat.card (Set.range fun γ => fun v : X => σ γ v)}
  have hmem : ∀ X ∈ SimpleY T dual, AddSubgroup.toZModSubmodule p (X.map j) ∈ 𝒮V := by
    intro X hX
    set X' := AddSubgroup.toZModSubmodule p (X.map j)
    have hinv : Invar σ X' := by
      rintro γ _ ⟨x, hx, rfl⟩
      exact ⟨_, hX.1 _ (τ γ).2 x hx, (hσj γ x).symm⟩
    refine ⟨⟨hinv, ?_, ?_⟩, ?_⟩
    · intro h
      apply hX.2.1
      rw [eq_bot_iff]
      intro x hx
      have : j x ∈ X' := ⟨x, hx, rfl⟩
      rw [h, Submodule.mem_bot] at this
      rw [AddSubgroup.mem_bot]
      exact hj (this.trans (map_zero j).symm)
    · intro W hW hWX
      let W' : AddSubgroup (Fin a → K) := W.toAddSubgroup.comap j ⊓ X
      have hW' : InvY T dual W' := by
        intro g hg x hx
        obtain ⟨γ, hγ⟩ := hτ ⟨g, hg⟩
        refine ⟨?_, hX.1 g hg x hx.2⟩
        show j (natRep dual g *ᵥ x) ∈ W
        have := hW γ (j x) hx.1
        rw [hσj, hγ] at this
        exact this
      rcases hX.2.2 W' hW' inf_le_right with h | h
      · left
        rw [eq_bot_iff]
        intro w hw
        obtain ⟨x, hx, rfl⟩ := hWX hw
        have : x ∈ W' := ⟨hw, hx⟩
        rw [h, AddSubgroup.mem_bot] at this
        rw [this, map_zero]
        exact Submodule.zero_mem _
      · right
        refine le_antisymm hWX ?_
        rintro _ ⟨x, hx, rfl⟩
        have : x ∈ W' := h ▸ hx
        exact this.1
    · -- many values
      refine hB.trans_le ?_
      choose γg hγg using hτ
      let F : T → Set.range fun γ => fun v : X' => σ γ v := fun g =>
        ⟨fun v => σ (γg g) v, γg g, rfl⟩
      let N : Subgroup T := Subgroup.center T
      -- elements with the same values on `X` differ by a central element
      have hF : ∀ g g' : T, F g = F g' → g⁻¹ * g' ∈ N := by
        intro g g' h
        refine fixer_le_center hT hTq hX.1 hX.2.1 _ fun x hx => ?_
        have h1 := congrFun (congrArg Subtype.val h) ⟨j x, x, hx, rfl⟩
        simp only [F] at h1
        rw [hσj, hσj, hγg, hγg] at h1
        have h2 := hj h1
        have : natRep dual ((g⁻¹ * g' : T) : GL (Fin a) K) *ᵥ x =
            natRep dual ((g⁻¹ : T) : GL (Fin a) K) *ᵥ (natRep dual (g : GL (Fin a) K) *ᵥ x) := by
          rw [h2, Subgroup.coe_mul, map_mul, mulVec_mulVec]
        rw [this, mulVec_mulVec, ← map_mul, Subgroup.coe_inv, inv_mul_cancel, map_one,
          one_mulVec]
      let G : T ⧸ N → Set.range fun γ => fun v : X' => σ γ v :=
        fun q => F (Quotient.out q)
      have hG : Function.Injective G := by
        intro q q' h
        rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
        exact QuotientGroup.eq.2 (hF _ _ h)
      have : Finite (Set.range fun γ => fun v : X' => σ γ v) := by
        have : Finite (X' → V) := by
          have : Finite V := Module.finite_of_finite (ZMod p)
          infer_instance
        infer_instance
      exact Nat.card_le_card_of_injective G hG
  have hle : (sSup (SimpleY T dual)).map j ≤ (sSup 𝒮V).toAddSubgroup := by
    rw [AddSubgroup.map_le_iff_le_comap]
    refine sSup_le fun X hX => ?_
    rw [← AddSubgroup.map_le_iff_le_comap]
    have h1 : AddSubgroup.toZModSubmodule p (X.map j) ≤ sSup 𝒮V := le_sSup (hmem X hX)
    intro v hv
    exact h1 hv
  exact hle ⟨y, (sSup_simpleY hT).symm ▸ AddSubgroup.mem_top y, rfl⟩

end Summand

end GroupIso.Deg2.R2bIndex
