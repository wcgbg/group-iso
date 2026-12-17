import GroupIso.Classical.OddWhole.Basic
import GroupIso.Classical.OddWhole.ExtSemilinear

/-!
# `family:odd-whole-hom`: restriction of scalars and independent factors

`family:odd-whole-hom`. Split verbatim from `GroupIso/Classical/OddChar.lean` (2026-11-21, before the P6 wave); statements unchanged. `OddChar.lean` re-exports the whole development.

All proved (step P6 of Phase 2, key `Ext`), without cited axioms:

* `odd_whole_hom_restrictScalars` (`family:odd-whole-hom`), from the explicit splitting of
  restriction of scalars in `OddWhole/ExtSemilinear.lean`;
* `odd_whole_hom_external` (`family:odd-whole-hom`), from `family:product-cocycles` and the
  irreducibility of the natural modules (`OddWhole/ExtBase.lean`);
* `odd_whole_hom_oneFactor`, `h1Zero_of_actsThrough`, `isBasicOf_actsThrough`.
-/

namespace GroupIso.Classical

open Matrix

/-- A basic module of the factor `i` is trivial on the other factors. Proved. -/
theorem isBasicOf_actsThrough {p t : ℕ} [Fact p.Prime] {Fs : Fin t → ClFactor p} {i : Fin t}
    {L : Type} [Field L] {a : ℕ} {ρ : ClProd Fs →* GL (Fin a) L} (h : IsBasicOf Fs i ρ)
    (g : ClProd Fs) (hg : g i = 1) : ρ g = 1 := by
  obtain ⟨e, r, dual, hb⟩ := h
  let _ : Module L (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
  obtain ⟨b, hb⟩ := hb
  have hnat : ClProd.nat Fs i g = 1 := by simp [ClProd.nat, hg]
  have hc : ∀ c : Fin a → L, (ρ g : Matrix (Fin a) (Fin a) L).mulVec c = c := by
    intro c
    have := hb g c
    rw [hnat, map_one, Units.val_one, Matrix.one_mulVec] at this
    apply b.equivFun.symm.injective
    simpa [Module.Basis.equivFun_symm_apply] using this
  ext x y
  have := congrFun (hc (Pi.single y 1)) x
  simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm] using this

/-- **Inflation from one factor** (`family:odd-whole-hom`: "A further perfect factor acting trivially
contributes only the zero homomorphism to the additive coefficient module"). If `ρ` is trivial on
the elements with `g i = 1`, a cocycle restricts on them to a homomorphism into a finite
`p`-group, which vanishes by `family:trivial-h2` (`htriv`); so `H^1` of `ρ` vanishes once it does
for the factor `i`. Proved. -/
theorem h1Zero_of_actsThrough {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) (i : Fin t)
    {W : Type} [AddCommGroup W] [Finite W] (hW : ∀ x : W, p • x = 0)
    (ρ : Representation ℤ (ClProd Fs) W) (hρ : ∀ g : ClProd Fs, g i = 1 → ρ g = 1)
    (htriv : ∀ (W : Type) [AddCommGroup W] (ρ : Representation ℤ (ClProd Fs) W)
      (T : AddSubgroup W), Finite T → (∀ x ∈ T, p • x = 0) → (∀ g, ∀ x ∈ T, ρ g x = x) →
        H1QuotZero ρ T ⊥ ∧ H2QuotZero ρ T ⊥)
    (h : H1Zero (ρ.comp (MonoidHom.mulSingle (fun j => (Fs j).form.derived) i))) : H1Zero ρ := by
  classical
  rw [h1Zero_iff] at h ⊢
  intro c hc
  -- the projection killing the factor `i`
  let π : ClProd Fs → ClProd Fs := fun g => (Pi.mulSingle i (g i))⁻¹ * g
  have hπi : ∀ g, π g i = 1 := fun g => by simp [π]
  have hπmul : ∀ g h, π (g * h) = π g * π h := by
    intro g h
    funext j
    by_cases hj : j = i
    · subst hj; simp [π]
    · simp [π, Pi.mulSingle_eq_of_ne hj]
  have hdec : ∀ g, g = Pi.mulSingle i (g i) * π g := fun g => by simp [π]
  -- `c ∘ π` is a homomorphism, hence zero
  have hcπ : ∀ g, c (π g) = 0 := by
    have hcoc : AffCocycle (Representation.trivial ℤ (ClProd Fs) W) (fun g => c (π g)) := by
      intro g h
      show c (π (g * h)) = c (π g) + c (π h)
      rw [hπmul, hc, hρ _ (hπi g)]
      rfl
    have hT := (htriv W (Representation.trivial ℤ (ClProd Fs) W) ⊤ inferInstance
      (fun x _ => hW x) (fun g x _ => rfl)).1
    intro g
    obtain ⟨b, -, hb⟩ := hT (fun g => c (π g)) (fun _ => AddSubgroup.mem_top _)
      (fun g h => by
        have := hcoc g h
        simp only at this
        rw [this, sub_self]; exact AddSubgroup.zero_mem _)
    simpa using hb g
  -- `c` is inflated from the factor `i`
  have hcf : AffCocycle (ρ.comp (MonoidHom.mulSingle (fun j => (Fs j).form.derived) i))
      (fun x => c (Pi.mulSingle i x)) := by
    intro x y
    simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.mulSingle_apply]
    rw [← hc, Pi.mulSingle_mul]
  obtain ⟨b, hb⟩ := h _ hcf
  refine ⟨b, fun g => ?_⟩
  have hρg : ρ g = ρ (Pi.mulSingle i (g i)) := by
    conv_lhs => rw [hdec g]
    rw [map_mul, hρ _ (hπi g), mul_one]
  have hcg : c g = c (Pi.mulSingle i (g i)) := by
    conv_lhs => rw [hdec g]
    rw [hc, hcπ, map_zero, add_zero]
  rw [hcg, hρg]
  exact hb (g i)

/-- **Step of `family:odd-whole-hom`: restriction of scalars for one factor** (`family:odd-whole-hom`, "viewed over `F_p` by restriction of scalars"). Let `X`, `Y` be basic modules of the
factor `i`, or trivial, given the vanishing for the factor (`hfac`) and perfectness of `D_i`
(`hperf`). Then `H^1(D_i, Hom_L(X|_L, Y|_L)) = 0`. Proved, by cases:

* both trivial: a cocycle is a homomorphism from the perfect group `D_i` to an abelian group, so
  it is zero (`P6Ext.h1Zero_of_trivial_perfect`);
* one side trivial: `Hom_L` is a sum of copies of `Y|_L`, or of the `L`-dual of `X|_L`, which is
  again a basic module (`P6Ext.isBasicOf_dual`); in `L`-coordinates a basic module is
  `V^{[r]}_d` viewed over `F_p`, the second part of `hfac`;
* both basic: the paper splits `Hom_L(X|_L, Y|_L)` along `K_i ⊗_L K_i ≅ ∏_τ K_i`. Here it is an
  equivariant retract of `⊕_{s<e} Hom_{K_i}(X^{[s]}, Y)` (`P6Ext.h1Zero_restrictScalars_hom`): every
  additive map `K_i^n → K_i^n` is the sum of its `p^s`-semilinear parts, and averaging over `L^×`
  projects onto the `L`-linear maps. The summand for `s` is `V^{[r_Y]}_{d_Y} ⊗ V^{[r_X + s]}_{¬d_X}`
  in its tensor basis (`Cited.clPairRep`), the first part of `hfac`. -/
theorem odd_whole_hom_restrictScalars {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)
    (i : Fin t) {L : Type} [Field L] [Fintype L] [CharP L p] {a b : ℕ}
    (ρY : ClProd Fs →* GL (Fin a) L) (ρX : ClProd Fs →* GL (Fin b) L)
    (hY : (∀ g, ρY g = 1) ∨ IsBasicOf Fs i ρY) (hX : (∀ g, ρX g = 1) ∨ IsBasicOf Fs i ρX)
    (hfac : FactorH1 (Fs i))
    (hperf : ⁅(⊤ : Subgroup (Fs i).form.derived), (⊤ : Subgroup (Fs i).form.derived)⁆ = ⊤) :
    H1Zero ((sideRep ρY ((dualHom b).comp ρX)).comp
      (MonoidHom.mulSingle (fun j => (Fs j).form.derived) i)) := by
  classical
  let ι := MonoidHom.mulSingle (fun j => (Fs j).form.derived) i
  change H1Zero (sideRep (ρY.comp ι) (((dualHom b).comp ρX).comp ι))
  -- a basic module of the factor `i` is `V^{[r]}_d` over `F_p`, in `L`-coordinates
  have hι : ∀ y : (Fs i).form.derived,
      ClProd.nat Fs i (ι y) = (y : GL (Fin (Fs i).n) (Fs i).K) := fun y =>
    P6Ext.nat_mulSingle i y
  have hbasic : ∀ {c : ℕ} {ρ : ClProd Fs →* GL (Fin c) L}, IsBasicOf Fs i ρ →
      H1Zero (matRep (ρ.comp ι)) := by
    intro c ρ h
    obtain ⟨e, r, d, ξ, -, heq⟩ := P6Ext.isBasicOf_coords h
    refine h1Zero_of_addEquiv _ (matRep (Cited.clBasicHom p (Fs i).form r d)) ξ.symm
      (fun y v => ?_) (hfac.2 r d)
    apply ξ.injective
    have := heq (ι y) (ξ.symm v)
    rw [hι, AddEquiv.apply_symm_apply] at this
    rw [AddEquiv.apply_symm_apply, matRep_apply, matRep_apply]
    exact this.symm
  rcases hY with hY | hY <;> rcases hX with hX | hX
  · -- both trivial: `D_i` is perfect
    refine P6Ext.h1Zero_of_trivial_perfect _ (fun y => ?_) hperf
    refine LinearMap.ext fun A => ?_
    simp [hY, hX]
  · -- `Y` trivial: the rows are copies of the dual of `X`
    exact P6Ext.h1Zero_sideRep_rows _ _ (fun y => hY _) (hbasic (P6Ext.isBasicOf_dual hX))
  · -- `X` trivial: the columns are copies of `Y`
    exact P6Ext.h1Zero_sideRep_cols _ _ (fun y => by simp [hX]) (hbasic hY)
  · -- both basic: the semilinear parts are the tensor products `V^{[r₁]}_{d₁} ⊗ V^{[r₂]}_{d₂}`
    obtain ⟨eY, rY, dY, ξY, hsY, heY⟩ := P6Ext.isBasicOf_coords hY
    obtain ⟨eX, rX, dX, ξX, hsX, heX⟩ := P6Ext.isBasicOf_coords hX
    rw [MonoidHom.comp_assoc]
    refine P6Ext.h1Zero_restrictScalars_hom (p := p) (K := (Fs i).K) (L := L)
      (D := (Fs i).form.derived) (Cited.clBasicHom p (Fs i).form rY dY)
      (Cited.clBasicHom p (Fs i).form rX dX) (ρY.comp ι) (ρX.comp ι) eY eX ξY ξX hsY hsX
      (fun y x => ?_) (fun y x => ?_) (fun s => ?_)
    · have := heY (ι y) x
      rwa [hι] at this
    · have := heX (ι y) x
      rwa [hι] at this
    · have e : (dualHom (Fs i).n).comp ((twistHom p (Fs i).n s).comp
          (Cited.clBasicHom p (Fs i).form rX dX)) =
          Cited.clBasicHom p (Fs i).form (rX + s) (!dX) :=
        MonoidHom.ext fun y => P6Ext.dualHom_twistHom_twistDualHom rX s dX _
      rw [e]
      exact h1Zero_of_addEquiv _ _ (AddEquiv.refl _) (fun _ _ => rfl)
        (hfac.1 rY dY (rX + s) (!dX))

/-- **Step of `family:odd-whole-hom`: one factor** (`family:odd-whole-hom`). Let `X`, `Y`
be basic modules of the factor `i`, or trivial: the summand `Hom(X, Y)` is inflated from the
factor `i` (`h1Zero_of_actsThrough`, by `family:trivial-h2`), and there it is
`odd_whole_hom_restrictScalars`. Proved from these. -/
theorem odd_whole_hom_oneFactor {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) (i : Fin t)
    {L : Type} [Field L] [Fintype L] [CharP L p] {a b : ℕ} (ρY : ClProd Fs →* GL (Fin a) L)
    (ρX : ClProd Fs →* GL (Fin b) L) (hY : (∀ g, ρY g = 1) ∨ IsBasicOf Fs i ρY)
    (hX : (∀ g, ρX g = 1) ∨ IsBasicOf Fs i ρX) (hfac : FactorH1 (Fs i))
    (hperf : ⁅(⊤ : Subgroup (Fs i).form.derived), (⊤ : Subgroup (Fs i).form.derived)⁆ = ⊤)
    (htriv : ∀ (W : Type) [AddCommGroup W] (ρ : Representation ℤ (ClProd Fs) W)
      (T : AddSubgroup W), Finite T → (∀ x ∈ T, p • x = 0) → (∀ g, ∀ x ∈ T, ρ g x = x) →
        H1QuotZero ρ T ⊥ ∧ H2QuotZero ρ T ⊥) :
    H1Zero (sideRep ρY ((dualHom b).comp ρX)) := by
  have hY1 : ∀ g : ClProd Fs, g i = 1 → ρY g = 1 := fun g hg =>
    hY.elim (fun h => h g) fun h => isBasicOf_actsThrough h g hg
  have hX1 : ∀ g : ClProd Fs, g i = 1 → ρX g = 1 := fun g hg =>
    hX.elim (fun h => h g) fun h => isBasicOf_actsThrough h g hg
  refine h1Zero_of_actsThrough Fs i (fun x => ?_) _ (fun g hg => ?_) htriv
    (odd_whole_hom_restrictScalars Fs i ρY ρX hY hX hfac hperf)
  · ext u v
    simp [Matrix.smul_apply, nsmul_eq_mul, CharP.cast_eq_zero]
  · refine LinearMap.ext fun A => ?_
    simp [hY1 g hg, hX1 g hg]

/-- **Step of `family:odd-whole-hom`: independent factors** (`family:odd-whole-hom`). Let `X` be a
basic module of the factor `i` and `Y` one of the factor `j ≠ i`. Then `H^1(D, Hom_L(X, Y)) = 0`.
Proved: `D` is the image of `D × D` under the surjection `piSelect i`, which takes the coordinate
`i` from the second factor (acting on `X`) and the others from the first (acting on `Y`); there
`Hom_L(X, Y) = Y ⊗_L X^*` is the external tensor product (`P6Ext.tensorMat`). The modules `Y` and
`X^*` (again basic, `P6Ext.isBasicOf_dual`) have no nonzero fixed vectors
(`P6Ext.h0Zero_matRep_of_isBasicOf`: the natural modules of the stable derived classical groups
are irreducible), so `family:product-cocycles` (`family_product_cocycles`) gives `H^1 = 0`. -/
theorem odd_whole_hom_external {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)
    (hF : ClProd.Stable Fs) {i j : Fin t} (hij : i ≠ j) {L : Type} [Field L] [Fintype L]
    [CharP L p] {a b : ℕ} (ρY : ClProd Fs →* GL (Fin a) L) (ρX : ClProd Fs →* GL (Fin b) L)
    (hY : IsBasicOf Fs j ρY) (hX : IsBasicOf Fs i ρX) :
    H1Zero (sideRep ρY ((dualHom b).comp ρX)) := by
  -- the fixed spaces of `Y` and of `X^*` vanish
  have hY0 : H0Zero (matRep ρY) := P6Ext.h0Zero_matRep_of_isBasicOf hF hY
  have hX0 : H0Zero (matRep ((dualHom b).comp ρX)) :=
    P6Ext.h0Zero_matRep_of_isBasicOf hF (P6Ext.isBasicOf_dual hX)
  have hprod := family_product_cocycles (matRep ρY) (matRep ((dualHom b).comp ρX)) hY0 hX0
  -- `ψ(x, y)` has the coordinate `i` of `y` and the others of `x`
  have hψY : ∀ x y : ClProd Fs, ρY (piSelect i (x, y)) = ρY x := by
    intro x y
    have h1 : ρY (x⁻¹ * piSelect i (x, y)) = 1 := isBasicOf_actsThrough hY _ (by
      rw [Pi.mul_apply, Pi.inv_apply, piSelect_apply_ne (Ne.symm hij), inv_mul_cancel])
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  have hψX : ∀ x y : ClProd Fs, ρX (piSelect i (x, y)) = ρX y := by
    intro x y
    have h1 : ρX (y⁻¹ * piSelect i (x, y)) = 1 := isBasicOf_actsThrough hX _ (by
      rw [Pi.mul_apply, Pi.inv_apply, piSelect_apply_self, inv_mul_cancel])
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  refine h1QuotZero_of_comp_surj _ (piSelect i) (piSelect_surjective i) ?_
  refine h1Zero_of_addEquiv _ _ (P6Ext.tensorMat L a b).symm (fun g A => ?_) hprod
  apply (P6Ext.tensorMat L a b).injective
  rw [AddEquiv.apply_symm_apply, P6Ext.tensorMat_prodTensorRep, AddEquiv.apply_symm_apply]
  obtain ⟨x, y⟩ := g
  simp only [MonoidHom.coe_comp, Function.comp_apply, sideRep_apply, hψY, hψX]

end GroupIso.Classical
