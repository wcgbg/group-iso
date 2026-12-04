/-
Vendored from AxiomMath/CFSG. Released under the Apache License 2.0 (the CFSG repository's
LICENSE file; the original file has no copyright header of its own).
-/
import GroupIso.Vendor.CFSG.LieType.BorelTits.OrthogonalForm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic

/-!
# Vendored from CFSG: Lagrangian subspaces and the Dickson invariant

**Source.** https://github.com/AxiomMath/CFSG, commit
`965a0775e82217494217503621b843e1b0e1e337`, file `CFSG/LieType/BorelTits/Families.lean`.
Apache License 2.0.

The Dickson invariant of an isometry `g` relative to a Lagrangian `X₀` is
`dim X₀ - dim (X₀ ∩ g X₀) mod 2`; `QuadForm.dicksonInvariant_mul` proves that it is additive, by
the parity identity `QuadForm.IsLagrangian.even_add_add` for three Lagrangians.

**Changes.**
* This copy retains the declarations needed for `QuadForm.dicksonInvariant_mul` and
  the `prodNeg` construction through `prodNeg_Q_prodMap`. The omitted material includes
  `IsTotallySingular.sup_span`, `isLagrangian_iff_maximal`, `finrank_eq_of_maximal`,
  `exists_isLagrangian_le`, `exists_isLagrangian_pair`, `dicksonInvariant_eq`, the reflection
  lemmas, `dicksonHom`, `prodIdRep`, `orthGroup` and `StatedOmega`.
* The Lean module-system keywords (`module`, `public import`, `public section`, `@[expose]`) are
  removed; the import `CFSG.LieType.BorelTits.OrthogonalModels` is replaced by the vendored
  `OrthogonalForm` plus the Mathlib modules these declarations need, and
  `open Module Matrix CFSG.Assembly.LowTwoRank` by `open Module`.
* The universe `w`, used only by dropped declarations, is removed.
* Mathlib drift: in `dicksonInvariant_mul`, the deprecated `Module.End.mul_apply` is replaced by
  `mul_apply_eq_comp`.
* This header and module docstring are added.
-/

namespace CFSG.LieType.BorelTits

open Module

universe u v

section General

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

namespace ReflForm

variable {F : ReflForm K V}

theorem IsTotallyIsotropic.finrank_add_finrank_inf_le [FiniteDimensional K V]
    {Y : Submodule K V} (hY : F.IsTotallyIsotropic Y) (X : Submodule K V) :
    finrank K Y + finrank K ↥(X ⊓ Y) ≤ finrank K X + finrank K ↥(Y ⊓ F.perp X) := by
  have hle : Y ⊔ F.perp X ≤ F.perp (X ⊓ Y) :=
    sup_le (hY.trans (F.perp_antitone inf_le_right)) (F.perp_antitone inf_le_left)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq Y (F.perp X)
  have h2 := Submodule.finrank_mono hle
  have h3 := F.finrank_perp X
  have h4 := F.finrank_perp (X ⊓ Y)
  omega

variable (F) in
theorem finrank_le_finrank_inf_perp_span_singleton_add_one [FiniteDimensional K V]
    (A : Submodule K V) (v : V) : finrank K A ≤ finrank K ↥(A ⊓ F.perp (K ∙ v)) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A (F.perp (K ∙ v))
  have h2 := Submodule.finrank_le (A ⊔ F.perp (K ∙ v))
  have h3 := F.finrank_perp (K ∙ v)
  have h4 : finrank K (K ∙ v) ≤ 1 := (finrank_span_le_card ({v} : Set V)).trans (by simp)
  omega

end ReflForm

namespace QuadForm

variable (Φ : QuadForm K V)

private theorem polar_smul_left' (c : K) (u v : V) :
    Φ.polar.β (c • u) v = c * Φ.polar.β u v := by
  rw [Φ.polar.smul_left, Φ.polar_σ, RingEquiv.refl_apply]

def IsTotallySingular (W : Submodule K V) : Prop :=
  ∀ w ∈ W, Φ.Q w = 0

variable {Φ}

theorem IsTotallySingular.mono {W W' : Submodule K V} (hW : Φ.IsTotallySingular W)
    (h : W' ≤ W) : Φ.IsTotallySingular W' :=
  fun w hw => hW w (h hw)

theorem isTotallySingular_bot : Φ.IsTotallySingular ⊥ := by
  intro w hw
  rw [Submodule.mem_bot] at hw
  rw [hw, Φ.Q_zero]

theorem isTotallySingular_span_singleton {v : V} (hv : Φ.Q v = 0) :
    Φ.IsTotallySingular (K ∙ v) := by
  intro w hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [Φ.Q_smul, hv, mul_zero]

theorem IsTotallySingular.isTotallyIsotropic {W : Submodule K V}
    (hW : Φ.IsTotallySingular W) : Φ.polar.IsTotallyIsotropic W := by
  intro v hv w hw
  have h := Φ.Q_add w v
  rw [hW _ (add_mem hw hv), hW w hw, hW v hv] at h
  linear_combination -h

theorem IsTotallySingular.sup {A B : Submodule K V} (hA : Φ.IsTotallySingular A)
    (hB : Φ.IsTotallySingular B) (hAB : A ≤ Φ.polar.perp B) : Φ.IsTotallySingular (A ⊔ B) := by
  intro w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
  rw [Φ.Q_add, hA a ha, hB b hb, Φ.polar_symm, hAB ha b hb, add_zero, add_zero]

theorem IsTotallySingular.two_mul_finrank_le [FiniteDimensional K V] {W : Submodule K V}
    (hW : Φ.IsTotallySingular W) : 2 * finrank K W ≤ finrank K V := by
  have h1 := Φ.polar.finrank_perp W
  have h2 := Submodule.finrank_mono hW.isTotallyIsotropic
  omega

variable (Φ) in
def IsLagrangian (W : Submodule K V) : Prop :=
  Φ.IsTotallySingular W ∧ 2 * finrank K W = finrank K V

theorem IsLagrangian.perp_eq [FiniteDimensional K V] {X : Submodule K V}
    (hX : Φ.IsLagrangian X) : Φ.polar.perp X = X := by
  have h1 := Φ.polar.finrank_perp X
  have h2 := hX.2
  exact (Submodule.eq_of_le_of_finrank_eq hX.1.isTotallyIsotropic (by omega)).symm

theorem IsLagrangian.eq_of_le [FiniteDimensional K V] {X Y : Submodule K V}
    (hX : Φ.IsLagrangian X) (hY : Φ.IsTotallySingular Y) (hXY : X ≤ Y) : X = Y := by
  have h1 := hY.two_mul_finrank_le
  have h2 := Submodule.finrank_mono hXY
  exact Submodule.eq_of_le_of_finrank_eq hXY (by have := hX.2; omega)

private theorem finrank_inf_le_finrank_inf_add_one [FiniteDimensional K V]
    {I Y : Submodule K V} (hIY : I ≤ Y) (hI : finrank K I + 1 = finrank K Y)
    (X : Submodule K V) : finrank K ↥(X ⊓ Y) ≤ finrank K ↥(X ⊓ I) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ Y) I
  have h2 : X ⊓ Y ⊓ I = X ⊓ I := by rw [inf_assoc, inf_eq_right.mpr hIY]
  have h3 := Submodule.finrank_mono (sup_le inf_le_right hIY : X ⊓ Y ⊔ I ≤ Y)
  rw [h2] at h1
  omega

theorem IsLagrangian.mem_of_mem_perp [FiniteDimensional K V] {I Y : Submodule K V}
    (hY : Φ.IsLagrangian Y) (hIY : I ≤ Y) (hI : finrank K I + 1 = finrank K Y) {y u : V}
    (hy : y ∈ Y) (hyI : y ∉ I) (hu : u ∈ Φ.polar.perp I) (hyu : Φ.polar.β y u = 0) : u ∈ Y := by
  have hle : I ⊔ K ∙ y ≤ Y := sup_le hIY ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
  have hY' : I ⊔ K ∙ y = Y := by
    have h1 := Submodule.finrank_lt_finrank_of_lt (Submodule.lt_sup_iff_notMem.mpr hyI)
    have h2 := Submodule.finrank_mono hle
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  rw [← hY.perp_eq, ← hY', Φ.polar.perp_sup]
  exact Submodule.mem_inf.mpr ⟨hu, Φ.polar.mem_perp_span_singleton.mpr hyu⟩

theorem IsLagrangian.mem_or_mem_of_mem_sup [FiniteDimensional K V] {Y Y' : Submodule K V}
    (hY : Φ.IsLagrangian Y) (hY' : Φ.IsLagrangian Y')
    (hYY' : finrank K ↥(Y ⊓ Y') + 1 = finrank K Y) {w : V} (hw : w ∈ Y ⊔ Y')
    (hQw : Φ.Q w = 0) : w ∈ Y ∨ w ∈ Y' := by
  obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.mp hw
  have hyy' : Φ.polar.β y' y = 0 := by
    rw [Φ.Q_add, hY.1 y hy, hY'.1 y' hy', zero_add, zero_add] at hQw
    rw [Φ.polar_symm]
    exact hQw
  by_cases hy'Y : y' ∈ Y
  · exact Or.inl (add_mem hy hy'Y)
  · have hfin : finrank K ↥(Y ⊓ Y') + 1 = finrank K Y' := by
      have := hY.2
      have := hY'.2
      omega
    refine Or.inr (add_mem ?_ hy')
    exact hY'.mem_of_mem_perp inf_le_right hfin hy' (fun h => hy'Y (Submodule.mem_inf.mp h).1)
      (Φ.polar.perp_antitone inf_le_left (hY.1.isTotallyIsotropic hy)) hyy'

theorem IsLagrangian.finrank_inf_flip [FiniteDimensional K V] {n : ℕ}
    (hn : finrank K V = 2 * n) {X Y Y' : Submodule K V} (hX : Φ.IsLagrangian X)
    (hY : Φ.IsLagrangian Y) (hY' : Φ.IsLagrangian Y') (hI : finrank K ↥(Y ⊓ Y') + 1 = n) :
    finrank K ↥(X ⊓ Y) = finrank K ↥(X ⊓ (Y ⊓ Y')) ∧
        finrank K ↥(X ⊓ Y') = finrank K ↥(X ⊓ (Y ⊓ Y')) + 1 ∨
      finrank K ↥(X ⊓ Y) = finrank K ↥(X ⊓ (Y ⊓ Y')) + 1 ∧
        finrank K ↥(X ⊓ Y') = finrank K ↥(X ⊓ (Y ⊓ Y')) := by
  have hXn := hX.2
  have hYn := hY.2
  have hY'n := hY'.2
  have hle1 := finrank_inf_le_finrank_inf_add_one (inf_le_left : Y ⊓ Y' ≤ Y) (by omega) X
  have hle2 := finrank_inf_le_finrank_inf_add_one (inf_le_right : Y ⊓ Y' ≤ Y') (by omega) X
  have hsub1 : X ⊓ (Y ⊓ Y') ≤ X ⊓ Y := inf_le_inf_left X inf_le_left
  have hsub2 : X ⊓ (Y ⊓ Y') ≤ X ⊓ Y' := inf_le_inf_left X inf_le_right
  have hge1 := Submodule.finrank_mono hsub1
  have hge2 := Submodule.finrank_mono hsub2
  have hnb : ¬(finrank K ↥(X ⊓ (Y ⊓ Y')) < finrank K ↥(X ⊓ Y) ∧
      finrank K ↥(X ⊓ (Y ⊓ Y')) < finrank K ↥(X ⊓ Y')) := by
    rintro ⟨h1, h2⟩
    obtain ⟨y, hy, hyI⟩ :=
      IsConcreteLE.exists_of_lt (Submodule.lt_of_le_of_finrank_lt_finrank hsub1 h1)
    obtain ⟨y', hy', hy'I⟩ :=
      IsConcreteLE.exists_of_lt (Submodule.lt_of_le_of_finrank_lt_finrank hsub2 h2)
    rw [Submodule.mem_inf] at hy hy'
    have hyY' : y ∈ Y' := hY'.mem_of_mem_perp inf_le_right (by omega) hy'.2
      (fun h => hy'I (Submodule.mem_inf.mpr ⟨hy'.1, h⟩))
      (Φ.polar.perp_antitone inf_le_left (hY.1.isTotallyIsotropic hy.2))
      (hX.1.isTotallyIsotropic hy.1 y' hy'.1)
    exact hyI (Submodule.mem_inf.mpr ⟨hy.1, Submodule.mem_inf.mpr ⟨hy.2, hyY'⟩⟩)
  have hne : ¬(finrank K ↥(X ⊓ Y) = finrank K ↥(X ⊓ (Y ⊓ Y')) ∧
      finrank K ↥(X ⊓ Y') = finrank K ↥(X ⊓ (Y ⊓ Y'))) := by
    rintro ⟨h1, h2⟩
    have e1 := Submodule.eq_of_le_of_finrank_eq hsub1 h1.symm
    have e2 := Submodule.eq_of_le_of_finrank_eq hsub2 h2.symm
    have hIiso : Φ.polar.IsTotallyIsotropic (Y ⊓ Y') := hY.1.isTotallyIsotropic.mono inf_le_left
    have hA := hX.1.isTotallyIsotropic.finrank_add_finrank_inf_le (Y ⊓ Y')
    rw [inf_comm (Y ⊓ Y') X] at hA
    have hlt : X ⊓ (Y ⊓ Y') < X ⊓ Φ.polar.perp (Y ⊓ Y') :=
      Submodule.lt_of_le_of_finrank_lt_finrank (inf_le_inf_left X hIiso) (by omega)
    obtain ⟨w, hw, hwI⟩ := IsConcreteLE.exists_of_lt hlt
    rw [Submodule.mem_inf] at hw
    have hperp : Y ⊔ Y' = Φ.polar.perp (Y ⊓ Y') := by
      refine Submodule.eq_of_le_of_finrank_eq
        (sup_le (hY.1.isTotallyIsotropic.trans (Φ.polar.perp_antitone inf_le_left))
          (hY'.1.isTotallyIsotropic.trans (Φ.polar.perp_antitone inf_le_right))) ?_
      have := Submodule.finrank_sup_add_finrank_inf_eq Y Y'
      have := Φ.polar.finrank_perp (Y ⊓ Y')
      omega
    rcases hY.mem_or_mem_of_mem_sup hY' (by omega) (by rw [hperp]; exact hw.2) (hX.1 w hw.1)
      with h | h
    · exact hwI (by rw [e1]; exact Submodule.mem_inf.mpr ⟨hw.1, h⟩)
    · exact hwI (by rw [e2]; exact Submodule.mem_inf.mpr ⟨hw.1, h⟩)
  omega

theorem IsLagrangian.exists_finrank_inf_eq_succ [FiniteDimensional K V] {n : ℕ}
    (hn : finrank K V = 2 * n) {Y Z : Submodule K V} (hY : Φ.IsLagrangian Y)
    (hZ : Φ.IsLagrangian Z) (hYZ : finrank K ↥(Y ⊓ Z) < n) :
    ∃ Y', Φ.IsLagrangian Y' ∧ finrank K ↥(Y ⊓ Y') + 1 = n ∧
      finrank K ↥(Y' ⊓ Z) = finrank K ↥(Y ⊓ Z) + 1 := by
  have hYn := hY.2
  have hZn := hZ.2
  obtain ⟨z, hz, hzY⟩ : ∃ z ∈ Z, z ∉ Y := by
    by_contra! h
    have := Submodule.finrank_mono (le_inf h le_rfl : Z ≤ Y ⊓ Z)
    omega
  set A := Y ⊓ Φ.polar.perp (K ∙ z)
  have hAY : finrank K Y ≤ finrank K A + 1 :=
    Φ.polar.finrank_le_finrank_inf_perp_span_singleton_add_one Y z
  have hzA : z ∉ A := fun h => hzY (Submodule.mem_inf.mp h).1
  have hY's : Φ.IsTotallySingular (A ⊔ K ∙ z) :=
    (hY.1.mono inf_le_left).sup (isTotallySingular_span_singleton (hZ.1 z hz)) inf_le_right
  have h1 := Submodule.finrank_lt_finrank_of_lt (Submodule.lt_sup_iff_notMem.mpr hzA)
  have h2 := hY's.two_mul_finrank_le
  have hY' : Φ.IsLagrangian (A ⊔ K ∙ z) := ⟨hY's, by omega⟩
  have hzY' : z ∈ A ⊔ K ∙ z := Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
  have hYY' : finrank K ↥(Y ⊓ (A ⊔ K ∙ z)) + 1 = n := by
    have h3 := Submodule.finrank_mono (le_inf inf_le_left le_sup_left : A ≤ Y ⊓ (A ⊔ K ∙ z))
    have h4 : finrank K ↥(Y ⊓ (A ⊔ K ∙ z)) < finrank K Y := by
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h => hzY ?_)
      rw [hY.eq_of_le hY's (h.symm.le.trans inf_le_right)]
      exact hzY'
    omega
  refine ⟨A ⊔ K ∙ z, hY', hYY', ?_⟩
  have hZY' : Y ⊓ Z ≤ (A ⊔ K ∙ z) ⊓ Z := fun u hu => by
    rw [Submodule.mem_inf] at hu ⊢
    refine ⟨Submodule.mem_sup_left (Submodule.mem_inf.mpr ⟨hu.1, ?_⟩), hu.2⟩
    exact Φ.polar.mem_perp_span_singleton.mpr (hZ.1.isTotallyIsotropic hu.2 z hz)
  have hlt : Y ⊓ Z < (A ⊔ K ∙ z) ⊓ Z := lt_of_le_of_ne hZY' fun h => hzY <| by
    have : z ∈ (A ⊔ K ∙ z) ⊓ Z := Submodule.mem_inf.mpr ⟨hzY', hz⟩
    rw [← h] at this
    exact (Submodule.mem_inf.mp this).1
  have h5 := Submodule.finrank_lt_finrank_of_lt hlt
  have h6 := finrank_inf_le_finrank_inf_add_one (inf_le_right : Y ⊓ (A ⊔ K ∙ z) ≤ A ⊔ K ∙ z)
    (by omega) Z
  have h7 := Submodule.finrank_mono
    (inf_le_inf_left Z inf_le_left : Z ⊓ (Y ⊓ (A ⊔ K ∙ z)) ≤ Z ⊓ Y)
  rw [inf_comm Z (A ⊔ K ∙ z), inf_comm Z Y] at *
  omega

theorem IsLagrangian.even_add_add [FiniteDimensional K V] {n : ℕ} (hn : finrank K V = 2 * n)
    {X Y Z : Submodule K V} (hX : Φ.IsLagrangian X) (hY : Φ.IsLagrangian Y)
    (hZ : Φ.IsLagrangian Z) :
    Even ((n - finrank K ↥(X ⊓ Y)) + (n - finrank K ↥(Y ⊓ Z)) + (n - finrank K ↥(X ⊓ Z))) := by
  suffices h : ∀ k, ∀ Y, Φ.IsLagrangian Y → n - finrank K ↥(Y ⊓ Z) = k →
      Even ((n - finrank K ↥(X ⊓ Y)) + (n - finrank K ↥(Y ⊓ Z)) + (n - finrank K ↥(X ⊓ Z))) from
    h _ Y hY rfl
  intro k
  induction k with
  | zero =>
    intro Y hY hk
    have hYn := hY.2
    have hle := Submodule.finrank_mono (inf_le_left : Y ⊓ Z ≤ Y)
    have hYZ : Y ⊓ Z = Y := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    have hYeq : Y = Z := hY.eq_of_le hZ.1 (hYZ.symm.le.trans inf_le_right)
    subst hYeq
    rw [inf_idem, Nat.even_iff]
    omega
  | succ k ih =>
    intro Y hY hk
    have hYn := hY.2
    obtain ⟨Y', hY', hYY', hY'Z⟩ := hY.exists_finrank_inf_eq_succ hn hZ (by omega)
    have hih := ih Y' hY' (by omega)
    have hflip := hX.finrank_inf_flip hn hY hY' hYY'
    have hXn := hX.2
    have h1 := Submodule.finrank_mono (inf_le_left : X ⊓ Y ≤ X)
    have h2 := Submodule.finrank_mono (inf_le_left : X ⊓ Y' ≤ X)
    have h3 := Submodule.finrank_mono (inf_le_left : X ⊓ Z ≤ X)
    have h4 := Submodule.finrank_mono (inf_le_left : Y' ⊓ Z ≤ Y')
    have hY'n := hY'.2
    rw [Nat.even_iff] at hih ⊢
    omega

theorem injective_of_Q {g : V →ₗ[K] V} (hg : ∀ v, Φ.Q (g v) = Φ.Q v) :
    Function.Injective g := by
  refine (injective_iff_map_eq_zero g).mpr fun v hv => Φ.polar.nondeg v fun u => ?_
  rw [← Φ.polar_map_of_Q hg, hv, Φ.polar.β_zero_left]

theorem finrank_map_of_Q {g : V →ₗ[K] V} (hg : ∀ v, Φ.Q (g v) = Φ.Q v) (W : Submodule K V) :
    finrank K ↥(W.map g) = finrank K W :=
  (Submodule.equivMapOfInjective g (injective_of_Q hg) W).finrank_eq.symm

theorem IsLagrangian.map {X : Submodule K V} (hX : Φ.IsLagrangian X) {g : V →ₗ[K] V}
    (hg : ∀ v, Φ.Q (g v) = Φ.Q v) : Φ.IsLagrangian (X.map g) := by
  refine ⟨?_, by rw [finrank_map_of_Q hg]; exact hX.2⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [hg]
  exact hX.1 x hx

end QuadForm

noncomputable def dicksonInvariant (X₀ : Submodule K V) (g : Module.End K V) : ZMod 2 :=
  (finrank K X₀ - finrank K ↥(X₀ ⊓ X₀.map g) : ℕ)

namespace QuadForm

variable {Φ : QuadForm K V}

theorem dicksonInvariant_mul [FiniteDimensional K V] {X₀ : Submodule K V}
    (hX₀ : Φ.IsLagrangian X₀) {g h : Module.End K V} (hg : ∀ v, Φ.Q (g v) = Φ.Q v)
    (hh : ∀ v, Φ.Q (h v) = Φ.Q v) :
    dicksonInvariant X₀ (g * h) = dicksonInvariant X₀ g + dicksonInvariant X₀ h := by
  have hgh : ∀ v, Φ.Q ((g * h) v) = Φ.Q v := fun v => by rw [mul_apply_eq_comp, hg, hh]
  have hpar := hX₀.even_add_add hX₀.2.symm (hX₀.map hg) (hX₀.map hgh)
  have hmap : X₀.map g ⊓ X₀.map (g * h) = (X₀ ⊓ X₀.map h).map g := by
    rw [Module.End.mul_eq_comp, Submodule.map_comp, Submodule.map_inf g (injective_of_Q hg)]
  rw [hmap, finrank_map_of_Q hg, Nat.even_iff] at hpar
  have h1 := Submodule.finrank_mono (inf_le_left : X₀ ⊓ X₀.map g ≤ X₀)
  have h2 := Submodule.finrank_mono (inf_le_left : X₀ ⊓ X₀.map h ≤ X₀)
  have h3 := Submodule.finrank_mono (inf_le_left : X₀ ⊓ X₀.map (g * h) ≤ X₀)
  rw [dicksonInvariant, dicksonInvariant, dicksonInvariant, ← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff']
  omega

variable (Φ) in
def prodNeg : QuadForm K (V × V) where
  Q p := Φ.Q p.1 - Φ.Q p.2
  polar :=
    { σ := RingEquiv.refl K
      β := fun p q => Φ.polar.β p.1 q.1 - Φ.polar.β p.2 q.2
      add_left := fun p p' q => by
        simp only [Prod.fst_add, Prod.snd_add, Φ.polar.add_left]
        ring
      smul_left := fun c p q => by
        simp only [Prod.smul_fst, Prod.smul_snd, polar_smul_left', RingEquiv.refl_apply]
        ring
      add_right := fun p q q' => by
        simp only [Prod.fst_add, Prod.snd_add, Φ.polar.add_right]
        ring
      smul_right := fun c p q => by
        simp only [Prod.smul_fst, Prod.smul_snd, Φ.polar.smul_right]
        ring
      refl := fun p q h => by
        have h' : Φ.polar.β p.1 q.1 - Φ.polar.β p.2 q.2 = 0 := h
        show Φ.polar.β q.1 p.1 - Φ.polar.β q.2 p.2 = 0
        rw [Φ.polar_symm q.1, Φ.polar_symm q.2]
        exact h'
      nondeg := fun p h => by
        have h1 : p.1 = 0 := Φ.polar.nondeg _ fun u => by
          simpa [Φ.polar.β_zero_right] using h (u, 0)
        have h2 : p.2 = 0 := Φ.polar.nondeg _ fun u => by
          simpa [Φ.polar.β_zero_right] using h (0, u)
        exact Prod.ext h1 h2 }
  polar_σ := rfl
  Q_smul := fun c p => by
    simp only [Prod.smul_fst, Prod.smul_snd, Φ.Q_smul]
    ring
  Q_add := fun p q => by
    simp only [Prod.fst_add, Prod.snd_add, Φ.Q_add]
    ring

variable (Φ) in
@[simp] theorem prodNeg_Q (p : V × V) : Φ.prodNeg.Q p = Φ.Q p.1 - Φ.Q p.2 :=
  rfl

variable (Φ) in
@[simp] theorem prodNeg_polar_β (p q : V × V) :
    Φ.prodNeg.polar.β p q = Φ.polar.β p.1 q.1 - Φ.polar.β p.2 q.2 :=
  rfl

variable (Φ) in
theorem isLagrangian_prodNeg_diagonal [FiniteDimensional K V] :
    Φ.prodNeg.IsLagrangian (LinearMap.range (LinearMap.id.prod LinearMap.id : V →ₗ[K] V × V)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    simp
  · rw [LinearMap.finrank_range_of_inj fun v w h => congrArg Prod.fst h, Module.finrank_prod]
    ring

theorem prodNeg_Q_prodMap {g : Module.End K V} (hg : ∀ v, Φ.Q (g v) = Φ.Q v) (p : V × V) :
    Φ.prodNeg.Q (g.prodMap LinearMap.id p) = Φ.prodNeg.Q p := by
  simp [hg]

end QuadForm

end General

end CFSG.LieType.BorelTits
