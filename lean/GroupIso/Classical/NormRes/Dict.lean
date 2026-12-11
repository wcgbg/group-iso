import GroupIso.Classical.NormRes.Homog
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Homogeneous cochains and Mathlib's group cohomology

Support for `family:normal-restriction` (`family:general-linear-cohomology-intertwining-maps`). Mathlib defines `H^n(G, V)` as the
cohomology of the inhomogeneous cochains `(Fin n → G) → V`. The proof of `family:normal-restriction` uses
homogeneous cochains: `G`-equivariant functions `F : G^{n+1} → V` for diagonal left translation,
with the differential `hd` of `Homog.lean`. Evaluation at `(1, g₁, g₁g₂, …, g₁⋯g_n)` gives the
inhomogeneous coordinates (`family:normal-restriction`). This file sets up the dictionary:

* `IsEquiv σ F`: `F(g x₀, …, g x_n) = σ(g) F(x₀, …, x_n)`.
* `homog σ f` and `inhom F`: the two coordinate changes, inverse to each other on equivariant
  functions (`inhom_homog`, `homog_inhom`); `inhom (hd F) = d (inhom F)` for equivariant `F`
  (`inhom_hd`), so `homog σ (d f) = hd (homog σ f)` (`homog_d`).
* `IsCob σ F`: `F = hd E` for an equivariant `E` (and `F = 0` in degree zero).
* `cls σ F`: the class in Mathlib's `groupCohomology (Rep.of σ) n` of a homogeneous cocycle `F`.
  Every class is of this form (`cls_surjective`), `cls σ F = cls σ F'` if and only if
  `IsCob σ (F - F')` (`cls_eq_iff`), and `groupCohomology.map f φ` acts on representatives by
  `F ↦ φ ∘ F ∘ f` (`cls_map`).
* `homologyπ_eq_zero_iff`: in a complex of modules, a cycle has zero class if and only if it is a
  boundary (Mathlib states this only in degrees one and two of group cohomology).

The auxiliary declarations are in the namespace `GroupIso.Classical.P6NormRes`.
-/

namespace GroupIso.Classical.P6NormRes

open CategoryTheory groupCohomology

/-! ## Boundaries in complexes of modules -/

section Boundaries

variable {k : Type} [CommRing k]

/-- In a short complex of modules, a cycle has zero class if and only if it is a boundary. -/
theorem shortComplex_homologyπ_eq_zero_iff (S : ShortComplex (ModuleCat.{0} k)) (z : S.cycles) :
    S.homologyπ z = 0 ↔ ∃ y : S.X₁, S.f y = S.iCycles z := by
  constructor
  · intro h
    have h1 := congrArg S.moduleCatHomologyIso.hom h
    rw [ShortComplex.π_moduleCatCyclesIso_hom_apply, map_zero,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at h1
    obtain ⟨y, hy⟩ := h1
    refine ⟨y, ?_⟩
    rw [← ShortComplex.moduleCatCyclesIso_hom_i_apply, ← hy]
    rfl
  · rintro ⟨y, hy⟩
    have hz : S.toCycles y = z := by
      apply (ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
      rw [← hy, ← ConcreteCategory.comp_apply, S.toCycles_i]
    rw [← hz, ← ConcreteCategory.comp_apply, S.toCycles_comp_homologyπ]
    rfl

/-- In a complex of modules, a cycle in degree `j` has zero class if and only if it is the
differential of an element in degree `i = prev j`. -/
theorem homologyπ_eq_zero_iff {ι : Type*} {c : ComplexShape ι}
    (C : HomologicalComplex (ModuleCat.{0} k) c) {i j : ι} (hij : c.prev j = i) (z : C.cycles j) :
    C.homologyπ j z = 0 ↔ ∃ y : C.X i, C.d i j y = C.iCycles j z := by
  subst hij
  exact shortComplex_homologyπ_eq_zero_iff (C.sc j) z

end Boundaries

/-! ## The dictionary -/

section Dict

variable {k G V : Type} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- Equivariance for diagonal left translation: `F(g x₀, …, g x_{n-1}) = σ(g) F(x₀, …, x_{n-1})`.
Homogeneous cochains are the equivariant functions (`family:normal-restriction`). -/
def IsEquiv (σ : Representation k G V) {n : ℕ} (F : (Fin n → G) → V) : Prop :=
  ∀ (g : G) (x : Fin n → G), F (fun i => g * x i) = σ g (F x)

/-- The homogeneous cochain of an inhomogeneous one:
`(homog σ f)(x₀, …, x_n) = σ(x₀) f(x₀⁻¹x₁, …, x_{n-1}⁻¹x_n)`. -/
def homog (σ : Representation k G V) {n : ℕ} (f : (Fin n → G) → V) : (Fin (n + 1) → G) → V :=
  fun x => σ (x 0) (f fun i => (x i.castSucc)⁻¹ * x i.succ)

/-- The inhomogeneous coordinates of a homogeneous cochain: evaluation at
`(1, g₁, g₁g₂, …, g₁⋯g_n)` (`family:normal-restriction`). -/
def inhom {n : ℕ} (F : (Fin (n + 1) → G) → V) : (Fin n → G) → V :=
  fun g => F (Fin.partialProd g)

theorem homog_zero (σ : Representation k G V) {n : ℕ} :
    homog σ (0 : (Fin n → G) → V) = 0 := by
  funext x; simp [homog]

theorem inhom_homog (σ : Representation k G V) {n : ℕ} (f : (Fin n → G) → V) :
    inhom (homog σ f) = f := by
  funext g
  simp [inhom, homog, Fin.partialProd_right_inv]

theorem homog_inhom (σ : Representation k G V) {n : ℕ} {F : (Fin (n + 1) → G) → V}
    (hF : IsEquiv σ F) : homog σ (inhom F) = F := by
  funext x
  simp only [homog, inhom]
  rw [← hF]
  congr 1
  have := Fin.partialProd_left_inv x
  funext i
  exact congrFun this i

theorem isEquiv_homog (σ : Representation k G V) {n : ℕ} (f : (Fin n → G) → V) :
    IsEquiv σ (homog σ f) := by
  intro g x
  simp only [homog, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rfl

theorem isEquiv_hd (σ : Representation k G V) {n : ℕ} {F : (Fin n → G) → V} (hF : IsEquiv σ F) :
    IsEquiv σ (hd F) := by
  intro g x
  simp only [hd_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hF]
  rfl

theorem isEquiv_zero (σ : Representation k G V) {n : ℕ} : IsEquiv σ (0 : (Fin n → G) → V) := by
  intro g x; simp

theorem isEquiv_add (σ : Representation k G V) {n : ℕ} {F F' : (Fin n → G) → V}
    (hF : IsEquiv σ F) (hF' : IsEquiv σ F') : IsEquiv σ (F + F') := by
  intro g x; simp [hF g x, hF' g x]

theorem isEquiv_sub (σ : Representation k G V) {n : ℕ} {F F' : (Fin n → G) → V}
    (hF : IsEquiv σ F) (hF' : IsEquiv σ F') : IsEquiv σ (F - F') := by
  intro g x; simp [hF g x, hF' g x]

theorem isEquiv_neg (σ : Representation k G V) {n : ℕ} {F : (Fin n → G) → V}
    (hF : IsEquiv σ F) : IsEquiv σ (-F) := by
  intro g x; simp [hF g x]

theorem isEquiv_smul (σ : Representation k G V) {n : ℕ} (c : k) {F : (Fin n → G) → V}
    (hF : IsEquiv σ F) : IsEquiv σ (c • F) := by
  intro g x; simp [hF g x]

/-- The homogeneous and inhomogeneous differentials agree:
`inhom (hd F) = d (inhom F)` for equivariant `F`. -/
theorem inhom_hd (σ : Representation k G V) {n : ℕ} {F : (Fin (n + 1) → G) → V}
    (hF : IsEquiv σ F) :
    inhom (hd F) = inhomogeneousCochains.d (Rep.of σ) n (inhom F) := by
  funext g
  rw [inhomogeneousCochains.d_hom_apply]
  simp only [inhom, hd_apply]
  rw [Fin.sum_univ_succ]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero]
    have : (Fin.partialProd g ∘ Fin.succ) =
        fun i => g 0 * Fin.partialProd (fun i => g i.succ) i := by
      funext i
      simp only [Function.comp_apply, Fin.partialProd_succ']
      rfl
    rw [this, hF]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.partialProd_contractNth, Fin.val_succ]
    rw [← Int.cast_smul_eq_zsmul k]
    push_cast
    rfl

/-- `homog σ (d f) = hd (homog σ f)`. -/
theorem homog_d (σ : Representation k G V) {n : ℕ} (f : (Fin n → G) → V) :
    homog σ (inhomogeneousCochains.d (Rep.of σ) n f) = hd (homog σ f) := by
  have h := inhom_hd σ (isEquiv_homog σ f)
  rw [inhom_homog] at h
  rw [← h, homog_inhom σ (isEquiv_hd σ (isEquiv_homog σ f))]

theorem d_inhom_eq_zero (σ : Representation k G V) {n : ℕ} {F : (Fin (n + 1) → G) → V}
    (hF : IsEquiv σ F ∧ hd F = 0) :
    inhomogeneousCochains.d (Rep.of σ) n (inhom F) = 0 := by
  rw [← inhom_hd σ hF.1, hF.2]
  rfl

/-! ## Homogeneous coboundaries -/

/-- `F` is a homogeneous coboundary: `F = hd E` with `E` equivariant, and `E = 0` in degree zero
(so that `F = 0`). -/
def IsCob (σ : Representation k G V) {n : ℕ} (F : (Fin (n + 1) → G) → V) : Prop :=
  ∃ E : (Fin n → G) → V, IsEquiv σ E ∧ (n = 0 → E = 0) ∧ F = hd E

theorem isCob_zero (σ : Representation k G V) {n : ℕ} :
    IsCob σ (0 : (Fin (n + 1) → G) → V) :=
  ⟨0, isEquiv_zero σ, fun _ => rfl, hd_zero.symm⟩

theorem isCob_add (σ : Representation k G V) {n : ℕ} {F F' : (Fin (n + 1) → G) → V}
    (hF : IsCob σ F) (hF' : IsCob σ F') : IsCob σ (F + F') := by
  obtain ⟨E, hE, hE0, rfl⟩ := hF
  obtain ⟨E', hE', hE0', rfl⟩ := hF'
  exact ⟨E + E', isEquiv_add σ hE hE', fun h => by rw [hE0 h, hE0' h, add_zero], (hd_add _ _).symm⟩

theorem isCob_neg (σ : Representation k G V) {n : ℕ} {F : (Fin (n + 1) → G) → V}
    (hF : IsCob σ F) : IsCob σ (-F) := by
  obtain ⟨E, hE, hE0, rfl⟩ := hF
  exact ⟨-E, isEquiv_neg σ hE, fun h => by rw [hE0 h, neg_zero], (hd_neg _).symm⟩

theorem isCob_sub (σ : Representation k G V) {n : ℕ} {F F' : (Fin (n + 1) → G) → V}
    (hF : IsCob σ F) (hF' : IsCob σ F') : IsCob σ (F - F') := by
  rw [sub_eq_add_neg]
  exact isCob_add σ hF (isCob_neg σ hF')

theorem isCob_smul (σ : Representation k G V) {n : ℕ} (c : k) {F : (Fin (n + 1) → G) → V}
    (hF : IsCob σ F) : IsCob σ (c • F) := by
  obtain ⟨E, hE, hE0, rfl⟩ := hF
  refine ⟨c • E, isEquiv_smul σ c hE, fun h => by rw [hE0 h, smul_zero], ?_⟩
  funext x
  simp [hd_apply, Finset.smul_sum, smul_comm c]

theorem isCob_sum {ι : Type*} (σ : Representation k G V) {n : ℕ} (s : Finset ι)
    {F : ι → (Fin (n + 1) → G) → V} (hF : ∀ i ∈ s, IsCob σ (F i)) :
    IsCob σ (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCob_zero σ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isCob_add σ (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-! ## Classes of homogeneous cocycles -/

/-- The class in `H^n(G, V)` (Mathlib's `groupCohomology`) of a homogeneous cocycle `F`, that is,
of its inhomogeneous coordinates `inhom F`; `0` if `F` is not an equivariant cocycle. -/
noncomputable def cls (σ : Representation k G V) {n : ℕ} (F : (Fin (n + 1) → G) → V) :
    groupCohomology (Rep.of σ) n := by
  classical
  exact if h : IsEquiv σ F ∧ hd F = 0 then
    groupCohomology.π (Rep.of σ) n (cocyclesMk (inhom F) (d_inhom_eq_zero σ h)) else 0

theorem cls_of (σ : Representation k G V) {n : ℕ} {F : (Fin (n + 1) → G) → V}
    (h : IsEquiv σ F ∧ hd F = 0) :
    cls σ F = groupCohomology.π (Rep.of σ) n (cocyclesMk (inhom F) (d_inhom_eq_zero σ h)) := by
  classical
  unfold cls
  split_ifs
  rfl

/-- Every class is the class of a homogeneous cocycle. -/
theorem cls_surjective (σ : Representation k G V) {n : ℕ} (x : groupCohomology (Rep.of σ) n) :
    ∃ F : (Fin (n + 1) → G) → V, IsEquiv σ F ∧ hd F = 0 ∧ cls σ F = x := by
  induction x using groupCohomology_induction_on with
  | h z =>
    have hdf : inhomogeneousCochains.d (Rep.of σ) n (iCocycles (Rep.of σ) n z) = 0 := by
      have := (inhomogeneousCochains (Rep.of σ)).iCycles_d n (n + 1)
      rw [inhomogeneousCochains.d_def] at this
      have h2 := congrArg (fun φ => φ z) this
      simp only [ConcreteCategory.comp_apply] at h2
      exact h2.trans (by simp)
    set f := iCocycles (Rep.of σ) n z
    have hF : IsEquiv σ (homog σ f) ∧ hd (homog σ f) = 0 := by
      refine ⟨isEquiv_homog σ f, ?_⟩
      rw [← homog_d, hdf]
      exact homog_zero σ
    refine ⟨homog σ f, hF.1, hF.2, ?_⟩
    rw [cls_of σ hF]
    congr 1
    apply (ModuleCat.mono_iff_injective (iCocycles (Rep.of σ) n)).1 inferInstance
    rw [iCocycles_mk, inhom_homog]

theorem iCocycles_cls (σ : Representation k G V) {n : ℕ} {F : (Fin (n + 1) → G) → V}
    (h : IsEquiv σ F ∧ hd F = 0) :
    iCocycles (Rep.of σ) n (cocyclesMk (inhom F) (d_inhom_eq_zero σ h)) = inhom F :=
  iCocycles_mk _ _

/-- A homogeneous cocycle has zero class if and only if it is a homogeneous coboundary. -/
theorem cls_eq_zero_iff (σ : Representation k G V) {n : ℕ} {F : (Fin (n + 1) → G) → V}
    (h : IsEquiv σ F ∧ hd F = 0) : cls σ F = 0 ↔ IsCob σ F := by
  rw [cls_of σ h]
  cases n with
  | zero =>
    rw [homologyπ_eq_zero_iff _ (CochainComplex.prev_nat_zero)]
    have hd0 : (inhomogeneousCochains (Rep.of σ)).d 0 0 = 0 :=
      (inhomogeneousCochains (Rep.of σ)).shape 0 0 (by simp)
    rw [hd0]
    constructor
    · rintro ⟨y, hy⟩
      have h0 : inhom F = 0 := by
        rw [← iCocycles_cls σ h]
        exact hy.symm
      refine ⟨0, isEquiv_zero σ, fun _ => rfl, ?_⟩
      rw [hd_zero, ← homog_inhom σ h.1, h0]
      exact homog_zero σ
    · rintro ⟨E, -, hE0, hFE⟩
      refine ⟨0, ?_⟩
      have : F = 0 := by rw [hFE, hE0 rfl, hd_zero]
      have h0 : inhom F = 0 := by rw [this]; rfl
      rw [iCocycles_cls σ h, h0]
      rfl
  | succ m =>
    rw [homologyπ_eq_zero_iff _ (CochainComplex.prev_nat_succ m)]
    rw [inhomogeneousCochains.d_def, iCocycles_cls σ h]
    constructor
    · rintro ⟨e, he⟩
      refine ⟨homog σ e, isEquiv_homog σ e, fun h => absurd h (Nat.succ_ne_zero m), ?_⟩
      rw [← homog_d, he, homog_inhom σ h.1]
    · rintro ⟨E, hE, -, hFE⟩
      refine ⟨inhom E, ?_⟩
      rw [← inhom_hd σ hE, ← hFE]

theorem cls_sub (σ : Representation k G V) {n : ℕ} {F F' : (Fin (n + 1) → G) → V}
    (h : IsEquiv σ F ∧ hd F = 0) (h' : IsEquiv σ F' ∧ hd F' = 0) :
    cls σ (F - F') = cls σ F - cls σ F' := by
  have h'' : IsEquiv σ (F - F') ∧ hd (F - F') = 0 :=
    ⟨isEquiv_sub σ h.1 h'.1, by rw [hd_sub, h.2, h'.2, sub_zero]⟩
  rw [cls_of σ h, cls_of σ h', cls_of σ h'', ← map_sub]
  congr 1
  apply (ModuleCat.mono_iff_injective (iCocycles (Rep.of σ) n)).1 inferInstance
  rw [map_sub, iCocycles_mk, iCocycles_mk, iCocycles_mk]
  rfl

/-- Two homogeneous cocycles have the same class if and only if they differ by a homogeneous
coboundary. -/
theorem cls_eq_iff (σ : Representation k G V) {n : ℕ} {F F' : (Fin (n + 1) → G) → V}
    (h : IsEquiv σ F ∧ hd F = 0) (h' : IsEquiv σ F' ∧ hd F' = 0) :
    cls σ F = cls σ F' ↔ IsCob σ (F - F') := by
  have h'' : IsEquiv σ (F - F') ∧ hd (F - F') = 0 :=
    ⟨isEquiv_sub σ h.1 h'.1, by rw [hd_sub, h.2, h'.2, sub_zero]⟩
  rw [← cls_eq_zero_iff σ h'', cls_sub σ h h', sub_eq_zero]

/-! ## Functoriality -/

theorem partialProd_map {H : Type} [Group H] (f : H →* G) {n : ℕ} (g : Fin n → H) :
    Fin.partialProd (fun i => f (g i)) = fun i => f (Fin.partialProd g i) := by
  funext i
  induction i using Fin.inductionOn with
  | zero => simp
  | succ i ih => rw [Fin.partialProd_succ, Fin.partialProd_succ, ih, map_mul]

/-- **Functoriality on representatives.** For `f : H → G` and a map of representations
`φ : res_f V → W`, the induced map `H^n(G, V) → H^n(H, W)` sends the class of a homogeneous
cocycle `F` to the class of `x ↦ φ(F(f x₀, …, f x_n))`. -/
theorem cls_map {H W : Type} [Group H] [AddCommGroup W] [Module k W]
    (σ : Representation k G V) (τ : Representation k H W) (f : H →* G)
    (φ : Rep.res f (Rep.of σ) ⟶ Rep.of τ) {n : ℕ} {F : (Fin (n + 1) → G) → V}
    (h : IsEquiv σ F ∧ hd F = 0) :
    (IsEquiv τ (fun x => φ.hom (F fun i => f (x i))) ∧ hd (fun x => φ.hom (F fun i => f (x i))) = 0)
      ∧ (groupCohomology.map f φ n).hom (cls σ F) = cls τ (fun x => φ.hom (F fun i => f (x i))) := by
  have h' : IsEquiv τ (fun x => φ.hom (F fun i => f (x i))) ∧
      hd (fun x => φ.hom (F fun i => f (x i))) = 0 := by
    constructor
    · intro g x
      simp only [map_mul]
      rw [h.1]
      exact LinearMap.congr_fun (φ.hom.isIntertwining' g) _
    · funext x
      have h0 := congrFun h.2 (fun i => f (x i))
      simp only [hd_apply, Pi.zero_apply] at h0 ⊢
      calc _ = φ.hom (∑ j : Fin (n + 2),
            (-1 : ℤ) ^ (j : ℕ) • F ((fun i => f (x i)) ∘ j.succAbove)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_zsmul]
            rfl
        _ = 0 := by rw [h0, map_zero]
  refine ⟨h', ?_⟩
  rw [cls_of σ h, cls_of τ h', groupCohomology.π_map_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective (iCocycles (Rep.of τ) n)).1 inferInstance
  rw [iCocycles_mk]
  have := (HomologicalComplex.cyclesMap_i (cochainsMap f φ) n)
  have h2 := congrArg (fun ψ => ψ (cocyclesMk (inhom F) (d_inhom_eq_zero σ h))) this
  simp only [ConcreteCategory.comp_apply] at h2
  rw [h2, iCocycles_mk]
  funext g
  show φ.hom (F (Fin.partialProd fun i => f (g i))) = φ.hom (F fun i => f (Fin.partialProd g i))
  rw [partialProd_map]

end Dict

end GroupIso.Classical.P6NormRes
