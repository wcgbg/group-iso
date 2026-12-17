import GroupIso.GroupIsoSec.Layer.Pairs
import GroupIso.GroupIsoSec.Layer.ExtCoords

/-!
# Shears of a group: the kernel of `pairOfAut`

`group:main` (proof of `group:main`): "The kernel on `A, Q` consists of
`(u, q) ↦ (u + z(q), q)` for `z ∈ Z¹(Q, A)`."

Here this is done in `G` itself, with `A = E(G)` identified with an additive group `V` by
`c : A ≃* Multiplicative V`, so that no section is needed. A map `ζ : G → V` with
`ζ(xy) = ζ(x) + θ_x ζ(y)` (`θ_x` conjugation by `x` on `A`) and `ζ(A) = 0` is constant on the
cosets of `A`; it is a crossed homomorphism of `G / A`. Its shear is `x ↦ c⁻¹(ζ x) x`.

## Main definitions

* `shearTheta c x`: conjugation by `x` on `A`, in the coordinates `c`.
* `zetaSub c`: the additive group of the maps `ζ` above.
* `shearHom c : Multiplicative (zetaSub c) →* MulAut G`: the shears; sums of maps go to products
  of shears.

## Main results

* `ker_pairOfAut_le_range_shearHom`: every automorphism inducing the identity on `A` and on
  `G / A` is a shear.
* `ker_pairOfAut_le_closure_shears`: the shears of an additive generating set of `zetaSub c`
  generate the kernel of `pairOfAut`.
-/

namespace GroupIso.Layer

open GroupIsoSec

noncomputable section ShearAux

variable {G : Type*} [Group G] [Finite G] {V : Type*} [AddCommGroup V]
  (c : eachar G ≃* Multiplicative V)

/-- Conjugation by `x` on `A = E(G)`, in the coordinates `c`: `θ_x v = c(x c⁻¹(v) x⁻¹)`. -/
def shearTheta (x : G) : V →+ V where
  toFun v := Multiplicative.toAdd (c (conjA x (c.symm (Multiplicative.ofAdd v))))
  map_zero' := by simp
  map_add' v w := by rw [ofAdd_add, map_mul, map_mul, map_mul, toAdd_mul]

theorem shearTheta_apply (x : G) (v : V) :
    shearTheta c x v = Multiplicative.toAdd (c (conjA x (c.symm (Multiplicative.ofAdd v)))) :=
  rfl

theorem shearTheta_symm (x : G) (v : V) :
    c.symm (Multiplicative.ofAdd (shearTheta c x v)) =
      conjA x (c.symm (Multiplicative.ofAdd v)) := by
  rw [shearTheta_apply, ofAdd_toAdd, MulEquiv.symm_apply_apply]

/-- Conjugation by an element of the abelian group `A` is trivial on `A`. -/
theorem shearTheta_of_mem {u : G} (hu : u ∈ eachar G) (v : V) : shearTheta c u v = v := by
  have h : conjA u (c.symm (Multiplicative.ofAdd v)) = c.symm (Multiplicative.ofAdd v) := by
    apply Subtype.ext
    rw [conjA_apply]
    have hc := congrArg Subtype.val (comm_of_equiv c ⟨u, hu⟩ (c.symm (Multiplicative.ofAdd v)))
    simp only [Subgroup.coe_mul] at hc
    rw [hc, mul_inv_cancel_right]
  rw [shearTheta_apply, h, MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- The maps `ζ : G → V` with `ζ(xy) = ζ(x) + θ_x ζ(y)` and `ζ(A) = 0`: the crossed
homomorphisms of `G / A` with values in `A`, in coordinates. -/
def zetaSub : AddSubgroup (G → V) where
  carrier := {ζ | (∀ x y, ζ (x * y) = ζ x + shearTheta c x (ζ y)) ∧ ∀ u ∈ eachar G, ζ u = 0}
  zero_mem' := ⟨fun x y => by simp, fun _ _ => rfl⟩
  add_mem' := fun {ζ η} hζ hη => ⟨fun x y => by
      simp only [Pi.add_apply, hζ.1, hη.1, map_add]; abel,
    fun u hu => by simp [hζ.2 u hu, hη.2 u hu]⟩
  neg_mem' := fun {ζ} hζ => ⟨fun x y => by
      simp only [Pi.neg_apply, hζ.1, map_neg]; abel,
    fun u hu => by simp [hζ.2 u hu]⟩

theorem mem_zetaSub {ζ : G → V} :
    ζ ∈ zetaSub c ↔
      (∀ x y, ζ (x * y) = ζ x + shearTheta c x (ζ y)) ∧ ∀ u ∈ eachar G, ζ u = 0 :=
  Iff.rfl

/-- The shear `x ↦ c⁻¹(ζ x) x`. -/
def shearFun (ζ : G → V) (x : G) : G := (c.symm (Multiplicative.ofAdd (ζ x)) : G) * x

theorem shearFun_apply (ζ : G → V) (x : G) :
    shearFun c ζ x = (c.symm (Multiplicative.ofAdd (ζ x)) : G) * x := rfl

variable {c}

theorem zeta_mul_of_mem {ζ : G → V} (hζ : ζ ∈ zetaSub c) {u : G} (hu : u ∈ eachar G) (x : G) :
    ζ (u * x) = ζ x := by
  rw [hζ.1, hζ.2 u hu, shearTheta_of_mem c hu, zero_add]

theorem shearFun_add {ζ : G → V} (hζ : ζ ∈ zetaSub c) (η : G → V) (x : G) :
    shearFun c (ζ + η) x = shearFun c ζ (shearFun c η x) := by
  simp only [shearFun_apply]
  rw [zeta_mul_of_mem hζ (c.symm _).2, Pi.add_apply, ofAdd_add, map_mul, Subgroup.coe_mul,
    mul_assoc]

variable (c) in
theorem shearFun_zero (x : G) : shearFun c 0 x = x := by
  simp [shearFun_apply]

theorem shearFun_mul {ζ : G → V} (hζ : ζ ∈ zetaSub c) (x y : G) :
    shearFun c ζ (x * y) = shearFun c ζ x * shearFun c ζ y := by
  simp only [shearFun_apply]
  rw [hζ.1, ofAdd_add, map_mul, shearTheta_symm, Subgroup.coe_mul, conjA_apply]
  group

variable (c)

/-- **The shears** (`group:main`): `ζ ↦ (x ↦ c⁻¹(ζ x) x)`, a homomorphism from the additive
group `zetaSub c` to the automorphisms of `G`. -/
def shearHom : Multiplicative (zetaSub c) →* MulAut G where
  toFun ζ :=
    { toFun := shearFun c (Multiplicative.toAdd ζ).1
      invFun := shearFun c (-(Multiplicative.toAdd ζ).1)
      left_inv := fun x => by
        show shearFun c _ (shearFun c _ x) = x
        rw [← shearFun_add (neg_mem (Multiplicative.toAdd ζ).2), neg_add_cancel, shearFun_zero]
      right_inv := fun x => by
        show shearFun c _ (shearFun c _ x) = x
        rw [← shearFun_add (Multiplicative.toAdd ζ).2, add_neg_cancel, shearFun_zero]
      map_mul' := shearFun_mul (Multiplicative.toAdd ζ).2 }
  map_one' := MulEquiv.ext fun x => shearFun_zero c x
  map_mul' ζ η := MulEquiv.ext fun x => shearFun_add (Multiplicative.toAdd ζ).2 _ x

theorem shearHom_apply (ζ : Multiplicative (zetaSub c)) (x : G) :
    shearHom c ζ x = (c.symm (Multiplicative.ofAdd ((Multiplicative.toAdd ζ).1 x)) : G) * x :=
  rfl

/-- **The kernel of `pairOfAut` consists of shears** (`group:main`): an automorphism `σ`
inducing the identity on `A` and on `G / A` is the shear of `ζ(x) = c(σ(x) x⁻¹)`. -/
theorem ker_pairOfAut_le_range_shearHom : (pairOfAut (G := G)).ker ≤ (shearHom c).range := by
  intro σ hσ
  rw [MonoidHom.mem_ker, Prod.ext_iff] at hσ
  have h1 : ∀ u : eachar G, σ u = u := fun u =>
    congrArg (fun φ : MulAut (eachar G) => (φ u : G)) hσ.1
  have hmem : ∀ x : G, σ x * x⁻¹ ∈ eachar G := fun x => by
    have h2 := congrArg (fun φ : MulAut (G ⧸ eachar G) => φ (QuotientGroup.mk x)) hσ.2
    simp only [pairOfAut, MonoidHom.coe_mk, OneHom.coe_mk] at h2
    rw [← div_eq_mul_inv]
    exact QuotientGroup.eq_iff_div_mem.1 h2
  let ζ : G → V := fun x => Multiplicative.toAdd (c ⟨σ x * x⁻¹, hmem x⟩)
  have hζ : ζ ∈ zetaSub c := by
    refine ⟨fun x y => ?_, fun u hu => ?_⟩
    · simp only [ζ, shearTheta_apply, ofAdd_toAdd, MulEquiv.symm_apply_apply, ← toAdd_mul,
        ← map_mul]
      congr 2
      apply Subtype.ext
      simp only [Subgroup.coe_mul, conjA_apply, map_mul]
      group
    · have : (⟨σ u * u⁻¹, hmem u⟩ : eachar G) = 1 :=
        Subtype.ext (by
          show σ u * u⁻¹ = 1
          rw [show σ u = u from h1 ⟨u, hu⟩, mul_inv_cancel])
      simp only [ζ, this, map_one, toAdd_one]
  refine ⟨Multiplicative.ofAdd ⟨ζ, hζ⟩, MulEquiv.ext fun x => ?_⟩
  rw [shearHom_apply]
  simp only [toAdd_ofAdd, ζ, ofAdd_toAdd, MulEquiv.symm_apply_apply, inv_mul_cancel_right]

/-- **The shears of a generating set generate the kernel** (`group:main`: "A basis of
`Z¹(Q, A)` therefore supplies the remaining generators"): if `S ⊆ zetaSub c` generates
`zetaSub c` additively, and `ks` contains the shears of the elements of `S`, then `ks` generates a
group containing the kernel of `pairOfAut`. -/
theorem ker_pairOfAut_le_closure_shears (S : Set (G → V)) (hS : S ⊆ zetaSub c)
    (hgen : ∀ ζ ∈ zetaSub c, ζ ∈ AddSubgroup.closure S) (ks : Set (MulAut G))
    (hks : ∀ ζ (h : ζ ∈ S), shearHom c (Multiplicative.ofAdd ⟨ζ, hS h⟩) ∈ ks) :
    (pairOfAut (G := G)).ker ≤ Subgroup.closure ks := by
  intro σ hσ
  obtain ⟨ζ, rfl⟩ := ker_pairOfAut_le_range_shearHom c hσ
  have hle : AddSubgroup.closure S ≤ zetaSub c := (AddSubgroup.closure_le _).2 hS
  have key : ∀ z ∈ AddSubgroup.closure S, ∀ h : z ∈ zetaSub c,
      shearHom c (Multiplicative.ofAdd ⟨z, h⟩) ∈ Subgroup.closure ks := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz => exact fun _ => Subgroup.subset_closure (hks z hz)
    | zero =>
      intro h
      show shearHom c (Multiplicative.ofAdd 0) ∈ _
      rw [ofAdd_zero, map_one]
      exact Subgroup.one_mem _
    | add z w hz hw ihz ihw =>
      intro h
      show shearHom c (Multiplicative.ofAdd ⟨z, hle hz⟩ * Multiplicative.ofAdd ⟨w, hle hw⟩) ∈ _
      rw [map_mul]
      exact Subgroup.mul_mem _ (ihz (hle hz)) (ihw (hle hw))
    | neg z hz ih =>
      intro h
      show shearHom c (Multiplicative.ofAdd ⟨z, hle hz⟩)⁻¹ ∈ _
      rw [map_inv]
      exact Subgroup.inv_mem _ (ih (hle hz))
  exact key _ (hgen _ (Multiplicative.toAdd ζ).2) (Multiplicative.toAdd ζ).2

end ShearAux

end GroupIso.Layer
