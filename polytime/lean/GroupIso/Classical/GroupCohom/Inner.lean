import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Inner automorphisms act trivially on group homology

Support for `conjHom_eq_id_of_mem` (`GroupCohom.lean`), the step of the proof of
`family:determinant-transfer` (`family:general-linear-cohomology-intertwining-maps`) at `family:determinant-transfer`: simultaneous conjugation
by an element `h` of the group, together with the action of `h` on the coefficients, induces the
identity on group (co)homology.

The paper argues on homogeneous cochains: conjugation by `h` becomes right multiplication by `h`
in every argument, which is left-equivariant, and the explicit homotopy of
`family:normal-restriction` joins it to the identity; it then dualizes to
homology. Here the same argument is carried out directly on homology, in Mathlib's coordinates:

* `barConj h`: the chain endomorphism of the bar resolution `Rep.barComplex k G` sending
  `single x (single g r)` to `single (h x h⁻¹) (single (g h⁻¹) r)`. In homogeneous coordinates
  (`(g, g x₁, g x₁ x₂, …)`) this is right multiplication by `h⁻¹` in every argument. It is a map of
  `G`-representations and lifts the identity of the trivial module `k` (`barConj_π`).
* `barConjHomotopy h`: a homotopy from `barConj h` to the identity. It comes from Mathlib's
  comparison theorem for projective resolutions (`ProjectiveResolution.liftHomotopy`), in place
  of the paper's explicit formula; both are homotopies between two lifts of the identity.
* `chainsMap_comp_iso`: under `groupHomology.inhomogeneousChainsIso` (inhomogeneous chains of `A`
  are the coinvariants `(A ⊗ P)_G` of the bar resolution `P`), the chain map of conjugation by `h`
  with coefficient map `ρ(h)` is `(A ⊗ barConj h)_G`.
* `groupHomology_map_inner` (proved): hence `groupHomology.map f φ n = 𝟙` whenever `f` is
  conjugation by `h` and `φ = ρ(h)`.

All declarations are proved; none uses a cited axiom.
-/

open CategoryTheory Rep Finsupp

namespace GroupIso.Classical.P6Dual

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- The degree-`n` component of `barConj h`: `single x (single g r) ↦
single (h x h⁻¹) (single (g h⁻¹) r)` on `Gⁿ →₀ k[G]`. -/
noncomputable def barConjF (h : G) (n : ℕ) :
    (Rep.barComplex k G).X n ⟶ (Rep.barComplex k G).X n :=
  Rep.freeLift k G (free k G (Fin n → G))
    (fun x => single (fun i => h * x i * h⁻¹) (MonoidAlgebra.single h⁻¹ (1 : k)))

lemma barConjF_single (h : G) (n : ℕ) (x : Fin n → G) (g : G) (r : k) :
    (barConjF (k := k) h n).hom (single x (MonoidAlgebra.single g r)) =
      single (fun i => h * x i * h⁻¹) (MonoidAlgebra.single (g * h⁻¹) r) := by
  simp [barConjF]

/-- The differential of the bar resolution on a general basis element `single x (single g r)`. -/
lemma barD_single (n : ℕ) (x : Fin (n + 1) → G) (g : G) (r : k) :
    (Rep.barComplex.d k G n).hom (single x (MonoidAlgebra.single g r)) =
      single (fun i => x i.succ) (MonoidAlgebra.single (g * x 0) r) +
      ∑ j : Fin (n + 1), single (j.contractNth (· * ·) x)
        (MonoidAlgebra.single g (r * (-1 : k) ^ (j.val + 1))) := by
  simp [Rep.barComplex.d, ← Representation.IntertwiningMap.toLinearMap_apply, Finset.smul_sum]

/-- `barConjF h` commutes with the differentials of the bar resolution. -/
lemma barConjF_comm (h : G) (n : ℕ) :
    barConjF (k := k) h (n + 1) ≫ (Rep.barComplex k G).d (n + 1) n =
      (Rep.barComplex k G).d (n + 1) n ≫ barConjF h n := by
  rw [Rep.barComplex.d_def]
  refine free_ext k G _ _ _ fun x => ?_
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [barConjF_single, barD_single, barD_single, map_add, map_sum]
  congr 1
  · rw [barConjF_single]
    simp [mul_assoc]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [barConjF_single]
    congr 1
    exact (Fin.comp_contractNth (· * ·) (· * ·) (f := fun y => h * y * h⁻¹)
      (by intro a b; group) j x).symm

/-- Conjugation by `h` on the bar resolution, as a chain map of `G`-representations (right
multiplication by `h⁻¹` in homogeneous coordinates). -/
noncomputable def barConj (h : G) : Rep.barComplex k G ⟶ Rep.barComplex k G :=
  ChainComplex.ofHom (barConjF h) (barConjF_comm h)

/-- In degree `0`, `barConjF h` does not change a map to a trivial representation. -/
lemma barConjF_zero_comp {B : Rep k G} (h : G) (p : free k G (Fin 0 → G) ⟶ B)
    (hB : ∀ g (b : B), B.ρ g b = b) : barConjF h 0 ≫ p = p := by
  refine free_ext k G _ _ _ fun x => ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, barConjF_single,
    Subsingleton.elim (fun i => h * x i * h⁻¹) x, one_mul]
  have e : (single x (MonoidAlgebra.single h⁻¹ (1 : k)) : (Fin 0 → G) →₀ MonoidAlgebra k G) =
      (free k G (Fin 0 → G)).ρ h⁻¹ (single x (MonoidAlgebra.single 1 1)) := by
    simp
  rw [e, Rep.hom_comm_apply, hB]

/-- The augmentation of the bar resolution, with source `Rep.barComplex k G`. -/
noncomputable def barπ :
    Rep.barComplex k G ⟶ (ChainComplex.single₀ (Rep k G)).obj (Rep.trivial k G k) :=
  (Rep.barResolution k G).π

/-- `barConj h` lifts the identity of the trivial module `k`. -/
lemma barConj_π (h : G) : barConj (k := k) h ≫ barπ = barπ := by
  ext1
  rw [HomologicalComplex.comp_f, ← cancel_mono
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (Rep.trivial k G k)).hom,
    Category.assoc]
  exact barConjF_zero_comp h _ fun _ _ => rfl

/-- `barConj h` is homotopic to the identity: both lift the identity of `k` to the bar resolution,
a projective resolution (the comparison theorem). -/
noncomputable def barConjHomotopy (h : G) : Homotopy (barConj (k := k) h) (𝟙 _) :=
  ProjectiveResolution.liftHomotopy (P := Rep.barResolution k G) (Q := Rep.barResolution k G)
    (𝟙 _) _ _ (by rw [CategoryTheory.Functor.map_id, Category.comp_id]; exact barConj_π h)
    (by rw [CategoryTheory.Functor.map_id, Category.comp_id]; exact Category.id_comp _)

lemma mapBarConj_mk (A : Rep k G) (h : G) (n : ℕ) (x : Fin n → G) (a : A) :
    ((((coinvariantsTensor k G).obj A).mapHomologicalComplex _).map (barConj h)).f n
      (Representation.Coinvariants.mk (A.ρ.tprod (Representation.free k G (Fin n → G)))
        (a ⊗ₜ[k] single x (MonoidAlgebra.single 1 1))) =
    Representation.Coinvariants.mk (A.ρ.tprod (Representation.free k G (Fin n → G)))
      (a ⊗ₜ[k] single (fun i => h * x i * h⁻¹) (MonoidAlgebra.single h⁻¹ (1 : k))) := by
  have e := barConjF_single (k := k) h n x 1 1
  rw [one_mul] at e
  rw [← e]
  rfl

lemma chainsIso_hom_single (A : Rep k G) (n : ℕ) (x : Fin n → G) (a : A) :
    (groupHomology.inhomogeneousChainsIso A).hom.f n (single x a) =
    Representation.Coinvariants.mk (A.ρ.tprod (Representation.free k G (Fin n → G)))
        (a ⊗ₜ[k] single x (MonoidAlgebra.single 1 1)) := by
  simp [groupHomology.inhomogeneousChainsIso]

/-- On inhomogeneous chains, the chain map of conjugation by `h` (coefficient map `ρ(h)`) is
`(A ⊗ barConj h)_G` under `groupHomology.inhomogeneousChainsIso`. -/
lemma chainsMap_comp_iso (A : Rep k G) (h : G) (f : G →* G) (hf : ∀ s, f s = h * s * h⁻¹)
    (φ : A ⟶ res f A) (hφ : ∀ a, φ.hom a = A.ρ h a) :
    groupHomology.chainsMap f φ ≫ (groupHomology.inhomogeneousChainsIso A).hom =
      (groupHomology.inhomogeneousChainsIso A).hom ≫
        (((coinvariantsTensor k G).obj A).mapHomologicalComplex _).map (barConj h) := by
  ext n : 1
  refine groupHomology.inhomogeneousChains.ext fun x =>
    ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, Finsupp.lsingle_apply]
  rw [groupHomology.chainsMap_f_single, chainsIso_hom_single, chainsIso_hom_single,
    mapBarConj_mk, hφ]
  have hfx : (⇑f ∘ x) = fun i => h * x i * h⁻¹ := funext fun i => hf (x i)
  rw [hfx, ← Representation.Coinvariants.mk_self_apply _ h⁻¹]
  congr 1
  simp

/-- **Inner automorphisms act trivially on homology** (`family:determinant-transfer`). If `f` is conjugation
`s ↦ h s h⁻¹` by `h ∈ G` and the coefficient map `φ` is `ρ(h)`, then `f` and `φ` induce the
identity on `H_n(G, A)` for every `n`. -/
theorem groupHomology_map_inner (A : Rep k G) (h : G) (f : G →* G)
    (hf : ∀ s, f s = h * s * h⁻¹) (φ : A ⟶ res f A) (hφ : ∀ a, φ.hom a = A.ρ h a) (n : ℕ) :
    groupHomology.map f φ n = 𝟙 _ := by
  set F := ((coinvariantsTensor k G).obj A).mapHomologicalComplex (ComplexShape.down ℕ)
  set e := groupHomology.inhomogeneousChainsIso A
  have hc : groupHomology.chainsMap f φ = e.hom ≫ F.map (barConj h) ≫ e.inv := by
    rw [← Category.assoc, ← chainsMap_comp_iso A h f hf φ hφ, Category.assoc, e.hom_inv_id,
      Category.comp_id]
  have hH : HomologicalComplex.homologyMap (F.map (barConj h)) n = 𝟙 _ := by
    rw [(((coinvariantsTensor k G).obj A).mapHomotopy (barConjHomotopy h)).homologyMap_eq n,
      CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  rw [groupHomology.map, hc, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, hH, Category.id_comp,
    ← HomologicalComplex.homologyMap_comp, e.hom_inv_id, HomologicalComplex.homologyMap_id]
  rfl

end GroupIso.Classical.P6Dual
