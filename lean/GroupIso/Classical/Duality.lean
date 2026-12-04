import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Duality for finite-dimensional algebras

The duality facts of the §6 preliminaries (`family:cogenerators`), proved. They replace the citation
of [Benson91, §1.5] in the earlier manuscript.

* **Cogenerators** (`family:cogenerators`): `IsIndecomposable`.
* **`D(A)` and equation `family:dual-right-evaluation`** (`family:cogenerators`), for the idempotent
  `e = 1` (an arbitrary idempotent: `DualityIdem.lean`): `DualReg F A` is `D(A) = Hom_F(A, F)` with `(a f)(b) = f(b a)`; the isomorphism
  `family_dual_right_evaluation : Hom_A(M, D(A)) ≃ D(M)` is the evaluation `f ↦ (x ↦ f(x)(1))`
  (`dualRightEval`), with inverse `dualRightLift` sending `ℓ` to `m ↦ (b ↦ ℓ(b m))`.
* `D(A)` is injective, by extension of functionals (`family:cogenerators`): `dualReg_injective`.
* `D(A)` is a cogenerator (`family:cogenerators`): `dualReg_cogenerator`.
* **Indecomposable injectives** (`family:cogenerators`): every vector of a finite-dimensional
  injective module is detected by a map to a finite-dimensional indecomposable injective module
  (`exists_indecomposable_injective`), so a module containing a copy of every such module is a
  cogenerator (`cogenerator_of_embeds_injectives`). This is the input of the proof of
  `family:cogenerator`.

The paper splits `D(A) = ⊕_i D(e_i A)` along a primitive decomposition `1 = Σ_i e_i`, obtained by
lifting matrix units of `A / rad A` (`y = 3x² - 2x³`), shows that `D(e_i A)` has a simple essential
socle, and identifies every indecomposable injective with some `D(e_i A)`. These statements, and
equation `family:dual-right-evaluation` for an arbitrary idempotent, are in `DualityIdem.lean`
(`family_injective_modules`). For the cogenerator statement it suffices to split `D(A)` into
indecomposable direct summands, which we do here by induction on the dimension; direct summands of
an injective module are injective (`injective_of_retract`).
-/

namespace GroupIso.Classical

open Module

/-- A module is **indecomposable**: nonzero, and not a direct sum of two nonzero submodules. -/
def IsIndecomposable (A I : Type*) [Ring A] [AddCommGroup I] [Module A I] : Prop :=
  Nontrivial I ∧ ∀ X Y : Submodule A I, IsCompl X Y → X = ⊥ ∨ Y = ⊥

section DualRegular

variable (F A : Type*) [Field F] [Ring A] [Algebra F A]

/-- `D(A) = Hom_F(A, F)` (`family:cogenerators`), as a type carrying the left `A`-action
`(a f)(b) = f(b a)` of `family:cogenerators`. -/
def DualReg : Type _ := Module.Dual F A

instance : AddCommGroup (DualReg F A) := inferInstanceAs (AddCommGroup (Module.Dual F A))

instance : Module F (DualReg F A) := inferInstanceAs (Module F (Module.Dual F A))

variable {F A}

/-- The `F`-linear functional underlying an element of `D(A)`. -/
def DualReg.toDual (f : DualReg F A) : Module.Dual F A := f

/-- An `F`-linear functional, viewed in `D(A)`. -/
def DualReg.ofDual (f : Module.Dual F A) : DualReg F A := f

@[simp] theorem DualReg.toDual_ofDual (f : Module.Dual F A) : (DualReg.ofDual f).toDual = f := rfl

theorem DualReg.ext {f g : DualReg F A} (h : ∀ b, f.toDual b = g.toDual b) : f = g := by
  change f.toDual = g.toDual
  exact LinearMap.ext h

@[simp] theorem DualReg.add_apply (f g : DualReg F A) (b : A) :
    (f + g).toDual b = f.toDual b + g.toDual b := rfl

@[simp] theorem DualReg.zero_apply (b : A) : (0 : DualReg F A).toDual b = 0 := rfl

@[simp] theorem DualReg.fsmul_apply (c : F) (f : DualReg F A) (b : A) :
    (c • f).toDual b = c * f.toDual b := rfl

instance : SMul A (DualReg F A) :=
  ⟨fun a f => DualReg.ofDual (f.toDual ∘ₗ LinearMap.mulRight F a)⟩

/-- `(a f)(b) = f(b a)` (`family:cogenerators`). -/
@[simp] theorem DualReg.smul_apply (a : A) (f : DualReg F A) (b : A) :
    (a • f).toDual b = f.toDual (b * a) := rfl

instance : Module A (DualReg F A) where
  one_smul f := DualReg.ext fun b => by simp
  mul_smul x y f := DualReg.ext fun b => by simp [mul_assoc]
  smul_zero a := DualReg.ext fun b => by simp
  smul_add a f g := DualReg.ext fun b => by simp
  add_smul x y f := DualReg.ext fun b => by simp [mul_add]
  zero_smul f := DualReg.ext fun b => by simp

instance : IsScalarTower F A (DualReg F A) where
  smul_assoc c a f := DualReg.ext fun b => by
    simp [Algebra.mul_smul_comm]

variable {M : Type*} [AddCommGroup M] [Module A M] [Module F M] [IsScalarTower F A M]

/-- The map `m ↦ (b ↦ ℓ(b m))` of `family:dual-right-evaluation`, for `e = 1`. -/
def dualRightLift (ℓ : Module.Dual F M) : M →ₗ[A] DualReg F A where
  toFun m := DualReg.ofDual
    { toFun := fun b => ℓ (b • m)
      map_add' := fun b b' => by simp [add_smul]
      map_smul' := fun c b => by simp [smul_assoc] }
  map_add' m m' := DualReg.ext fun b => by simp
  map_smul' a m := DualReg.ext fun b => by simp [mul_smul]

@[simp] theorem dualRightLift_apply (ℓ : Module.Dual F M) (m : M) (b : A) :
    (dualRightLift ℓ m).toDual b = ℓ (b • m) := rfl

/-- **Equation `family:dual-right-evaluation`** for `e = 1`: the evaluation
`Hom_A(M, D(A)) → D(M)`, `f ↦ (x ↦ f(x)(1))`. -/
def dualRightEval (f : M →ₗ[A] DualReg F A) : Module.Dual F M where
  toFun x := (f x).toDual 1
  map_add' x y := by simp
  map_smul' c x := by
    simp [LinearMap.map_smul_of_tower]

@[simp] theorem dualRightEval_apply (f : M →ₗ[A] DualReg F A) (x : M) :
    dualRightEval f x = (f x).toDual 1 := rfl

/-- The two maps of equation `family:dual-right-evaluation` are inverse (one direction). -/
@[simp] theorem dualRightEval_lift (ℓ : Module.Dual F M) : dualRightEval (dualRightLift (A := A) ℓ) = ℓ := by
  ext x; simp

/-- The two maps of equation `family:dual-right-evaluation` are inverse (other direction). -/
@[simp] theorem dualRightLift_eval (f : M →ₗ[A] DualReg F A) : dualRightLift (dualRightEval f) = f := by
  ext m
  exact DualReg.ext fun b => by simp [map_smul]

/-- **Equation `family:dual-right-evaluation`**, for the idempotent `e = 1`:
`Hom_A(M, D(A)) ≅ D(M)`, `f ↦ (x ↦ f(x)(1))`, with inverse `ℓ ↦ (m ↦ (b ↦ ℓ(b m)))`
(`family:dual-right-evaluation`). The general idempotent `e`, `Hom_A(M, D(eA)) ≅ D(eM)`, is
`family_dual_right_evaluation_idem` (`DualityIdem.lean`). -/
def family_dual_right_evaluation : (M →ₗ[A] DualReg F A) ≃ₗ[F] Module.Dual F M where
  toFun := dualRightEval
  invFun := dualRightLift
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp
  left_inv := dualRightLift_eval
  right_inv := dualRightEval_lift

/-- `D(A)` is an injective left `A`-module (`family:cogenerators`): Baer's criterion, extending a
functional from a left ideal to `A`. -/
theorem dualReg_injective : Module.Injective A (DualReg F A) := by
  apply Module.Baer.injective
  intro I g
  let eI : I.restrictScalars F →ₗ[F] I :=
    { toFun := fun x => ⟨x, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ev1 : DualReg F A →ₗ[F] F :=
    { toFun := fun f => f.toDual 1
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  -- the functional `x ↦ g(x)(1)` on `I`, extended to `A`
  obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend (ev1 ∘ₗ (g.restrictScalars F) ∘ₗ eI)
  refine ⟨dualRightLift (M := A) ℓ', fun x hx => DualReg.ext fun b => ?_⟩
  rw [dualRightLift_apply, smul_eq_mul]
  have hbx : b * x ∈ I := I.mul_mem_left b hx
  have key : ℓ' (b * x) = (g (b • ⟨x, hx⟩)).toDual 1 :=
    LinearMap.congr_fun hℓ' (⟨b * x, hbx⟩ : I.restrictScalars F)
  rw [key, map_smul, DualReg.smul_apply, one_mul]

/-- `D(A)` is a cogenerator (`family:cogenerators`): a functional nonzero on `m` gives, through
`dualRightLift`, a map `M → D(A)` detecting `m`. -/
theorem dualReg_cogenerator [Module.Free F M] (m : M) (hm : m ≠ 0) :
    ∃ f : M →ₗ[A] DualReg F A, f m ≠ 0 := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual F M, ℓ m ≠ 0 := by
    by_contra h
    push Not at h
    exact hm ((Module.forall_dual_apply_eq_zero_iff F m).1 h)
  refine ⟨dualRightLift ℓ, fun h => hℓ ?_⟩
  have := congrArg (fun f : DualReg F A => f.toDual 1) h
  simpa using this

end DualRegular

section Indecomposable

variable {F A : Type} [Field F] [Ring A] [Algebra F A]

/-- A retract of an injective module is injective (a direct summand of an injective module is
injective). -/
theorem injective_of_retract {Q X : Type} [AddCommGroup Q] [Module A Q] [AddCommGroup X]
    [Module A X] [hQ : Module.Injective A Q] (i : X →ₗ[A] Q) (r : Q →ₗ[A] X)
    (h : ∀ x, r (i x) = x) : Module.Injective A X := by
  refine ⟨fun Y Z _ _ _ _ f hf g => ?_⟩
  obtain ⟨k, hk⟩ := hQ.out f hf (i ∘ₗ g)
  exact ⟨r ∘ₗ k, fun y => by simp [hk, h]⟩

/-- In a finite-dimensional injective module, every nonzero vector has a nonzero image in some
finite-dimensional indecomposable injective module: split off indecomposable direct summands by
induction on the dimension (`family:cogenerators`). -/
theorem exists_indecomposable_injective
    (D : Type) [AddCommGroup D] [Module A D] [Module F D] [IsScalarTower F A D]
    [FiniteDimensional F D] [Module.Injective A D] (w : D) (hw : w ≠ 0) :
    ∃ (I : Type) (_ : AddCommGroup I) (_ : Module A I) (_ : Module F I)
      (_ : IsScalarTower F A I) (_ : FiniteDimensional F I),
      Module.Injective A I ∧ IsIndecomposable A I ∧ ∃ p : D →ₗ[A] I, p w ≠ 0 := by
  classical
  -- induction on the dimension of the image of an idempotent endomorphism not killing `w`
  have main : ∀ n : ℕ, ∀ e : D →ₗ[A] D, e ∘ₗ e = e → e w ≠ 0 →
      finrank F ((LinearMap.range e).restrictScalars F) = n →
      ∃ (I : Type) (_ : AddCommGroup I) (_ : Module A I) (_ : Module F I)
        (_ : IsScalarTower F A I) (_ : FiniteDimensional F I),
        Module.Injective A I ∧ IsIndecomposable A I ∧ ∃ p : D →ₗ[A] I, p w ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro e he hew hn
    set R := LinearMap.range e with hR
    let r : D →ₗ[A] R := e.rangeRestrict
    let ι : R →ₗ[A] D := R.subtype
    have hιr : ∀ d, ι (r d) = e d := fun d => rfl
    have hri : ∀ x : R, r (ι x) = x := by
      rintro ⟨_, d, rfl⟩
      apply Subtype.ext
      change e (e d) = e d
      exact LinearMap.congr_fun he d
    have hrw : r w ≠ 0 := by
      intro h; apply hew; rw [← hιr, h, map_zero]
    by_cases hind : ∀ X Y : Submodule A R, IsCompl X Y → X = ⊥ ∨ Y = ⊥
    · have : FiniteDimensional F R :=
        Module.Finite.of_injective (ι.restrictScalars F) Subtype.val_injective
      exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, this,
        injective_of_retract ι r hri, ⟨nontrivial_of_ne _ _ hrw, hind⟩, r, hrw⟩
    · push Not at hind
      obtain ⟨X1, X2, hc, h1, h2⟩ := hind
      let P1 : R →ₗ[A] R := X1.projection X2 hc
      let P2 : R →ₗ[A] R := X2.projection X1 hc.symm
      have hP : ∀ x, P1 x + P2 x = x := fun x => Submodule.projection_add_projection_eq_self hc x
      let e1 := ι ∘ₗ P1 ∘ₗ r
      let e2 := ι ∘ₗ P2 ∘ₗ r
      have hidem : ∀ (X Y : Submodule A R) (hXY : IsCompl X Y),
          (ι ∘ₗ X.projection Y hXY ∘ₗ r) ∘ₗ (ι ∘ₗ X.projection Y hXY ∘ₗ r) =
            ι ∘ₗ X.projection Y hXY ∘ₗ r := by
        intro X Y hXY
        ext d
        simp only [LinearMap.comp_apply, hri]
        congr 1
        exact LinearMap.congr_fun (Submodule.isIdempotentElem_projection hXY) (r d)
      have hlt : ∀ (X Y : Submodule A R) (hXY : IsCompl X Y), Y ≠ ⊥ →
          finrank F ((LinearMap.range (ι ∘ₗ X.projection Y hXY ∘ₗ r)).restrictScalars F) < n := by
        intro X Y hXY hY
        rw [← hn]
        apply Submodule.finrank_lt_finrank_of_lt
        apply (Submodule.restrictScalarsEmbedding F A D).strictMono
        rw [IsConcreteLE.lt_iff_le_and_exists]
        refine ⟨?_, ?_⟩
        · rintro _ ⟨d, rfl⟩
          exact (X.projection Y hXY (r d)).2
        · obtain ⟨y, hyY, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY
          refine ⟨ι y, y.2, ?_⟩
          rintro ⟨d, hd⟩
          have hy : y = X.projection Y hXY (r d) := Subtype.ext hd.symm
          have hyX : y ∈ X := hy ▸ Submodule.projection_apply_mem hXY _
          have : y ∈ X ⊓ Y := ⟨hyX, hyY⟩
          rw [hXY.inf_eq_bot, Submodule.mem_bot] at this
          exact hy0 this
      have hsum : e1 w + e2 w = e w := by
        simp only [e1, e2, LinearMap.comp_apply, ← map_add, hP]
        exact hιr w
      by_cases h1w : e1 w = 0
      · have h2w : e2 w ≠ 0 := by
          intro h2w; apply hew; rw [← hsum, h1w, h2w, add_zero]
        exact ih _ (hlt X2 X1 hc.symm h1) e2 (hidem X2 X1 hc.symm) h2w rfl
      · exact ih _ (hlt X1 X2 hc h2) e1 (hidem X1 X2 hc) h1w rfl
  exact main _ LinearMap.id (by ext; rfl) (by simpa using hw) rfl

/-- **Indecomposable injectives cogenerate** (`family:cogenerators`; used in the proof of
`family:cogenerator`). Over a finite-dimensional algebra `A` over a field `F`,
a finite-dimensional module `C` containing a copy of every finite-dimensional indecomposable
injective module is a cogenerator: for every finite-dimensional module `M` and `v ≠ 0` in `M`
there is `f : M → C` with `f v ≠ 0`. Proof: `D(A)` is an injective cogenerator; a map to `D(A)`
detecting `v`, followed by the projection to a suitable indecomposable summand, still detects `v`.
(This was the axiom `benson91_cogenerator` citing [Benson91, §1.5].) -/
theorem cogenerator_of_embeds_injectives [FiniteDimensional F A]
    (C : Type) [AddCommGroup C] [Module A C] [Module F C] [IsScalarTower F A C]
    [FiniteDimensional F C]
    (hC : ∀ (I : Type) [AddCommGroup I] [Module A I] [Module F I] [IsScalarTower F A I]
      [FiniteDimensional F I], Module.Injective A I → IsIndecomposable A I →
        ∃ f : I →ₗ[A] C, Function.Injective f)
    (M : Type) [AddCommGroup M] [Module A M] [Module F M] [IsScalarTower F A M]
    [FiniteDimensional F M] (v : M) (hv : v ≠ 0) :
    ∃ f : M →ₗ[A] C, f v ≠ 0 := by
  have : Module.Injective A (DualReg F A) := dualReg_injective
  have : FiniteDimensional F (DualReg F A) :=
    inferInstanceAs (FiniteDimensional F (Module.Dual F A))
  obtain ⟨g, hg⟩ := dualReg_cogenerator (F := F) (A := A) v hv
  obtain ⟨I, _, _, _, _, _, hIinj, hIind, p, hp⟩ :=
    exists_indecomposable_injective (F := F) (A := A) (DualReg F A) (g v) hg
  obtain ⟨ι, hι⟩ := hC I hIinj hIind
  refine ⟨ι ∘ₗ p ∘ₗ g, fun h => hp (hι ?_)⟩
  simpa using h

end Indecomposable

end GroupIso.Classical
