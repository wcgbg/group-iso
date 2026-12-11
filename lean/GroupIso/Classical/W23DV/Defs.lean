import Mathlib.CategoryTheory.Category.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RepresentationTheory.Basic

/-!
# The functor category `𝓕(K)` and `Ext¹` (wave 23, key DV)

Definitions needed to state [DjamentVespa2010, Cor 3.33] (`Cited.djamentVespa10_sp_h1_ext`) and to
carry out the manuscript's functor computation (display (tensor:sp-functor), `tensor:sp-cubic-cohomology`).

* `FinV K`: the category of coordinate spaces `K^α` (`α` a finite type), with matrices
  `Matrix β α K` as morphisms `K^α → K^β`. It is equivalent to the category `𝓔^f(K)` of
  finite-dimensional `K`-spaces, so functors from it are the objects of `𝓕(K)` (`tensor:sp-cubic-cohomology`).
* `KFun K D`: functors from a category `D` to `K`-vector spaces, with linear maps.
* `Ext1 X Y`: `Ext¹` in the functor category, as derivations modulo inner derivations. Every short
  exact sequence `0 → Y → E → X → 0` of functors splits objectwise, so `E(d) = Y(d) ⊕ X(d)` and
  `E(f) = (Y(f), c_f; 0, X(f))`; functoriality of `E` is the cocycle identity
  `c_{f ≫ g} = Y(g) c_f + c_g X(f)`, and isomorphisms of extensions change `c` by
  `f ↦ Y(f) h − h X(f)`. So `Ext1 X Y` is the Yoneda `Ext¹` of the abelian category of functors.
* `SFun D`, `SFun.lin`: set-valued functors and their linearization `K[S]` (`tensor:sp-cubic-cohomology`).
* `altS K`, `altA K`: `Λ²U` as alternating matrices (`u ∧ v ↦ u vᵀ − v uᵀ`, with
  `f · M = f M fᵀ`), and `A = K[Λ²]` (`tensor:sp-cubic-cohomology`).
* `twT K tw`: `I_{tw 0} ⊗ ⋯ ⊗ I_{tw (r-1)}` for Frobenius twists `I_a : U ↦ U^{[a]}` in
  characteristic 2 (`tensor:sp-cubic-cohomology`), as functions on `(Fin r → α)` with the Kronecker product of the
  twisted matrices.
* `evalRep F G`: the representation of `G ≤ GL(n, K)` on `F(K^n)` given by functoriality.
-/

universe u v

namespace GroupIso.W23DV

open CategoryTheory

section Cat

variable (K : Type) [Field K]

/-- Coordinate spaces `K^α`, `α` a finite type with decidable equality. -/
structure FinV (K : Type) where
  /-- The index type of the coordinates. -/
  α : Type
  [fin : Fintype α]
  [dec : DecidableEq α]

attribute [instance] FinV.fin FinV.dec

instance : Category (FinV K) where
  Hom U W := Matrix W.α U.α K
  id U := (1 : Matrix U.α U.α K)
  comp f g := g * f
  id_comp f := Matrix.mul_one f
  comp_id f := Matrix.one_mul f
  assoc f g h := (Matrix.mul_assoc h g f).symm

variable {K}

/-- A morphism of `FinV K` as a matrix. -/
abbrev FinV.mat {U W : FinV K} (f : U ⟶ W) : Matrix W.α U.α K := f

/-- A matrix as a morphism of `FinV K`. -/
abbrev FinV.hom {U W : FinV K} (f : Matrix W.α U.α K) : U ⟶ W := f

theorem FinV.comp_mat {U V W : FinV K} (f : U ⟶ V) (g : V ⟶ W) :
    FinV.mat (f ≫ g) = FinV.mat g * FinV.mat f := rfl

theorem FinV.id_mat (U : FinV K) : FinV.mat (𝟙 U) = 1 := rfl

/-- The object `K^n`. -/
def FinV.ofFin (n : ℕ) : FinV K := ⟨Fin n⟩

end Cat

section KFun

variable (K : Type) [Field K]

/-- A functor from `D` to `K`-vector spaces. -/
structure KFun (D : Type u) [Category.{v} D] where
  /-- Values. -/
  obj : D → Type
  [acg : ∀ d, AddCommGroup (obj d)]
  [mod : ∀ d, Module K (obj d)]
  /-- Effect on morphisms. -/
  map : ∀ {d d' : D}, (d ⟶ d') → obj d →ₗ[K] obj d'
  map_id : ∀ d, map (𝟙 d) = LinearMap.id
  map_comp : ∀ {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d''), map (f ≫ g) = map g ∘ₗ map f

attribute [instance] KFun.acg KFun.mod

variable {K} {D : Type u} [Category.{v} D]

/-- Cochains: a linear map `X(d) → Y(d')` for every morphism `d ⟶ d'`. -/
abbrev Cochain (X Y : KFun K D) : Type (max u v) :=
  ∀ (d d' : D), (d ⟶ d') → (X.obj d →ₗ[K] Y.obj d')

/-- Zero-cochains: a linear map `X(d) → Y(d)` for every object. -/
abbrev Cochain0 (X Y : KFun K D) : Type u := ∀ d : D, X.obj d →ₗ[K] Y.obj d

/-- The coboundary `(δ h)_f = Y(f) h_d − h_{d'} X(f)` (inner derivations). -/
def cob (X Y : KFun K D) : Cochain0 X Y →ₗ[K] Cochain X Y where
  toFun h d d' f := Y.map f ∘ₗ h d - h d' ∘ₗ X.map f
  map_add' h h' := by
    funext d d' f
    simp only [Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' a h := by
    funext d d' f
    simp only [Pi.smul_apply, LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply,
      smul_sub]

theorem cob_apply (X Y : KFun K D) (h : Cochain0 X Y) {d d' : D} (f : d ⟶ d') :
    cob X Y h d d' f = Y.map f ∘ₗ h d - h d' ∘ₗ X.map f := rfl

/-- Derivations: cochains with `c_{f ≫ g} = Y(g) c_f + c_g X(f)`. -/
def Der (X Y : KFun K D) : Submodule K (Cochain X Y) where
  carrier := {c | ∀ (d d' d'' : D) (f : d ⟶ d') (g : d' ⟶ d''),
    c d d'' (f ≫ g) = Y.map g ∘ₗ c d d' f + c d' d'' g ∘ₗ X.map f}
  add_mem' {c c'} hc hc' d d' d'' f g := by
    simp only [Pi.add_apply, hc d d' d'' f g, hc' d d' d'' f g, LinearMap.comp_add,
      LinearMap.add_comp]
    abel
  zero_mem' d d' d'' f g := by simp
  smul_mem' a c hc d d' d'' f g := by
    simp only [Pi.smul_apply, hc d d' d'' f g, LinearMap.comp_smul, LinearMap.smul_comp,
      smul_add]

theorem cob_mem_der (X Y : KFun K D) (h : Cochain0 X Y) : cob X Y h ∈ Der X Y := by
  intro d d' d'' f g
  simp only [cob_apply, X.map_comp, Y.map_comp]
  ext x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_sub]
  abel

/-- Coboundaries, as a submodule of the derivations. -/
def Cob (X Y : KFun K D) : Submodule K (Der X Y) :=
  (LinearMap.range (cob X Y)).comap (Der X Y).subtype

/-- `Ext¹` in the functor category `KFun K D`: derivations modulo inner derivations. -/
abbrev Ext1 (X Y : KFun K D) : Type (max u v) := Der X Y ⧸ Cob X Y

end KFun

section SFun

variable {D : Type u} [Category.{v} D]

/-- A set-valued functor. -/
structure SFun (D : Type u) [Category.{v} D] where
  /-- Values. -/
  obj : D → Type
  /-- Effect on morphisms. -/
  map : ∀ {d d' : D}, (d ⟶ d') → obj d → obj d'
  map_id : ∀ d (x : obj d), map (𝟙 d) x = x
  map_comp : ∀ {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d'') (x : obj d),
    map (f ≫ g) x = map g (map f x)

variable (K : Type) [Field K]

/-- The linearization `K[S]` of a set-valued functor (`tensor:sp-cubic-cohomology`). -/
@[reducible] noncomputable def SFun.lin (S : SFun D) : KFun K D where
  obj d := S.obj d →₀ K
  map f := Finsupp.lmapDomain K K (S.map f)
  map_id d := by
    rw [show S.map (𝟙 d) = id from funext (S.map_id d)]
    exact Finsupp.lmapDomain_id K K
  map_comp f g := by
    rw [show S.map (f ≫ g) = S.map g ∘ S.map f from funext (S.map_comp f g)]
    exact Finsupp.lmapDomain_comp K K _ _

end SFun

section Alt

variable (K : Type) [Field K]

/-- `M` is alternating: `Mᵀ = −M` with zero diagonal. -/
def IsAltMat {α : Type} (M : Matrix α α K) : Prop := (∀ i j, M j i = -M i j) ∧ ∀ i, M i i = 0

variable {K}

theorem isAltMat_conj {α β : Type} [Fintype α] [Fintype β] {M : Matrix α α K} (hM : IsAltMat K M)
    (f : Matrix β α K) : IsAltMat K (f * M * f.transpose) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hM.1 x y]
    ring
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ h => ?_)
      (fun p _ => Finset.mem_univ _) (fun p _ => rfl)
    · simp only
      rw [hM.1 p.1 p.2]
      ring
    · intro hp
      apply h
      have : p.1 = p.2 := (Prod.ext_iff.1 hp).1.symm
      simp only [this, hM.2 p.2, mul_zero, zero_mul]

variable (K)

/-- `Λ²` as a set-valued functor on `FinV K`: alternating matrices, `f · M = f M fᵀ`
(the natural isomorphism `Λ²(K^α) → Alt_α(K)` is `u ∧ v ↦ u vᵀ − v uᵀ`). -/
def altS : SFun (FinV K) where
  obj U := {M : Matrix U.α U.α K // IsAltMat K M}
  map f M := ⟨FinV.mat f * M.1 * (FinV.mat f).transpose, isAltMat_conj M.2 (FinV.mat f)⟩
  map_id U M := by
    apply Subtype.ext
    simp [FinV.id_mat]
  map_comp f g M := by
    apply Subtype.ext
    simp only [FinV.comp_mat, Matrix.transpose_mul, Matrix.mul_assoc]

/-- `A = K[Λ²]` (`tensor:sp-cubic-cohomology`). -/
noncomputable def altA : KFun K (FinV K) := (altS K).lin K

end Alt

section Twist

variable (K : Type) [Field K] [CharP K 2]

/-- The entry formula of `I_{tw 0} ⊗ ⋯ ⊗ I_{tw (r-1)}` on a morphism `f`: the Kronecker product of
the Frobenius twists `f^{[tw p]}` (entries raised to the power `2^{tw p}`). -/
def twEnt {r : ℕ} (tw : Fin r → ℕ) {α β : Type} (f : Matrix β α K) :
    Matrix (Fin r → β) (Fin r → α) K :=
  Matrix.of fun y x => ∏ p, f (y p) (x p) ^ 2 ^ tw p

variable {K}

omit [CharP K 2] in
theorem twEnt_one {r : ℕ} (tw : Fin r → ℕ) {α : Type} [DecidableEq α] :
    twEnt K tw (1 : Matrix α α K) = 1 := by
  ext y x
  simp only [twEnt, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · simp only [h, ite_false]
    obtain ⟨p, hp⟩ : ∃ p, y p ≠ x p := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])

theorem twEnt_mul {r : ℕ} (tw : Fin r → ℕ) {α β γ : Type} [Fintype β]
    (g : Matrix γ β K) (f : Matrix β α K) :
    twEnt K tw (g * f) = twEnt K tw g * twEnt K tw f := by
  ext y x
  simp only [twEnt, Matrix.of_apply, Matrix.mul_apply]
  have h1 : ∀ p, (∑ z, g (y p) z * f z (x p)) ^ 2 ^ tw p =
      ∑ z, g (y p) z ^ 2 ^ tw p * f z (x p) ^ 2 ^ tw p := by
    intro p
    have := map_sum (iterateFrobenius K 2 (tw p)) (fun z => g (y p) z * f z (x p)) Finset.univ
    simp only [map_mul, iterateFrobenius_def] at this
    exact this
  simp only [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

variable (K)

/-- `T = I_{tw 0} ⊗ ⋯ ⊗ I_{tw (r-1)}` on `FinV K`: `T(K^α)` is the space of functions on
`Fin r → α` (that is, `(K^α)^{⊗ r}`), and `T(f)` is the Kronecker product of the twisted matrices
`f^{[tw p]}` (`tensor:sp-cubic-cohomology`, `tensor:sp-functor`). -/
noncomputable def twT {r : ℕ} (tw : Fin r → ℕ) : KFun K (FinV K) where
  obj U := (Fin r → U.α) → K
  map f := Matrix.mulVecLin (twEnt K tw (FinV.mat f))
  map_id U := by
    rw [FinV.id_mat, twEnt_one]
    exact Matrix.mulVecLin_one
  map_comp f g := by
    rw [FinV.comp_mat, twEnt_mul, Matrix.mulVecLin_mul]

end Twist

section Eval

variable {K : Type} [Field K]

/-- The representation of `G ≤ GL(n, K)` on `F(K^n)` by functoriality. -/
noncomputable def evalRep (F : KFun K (FinV K)) {n : ℕ} (G : Subgroup (GL (Fin n) K)) :
    Representation K G (F.obj (FinV.ofFin n)) where
  toFun g := F.map (d := FinV.ofFin n) (d' := FinV.ofFin n)
    (FinV.hom ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
  map_one' := by
    simp only [OneMemClass.coe_one, Units.val_one]
    exact F.map_id (FinV.ofFin n)
  map_mul' g h := by
    simp only [Subgroup.coe_mul, Units.val_mul]
    exact F.map_comp (d := FinV.ofFin n) (d' := FinV.ofFin n) (d'' := FinV.ofFin n)
      (FinV.hom ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
      (FinV.hom ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))

end Eval

end GroupIso.W23DV
