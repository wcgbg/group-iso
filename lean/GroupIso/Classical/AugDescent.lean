import GroupIso.Classical.CentralExt
import GroupIso.Classical.P6bDerTr.Subquot
import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Group.Commutator

/-!
# Augmentation and field descent: the steps

The steps of the proof of `family:augmentation-descent` (`family:descent-whole-enveloping-algebra`), in the abstract
group algebra `R = K[G]` (`MonoidAlgebra K G`):

* `augIdeal K G = Δ = ker ε` and `annIdeal σ = ker(R → End(W))`, two-sided ideals, as
  `K`-submodules of `R` (products of `K`-submodules are Mathlib's `Submodule.mul`).
* `augIdeal_le_sq` (`family:augmentation-descent`): for perfect `G`, `Δ = Δ²`. Proved.
* `augIdeal_le_ann_sup` (`family:augmentation-descent`): `Δ ≤ J_i + J_j` when `W^{[i]}` and `W^{[j]}` have no
  common nontrivial absolutely simple composition factor. Proved: over the larger field by
  separation by annihilators (`P6bDerTr/Subquot.lean`), then by linear descent; with
  `augmentation_apply`, `augIdeal_le_span` (`Δ` is spanned by the `g - 1`) and the matrix entries
  of `ρ(c)` (`asAlgebraHom_matRep_apply`, `mem_annIdeal_iff`).
* `le_sup_iInf_of_le_sq` (`family:augmentation-descent`): from `Δ ≤ Δ²` and `Δ ≤ J₀ + J_i` for each `i`,
  `Δ ≤ J₀ + ⋂_i J_i` (expanding the ordered product). Proved.
* `trace_descent` (`family:augmentation-descent`): an element `w ∈ Δ` killed by the twists `ρ_i`,
  `0 < i < e`, has `ρ(w)` in the prime-field span of `{ρ(g) - I}`. Proved.
* `exists_int_of_pow_char` (proved): solutions of `y^p = y` lie in the prime field.
* `NoCommonNontrivial` (moved unchanged from `Comparison.lean`).
-/

namespace GroupIso.Classical

open Matrix

/-- No common nontrivial simple subquotient: every isomorphism between a simple subquotient of
`ρ` and one of `ρ'` is between trivial modules. -/
def NoCommonNontrivial {k G W W' : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
    [AddCommGroup W'] [Module k W'] (ρ : Representation k G W) (ρ' : Representation k G W') : Prop :=
  ∀ N P N' P', IsSimpleSubquot ρ N P → IsSimpleSubquot ρ' N' P' → SubquotIso ρ N P ρ' N' P' →
    ∀ g, ∀ x ∈ N, ρ g x - x ∈ P

section Ideals

variable (K : Type) [Field K] (G : Type) [Group G]

/-- The augmentation map `ε : K[G] → K`, `Σ a_g g ↦ Σ a_g` (`family:augmentation-descent`). -/
noncomputable def augmentation : MonoidAlgebra K G →ₐ[K] K := MonoidAlgebra.lift K K G 1

/-- The augmentation ideal `Δ = ker ε` (`family:augmentation-descent`). -/
noncomputable def augIdeal : Submodule K (MonoidAlgebra K G) :=
  LinearMap.ker (augmentation K G).toLinearMap

variable {K G}

/-- The annihilator `J = ker(K[G] → End_K(W))` of a representation (`family:augmentation-descent`). -/
noncomputable def annIdeal {V : Type} [AddCommGroup V] [Module K V] (σ : Representation K G V) :
    Submodule K (MonoidAlgebra K G) :=
  LinearMap.ker (Representation.asAlgebraHom σ).toLinearMap

/-- A two-sided ideal, as a `K`-submodule. -/
def TwoSided {A : Type*} [Ring A] [Algebra K A] (I : Submodule K A) : Prop :=
  ∀ a ∈ I, ∀ x : A, x * a ∈ I ∧ a * x ∈ I

theorem twoSided_ker {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B] (f : A →ₐ[K] B) :
    TwoSided (LinearMap.ker f.toLinearMap) := fun a ha x => by
  simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at ha ⊢
  exact ⟨by rw [map_mul, ha, mul_zero], by rw [map_mul, ha, zero_mul]⟩

theorem twoSided_augIdeal : TwoSided (augIdeal K G) := twoSided_ker _

theorem twoSided_annIdeal {V : Type} [AddCommGroup V] [Module K V] (σ : Representation K G V) :
    TwoSided (annIdeal σ) := twoSided_ker _

theorem TwoSided.inf {A : Type*} [Ring A] [Algebra K A] {I J : Submodule K A}
    (hI : TwoSided I) (hJ : TwoSided J) : TwoSided (I ⊓ J) := fun a ha x =>
  ⟨⟨(hI a ha.1 x).1, (hJ a ha.2 x).1⟩, ⟨(hI a ha.1 x).2, (hJ a ha.2 x).2⟩⟩

theorem twoSided_top {A : Type*} [Ring A] [Algebra K A] : TwoSided (⊤ : Submodule K A) :=
  fun _ _ _ => ⟨trivial, trivial⟩

theorem twoSided_iInf {A : Type*} [Ring A] [Algebra K A] (J : ℕ → Submodule K A)
    (hJ : ∀ i, TwoSided (J i)) (s : Finset ℕ) : TwoSided (⨅ i ∈ s, J i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using twoSided_top (K := K)
  | insert l s _ ih =>
    rw [Finset.iInf_insert]
    exact (hJ l).inf ih

/-- **Expanding the ordered product** (`family:augmentation-descent`). For two-sided ideals, if `Δ ≤ Δ²` and
`Δ ≤ J₀ + J_i` for every `i ∈ s`, then `Δ ≤ J₀ + ⋂_{i ∈ s} J_i`: every term of
`∏_i (J₀ + J_i)` containing `J₀` lies in `J₀`, and the remaining product lies in every `J_i`. -/
theorem le_sup_iInf_of_le_sq {A : Type*} [Ring A] [Algebra K A] (Δ J₀ : Submodule K A)
    (J : ℕ → Submodule K A) (hJ₀ : TwoSided J₀) (hJ : ∀ i, TwoSided (J i))
    (hΔ : Δ ≤ Δ * Δ) (s : Finset ℕ) (h : ∀ i ∈ s, Δ ≤ J₀ ⊔ J i) :
    Δ ≤ J₀ ⊔ ⨅ i ∈ s, J i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hk := h k (Finset.mem_insert_self k s)
    have hB := twoSided_iInf J hJ s
    rw [Finset.iInf_insert]
    refine hΔ.trans ((mul_le_mul' ih' hk).trans ?_)
    rw [Submodule.mul_sup, Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · exact (Submodule.mul_le.2 fun a ha x _ => (hJ₀ a ha x).2).trans le_sup_left
    · exact (Submodule.mul_le.2 fun x _ a ha => (hJ₀ a ha x).1).trans le_sup_left
    · exact (Submodule.mul_le.2 fun a ha x _ => (hJ₀ a ha x).2).trans le_sup_left
    · refine (Submodule.mul_le.2 fun b hb c hc => ?_).trans le_sup_right
      exact ⟨(hJ k c hc b).1, (hB b hb c).2⟩

end Ideals

/-- **Perfect groups have idempotent augmentation ideal** (`family:augmentation-descent`): `g ↦ g - 1 + Δ²`
is a homomorphism `G → Δ/Δ²` to an abelian group, so for perfect `G` it is trivial, and `Δ`
(spanned by the `g - 1`) equals `Δ²`. Here: `gh - 1 = (g - 1)(h - 1) + (g - 1) + (h - 1)`, so
`{g : g - 1 ∈ Δ²}` is a subgroup, and it contains every commutator since
`ab(ba)⁻¹ - 1 = ((a - 1)(b - 1) - (b - 1)(a - 1)) (ba)⁻¹`. -/
theorem augIdeal_le_sq {K : Type} [Field K] {G : Type} [Group G] (hG : IsPerfect G) :
    augIdeal K G ≤ augIdeal K G * augIdeal K G := by
  set Δ := augIdeal K G
  set e : G → MonoidAlgebra K G := fun g => MonoidAlgebra.single g 1 - 1
  have he : ∀ g, e g ∈ Δ := fun g => by
    show augmentation K G (MonoidAlgebra.single g 1 - 1) = 0
    simp [augmentation, MonoidAlgebra.lift_single]
  have hleft : ∀ x, ∀ r ∈ Δ * Δ, x * r ∈ Δ * Δ := fun x r hr =>
    Submodule.mul_induction_on (C := fun r => x * r ∈ Δ * Δ) hr
      (fun a ha b hb => by
        rw [← mul_assoc]; exact Submodule.mul_mem_mul ((twoSided_augIdeal a ha x).1) hb)
      (fun a b ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
  have hright : ∀ x, ∀ r ∈ Δ * Δ, r * x ∈ Δ * Δ := fun x r hr =>
    Submodule.mul_induction_on (C := fun r => r * x ∈ Δ * Δ) hr
      (fun a ha b hb => by
        rw [mul_assoc]; exact Submodule.mul_mem_mul ha ((twoSided_augIdeal b hb x).2))
      (fun a b ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
  have hmul : ∀ g h, e (g * h) = e g * e h + e g + e h := fun g h => by
    simp only [e, sub_mul, mul_sub, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    abel
  have hdiv : ∀ x y, e (x * y⁻¹) = (e x - e y) * MonoidAlgebra.single y⁻¹ 1 := fun x y => by
    simp only [e, sub_sub_sub_cancel_right, sub_mul, MonoidAlgebra.single_mul_single, mul_one,
      mul_inv_cancel, MonoidAlgebra.one_def]
  let H : Subgroup G :=
    { carrier := {g | e g ∈ Δ * Δ}
      one_mem' := by
        show MonoidAlgebra.single 1 1 - 1 ∈ Δ * Δ
        rw [← MonoidAlgebra.one_def, sub_self]; exact Submodule.zero_mem _
      mul_mem' := fun {g h} hg hh => by
        show e (g * h) ∈ Δ * Δ
        rw [hmul]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mul_mem_mul (he g) (he h)) hg) hh
      inv_mem' := fun {g} hg => by
        show e g⁻¹ ∈ Δ * Δ
        have : e g⁻¹ = (e 1 - e g) * MonoidAlgebra.single g⁻¹ 1 := by rw [← hdiv, one_mul]
        rw [this]
        refine hright _ _ (Submodule.sub_mem _ ?_ hg)
        show MonoidAlgebra.single 1 1 - 1 ∈ Δ * Δ
        rw [← MonoidAlgebra.one_def, sub_self]; exact Submodule.zero_mem _ }
  have hcomm : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ H := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [commutatorElement_def]
    show e (a * b * a⁻¹ * b⁻¹) ∈ Δ * Δ
    have hab : a * b * a⁻¹ * b⁻¹ = (a * b) * (b * a)⁻¹ := by group
    rw [hab, hdiv, hmul, hmul]
    refine hright _ _ ?_
    have : e a * e b + e a + e b - (e b * e a + e b + e a) = e a * e b - e b * e a := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul (he a) (he b))
      (Submodule.mul_mem_mul (he b) (he a))
  rw [hG] at hcomm
  have hall : ∀ x : MonoidAlgebra K G, x - augmentation K G x • (1 : MonoidAlgebra K G) ∈ Δ * Δ :=
    fun x => by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        have : x + y - augmentation K G (x + y) • (1 : MonoidAlgebra K G) =
            (x - augmentation K G x • 1) + (y - augmentation K G y • 1) := by
          rw [map_add, add_smul]; abel
        rw [this]; exact Submodule.add_mem _ hx hy
      | single g c =>
        have h1 : augmentation K G (MonoidAlgebra.single g c) = c := by
          simp [augmentation, MonoidAlgebra.lift_single]
        have h2 : MonoidAlgebra.single g c - c • (1 : MonoidAlgebra K G) = c • e g := by
          simp only [e, smul_sub, MonoidAlgebra.smul_single', mul_one]
        rw [h1, h2]
        exact Submodule.smul_mem _ c (hcomm (Subgroup.mem_top g))
  intro x hx
  have h0 : augmentation K G x = 0 := hx
  have := hall x
  rwa [h0, zero_smul, sub_zero] at this

theorem augmentation_apply {K : Type} [Field K] {G : Type} [Group G] (w : MonoidAlgebra K G) :
    augmentation K G w = w.coeff.sum fun _ a => a := by
  simp [augmentation, MonoidAlgebra.lift_apply]

/-- The augmentation ideal is spanned by the elements `g - 1`: `w = Σ_g w_g (g - 1)` when
`Σ_g w_g = 0`. -/
theorem augIdeal_le_span {K : Type} [Field K] {G : Type} [Group G] :
    augIdeal K G ≤
      Submodule.span K (Set.range fun g : G => MonoidAlgebra.single g (1 : K) - 1) := by
  set S := Submodule.span K (Set.range fun g : G => MonoidAlgebra.single g (1 : K) - 1)
  have hall : ∀ x : MonoidAlgebra K G, x - augmentation K G x • (1 : MonoidAlgebra K G) ∈ S :=
    fun x => by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        have : x + y - augmentation K G (x + y) • (1 : MonoidAlgebra K G) =
            (x - augmentation K G x • 1) + (y - augmentation K G y • 1) := by
          rw [map_add, add_smul]; abel
        rw [this]; exact S.add_mem hx hy
      | single g c =>
        have h1 : augmentation K G (MonoidAlgebra.single g c) = c := by
          simp [augmentation, MonoidAlgebra.lift_single]
        have h2 : MonoidAlgebra.single g c - c • (1 : MonoidAlgebra K G) =
            c • (MonoidAlgebra.single g 1 - 1) := by
          simp only [smul_sub, MonoidAlgebra.smul_single', mul_one]
        rw [h1, h2]
        exact S.smul_mem c (Submodule.subset_span ⟨g, rfl⟩)
  intro x hx
  have h0 : augmentation K G x = 0 := hx
  have := hall x
  rwa [h0, zero_smul, sub_zero] at this

/-- The matrix entries of `ρ(c) = Σ_g c_g ρ(g)` for `c ∈ k[G]`. -/
theorem asAlgebraHom_matRep_apply {k : Type} [Field k] {G : Type} [Group G] {d : ℕ}
    (ρ : G →* GL (Fin d) k) (c : MonoidAlgebra k G) (r s : Fin d) :
    Representation.asAlgebraHom (matRep ρ) c (Pi.single s 1) r =
      c.coeff.sum fun g a => a * (ρ g : Matrix (Fin d) (Fin d) k) r s := by
  rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]
  simp [Finsupp.sum]

theorem mem_annIdeal_iff {k : Type} [Field k] {G : Type} [Group G] {d : ℕ}
    (ρ : G →* GL (Fin d) k) (c : MonoidAlgebra k G) :
    c ∈ annIdeal (matRep ρ) ↔
      ∀ r s, (c.coeff.sum fun g a => a * (ρ g : Matrix (Fin d) (Fin d) k) r s) = 0 := by
  constructor
  · intro hc r s
    have hc' : Representation.asAlgebraHom (matRep ρ) c = 0 := hc
    rw [← asAlgebraHom_matRep_apply, hc']
    rfl
  · intro h
    show Representation.asAlgebraHom (matRep ρ) c = 0
    refine (Pi.basisFun k (Fin d)).ext fun s => funext fun r => ?_
    rw [Pi.basisFun_apply, asAlgebraHom_matRep_apply, h]
    rfl

/-- **Separation by annihilators** (`family:augmentation-descent`). Let `ρ : G → GL(d, K)` with `G` perfect,
and `F ⊇ K` a field. If the Frobenius twists `W^{[i]}` and `W^{[j]}` have no common nontrivial
simple composition factor after extension of scalars to `F`, then `Δ ≤ J_i + J_j`.

Proved. Over `F` this is `P6bDerTr.le_ker_sup_ker` (with `Δ = Δ²`, `augIdeal_le_sq`): otherwise a
simple subquotient of the image of `Δ + J_j` in `End(W^{[i]})`, on which `Δ` acts nontrivially, is
isomorphic to simple subquotients of `F ⊗ W^{[i]}` and of `F ⊗ W^{[j]}` (the paper's "`R/J_i` embeds
in `(W^{[i]})^s`", and `R/(J_i + J_j)` is a quotient of both `R/J_i` and `R/J_j`). The paper's
passage to the composition factors after extension of scalars is replaced by descent: for
`w ∈ Δ`, the pair `(ρ_i(w), 0)` of matrices over `K` is an `F`-linear combination of the pairs
`(ρ_i(g), ρ_j(g))`, hence a `K`-linear combination (`P6bDerTr.exists_finsupp_of_algebraMap`). -/
theorem augIdeal_le_ann_sup {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ}
    [Fact p.Prime] [CharP K p] {G : Type} [Group G] (hG : IsPerfect G) {d : ℕ}
    (ρ : G →* GL (Fin d) K) (i j : ℕ)
    (h : NoCommonNontrivial (matRep ((Matrix.GeneralLinearGroup.map (algebraMap K F)).comp
          ((twistHom p d i).comp ρ)))
        (matRep ((Matrix.GeneralLinearGroup.map (algebraMap K F)).comp ((twistHom p d j).comp ρ)))) :
    augIdeal K G ≤ annIdeal (matRep ((twistHom p d i).comp ρ)) ⊔
      annIdeal (matRep ((twistHom p d j).comp ρ)) := by
  classical
  set ρi := (twistHom p d i).comp ρ
  set ρj := (twistHom p d j).comp ρ
  set φ := Matrix.GeneralLinearGroup.map (n := Fin d) (algebraMap K F)
  have hφ : ∀ (g : GL (Fin d) K) r s,
      ((φ g : GL (Fin d) F) : Matrix (Fin d) (Fin d) F) r s =
        algebraMap K F ((g : Matrix (Fin d) (Fin d) K) r s) := fun _ _ _ => rfl
  -- over `F`
  have hF := P6bDerTr.le_ker_sup_ker (φ.comp ρi) (φ.comp ρj) (augIdeal F G) (augIdeal_le_sq hG)
    (fun g w hw => (twoSided_augIdeal w hw _).1) augIdeal_le_span h
  intro w hw
  set wF : MonoidAlgebra F G :=
    MonoidAlgebra.ofCoeff (Finsupp.mapRange (algebraMap K F) (map_zero _) w.coeff)
  have hwF : wF ∈ augIdeal F G := by
    have h0 : augmentation K G w = 0 := hw
    show augmentation F G wF = 0
    rw [augmentation_apply, MonoidAlgebra.coeff_ofCoeff,
      Finsupp.sum_mapRange_index (fun _ => rfl), ← map_finsuppSum, ← augmentation_apply, h0,
      map_zero]
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hF hwF)
  replace ha : a ∈ annIdeal (matRep (φ.comp ρi)) := ha
  replace hb : b ∈ annIdeal (matRep (φ.comp ρj)) := hb
  rw [mem_annIdeal_iff] at ha hb
  -- descent of `(ρ_i(w), 0)`
  have hdesc : ∀ x : Bool × Fin d × Fin d,
      algebraMap K F (if x.1 then
        w.coeff.sum (fun g a => a * (ρi g : Matrix (Fin d) (Fin d) K) x.2.1 x.2.2) else 0) =
      b.coeff.sum fun g c => c * algebraMap K F (if x.1 then
        (ρi g : Matrix (Fin d) (Fin d) K) x.2.1 x.2.2
        else (ρj g : Matrix (Fin d) (Fin d) K) x.2.1 x.2.2) := by
    rintro ⟨_ | _, r, s⟩
    · simp only [Bool.false_eq_true, ite_false, map_zero]
      have := hb r s
      simp only [MonoidHom.comp_apply, hφ] at this
      exact this.symm
    · simp only [ite_true]
      have h1 := ha r s
      simp only [MonoidHom.comp_apply, hφ] at h1
      have hsum : (wF.coeff.sum fun g x =>
          x * algebraMap K F ((ρi g : Matrix (Fin d) (Fin d) K) r s)) =
          b.coeff.sum fun g x => x * algebraMap K F ((ρi g : Matrix (Fin d) (Fin d) K) r s) := by
        rw [← hab, MonoidAlgebra.coeff_add,
          Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), h1, zero_add]
      rw [← hsum, MonoidAlgebra.coeff_ofCoeff, Finsupp.sum_mapRange_index (fun _ => zero_mul _),
        map_finsuppSum]
      simp only [map_mul]
  obtain ⟨c, hc⟩ := P6bDerTr.exists_finsupp_of_algebraMap _ _ b.coeff hdesc
  refine Submodule.mem_sup.2 ⟨w - MonoidAlgebra.ofCoeff c, ?_, MonoidAlgebra.ofCoeff c, ?_,
    sub_add_cancel _ _⟩
  · rw [mem_annIdeal_iff]
    intro r s
    have := hc (true, r, s)
    simp only [ite_true] at this
    rw [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_ofCoeff,
      Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _), this, sub_self]
  · rw [mem_annIdeal_iff]
    intro r s
    have := hc (false, r, s)
    simp only [Bool.false_eq_true, ite_false] at this
    rw [MonoidAlgebra.coeff_ofCoeff]
    exact this.symm

/-- In a field of characteristic `p`, the solutions of `y^p = y` are the elements of the prime
field: the `p` distinct values `0, 1, …, p - 1` already exhaust the roots of `X^p - X`. -/
theorem exists_int_of_pow_char {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    (y : K) (hy : y ^ p = y) : ∃ m : ℤ, (m : K) = y := by
  classical
  set S : Finset K := (Finset.range p).image fun k : ℕ => (k : K)
  have hroot : ∀ x : K, x ^ p = x →
      x ∈ (Polynomial.X ^ p - Polynomial.X : Polynomial K).roots := fun x hx => by
    rw [Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hp.out.one_lt)]
    simp [hx]
  have hS : ∀ x ∈ S, x ^ p = x := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    have := congrArg (ZMod.castHom (dvd_refl p) K) (ZMod.pow_card (k : ZMod p))
    simp only [map_pow, map_natCast] at this
    exact this
  by_contra hne
  have hyS : y ∉ S := fun h => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
    exact hne ⟨k, by simp⟩
  have hcard : (insert y S).card = p + 1 := by
    rw [Finset.card_insert_of_notMem hyS, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact CharP.natCast_injOn_Iio K p (by simpa using ha) (by simpa using hb) hab
  have hle := Polynomial.card_le_degree_of_subset_roots
    (p := (Polynomial.X ^ p - Polynomial.X : Polynomial K)) (Z := insert y S) (fun x hx => by
      have hx' : x ∈ insert y S := hx
      rcases Finset.mem_insert.1 hx' with rfl | h
      · exact hroot _ hy
      · exact hroot x (hS x h))
  rw [Polynomial.natDegree_X_pow_sub_X hp.out.one_lt, hcard] at hle
  omega

/-- **Frobenius trace descent** (`family:augmentation-descent`). Let `|K| = p^e`. If `w ∈ Δ` is killed by
every twisted representation `ρ_i`, `0 < i < e`, then `ρ(w)` lies in the prime-field span of
`{ρ(g) - I : g ∈ G}`: with the coefficient Frobenius `σ`, `u = Σ_{s < e} σ^s(w)` has coefficients
in `F_p` and augmentation zero, and `ρ(σ^s(w)) = ρ_{e-s}(w)^{(p^s)} = 0` for `0 < s < e`, so
`ρ(u) = ρ(w)`. Entrywise, `Σ_g w_g^{p^s} ρ(g)_{ab} = (Σ_g w_g ρ(g)_{ab}^{p^{e-s}})^{p^s}` since
`x^{p^e} = x` on `K`, and the trace `Σ_{s < e} x^{p^s}` takes values in `F_p`. -/
theorem trace_descent {K : Type} [Field K] [Fintype K] {p e : ℕ} [hp : Fact p.Prime] [CharP K p]
    (hK : Fintype.card K = p ^ e) {G : Type} [Group G] {d : ℕ} (ρ : G →* GL (Fin d) K)
    (w : MonoidAlgebra K G) (hw0 : w ∈ augIdeal K G)
    (hw : ∀ i, 0 < i → i < e → w ∈ annIdeal (matRep ((twistHom p d i).comp ρ))) :
    Representation.asAlgebraHom (matRep ρ) w ∈
      AddSubgroup.closure (Set.range fun g => matRep ρ g - 1) := by
  classical
  set S := w.coeff.support
  set c : G → K := fun g => w.coeff g
  set M : G → Matrix (Fin d) (Fin d) K := fun g => (ρ g : Matrix (Fin d) (Fin d) K)
  have hfrobe : ∀ x : K, x ^ p ^ e = x := fun x => by rw [← hK]; exact FiniteField.pow_card x
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · have := Fintype.one_lt_card (α := K); rw [hK, h, pow_zero] at this; omega
    · exact h
  -- `ρ_i(w)` as a matrix
  have hρi : ∀ i, Representation.asAlgebraHom (matRep ((twistHom p d i).comp ρ)) w =
      Matrix.toLin' (∑ g ∈ S, c g • (M g).map (iterateFrobenius K p i)) := fun i => by
    rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul]
    rfl
  have hρ0 : Representation.asAlgebraHom (matRep ρ) w = Matrix.toLin' (∑ g ∈ S, c g • M g) := by
    rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul]
    rfl
  -- `Σ_g w_g^{p^s} ρ(g) = 0` for `0 < s < e`
  have hzero : ∀ s, 0 < s → s < e → ∑ g ∈ S, c g ^ p ^ s • M g = 0 := by
    intro s hs0 hse
    have h0 : (∑ g ∈ S, c g • (M g).map (iterateFrobenius K p (e - s))) = 0 := by
      have h1 : Matrix.toLin' (∑ g ∈ S, c g • (M g).map (iterateFrobenius K p (e - s))) = 0 := by
        rw [← hρi]; exact hw (e - s) (by omega) (by omega)
      exact Matrix.toLin'.injective (h1.trans (map_zero _).symm)
    ext a b
    have hab := congrFun (congrFun h0 a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      iterateFrobenius_def, Matrix.zero_apply] at hab ⊢
    have := congrArg (· ^ p ^ s) hab
    simp only [sum_pow_char_pow, mul_pow, ← pow_mul, ← pow_add,
      zero_pow (pow_ne_zero s hp.out.ne_zero)] at this
    rw [← this]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Nat.sub_add_cancel hse.le, hfrobe]
  -- the traces `t_g = Σ_{s < e} w_g^{p^s}`
  set t : G → K := fun g => ∑ s ∈ Finset.range e, c g ^ p ^ s
  have hsum : ∑ g ∈ S, c g • M g = ∑ g ∈ S, t g • M g := by
    have : ∑ g ∈ S, t g • M g = ∑ s ∈ Finset.range e, ∑ g ∈ S, c g ^ p ^ s • M g := by
      simp only [t, Finset.sum_smul]
      exact Finset.sum_comm
    rw [this, Finset.sum_eq_single 0 (fun s hs hs0 => hzero s (Nat.pos_of_ne_zero hs0)
      (Finset.mem_range.1 hs)) (fun h => absurd (Finset.mem_range.2 he) h)]
    simp
  have htsum : ∑ g ∈ S, t g = 0 := by
    have hε : ∑ g ∈ S, c g = 0 := by
      have : augmentation K G w = 0 := hw0
      rw [augmentation, MonoidAlgebra.lift_apply, Finsupp.sum] at this
      simpa using this
    simp only [t]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun s _ => by rw [← sum_pow_char_pow, hε, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  have htp : ∀ g, t g ^ p = t g := fun g => by
    obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    simp only [t]
    rw [sum_pow_char]
    simp only [← pow_mul, ← pow_succ]
    rw [he', Finset.sum_range_succ, Finset.sum_range_succ' (fun s => c g ^ p ^ s)]
    rw [he'] at hfrobe
    rw [hfrobe, pow_zero, pow_one]
  rw [hρ0, hsum, map_sum]
  have hrewrite : ∑ g ∈ S, Matrix.toLin' (t g • M g) =
      ∑ g ∈ S, t g • (matRep ρ g - 1) := by
    have h1 : ∑ g ∈ S, t g • (1 : Module.End K (Fin d → K)) = 0 := by
      rw [← Finset.sum_smul, htsum, zero_smul]
    rw [← sub_zero (∑ g ∈ S, Matrix.toLin' (t g • M g)), ← h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, smul_sub]
    rfl
  rw [hrewrite]
  refine AddSubgroup.sum_mem _ fun g _ => ?_
  obtain ⟨m, hm⟩ := exists_int_of_pow_char (t g) (htp g)
  rw [← hm]
  have hmem : m • (matRep ρ g - 1) ∈
      AddSubgroup.closure (Set.range fun g => matRep ρ g - 1) :=
    AddSubgroup.zsmul_mem _
      (AddSubgroup.subset_closure (Set.mem_range_self (f := fun g => matRep ρ g - 1) g)) m
  convert hmem using 1
  exact Int.cast_smul_eq_zsmul K m (matRep ρ g - 1 : Module.End K (Fin d → K))

end GroupIso.Classical
