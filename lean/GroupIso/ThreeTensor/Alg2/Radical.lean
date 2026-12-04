import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The radical of an algebra of matrices

Facts used in the proof of `thm:deg3` at `thm:deg3` ("Nilpotence of `𝔯` gives `M ≠ 0`,
and `M` is semisimple as a `D`-module"), for a subalgebra `A` of `n × n` matrices over a field and
its radical `𝔍 = {x ∈ A : x y nilpotent for all y ∈ A}` (`radSetOf`; this is the Jacobson radical,
the set returned by `struct:algebra`, `GroupIso.Cited.ron90_radical`).

* `radSetOf_conj`: conjugation preserving `A` preserves `𝔍`.
* `adjoin_invariant`: subspaces invariant under generators are invariant under the algebra.
* `rad_nakayama`: if `E ≤ N` are `A`-invariant and `N ≤ E + 𝔍 N`, then `N ≤ E`.
* `rad_semisimple`: if `𝔍 N ≤ U ≤ N` are `A`-invariant, `A`-invariant subspaces between `U` and `N`
  have `A`-invariant complements there.
-/

namespace GroupIso.ThreeTensor.Alg2

open Matrix

section Radical

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The radical `{x ∈ A : x y nilpotent for all y ∈ A}` of a subalgebra of matrices. -/
def radSetOf (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) : Set (Matrix (Fin n) (Fin n) K) :=
  {x | x ∈ A ∧ ∀ y ∈ A, IsNilpotent (x * y)}

/-- `𝔍 N`: the span of the vectors `j v` with `j` in the radical and `v ∈ N`. -/
def radMul (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (N : Submodule K (Fin n → K)) :
    Submodule K (Fin n → K) :=
  Submodule.span K {w | ∃ j ∈ radSetOf A, ∃ v ∈ N, w = j *ᵥ v}

/-- `W` is invariant under the algebra `A`. -/
def AInv (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (W : Submodule K (Fin n → K)) : Prop :=
  ∀ a ∈ A, ∀ v ∈ W, a *ᵥ v ∈ W

/-- Conjugation by an invertible matrix preserving `A` preserves its radical. -/
theorem radSetOf_conj (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    {U V : Matrix (Fin n) (Fin n) K} (hUV : U * V = 1) (hVU : V * U = 1)
    (hu : ∀ a ∈ A, U * a * V ∈ A) (hu' : ∀ a ∈ A, V * a * U ∈ A) {x : Matrix (Fin n) (Fin n) K}
    (hx : x ∈ radSetOf A) : U * x * V ∈ radSetOf A := by
  refine ⟨hu x hx.1, fun y hy => ?_⟩
  obtain ⟨k, hk⟩ := hx.2 _ (hu' y hy)
  refine ⟨k, ?_⟩
  have e : U * x * V * y = U * (x * (V * y * U)) * V := by
    simp only [mul_assoc, hUV, mul_one]
  rw [e]
  have key : ∀ m : ℕ, (U * (x * (V * y * U)) * V) ^ m = U * (x * (V * y * U)) ^ m * V := by
    intro m
    induction m with
    | zero => simp [hUV]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc V U, hVU, one_mul]
  rw [key, hk]
  simp

end Radical

/-! ### The radical is the Jacobson radical -/

section Jacobson

variable {K : Type*} [Field K] {n : ℕ} (A : Subalgebra K (Matrix (Fin n) (Fin n) K))

instance isArtinianRing_subalgebra : IsArtinianRing A := IsArtinianRing.of_finite K A

theorem pow_succ_mul_swap {R : Type*} [Monoid R] (x y : R) (k : ℕ) :
    (y * x) ^ (k + 1) = y * (x * y) ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]

/-- **`𝔍` is the Jacobson radical of `A`.** -/
theorem mem_radSetOf_iff (x : A) :
    (x : Matrix (Fin n) (Fin n) K) ∈ radSetOf A ↔ x ∈ Ring.jacobson A := by
  constructor
  · rintro ⟨-, h⟩
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    obtain ⟨k, hk⟩ := h y y.2
    have hn : IsNilpotent (y * x) := ⟨k + 1, by
      rw [pow_succ_mul_swap]
      have : (x * y) ^ k = 0 := Subtype.ext (by simpa using hk)
      rw [this, mul_zero, zero_mul]⟩
    obtain ⟨u, hu⟩ := hn.isUnit_add_one
    refine ⟨↑u⁻¹, ?_⟩
    rw [Ideal.mem_bot, mul_assoc, ← mul_add_one, ← hu, Units.inv_mul, sub_self]
  · intro hx
    refine ⟨x.2, fun y hy => ?_⟩
    obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson A
    have hxy : x * ⟨y, hy⟩ ∈ Ring.jacobson A := Ideal.mul_mem_right _ _ hx
    have h2 := Ideal.pow_mem_pow hxy k
    rw [hk, Ideal.zero_eq_bot, Ideal.mem_bot] at h2
    exact ⟨k, by simpa using congrArg Subtype.val h2⟩

/-- Products of `m` elements of the radical. -/
def radPow : ℕ → Set (Matrix (Fin n) (Fin n) K)
  | 0 => {1}
  | m + 1 => {z | ∃ x ∈ radPow m, ∃ j ∈ radSetOf A, z = x * j}

theorem radPow_mem (m : ℕ) : ∀ z ∈ radPow A m, ∃ hz : z ∈ A, (⟨z, hz⟩ : A) ∈ Ring.jacobson A ^ m := by
  induction m with
  | zero =>
    intro z hz
    rw [show z = 1 from hz]
    exact ⟨A.one_mem, by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
  | succ m ih =>
    rintro z ⟨x, hx, j, hj, rfl⟩
    obtain ⟨hxA, hxJ⟩ := ih x hx
    refine ⟨A.mul_mem hxA hj.1, ?_⟩
    have hjJ := (mem_radSetOf_iff A ⟨j, hj.1⟩).1 hj
    rw [Submodule.pow_succ]
    exact Ideal.mul_mem_mul hxJ hjJ

/-- **Nakayama's lemma for the radical** (`tensor:removing-translations-action-kernel`, "nilpotence of `𝔯` gives `M ≠ 0`"): if
`E ≤ N` are invariant under a subalgebra `A` of matrices and `N ≤ E + 𝔍 N`, then `N ≤ E`. The
radical is nilpotent (`IsArtinianRing.isNilpotent_jacobson`). -/
theorem rad_nakayama (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    {E N : Submodule K (Fin n → K)} (hE : AInv A E) (h : N ≤ E ⊔ radMul A N) : N ≤ E := by
  let T : ℕ → Submodule K (Fin n → K) := fun m =>
    Submodule.span K {w | ∃ z ∈ radPow A m, ∃ v ∈ N, w = z *ᵥ v}
  have hstep : ∀ m, N ≤ E ⊔ T m := by
    intro m
    induction m with
    | zero =>
      intro v hv
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨1, rfl, v, hv, (one_mulVec v).symm⟩)
    | succ m ih =>
      refine ih.trans (sup_le le_sup_left (Submodule.span_le.2 ?_))
      rintro _ ⟨z, hz, v, hv, rfl⟩
      obtain ⟨hzA, -⟩ := radPow_mem A m z hz
      have key : E ⊔ radMul A N ≤ (E ⊔ T (m + 1)).comap (Matrix.mulVecLin z) := by
        refine sup_le (fun e he => Submodule.mem_sup_left (hE z hzA e he)) (Submodule.span_le.2 ?_)
        rintro _ ⟨j, hj, w, hw, rfl⟩
        refine Submodule.mem_sup_right (Submodule.subset_span ⟨z * j, ⟨z, hz, j, hj, rfl⟩, w, hw, ?_⟩)
        show z *ᵥ (j *ᵥ w) = (z * j) *ᵥ w
        rw [mulVec_mulVec]
      exact key (h hv)
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson A
  have hT : T k = ⊥ := by
    refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨z, hz, v, hv, rfl⟩
    obtain ⟨hzA, hzJ⟩ := radPow_mem A k z hz
    rw [hk, Ideal.zero_eq_bot, Ideal.mem_bot] at hzJ
    have : z = 0 := congrArg Subtype.val hzJ
    rw [this, zero_mulVec]
    exact Submodule.zero_mem _
  have := hstep k
  rwa [hT, sup_bot_eq] at this


/-! ### Semisimplicity of `N / U` -/

/-- The action of `A` on `K^n`. -/
noncomputable def actHom : A →+* Module.End K (Fin n → K) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] _).toRingEquiv.toRingHom.comp
    A.val.toRingHom

/-- `K^n` as an `A`-module. -/
@[instance_reducible] noncomputable def actModule : Module A (Fin n → K) := Module.compHom _ (actHom A)

attribute [local instance] actModule

theorem act_smul (a : A) (v : Fin n → K) : a • v = (a : Matrix (Fin n) (Fin n) K) *ᵥ v := by
  show actHom A a v = _
  simp [actHom, Matrix.toLinAlgEquiv'_apply]

/-- Elements of `A` preserve `A`-submodules. -/
theorem mulVec_mem_subA {S : Submodule A (Fin n → K)} (a : A) {v : Fin n → K} (hv : v ∈ S) :
    (a : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ S := by
  have h := S.smul_mem a hv
  have e : a • v = (a : Matrix (Fin n) (Fin n) K) *ᵥ v := act_smul A a v
  exact e ▸ h

/-- An `A`-invariant subspace, as an `A`-submodule. -/
noncomputable def subA (W : Submodule K (Fin n → K)) (hW : AInv A W) : Submodule A (Fin n → K) :=
  { carrier := W
    add_mem' := W.add_mem
    zero_mem' := W.zero_mem
    smul_mem' := fun a v hv => by
      have := hW a a.2 v hv
      rw [← act_smul] at this
      exact this }

/-- **Semisimplicity over an Artinian ring modulo its radical**: if the Jacobson radical maps
`N` into `U ≤ N`, every submodule between `U` and `N` has a complement between `U` and `N`, since
`N/U` is a module over the semisimple ring `R / J(R)` (`IsSemiprimaryRing`). -/
theorem semisimple_abstract {R : Type*} [Ring R] [IsArtinianRing R] {V : Type*} [AddCommGroup V]
    [Module R V] {N U W : Submodule R V} (hJ : ∀ j ∈ Ring.jacobson R, ∀ v ∈ N, j • v ∈ U)
    (hUW : U ≤ W) (hWN : W ≤ N) :
    ∃ W' : Submodule R V, U ≤ W' ∧ W' ≤ N ∧ W ⊓ W' = U ∧ W ⊔ W' = N := by
  let UA : Submodule R N := U.comap N.subtype
  let mk : N →ₗ[R] N ⧸ UA := UA.mkQ
  have hmk0 : ∀ (v : V) (hv : v ∈ N), mk ⟨v, hv⟩ = 0 ↔ v ∈ U := fun v hv =>
    (Submodule.Quotient.mk_eq_zero UA).trans Iff.rfl
  have htors : Module.IsTorsionBySet R (N ⧸ UA) (Ring.jacobson R) := by
    intro q j
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨v, hv⟩ := x
      show j.1 • mk ⟨v, hv⟩ = 0
      rw [← map_smul]
      exact (hmk0 _ (N.smul_mem j.1 hv)).2 (hJ j.1 j.2 v hv)
  let _ : Module (R ⧸ Ring.jacobson R) (N ⧸ UA) := Module.IsTorsionBySet.module htors
  have hsm : ∀ (a : R) (q : N ⧸ UA), (Ideal.Quotient.mk (Ring.jacobson R) a) • q = a • q :=
    fun a q => Module.IsTorsionBySet.mk_smul htors a q
  let WQ : Submodule (R ⧸ Ring.jacobson R) (N ⧸ UA) :=
    { carrier := {q | ∃ (v : V) (hv : v ∈ N), v ∈ W ∧ mk ⟨v, hv⟩ = q}
      add_mem' := by
        rintro _ _ ⟨v, hv, hvW, rfl⟩ ⟨w, hw, hwW, rfl⟩
        exact ⟨v + w, N.add_mem hv hw, W.add_mem hvW hwW, by rw [← map_add]; rfl⟩
      zero_mem' := ⟨0, N.zero_mem, W.zero_mem, by rw [← map_zero mk]; rfl⟩
      smul_mem' := by
        rintro r _ ⟨v, hv, hvW, rfl⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        refine ⟨a • v, N.smul_mem a hv, W.smul_mem a hvW, ?_⟩
        rw [hsm, ← map_smul]; rfl }
  obtain ⟨C, hC⟩ := exists_isCompl WQ
  let W' : Submodule R V :=
    { carrier := {v | ∃ hv : v ∈ N, mk ⟨v, hv⟩ ∈ C}
      add_mem' := by
        rintro v w ⟨hv, hvC⟩ ⟨hw, hwC⟩
        refine ⟨N.add_mem hv hw, ?_⟩
        have : mk ⟨v + w, N.add_mem hv hw⟩ = mk ⟨v, hv⟩ + mk ⟨w, hw⟩ := by rw [← map_add]; rfl
        rw [this]; exact C.add_mem hvC hwC
      zero_mem' := ⟨N.zero_mem, by
        have : mk ⟨0, N.zero_mem⟩ = 0 := map_zero mk
        rw [this]; exact C.zero_mem⟩
      smul_mem' := by
        rintro a v ⟨hv, hvC⟩
        refine ⟨N.smul_mem a hv, ?_⟩
        have : mk ⟨a • v, N.smul_mem a hv⟩ = Ideal.Quotient.mk (Ring.jacobson R) a • mk ⟨v, hv⟩ := by
          rw [hsm, ← map_smul]; rfl
        rw [this]
        exact C.smul_mem _ hvC }
  have hW'N : W' ≤ N := fun v ⟨hv, _⟩ => hv
  have hUW' : U ≤ W' := fun v hv => ⟨(hUW.trans hWN) hv, by
    rw [(hmk0 v _).2 hv]; exact C.zero_mem⟩
  refine ⟨W', hUW', hW'N, ?_, ?_⟩
  · apply le_antisymm
    · rintro v ⟨hvW, hv, hvC⟩
      have hq : mk ⟨v, hv⟩ ∈ WQ ⊓ C := ⟨⟨v, hv, hvW, rfl⟩, hvC⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hq
      exact (hmk0 v hv).1 hq
    · exact le_inf hUW hUW'
  · apply le_antisymm (sup_le hWN hW'N)
    intro v hv
    have hq : mk ⟨v, hv⟩ ∈ WQ ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ⟨w, hw, hwW, rfl⟩, c, hc, hac⟩ := Submodule.mem_sup.1 hq
    obtain ⟨⟨v', hv'⟩, rfl⟩ := Submodule.Quotient.mk_surjective UA c
    have hv'W' : v' ∈ W' := ⟨hv', hc⟩
    have hrest : v - w - v' ∈ U := by
      refine (hmk0 _ (N.sub_mem (N.sub_mem hv hw) hv')).1 ?_
      have e : mk ⟨v - w - v', N.sub_mem (N.sub_mem hv hw) hv'⟩ =
          mk ⟨v, hv⟩ - mk ⟨w, hw⟩ - mk ⟨v', hv'⟩ := by rw [← map_sub, ← map_sub]; rfl
      rw [e, ← hac]
      show mk ⟨w, hw⟩ + mk ⟨v', hv'⟩ - mk ⟨w, hw⟩ - mk ⟨v', hv'⟩ = 0
      abel
    have e : v = (w + (v - w - v')) + v' := by abel
    rw [e]
    exact Submodule.add_mem_sup (W.add_mem hwW (hUW hrest)) hv'W'

/-- **Modules over `A / 𝔍` are semisimple** (`tensor:removing-translations-action-kernel`, "`M` is semisimple as a
`D`-module"): if `U ≤ N` are invariant under a subalgebra `A` of matrices and `𝔍 N ≤ U`, every
`A`-invariant `W` between `U` and `N` has an `A`-invariant complement between `U` and `N`. -/
theorem rad_semisimple {U N W : Submodule K (Fin n → K)} (hU : AInv A U) (hN : AInv A N)
    (hJ : radMul A N ≤ U) (hUW : U ≤ W) (hWN : W ≤ N) (hW : AInv A W) :
    ∃ W' : Submodule K (Fin n → K), U ≤ W' ∧ W' ≤ N ∧ AInv A W' ∧ W ⊓ W' = U ∧ W ⊔ W' = N := by
  have hJ' : ∀ j ∈ Ring.jacobson A, ∀ v ∈ subA A N hN, j • v ∈ subA A U hU := by
    intro j hj v hv
    show j • v ∈ U
    rw [act_smul]
    exact hJ (Submodule.subset_span ⟨_, (mem_radSetOf_iff A j).2 hj, v, hv, rfl⟩)
  obtain ⟨W'A, h1, h2, h3, h4⟩ := semisimple_abstract (U := subA A U hU) (N := subA A N hN)
    (W := subA A W hW) hJ' hUW hWN
  let W' : Submodule K (Fin n → K) :=
    { carrier := W'A
      add_mem' := W'A.add_mem
      zero_mem' := W'A.zero_mem
      smul_mem' := fun c v hv => by
        have := mulVec_mem_subA A (algebraMap K A c) hv
        have e : ((algebraMap K A c : A) : Matrix (Fin n) (Fin n) K) *ᵥ v = c • v := by
          rw [show ((algebraMap K A c : A) : Matrix (Fin n) (Fin n) K) =
            algebraMap K (Matrix (Fin n) (Fin n) K) c from rfl, Algebra.algebraMap_eq_smul_one,
            smul_mulVec, one_mulVec]
        rwa [e] at this }
  refine ⟨W', h1, h2, fun a ha v hv => ?_, ?_, ?_⟩
  · exact mulVec_mem_subA A ⟨a, ha⟩ hv
  · ext v
    have := SetLike.ext_iff.1 h3 v
    rw [Submodule.mem_inf] at this ⊢
    exact this
  · ext v
    have := SetLike.ext_iff.1 h4 v
    rw [Submodule.mem_sup] at this ⊢
    exact this

end Jacobson

/-- A subspace invariant under the generators is invariant under the algebra they generate. -/
theorem adjoin_invariant {K : Type*} [CommRing K] {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) K)}
    {W : Submodule K (Fin n → K)} (hS : ∀ x ∈ S, ∀ v ∈ W, x *ᵥ v ∈ W) :
    AInv (Algebra.adjoin K S) W := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    intro v hv
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
    exact W.smul_mem r hv
  | add x y _ _ hx hy =>
    intro v hv
    rw [add_mulVec]
    exact add_mem (hx v hv) (hy v hv)
  | mul x y _ _ hx hy =>
    intro v hv
    rw [← mulVec_mulVec]
    exact hx _ (hy v hv)

end GroupIso.ThreeTensor.Alg2
