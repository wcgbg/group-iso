import GroupIso.Classical.DualityIdem
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# The socle of `D(e A)` as the annihilator of `e rad A` (wave F4, `Inj`)

The socle sentence of the duality paragraph (`family:cogenerators`): "The socle of `D(e_iA)` is the
annihilator of `e_i rad A` under the dual pairing: a simple module is annihilated by `rad A`, and
this annihilator is the dual of the simple row module `e_iA/e_i rad A`. It is a simple left
module."

Here `rad A = Ring.jacobson A`, `e rad A = eA ∩ rad A` (`rightIdealRad`), and the annihilator is
`dualIdealAnn e = {f ∈ D(eA) : f(e rad A) = 0}`, an `A`-submodule.

* `dualIdealAnn_eq_sSup_simples`: for every idempotent `e` of a finite-dimensional algebra, the
  annihilator is the socle of `D(eA)`, the sum of its simple submodules.
* `dualIdealAnn_quotEquiv`, `dualIdealAnn_quotEquiv_smul`: the annihilator is the `F`-dual of
  `eA/e rad A`, compatibly with the actions (`(a f)(b) = f(b a)` on both sides).
* `dualIdeal_socle_eq_ann` (for `e` primitive): the annihilator is the simple essential socle of
  `D(eA)` (an atom contained in every nonzero submodule).
* `rowModule_simple` (for `e` primitive): `eA / e rad A` is a simple right module.
* `dualIdeal_socle_full`: the whole sentence, assembled.

All proved; no axioms beyond Lean's core.
-/

namespace GroupIso.Classical

open Module

section Socle

variable {F A : Type} [Field F] [Ring A] [Algebra F A]

/-- `e rad A`, as the `F`-subspace `eA ∩ rad A` of `eA` (for an idempotent `e`, `e rad A = eA ∩ rad A`
since `rad A` is a two-sided ideal; see `mem_rightIdealRad_iff`). -/
def rightIdealRad (e : A) : Submodule F (rightIdeal F e) :=
  ((Ring.jacobson A).restrictScalars F).comap (rightIdeal F e).subtype

theorem mem_rightIdealRad {e : A} {b : rightIdeal F e} :
    b ∈ rightIdealRad (F := F) e ↔ (b : A) ∈ Ring.jacobson A := Iff.rfl

/-- `eA ∩ rad A = e · rad A` for an idempotent `e`. -/
theorem mem_rightIdealRad_iff {e : A} (he : IsIdempotentElem e) {b : rightIdeal F e} :
    b ∈ rightIdealRad (F := F) e ↔ ∃ j ∈ Ring.jacobson A, (b : A) = e * j := by
  constructor
  · intro hb
    exact ⟨b, hb, ((mem_rightIdeal_iff he).1 b.2).symm⟩
  · rintro ⟨j, hj, hb⟩
    rw [mem_rightIdealRad, hb]
    exact Ideal.mul_mem_left _ e hj

/-- The annihilator of `e rad A` in `D(eA)` under the dual pairing (`family:cogenerators`). -/
def dualIdealAnn (e : A) : Submodule A (DualIdeal F e) where
  carrier := {f | ∀ b : rightIdeal F e, (b : A) ∈ Ring.jacobson A → f.toDual b = 0}
  add_mem' hf hg b hb := by simp [hf b hb, hg b hb]
  zero_mem' b _ := rfl
  smul_mem' a f hf b hb := by
    rw [DualIdeal.smul_apply]
    exact hf _ (Ideal.mul_mem_right a _ hb)

theorem mem_dualIdealAnn {e : A} {f : DualIdeal F e} :
    f ∈ dualIdealAnn (F := F) e ↔
      ∀ b : rightIdeal F e, (b : A) ∈ Ring.jacobson A → f.toDual b = 0 := Iff.rfl

/-- As an `F`-subspace of `Hom_F(eA, F)`, the annihilator is the dual annihilator of `e rad A`. -/
theorem dualIdealAnn_eq_dualAnnihilator (e : A) (f : DualIdeal F e) :
    f ∈ dualIdealAnn (F := F) e ↔ f.toDual ∈ (rightIdealRad (F := F) e).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  exact ⟨fun h b hb => h b hb, fun h b hb => h b hb⟩

/-- `rad A` kills the annihilator: `(j f)(b) = f(b j)` and `b j ∈ eA ∩ rad A`. -/
theorem jacobson_smul_dualIdealAnn {e : A} {j : A} (hj : j ∈ Ring.jacobson A) {f : DualIdeal F e}
    (hf : f ∈ dualIdealAnn (F := F) e) : j • f = 0 :=
  DualIdeal.ext fun b => by
    rw [DualIdeal.smul_apply, DualIdeal.zero_apply]
    exact hf _ (Ideal.mul_mem_left _ (b : A) hj)

/-- Conversely, a submodule killed by `rad A` lies in the annihilator. -/
theorem le_dualIdealAnn {e : A} (he : IsIdempotentElem e) (X : Submodule A (DualIdeal F e))
    (hX : ∀ j ∈ Ring.jacobson A, ∀ f ∈ X, j • f = 0) : X ≤ dualIdealAnn (F := F) e := by
  intro f hf b hb
  have h := congrArg (fun g : DualIdeal F e => g.toDual ⟨e, ⟨1, mul_one e⟩⟩) (hX _ hb f hf)
  simp only [DualIdeal.smul_apply, DualIdeal.zero_apply] at h
  rw [← h]
  congr 1
  exact Subtype.ext ((mem_rightIdeal_iff he).1 b.2).symm

/-- **A simple module is annihilated by `rad A`** (`family:cogenerators`), so every simple submodule of
`D(eA)` lies in the annihilator of `e rad A`. -/
theorem simple_le_dualIdealAnn {e : A} (he : IsIdempotentElem e) (S : Submodule A (DualIdeal F e))
    (hS : IsSimpleModule A S) : S ≤ dualIdealAnn (F := F) e := by
  refine le_dualIdealAnn he S fun j hj f hf => ?_
  have hann := IsSemisimpleModule.jacobson_le_annihilator (R := A) (M := S) hj
  have := Module.mem_annihilator.1 hann ⟨f, hf⟩
  exact congrArg Subtype.val this

/-- The annihilator is a semisimple module: it is a module over the semisimple ring
`A / rad A`. -/
theorem isSemisimpleModule_dualIdealAnn [FiniteDimensional F A] (e : A) :
    IsSemisimpleModule A (dualIdealAnn (F := F) e) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  have hT : Module.IsTorsionBySet A (dualIdealAnn (F := F) e) (Ring.jacobson A) := by
    intro x a
    exact Subtype.ext (jacobson_smul_dualIdealAnn a.2 x.2)
  let := hT.module
  exact (hT.isSemisimpleModule_iff).1 inferInstance

/-- **The annihilator of `e rad A` is the socle of `D(eA)`** (`family:cogenerators`), for every
idempotent `e` of a finite-dimensional algebra: it is the sum of all simple submodules of `D(eA)`.
Every simple submodule lies in it (it is killed by `rad A`), and it is semisimple (a module over
`A / rad A`), hence the sum of its simple submodules. -/
theorem dualIdealAnn_eq_sSup_simples [FiniteDimensional F A] {e : A} (he : IsIdempotentElem e) :
    dualIdealAnn (F := F) e = sSup {S : Submodule A (DualIdeal F e) | IsSimpleModule A S} := by
  apply le_antisymm
  · have := isSemisimpleModule_dualIdealAnn (F := F) e
    have htop := IsSemisimpleModule.sSup_simples_eq_top A (dualIdealAnn (F := F) e)
    intro f hf
    have hmem : (⟨f, hf⟩ : dualIdealAnn (F := F) e) ∈
        sSup {T : Submodule A (dualIdealAnn (F := F) e) | IsSimpleModule A T} := by
      rw [htop]; trivial
    have hmap := Submodule.mem_map_of_mem (f := (dualIdealAnn (F := F) e).subtype) hmem
    rw [(Submodule.gc_map_comap _).l_sSup] at hmap
    have hle : (⨆ T ∈ {T : Submodule A (dualIdealAnn (F := F) e) | IsSimpleModule A T},
        T.map (dualIdealAnn (F := F) e).subtype) ≤
        sSup {S : Submodule A (DualIdeal F e) | IsSimpleModule A S} := by
      refine iSup₂_le fun T hT => le_sSup ?_
      have : IsSimpleModule A T := hT
      exact IsSimpleModule.congr (Submodule.equivMapOfInjective _
        (Submodule.injective_subtype _) T).symm
    exact hle hmap
  · exact sSup_le fun S hS => simple_le_dualIdealAnn he S hS

/-- **The annihilator is the dual of the row module `eA / e rad A`** (`family:cogenerators`), as
`F`-spaces, by restriction of functionals. -/
noncomputable def dualIdealAnn_quotEquiv (e : A) :
    Module.Dual F (rightIdeal F e ⧸ rightIdealRad (F := F) e) ≃ₗ[F] dualIdealAnn (F := F) e :=
  (Submodule.dualQuotEquivDualAnnihilator (rightIdealRad (F := F) e)).trans
    { toFun := fun φ => ⟨DualIdeal.ofDual φ.1,
        (dualIdealAnn_eq_dualAnnihilator e _).2 φ.2⟩
      invFun := fun f => ⟨f.1.toDual, (dualIdealAnn_eq_dualAnnihilator e _).1 f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem dualIdealAnn_quotEquiv_apply (e : A)
    (φ : Module.Dual F (rightIdeal F e ⧸ rightIdealRad (F := F) e)) (b : rightIdeal F e) :
    ((dualIdealAnn_quotEquiv e φ : dualIdealAnn (F := F) e) : DualIdeal F e).toDual b =
      φ (Submodule.Quotient.mk b) := rfl

/-- Right multiplication by `a` on the row module `eA / e rad A`. -/
noncomputable def rowMulRight (e a : A) :
    (rightIdeal F e ⧸ rightIdealRad (F := F) e) →ₗ[F] (rightIdeal F e ⧸ rightIdealRad (F := F) e) :=
  (rightIdealRad (F := F) e).mapQ (rightIdealRad (F := F) e) (rightIdealMulRight e a)
    fun b hb => show (b : A) * a ∈ Ring.jacobson A from Ideal.mul_mem_right a _ hb

/-- **The identification is equivariant** (`family:cogenerators`): it carries the dual of the right
action on `eA / e rad A` to the left action on `D(eA)`, `(a f)(b) = f(b a)`. -/
theorem dualIdealAnn_quotEquiv_smul (e a : A)
    (φ : Module.Dual F (rightIdeal F e ⧸ rightIdealRad (F := F) e)) :
    ((dualIdealAnn_quotEquiv e (φ ∘ₗ rowMulRight e a) : dualIdealAnn (F := F) e) : DualIdeal F e) =
      a • ((dualIdealAnn_quotEquiv e φ : dualIdealAnn (F := F) e) : DualIdeal F e) :=
  DualIdeal.ext fun b => by
    rw [DualIdeal.smul_apply, dualIdealAnn_quotEquiv_apply, dualIdealAnn_quotEquiv_apply,
      LinearMap.comp_apply]
    rfl

/-- **The socle of `D(eA)` for a primitive idempotent** (`family:cogenerators`): the annihilator of
`e rad A` is a simple submodule contained in every nonzero submodule of `D(eA)`; so it is the
simple essential socle of `dualIdeal_socle`. -/
theorem dualIdeal_socle_eq_ann [FiniteDimensional F A] {e : A} (he : IsPrimitiveIdem e) :
    IsAtom (dualIdealAnn (F := F) e) ∧
      ∀ X : Submodule A (DualIdeal F e), X ≠ ⊥ → dualIdealAnn (F := F) e ≤ X := by
  obtain ⟨-, -, S, hS, hSle⟩ := dualIdeal_socle (F := F) he
  have hSA : S ≤ dualIdealAnn (F := F) e :=
    simple_le_dualIdealAnn he.1 S (isSimpleModule_iff_isAtom.2 hS)
  have hAS : dualIdealAnn (F := F) e ≤ S := by
    have := isSemisimpleModule_dualIdealAnn (F := F) e
    set N := dualIdealAnn (F := F) e
    obtain ⟨C, hC⟩ := exists_isCompl (S.comap N.subtype)
    have hCm : C.map N.subtype = ⊥ := by
      by_contra hne
      have h1 := hSle _ hne
      apply hS.1
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨c, hc, rfl⟩ := h1 hx
      have : c ∈ S.comap N.subtype ⊓ C := ⟨hx, hc⟩
      rw [hC.inf_eq_bot] at this
      rw [(Submodule.mem_bot A).1 this]
      exact Submodule.zero_mem _
    have hC0 : C = ⊥ := by
      rw [eq_bot_iff]
      intro c hc
      have : (c : DualIdeal F e) ∈ C.map N.subtype := ⟨c, hc, rfl⟩
      rw [hCm] at this
      exact (Submodule.mem_bot A).2 (Subtype.ext ((Submodule.mem_bot A).1 this))
    have htop : S.comap N.subtype = ⊤ := by
      have := hC.sup_eq_top
      rwa [hC0, sup_bot_eq] at this
    intro x hx
    have : (⟨x, hx⟩ : N) ∈ S.comap N.subtype := by rw [htop]; trivial
    exact this
  have heq : dualIdealAnn (F := F) e = S := le_antisymm hAS hSA
  rw [heq]
  exact ⟨hS, hSle⟩

/-- **The row module `eA / e rad A` is simple** for a primitive idempotent `e` (`family:cogenerators`):
`e rad A ≠ eA`, and every `F`-subspace `W` with `e rad A ≤ W ≤ eA` that is stable under right
multiplication by `A` is `e rad A` or `eA`. (Its dual annihilator is a submodule of the simple
annihilator of `e rad A`.) -/
theorem rowModule_simple [FiniteDimensional F A] {e : A} (he : IsPrimitiveIdem e) :
    rightIdealRad (F := F) e ≠ ⊤ ∧
      ∀ W : Submodule F (rightIdeal F e), rightIdealRad (F := F) e ≤ W →
        (∀ w ∈ W, ∀ a : A, rightIdealMulRight e a w ∈ W) →
        W = rightIdealRad (F := F) e ∨ W = ⊤ := by
  obtain ⟨hat, -⟩ := dualIdeal_socle_eq_ann (F := F) he
  refine ⟨fun htop => hat.1 ?_, fun W hW hWr => ?_⟩
  · rw [eq_bot_iff]
    intro f hf
    have h := (dualIdealAnn_eq_dualAnnihilator e f).1 hf
    rw [htop, Submodule.dualAnnihilator_top] at h
    exact (Submodule.mem_bot A).2 ((Submodule.mem_bot F).1 h)
  -- the dual annihilator of `W`, as a submodule of `D(eA)`
  let X : Submodule A (DualIdeal F e) :=
    { carrier := {f | f.toDual ∈ W.dualAnnihilator}
      add_mem' := fun hf hg => W.dualAnnihilator.add_mem hf hg
      zero_mem' := W.dualAnnihilator.zero_mem
      smul_mem' := fun a f hf => by
        rw [Set.mem_ofPred_eq, Submodule.mem_dualAnnihilator] at hf ⊢
        intro w hw
        rw [show (a • f).toDual w = f.toDual (rightIdealMulRight e a w) from rfl]
        exact hf _ (hWr w hw a) }
  have hXle : X ≤ dualIdealAnn (F := F) e := fun f hf =>
    (dualIdealAnn_eq_dualAnnihilator e f).2 (Submodule.dualAnnihilator_anti hW hf)
  rcases hat.le_iff.1 hXle with h | h
  · right
    rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_top, eq_bot_iff]
    intro φ hφ
    have h1 : (DualIdeal.ofDual φ : DualIdeal F e) ∈ X := hφ
    rw [h] at h1
    have h2 : (DualIdeal.ofDual φ : DualIdeal F e) = 0 := (Submodule.mem_bot A).1 h1
    exact (Submodule.mem_bot F).2 (congrArg DualIdeal.toDual h2)
  · left
    rw [← Subspace.dualAnnihilator_inj]
    ext φ
    constructor
    · intro hφ
      exact Submodule.dualAnnihilator_anti hW hφ
    · intro hφ
      have h1 : (DualIdeal.ofDual φ : DualIdeal F e) ∈ dualIdealAnn (F := F) e :=
        (dualIdealAnn_eq_dualAnnihilator e _).2 hφ
      rw [← h] at h1
      exact h1

/-- **The socle sentence of `family:cogenerators`, assembled.** For a primitive idempotent `e` of a
finite-dimensional algebra: the annihilator `dualIdealAnn e` of `e rad A` is the socle of `D(eA)`
(the sum of its simple submodules, and the simple essential socle); it is identified with the dual
of the row module `eA / e rad A`, compatibly with the actions; and the row module is simple. -/
theorem dualIdeal_socle_full [FiniteDimensional F A] {e : A} (he : IsPrimitiveIdem e) :
    dualIdealAnn (F := F) e = sSup {S : Submodule A (DualIdeal F e) | IsSimpleModule A S} ∧
    IsAtom (dualIdealAnn (F := F) e) ∧
    (∀ X : Submodule A (DualIdeal F e), X ≠ ⊥ → dualIdealAnn (F := F) e ≤ X) ∧
    (∃ ψ : Module.Dual F (rightIdeal F e ⧸ rightIdealRad (F := F) e) ≃ₗ[F] dualIdealAnn (F := F) e,
      (∀ φ b, ((ψ φ : dualIdealAnn (F := F) e) : DualIdeal F e).toDual b =
        φ (Submodule.Quotient.mk b)) ∧
      ∀ a φ, ((ψ (φ ∘ₗ rowMulRight e a) : dualIdealAnn (F := F) e) : DualIdeal F e) =
        a • ((ψ φ : dualIdealAnn (F := F) e) : DualIdeal F e)) ∧
    (rightIdealRad (F := F) e ≠ ⊤ ∧
      ∀ W : Submodule F (rightIdeal F e), rightIdealRad (F := F) e ≤ W →
        (∀ w ∈ W, ∀ a : A, rightIdealMulRight e a w ∈ W) →
        W = rightIdealRad (F := F) e ∨ W = ⊤) :=
  ⟨dualIdealAnn_eq_sSup_simples he.1, (dualIdeal_socle_eq_ann he).1,
    (dualIdeal_socle_eq_ann he).2,
    ⟨dualIdealAnn_quotEquiv e, dualIdealAnn_quotEquiv_apply e, dualIdealAnn_quotEquiv_smul e⟩,
    rowModule_simple he⟩

end Socle

end GroupIso.Classical
