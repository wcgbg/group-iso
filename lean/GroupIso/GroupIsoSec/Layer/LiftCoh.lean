import GroupIso.GroupIsoSec.Layer.LiftIota

/-!
# The lifting step: the instance of `group:h2-transport`

`group:main`. The group `K` of the compatible pairs `(A, g)` with `θ_G` on both sides is
given by the generators returned by `group:module-transport`; it acts on `G ⊔ Q` through the
injective homomorphism `ι = iotaHom` (`Layer/LiftIota.lean`), and the group `Γ'` of the instance is
`ι(K)` (`genGroup_eq_map_of_forall₂`). On `Γ'`:

* `kOf`: the pair of a permutation in `ι(K)`, the inverse of `ι`;
* `rhoOf`, `alphaOf`, `betaOf`: the actions of `Q` and `Γ'` on the single argument space `A`, as
  required by `CohomTransInst.ActionsOK`.

The cocycle `y = T_{k₀}⁻¹ f_H` is the cocycle of the extension data `pullExt` (`(θ_G, y)`), which
is isomorphic to the pulled-back data of `H` through `k₀` (`pullEquiv`).
-/

namespace GroupIso.Layer

open CayleyTable GroupIsoSec GroupIsoSec.ExtGroup Matrix

/-! ### Groups given by generators through an injective homomorphism -/

section Gen

variable {m : ℕ} {X : Type*} [Group X] (ι : X →* Equiv.Perm (Fin m))

theorem genGroup_eq_map_of_forall₂ {ls : List (List ℕ)} {xs : List X}
    (h : List.Forall₂ (fun l x => PermRep m l (ι x)) ls xs) :
    genGroup m ls = (Subgroup.closure {x | x ∈ xs}).map ι := by
  rw [MonoidHom.map_closure, genGroup]
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨l, hl, hσ⟩
    obtain ⟨x, hx, hlx⟩ := forall₂_exists_left h hl
    exact ⟨x, hx, hlx.unique hσ⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨l, hl, hlx⟩ := forall₂_exists_right h (by exact hx)
    exact ⟨l, hl, hlx⟩

variable {ι} (hι : Function.Injective ι) {K : Subgroup X}

/-- The pair of a permutation in `ι(K)`. -/
noncomputable def kOf : K.map ι →* X :=
  K.subtype.comp (K.equivMapOfInjective ι hι).symm.toMonoidHom

theorem kOf_mem (σ : K.map ι) : kOf hι σ ∈ K := ((K.equivMapOfInjective ι hι).symm σ).2

theorem iota_kOf (σ : K.map ι) : ι (kOf hι σ) = σ := by
  have := (K.equivMapOfInjective ι hι).apply_symm_apply σ
  exact congrArg Subtype.val this

end Gen

/-! ### The actions on the single argument space -/

section Actions

variable {M : Type*} [Monoid M] {R : Type*} [CommRing R] {a : ℕ}

/-- A representation on the single argument space `V_0 = R^a`, and the trivial representation on
the absent spaces `V_k`, `k ≥ 1` (of dimension `[a].getD k 0 = 0`). -/
def onFirst (θ : M →* Matrix (Fin a) (Fin a) R) :
    (k : ℕ) → M →* Matrix (Fin ([a].getD k 0)) (Fin ([a].getD k 0)) R
  | 0 => θ
  | _ + 1 => 1

@[simp] theorem onFirst_zero (θ : M →* Matrix (Fin a) (Fin a) R) : onFirst θ 0 = θ := rfl

end Actions

/-! ### The cocycle `y` -/

section Pull

variable {V Q : Type*} [AddCommGroup V] [Group Q]

/-- **The extension data `(θ, α⁻¹ f'(β ·, β ·))`** for a compatible pair `(α, β)` from `θ` to the
action of `E'` (`group:main`: `y = T_{k₀}⁻¹ f_H`). -/
def pullExt (E' : ExtData V Q) (θ : Q →* AddMonoid.End V) (α : V ≃+ V) (β : Q ≃* Q)
    (hc : ∀ q u, α (θ q u) = E'.θ (β q) (α u)) : ExtData V Q where
  θ := θ
  f q r := α.symm (E'.f (β q) (β r))
  cocycle q r s := by
    apply α.injective
    have h := E'.cocycle (β q) (β r) (β s)
    rw [map_add, map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hc,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, map_mul, map_mul]
    exact h
  norm q := by
    rw [map_one, (E'.norm (β q)).1, (E'.norm (β q)).2, map_zero]
    exact ⟨rfl, rfl⟩

/-- `(u, q) ↦ (α u, β q)`, an isomorphism of the extension groups. -/
theorem pullEquiv_cond (E' : ExtData V Q) (θ : Q →* AddMonoid.End V) (α : V ≃+ V)
    (β : Q ≃* Q) (hc : ∀ q u, α (θ q u) = E'.θ (β q) (α u)) :
    (∀ q u, α ((pullExt E' θ α β hc).θ q u) = E'.θ (β q) (α u)) ∧
      ∀ q r, (fun _ => (0 : V)) q + E'.θ (β q) ((fun _ => (0 : V)) r) - (fun _ => (0 : V)) (q * r) =
        α ((pullExt E' θ α β hc).f q r) - E'.f (β q) (β r) := by
  refine ⟨hc, fun q r => ?_⟩
  show (0 : V) + E'.θ (β q) 0 - 0 = α (α.symm (E'.f (β q) (β r))) - E'.f (β q) (β r)
  rw [map_zero, AddEquiv.apply_symm_apply]; abel

noncomputable def pullEquiv (E' : ExtData V Q) (θ : Q →* AddMonoid.End V) (α : V ≃+ V)
    (β : Q ≃* Q) (hc : ∀ q u, α (θ q u) = E'.θ (β q) (α u)) :
    ExtGroup (pullExt E' θ α β hc) ≃* ExtGroup E' :=
  ((gq17_iso_iff (E := pullExt E' θ α β hc) (E' := E') α β (fun _ => 0)).2
    (pullEquiv_cond E' θ α β hc)).choose

theorem pullEquiv_apply (E' : ExtData V Q) (θ : Q →* AddMonoid.End V) (α : V ≃+ V)
    (β : Q ≃* Q) (hc : ∀ q u, α (θ q u) = E'.θ (β q) (α u)) (x : ExtGroup (pullExt E' θ α β hc)) :
    pullEquiv E' θ α β hc x = ExtGroup.mk E' (α x.fst) (β x.snd) := by
  rw [pullEquiv, ((gq17_iso_iff (E := pullExt E' θ α β hc) (E' := E') α β (fun _ => 0)).2
    (pullEquiv_cond E' θ α β hc)).choose_spec]
  simp [extMap]

end Pull

end GroupIso.Layer
