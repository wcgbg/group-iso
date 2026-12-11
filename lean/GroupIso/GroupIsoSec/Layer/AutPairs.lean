import GroupIso.GroupIsoSec.Layer.ExtCoords

/-!
# Automorphisms of an extension and their compatible pairs

`group:extension`, `group:main` (proof of `group:main`): an automorphism of an extension that
preserves the kernel `A × 1` induces a pair `(α, β) ∈ Aut(A) × Aut(Q)`; this is a homomorphism
`pairHom`, whose kernel consists of the shears `(u, q) ↦ (u + z(q), q)`, `z ∈ Z¹(Q, A)`
(`mem_ker_pairHom`). Hence lifts of generators of the image, together with the shears of an
additive generating set of `Z¹`, generate all automorphisms (`closure_lifts_shears`).

## Main definitions

* `kerPart σ`, `quotPart σ`: the maps induced on `A` and on `Q` by an automorphism `σ` that
  preserves `A × 1`.
* `pairHom E hchar : MulAut (ExtGroup E) →* AddAut V × MulAut Q`, when every automorphism
  preserves `A × 1` (as for the characteristic kernel `E(G)`).

## Main results

* `apply_eq_extMap`: `σ (u, q) = (α u + b(q), β q)` with `b(q) = (σ (0, q)).fst`.
* `mem_ker_pairHom`: the kernel of `pairHom` consists of shears.
* `closure_lifts_shears`: the generation statement.
-/

namespace GroupIso.Layer

open GroupIsoSec GroupIsoSec.ExtGroup

variable {V Q : Type*} [AddCommGroup V] [Group Q] {E : ExtData V Q}

theorem mk_split (u : V) (q : Q) : mk E u q = mk E u 1 * mk E 0 q := by
  rw [mk_mul_mk, map_zero, (E.norm _).1, one_mul]; simp

theorem mk_zero_mul (q r : Q) : mk E 0 q * mk E 0 r = mk E (E.f q r) 1 * mk E 0 (q * r) := by
  rw [mk_mul_mk, mk_mul_mk, map_zero, θ_one, (E.norm _).1, one_mul]; simp

section Parts

variable (σ : ExtGroup E →* ExtGroup E) (hσ : ∀ u, (σ (mk E u 1)).snd = 1)

/-- The map induced on `A`. -/
def kerPart (σ : ExtGroup E →* ExtGroup E) (hσ : ∀ u, (σ (mk E u 1)).snd = 1) : V →+ V where
  toFun u := (σ (mk E u 1)).fst
  map_zero' := by show (σ 1).fst = 0; rw [map_one]; rfl
  map_add' u v := by
    have : mk E (u + v) 1 = mk E u 1 * mk E v 1 := by
      rw [mk_mul_mk, θ_one, (E.norm 1).1, add_zero, mul_one]
    show (σ (mk E (u + v) 1)).fst = _
    rw [this, map_mul, mul_fst, hσ u, hσ v, θ_one, (E.norm 1).1, add_zero]

/-- The map induced on `Q`. -/
def quotPart (σ : ExtGroup E →* ExtGroup E) (hσ : ∀ u, (σ (mk E u 1)).snd = 1) : Q →* Q where
  toFun q := (σ (mk E 0 q)).snd
  map_one' := by show (σ 1).snd = 1; rw [map_one]; rfl
  map_mul' q r := by
    show (σ (mk E 0 (q * r))).snd = (σ (mk E 0 q)).snd * (σ (mk E 0 r)).snd
    have h := congrArg ExtGroup.snd (map_mul σ (mk E 0 q) (mk E 0 r))
    rw [mul_snd] at h
    rw [← h, mk_zero_mul, map_mul, mul_snd, hσ, one_mul]

include hσ

theorem mk_kerPart (u : V) : σ (mk E u 1) = mk E (kerPart σ hσ u) 1 :=
  ExtGroup.ext rfl (hσ u)

/-- **The coordinate form** of an automorphism preserving `A × 1` (`group:extension`). -/
theorem apply_eq_extMap (x : ExtGroup E) :
    σ x = extMap E E (kerPart σ hσ) (quotPart σ hσ) (fun q => (σ (mk E 0 q)).fst) x := by
  have hx : x = mk E x.fst 1 * mk E 0 x.snd := by rw [← mk_split, mk_fst_snd]
  conv_lhs => rw [hx, map_mul, mk_kerPart σ hσ]
  ext
  · rw [mul_fst, fst_mk, snd_mk, θ_one, (E.norm _).1, add_zero]; rfl
  · rw [mul_snd, snd_mk, one_mul]; rfl

end Parts

theorem cocycle_one {z : Q → V} (hz : ∀ q r, z (q * r) = z q + E.θ q (z r)) : z 1 = 0 := by
  have := hz 1 1
  rw [mul_one, θ_one] at this
  have h2 : z 1 + z 1 = z 1 + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2

section PairHom

variable (E)

/-- The kernel `A × 1` is preserved by every automorphism. -/
abbrev KerChar : Prop := ∀ (σ : MulAut (ExtGroup E)) (u : V), (σ (mk E u 1)).snd = 1

variable {E} (hchar : KerChar E)
include hchar

theorem kerPart_mul (σ τ : MulAut (ExtGroup E)) (u : V) :
    kerPart (σ * τ).toMonoidHom (hchar _) u =
      kerPart σ.toMonoidHom (hchar σ) (kerPart τ.toMonoidHom (hchar τ) u) := by
  show (σ (τ (mk E u 1))).fst = (σ (mk E ((τ (mk E u 1)).fst) 1)).fst
  congr 2
  exact ExtGroup.ext rfl (hchar τ u)

theorem quotPart_mul (σ τ : MulAut (ExtGroup E)) (q : Q) :
    quotPart (σ * τ).toMonoidHom (hchar _) q =
      quotPart σ.toMonoidHom (hchar σ) (quotPart τ.toMonoidHom (hchar τ) q) := by
  have h : τ (mk E 0 q) = mk E (τ (mk E 0 q)).fst 1 * mk E 0 (τ (mk E 0 q)).snd := by
    rw [← mk_split, mk_fst_snd]
  show (σ (τ (mk E 0 q))).snd = (σ (mk E 0 ((τ (mk E 0 q)).snd))).snd
  conv_lhs => rw [h, map_mul, mul_snd, hchar σ, one_mul]

theorem kerPart_one (u : V) : kerPart (1 : MulAut (ExtGroup E)).toMonoidHom (hchar 1) u = u := rfl

theorem quotPart_one (q : Q) :
    quotPart (1 : MulAut (ExtGroup E)).toMonoidHom (hchar 1) q = q := rfl

/-- `σ ↦ (α_σ, β_σ)`, the pair induced on `A` and `Q` (`group:extension`). -/
noncomputable def pairHom : MulAut (ExtGroup E) →* Multiplicative (AddAut V) × MulAut Q where
  toFun σ :=
    (Multiplicative.ofAdd { kerPart σ.toMonoidHom (hchar σ) with
        invFun := kerPart σ⁻¹.toMonoidHom (hchar σ⁻¹)
        left_inv := fun u => by
          show kerPart _ _ (kerPart _ _ u) = u
          rw [← kerPart_mul hchar, inv_mul_cancel, kerPart_one hchar]
        right_inv := fun u => by
          show kerPart _ _ (kerPart _ _ u) = u
          rw [← kerPart_mul hchar, mul_inv_cancel, kerPart_one hchar] },
      { quotPart σ.toMonoidHom (hchar σ) with
        invFun := quotPart σ⁻¹.toMonoidHom (hchar σ⁻¹)
        left_inv := fun q => by
          show quotPart _ _ (quotPart _ _ q) = q
          rw [← quotPart_mul hchar, inv_mul_cancel, quotPart_one hchar]
        right_inv := fun q => by
          show quotPart _ _ (quotPart _ _ q) = q
          rw [← quotPart_mul hchar, mul_inv_cancel, quotPart_one hchar] })
  map_one' := Prod.ext (Multiplicative.toAdd.injective (AddEquiv.ext fun _ => rfl))
    (MulEquiv.ext fun _ => rfl)
  map_mul' σ τ := Prod.ext (Multiplicative.toAdd.injective
    (AddEquiv.ext fun u => kerPart_mul hchar σ τ u)) (MulEquiv.ext fun q => quotPart_mul hchar σ τ q)

theorem pairHom_fst_apply (σ : MulAut (ExtGroup E)) (u : V) :
    Multiplicative.toAdd (pairHom hchar σ).1 u = (σ (mk E u 1)).fst := rfl

theorem pairHom_snd_apply (σ : MulAut (ExtGroup E)) (q : Q) :
    (pairHom hchar σ).2 q = (σ (mk E 0 q)).snd := rfl

/-- **The kernel consists of shears** (`group:main`). -/
theorem mem_ker_pairHom (σ : MulAut (ExtGroup E)) :
    σ ∈ (pairHom hchar).ker ↔ ∃ (z : Q → V) (hz : ∀ q r, z (q * r) = z q + E.θ q (z r)),
      σ = shear E z hz := by
  constructor
  · intro h
    rw [MonoidHom.mem_ker, Prod.ext_iff] at h
    have h1 : ∀ u, kerPart σ.toMonoidHom (hchar σ) u = u := fun u =>
      congrArg (fun φ : Multiplicative (AddAut V) => Multiplicative.toAdd φ u) h.1
    have h2 : ∀ q, quotPart σ.toMonoidHom (hchar σ) q = q := fun q =>
      congrArg (fun φ : MulAut Q => φ q) h.2
    set z : Q → V := fun q => (σ (mk E 0 q)).fst
    have hform : ∀ x, σ x = extMap E E (AddEquiv.refl V) (MulEquiv.refl Q).toMonoidHom z x := by
      intro x
      refine (apply_eq_extMap σ.toMonoidHom (hchar σ) x).trans ?_
      simp only [extMap, h1, h2]
      rfl
    have hz : ∀ q r, z (q * r) = z q + E.θ q (z r) :=
      (shear_aut_iff (E := E) z).1 ⟨σ, funext hform⟩
    refine ⟨z, hz, MulEquiv.ext fun x => ?_⟩
    rw [hform, shear_apply]
    rfl
  · rintro ⟨z, hz, rfl⟩
    rw [MonoidHom.mem_ker]
    refine Prod.ext (Multiplicative.toAdd.injective (AddEquiv.ext fun u => ?_))
      (MulEquiv.ext fun q => ?_)
    · rw [pairHom_fst_apply, shear_apply]
      simp only [snd_mk, fst_mk, cocycle_one hz, add_zero]
      rfl
    · rw [pairHom_snd_apply, shear_apply]
      rfl

/-- **Lifts and shears generate** (`group:main`): if the pairs of the automorphisms in `S`
generate the image of `pairHom`, and `B` generates the 1-cocycles additively, then `S` and the
shears of `B` generate all automorphisms. -/
theorem closure_lifts_shears (S : Set (MulAut (ExtGroup E))) (B : Set (Q → V))
    (hB : ∀ b ∈ B, ∀ q r, b (q * r) = b q + E.θ q (b r))
    (hBgen : ∀ z : Q → V, (∀ q r, z (q * r) = z q + E.θ q (z r)) → z ∈ AddSubgroup.closure B)
    (hS : (pairHom hchar).range ≤ Subgroup.closure (pairHom hchar '' S)) :
    Subgroup.closure (S ∪ {σ | ∃ b, ∃ hb : b ∈ B, σ = shear E b (hB b hb)}) = ⊤ := by
  refine closure_eq_top_of_range_ker (pairHom hchar) _ ?_ ?_
  · refine hS.trans ?_
    rw [← MonoidHom.map_closure]
    exact Subgroup.map_mono (Subgroup.closure_mono Set.subset_union_left)
  · intro σ hσ
    obtain ⟨z, hz, rfl⟩ := (mem_ker_pairHom hchar σ).1 hσ
    exact Subgroup.closure_mono Set.subset_union_right
      (shear_mem_closure E B hB (hBgen z hz) hz)

end PairHom

end GroupIso.Layer
