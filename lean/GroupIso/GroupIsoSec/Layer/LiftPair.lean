import GroupIso.GroupIsoSec.Layer.LiftInst

/-!
# The lifting step: the compatible pair of an isomorphism

`group:extension`: an isomorphism of extensions preserving the kernel has the coordinate form
`F(u, q) = (α u + b(q), β q)` with `(α, β)` compatible and `b` a solution of
`group:lift-equation` (`compat_of_iso`, from `GroupIsoSec.exists_coords_of_hom` and
`GroupIsoSec.gq17_hom_iff`). For table groups `G ≅ H` with the coordinates of `Layer/LiftSem.lean`,
the isomorphism `G → H` in coordinates preserves the kernel `E × 1` (`isoQ_kernel`).

* `glOf α`: the matrix of an additive automorphism of `F_p^a`, as an element of `GL(a, p)`.
-/

namespace GroupIso.Layer

open CayleyTable GroupIsoSec GroupIsoSec.ExtGroup Matrix

/-! ### Isomorphisms of extensions -/

section Ext

variable {V Q : Type*} [AddCommGroup V] [Group Q] [Finite V] [Finite Q]

/-- **The coordinate form of an isomorphism of extensions preserving the kernel** (`group:extension`): `F(u, q) = (α u + b(q), β q)`, with `α`, `β` bijective, `(α, β)` compatible and `b` a
solution of `group:lift-equation`. -/
theorem compat_of_iso {E E' : ExtData V Q} (Φ : ExtGroup E ≃* ExtGroup E')
    (hA : ∀ u, (Φ (ExtGroup.mk E u 1)).snd = 1) :
    ∃ (α : V ≃+ V) (β : Q ≃* Q) (b : Q → V),
      (∀ x, Φ x = extMap E E' (α : V →+ V) β.toMonoidHom b x) ∧
      (∀ q u, α (E.θ q u) = E'.θ (β q) (α u)) ∧
      ∀ q r, b q + E'.θ (β q) (b r) - b (q * r) = α (E.f q r) - E'.f (β q) (β r) := by
  obtain ⟨α, β, b, hΦ⟩ := exists_coords_of_hom Φ.toMonoidHom hA
  replace hΦ : ∀ x, Φ x = extMap E E' α β b x := hΦ
  have hb1 : b 1 = 0 := by
    have h1 := congrArg ExtGroup.fst (hΦ 1)
    rw [map_one] at h1
    change (0 : V) = α 0 + b 1 at h1
    rw [map_zero, zero_add] at h1
    exact h1.symm
  have hαapp : ∀ u, α u = (Φ (ExtGroup.mk E u 1)).fst := fun u => by
    rw [hΦ]
    show α u = α u + b 1
    rw [hb1, add_zero]
  have hαinj : Function.Injective α := by
    intro u v huv
    rw [hαapp, hαapp] at huv
    have h1 := hA u
    have h2 := hA v
    have : Φ (ExtGroup.mk E u 1) = Φ (ExtGroup.mk E v 1) := ExtGroup.ext huv (h1.trans h2.symm)
    exact congrArg ExtGroup.fst (Φ.injective this)
  have hαsurj : Function.Surjective α := Finite.injective_iff_surjective.1 hαinj
  have hβker : ∀ q, β q = 1 → q = 1 := by
    intro q hq
    obtain ⟨u, hu⟩ := hαsurj (b q)
    have e : Φ (ExtGroup.mk E 0 q) = Φ (ExtGroup.mk E u 1) := by
      rw [hΦ, hΦ]
      ext
      · show α 0 + b q = α u + b 1
        rw [map_zero, zero_add, hb1, add_zero, hu]
      · show β q = β 1
        rw [hq, map_one]
    exact congrArg ExtGroup.snd (Φ.injective e)
  have hβinj : Function.Injective β := by
    intro q r hqr
    have := hβker (q * r⁻¹) (by rw [map_mul, map_inv, hqr, mul_inv_cancel])
    exact mul_inv_eq_one.1 this
  have hβbij : Function.Bijective β := ⟨hβinj, Finite.injective_iff_surjective.1 hβinj⟩
  let αe : V ≃+ V := AddEquiv.ofBijective α ⟨hαinj, hαsurj⟩
  let βe : Q ≃* Q := MulEquiv.ofBijective β hβbij
  have hhom := (gq17_hom_iff (E := E) (E' := E') α β b).1 (fun x y => by
    rw [← hΦ, ← hΦ, ← hΦ]; exact map_mul Φ x y)
  exact ⟨αe, βe, b, hΦ, hhom.1, hhom.2⟩

end Ext

/-! ### Invertible matrices -/

section GLmat

variable {p a : ℕ}

/-- The matrix of an additive automorphism of `F_p^a`, in `GL(a, p)`. -/
noncomputable def glOf (α : (Fin a → ZMod p) ≃+ (Fin a → ZMod p)) :
    GL (Fin a) (ZMod p) where
  val := thMat (α.toAddMonoidHom : AddMonoid.End (Fin a → ZMod p))
  inv := thMat (α.symm.toAddMonoidHom : AddMonoid.End (Fin a → ZMod p))
  val_inv := by
    let φ : AddMonoid.End (Fin a → ZMod p) := α.toAddMonoidHom
    let ψ : AddMonoid.End (Fin a → ZMod p) := α.symm.toAddMonoidHom
    have h := thMat_mul φ ψ
    have h1 : φ * ψ = 1 := by
      ext v : 1; exact α.apply_symm_apply v
    rw [h1, thMat_one] at h
    exact h.symm
  inv_val := by
    let φ : AddMonoid.End (Fin a → ZMod p) := α.toAddMonoidHom
    let ψ : AddMonoid.End (Fin a → ZMod p) := α.symm.toAddMonoidHom
    have h := thMat_mul ψ φ
    have h1 : ψ * φ = 1 := by
      ext v : 1; exact α.symm_apply_apply v
    rw [h1, thMat_one] at h
    exact h.symm

theorem glOf_mulVec (α : (Fin a → ZMod p) ≃+ (Fin a → ZMod p)) (v : Fin a → ZMod p) :
    ((glOf α : GL (Fin a) (ZMod p)) : Matrix (Fin a) (Fin a) (ZMod p)) *ᵥ v = α v :=
  thMat_mulVec _ v

end GLmat

/-! ### Tables -/

section Tables

variable {T : CayleyTable} [Group (TableGroup T)] [Group (TableGroup (desc T))]
  {qE : TableGroup (desc T) ≃* TableGroup T ⧸ eachar (TableGroup T)}
  (hmul : ∀ x y : TableGroup T, (x * y).1 = T.mulD x.1 y.1) (hq : QuotSpec qE)
  {p a : ℕ} (c : eachar (TableGroup T) ≃* Multiplicative (Fin a → ZMod p))

theorem eqvQ_snd (x : TableGroup T) :
    (eqvQ hmul hq c x).snd = qE.symm (QuotientGroup.mk x) := rfl

theorem eqvQ_snd_eq_one_iff (x : TableGroup T) :
    (eqvQ hmul hq c x).snd = 1 ↔ x ∈ eachar (TableGroup T) := by
  rw [eqvQ_snd, MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff]

theorem eqvQ_symm_mk_one (u : Fin a → ZMod p) :
    (eqvQ hmul hq c).symm (ExtGroup.mk _ u 1) =
      ((c.symm (Multiplicative.ofAdd u) : eachar (TableGroup T)) : TableGroup T) := by
  show (c.symm (Multiplicative.ofAdd u) : TableGroup T) * secF qE (qE 1) = _
  rw [map_one, secF_one hmul hq, mul_one]

end Tables

end GroupIso.Layer
