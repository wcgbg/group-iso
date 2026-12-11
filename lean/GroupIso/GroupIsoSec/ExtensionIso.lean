import Mathlib

/-!
# Extension coordinates and the extension-isomorphism criterion

`group:extension` (§9.2, "Characteristic kernels and extension coordinates"; equations
`group:product`, `group:module-pair`, `group:lift-equation`) and `group:main` (the kernel in the
proof of `group:main`). These are displayed equations, not numbered environments.

An extension of `A` by `Q` with action `θ` and normalised 2-cocycle `f` is the group `A × Q`
with `(u, q)(v, r) = (u + θ(q) v + f(q, r), q r)` (`ExtGroup`).

* `gq17_hom_iff` ([GQ17, Lemma 2.3] in these coordinates): `F(u, q) = (α u + b(q), β q)` is a
  homomorphism exactly when `α θ_G(q) = θ_H(β q) α` and
  `b(q) + θ_H(β q) b(r) - b(qr) = α f_G(q, r) - f_H(β q, β r)`.
* `gq17_iso_iff`: for bijective `α, β`, `F` is an isomorphism under the same conditions.
* `exists_coords_of_hom`: every homomorphism mapping `A × 1` into `A × 1` has this form.
* `lift_solvable_iff`: the lift equation is solvable exactly when `T_{α,β} f_G - f_H` is a
  coboundary, `(T f)(q₁, q₂) = α f(β⁻¹ q₁, β⁻¹ q₂)`.
* `shear_aut_iff` (`group:main`): `(u, q) ↦ (u + z(q), q)` is an automorphism exactly
  when `z` is a 1-cocycle.
-/

namespace GroupIso.GroupIsoSec

/-- An extension of `A` by `Q` in coordinates: an action `θ` and a normalised 2-cocycle `f`,
`f(q, r) + f(qr, s) = θ(q) f(r, s) + f(q, rs)`. -/
structure ExtData (A Q : Type*) [AddCommGroup A] [Group Q] where
  θ : Q →* AddMonoid.End A
  f : Q → Q → A
  cocycle : ∀ q r s, f q r + f (q * r) s = θ q (f r s) + f q (r * s)
  norm : ∀ q, f 1 q = 0 ∧ f q 1 = 0

variable {A Q : Type*} [AddCommGroup A] [Group Q]

/-- The extension group `A × Q` with the product of equation `group:product`. -/
def ExtGroup (_E : ExtData A Q) : Type _ := A × Q

namespace ExtGroup

variable {E : ExtData A Q}

/-- The element `(u, q)`. -/
def mk (E : ExtData A Q) (u : A) (q : Q) : ExtGroup E := (u, q)

/-- The `A`-coordinate. -/
def fst (x : ExtGroup E) : A := Prod.fst (α := A) (β := Q) x

/-- The `Q`-coordinate. -/
def snd (x : ExtGroup E) : Q := Prod.snd (α := A) (β := Q) x

@[simp] theorem fst_mk (u : A) (q : Q) : (mk E u q).fst = u := rfl
@[simp] theorem snd_mk (u : A) (q : Q) : (mk E u q).snd = q := rfl
@[simp] theorem mk_fst_snd (x : ExtGroup E) : mk E x.fst x.snd = x := rfl

@[ext] theorem ext {x y : ExtGroup E} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  Prod.ext (α := A) (β := Q) h1 h2

theorem θ_one (v : A) : E.θ 1 v = v := by rw [map_one]; rfl

theorem θ_mul (q r : Q) (v : A) : E.θ (q * r) v = E.θ q (E.θ r v) := by rw [map_mul]; rfl

instance : Group (ExtGroup E) where
  mul x y := mk E (x.fst + E.θ x.snd y.fst + E.f x.snd y.snd) (x.snd * y.snd)
  one := mk E 0 1
  inv x := mk E (-E.θ x.snd⁻¹ x.fst - E.f x.snd⁻¹ x.snd) x.snd⁻¹
  mul_assoc x y z := by
    ext
    · show x.fst + E.θ x.snd y.fst + E.f x.snd y.snd + E.θ (x.snd * y.snd) z.fst +
          E.f (x.snd * y.snd) z.snd =
        x.fst + E.θ x.snd (y.fst + E.θ y.snd z.fst + E.f y.snd z.snd) + E.f x.snd (y.snd * z.snd)
      rw [map_add, map_add, θ_mul]
      have := E.cocycle x.snd y.snd z.snd
      rw [← sub_eq_zero] at this ⊢
      rw [← this]; abel
    · exact mul_assoc x.snd y.snd z.snd
  one_mul x := by
    ext
    · show 0 + E.θ 1 x.fst + E.f 1 x.snd = x.fst
      rw [θ_one, (E.norm _).1]; abel
    · exact one_mul x.snd
  mul_one x := by
    ext
    · show x.fst + E.θ x.snd 0 + E.f x.snd 1 = x.fst
      rw [map_zero, (E.norm _).2]; abel
    · exact mul_one x.snd
  inv_mul_cancel x := by
    ext
    · show -E.θ x.snd⁻¹ x.fst - E.f x.snd⁻¹ x.snd + E.θ x.snd⁻¹ x.fst + E.f x.snd⁻¹ x.snd = 0
      abel
    · exact inv_mul_cancel x.snd

theorem mul_fst (x y : ExtGroup E) : (x * y).fst = x.fst + E.θ x.snd y.fst + E.f x.snd y.snd :=
  rfl

theorem mul_snd (x y : ExtGroup E) : (x * y).snd = x.snd * y.snd := rfl

theorem one_fst : (1 : ExtGroup E).fst = 0 := rfl

theorem one_snd : (1 : ExtGroup E).snd = 1 := rfl

theorem mk_mul_mk (u v : A) (q r : Q) :
    mk E u q * mk E v r = mk E (u + E.θ q v + E.f q r) (q * r) := rfl

end ExtGroup

open ExtGroup

variable {A' Q' : Type*} [AddCommGroup A'] [Group Q'] {E : ExtData A Q} {E' : ExtData A' Q'}

/-- The map `F(u, q) = (α u + b(q), β q)`. -/
def extMap (E : ExtData A Q) (E' : ExtData A' Q') (α : A →+ A') (β : Q →* Q') (b : Q → A') :
    ExtGroup E → ExtGroup E' := fun x => mk E' (α x.fst + b x.snd) (β x.snd)

theorem extMap_mul_fst (α : A →+ A') (β : Q →* Q') (b : Q → A') (x y : ExtGroup E) :
    (extMap E E' α β b (x * y)).fst =
      α x.fst + α (E.θ x.snd y.fst) + α (E.f x.snd y.snd) + b (x.snd * y.snd) := by
  simp [extMap, mul_fst, mul_snd, map_add]

theorem mul_extMap_fst (α : A →+ A') (β : Q →* Q') (b : Q → A') (x y : ExtGroup E) :
    (extMap E E' α β b x * extMap E E' α β b y).fst =
      α x.fst + b x.snd + E'.θ (β x.snd) (α y.fst) + E'.θ (β x.snd) (b y.snd) +
        E'.f (β x.snd) (β y.snd) := by
  simp only [extMap, mul_fst, fst_mk, snd_mk, map_add]
  abel

/-- **The extension-isomorphism criterion** [GQ17, Lemma 2.3] in the coordinates of
`group:extension`: `F(u, q) = (α u + b(q), β q)` is a homomorphism exactly when
`α θ_G(q) = θ_H(β q) α` (equation `group:module-pair`) and
`b(q) + θ_H(β q) b(r) - b(qr) = α f_G(q, r) - f_H(β q, β r)` (equation `group:lift-equation`). -/
theorem gq17_hom_iff (α : A →+ A') (β : Q →* Q') (b : Q → A') :
    (∀ x y, extMap E E' α β b (x * y) = extMap E E' α β b x * extMap E E' α β b y) ↔
      (∀ q u, α (E.θ q u) = E'.θ (β q) (α u)) ∧
      ∀ q r, b q + E'.θ (β q) (b r) - b (q * r) = α (E.f q r) - E'.f (β q) (β r) := by
  constructor
  · intro H
    have E1 : ∀ v q r, α (E.θ q v) + α (E.f q r) + b (q * r) =
        b q + E'.θ (β q) (α v) + E'.θ (β q) (b r) + E'.f (β q) (β r) := by
      intro v q r
      have := congrArg ExtGroup.fst (H (mk E 0 q) (mk E v r))
      rw [extMap_mul_fst, mul_extMap_fst] at this
      simp only [fst_mk, snd_mk, map_zero, zero_add] at this
      rw [this]
    refine ⟨fun q v => ?_, fun q r => ?_⟩
    · calc α (E.θ q v)
          = (α (E.θ q v) + α (E.f q 1) + b (q * 1)) -
              (α (E.θ q 0) + α (E.f q 1) + b (q * 1)) := by simp
        _ = (b q + E'.θ (β q) (α v) + E'.θ (β q) (b 1) + E'.f (β q) (β 1)) -
              (b q + E'.θ (β q) (α 0) + E'.θ (β q) (b 1) + E'.f (β q) (β 1)) := by
            rw [E1 v q 1, E1 0 q 1]
        _ = E'.θ (β q) (α v) := by rw [map_zero, map_zero]; abel
    · have h0 := E1 0 q r
      rw [map_zero, map_zero, map_zero, zero_add, add_zero] at h0
      rw [sub_eq_sub_iff_add_eq_add, ← h0]
  · rintro ⟨h1, h2⟩ x y
    ext
    · rw [extMap_mul_fst, mul_extMap_fst, h1]
      have hb : b (x.snd * y.snd) = b x.snd + E'.θ (β x.snd) (b y.snd) -
          (α (E.f x.snd y.snd) - E'.f (β x.snd) (β y.snd)) := by
        rw [← h2]; abel
      rw [hb]; abel
    · show β (x.snd * y.snd) = β x.snd * β y.snd
      exact map_mul _ _ _

/-- **[GQ17, Lemma 2.3]**, isomorphism form: for `α ∈ Iso(A, A')`, `β ∈ Iso(Q, Q')`, the map `F`
is a group isomorphism exactly when equations `group:module-pair` and `group:lift-equation`
hold. -/
theorem gq17_iso_iff (α : A ≃+ A') (β : Q ≃* Q') (b : Q → A') :
    (∃ e : ExtGroup E ≃* ExtGroup E', ⇑e = extMap E E' α β.toMonoidHom b) ↔
      (∀ q u, α (E.θ q u) = E'.θ (β q) (α u)) ∧
      ∀ q r, b q + E'.θ (β q) (b r) - b (q * r) = α (E.f q r) - E'.f (β q) (β r) := by
  have key := gq17_hom_iff (E := E) (E' := E') (α : A →+ A') β.toMonoidHom b
  refine Iff.trans ?_ key
  constructor
  · rintro ⟨e, he⟩ x y
    rw [← he]; exact map_mul e x y
  · intro H
    have hbij : Function.Bijective (extMap E E' (α : A →+ A') β.toMonoidHom b) := by
      constructor
      · intro x y hxy
        have hs : x.snd = y.snd := β.injective (congrArg ExtGroup.snd hxy)
        have h1 := congrArg ExtGroup.fst hxy
        simp only [extMap, fst_mk] at h1
        rw [hs, add_left_inj] at h1
        exact ExtGroup.ext (α.injective h1) hs
      · intro y
        refine ⟨mk E (α.symm (y.fst - b (β.symm y.snd))) (β.symm y.snd), ?_⟩
        ext <;> simp [extMap]
    exact ⟨MulEquiv.ofBijective (MonoidHom.mk' _ H) hbij, rfl⟩

/-- Every homomorphism of extensions mapping `A × 1` into `A × 1` has the coordinate form
`F(u, q) = (α u + b(q), β q)` (the converse half of [GQ17, Lemma 2.3]). -/
theorem exists_coords_of_hom (Φ : ExtGroup E →* ExtGroup E')
    (hA : ∀ u, (Φ (mk E u 1)).snd = 1) :
    ∃ (α : A →+ A') (β : Q →* Q') (b : Q → A'), ∀ x, Φ x = extMap E E' α β b x := by
  have hmk1 : ∀ u v : A, mk E (u + v) 1 = mk E u 1 * mk E v 1 := fun u v => by
    rw [mk_mul_mk, θ_one, (E.norm 1).1, add_zero, mul_one]
  have hfst : ∀ u v : A, (Φ (mk E (u + v) 1)).fst = (Φ (mk E u 1)).fst + (Φ (mk E v 1)).fst :=
    fun u v => by
      rw [hmk1, map_mul, mul_fst]
      simp only [hA, θ_one, (E'.norm 1).1, add_zero]
  let α : A →+ A' :=
    { toFun := fun u => (Φ (mk E u 1)).fst
      map_zero' := by show (Φ 1).fst = 0; rw [map_one]; rfl
      map_add' := hfst }
  have hsplit : ∀ q r : Q, mk E 0 q * mk E 0 r = mk E (E.f q r) 1 * mk E 0 (q * r) :=
    fun q r => by
      rw [mk_mul_mk, mk_mul_mk, map_zero, θ_one, (E.norm _).1, one_mul]
      simp
  let β : Q →* Q' :=
    { toFun := fun q => (Φ (mk E 0 q)).snd
      map_one' := by show (Φ 1).snd = 1; rw [map_one]; rfl
      map_mul' := fun q r => by
        show (Φ (mk E 0 (q * r))).snd = (Φ (mk E 0 q)).snd * (Φ (mk E 0 r)).snd
        rw [← mul_snd, ← map_mul, hsplit, map_mul, mul_snd, hA, one_mul] }
  refine ⟨α, β, fun q => (Φ (mk E 0 q)).fst, fun x => ?_⟩
  have hx : x = mk E x.fst 1 * mk E 0 x.snd := by
    rw [mk_mul_mk, map_zero, (E.norm _).1, one_mul]; simp
  have hΦ : Φ x = Φ (mk E x.fst 1) * Φ (mk E 0 x.snd) := by rw [← map_mul, ← hx]
  rw [hΦ]
  ext
  · rw [mul_fst, hA, θ_one, (E'.norm _).1, add_zero]
    simp [extMap, α]
  · rw [mul_snd, hA, one_mul]
    simp [extMap, β]

/-- The lift equation `group:lift-equation` is solvable exactly when `T_{α,β} f_G - f_H` is a
coboundary (`group:extension`): `(T f)(q₁, q₂) = α f(β⁻¹ q₁, β⁻¹ q₂)`. -/
theorem lift_solvable_iff (α : A →+ A') (β : Q ≃* Q') :
    (∃ b : Q → A', ∀ q r, b q + E'.θ (β q) (b r) - b (q * r) = α (E.f q r) - E'.f (β q) (β r)) ↔
      ∃ c : Q' → A', ∀ x y : Q',
        α (E.f (β.symm x) (β.symm y)) - E'.f x y = E'.θ x (c y) - c (x * y) + c x := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun x => b (β.symm x), fun x y => ?_⟩
    have := hb (β.symm x) (β.symm y)
    simp only [MulEquiv.apply_symm_apply, ← map_mul] at this
    rw [← this]; abel
  · rintro ⟨c, hc⟩
    refine ⟨fun q => c (β q), fun q r => ?_⟩
    have := hc (β q) (β r)
    simp only [MulEquiv.symm_apply_apply] at this
    simp only [map_mul]
    rw [this]; abel

/-- **The kernel on `A, Q`** (`group:main`): `(u, q) ↦ (u + z(q), q)` is an automorphism
of the extension exactly when `z` is a 1-cocycle, `z(qr) = z(q) + θ(q) z(r)`. -/
theorem shear_aut_iff (z : Q → A) :
    (∃ e : ExtGroup E ≃* ExtGroup E,
        ⇑e = extMap E E (AddEquiv.refl A) (MulEquiv.refl Q).toMonoidHom z) ↔
      ∀ q r, z (q * r) = z q + E.θ q (z r) := by
  rw [gq17_iso_iff]
  simp only [AddEquiv.refl_apply, MulEquiv.refl_apply, implies_true, sub_self, true_and]
  constructor
  · intro h q r
    have := h q r
    rw [sub_eq_zero] at this
    exact this.symm
  · intro h q r
    rw [h, sub_self]

end GroupIso.GroupIsoSec
