import GroupIso.W4DMisc.AffOps

/-!
# Lemmas on `M⁺ ⋊ G` for `transport:local-size`

For `ρ : G → Mat(n, F_p)` and the semidirect product `M⁺ ⋊ G`, `M = F_p^n` (written
multiplicatively, as in `Deg2/LocalOpsDefs.lean`):

* `inlSub H`: the translations in a subgroup `H`, `{v : inl v ∈ H}`, an `F_p`-subspace.
* `conj_inl`: `s · inl(v) · s⁻¹ = inl(ρ(π s) v)`.
* `eq_inl_of_right`: an element with trivial image in `G` is a translation.
* `transSub W`: the translations by a subspace `W`, a subgroup; it is normalized by every element
  whose image preserves `W`.
* `card_eq_mul`: `|H| = |π(H)| · |H ∩ M|`.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 Matrix

variable {p n : ℕ} [Fact p.Prime] {G : Type*} [Group G] {ρ : G →* Matrix (Fin n) (Fin n) (ZMod p)}

local notation "SDG" => Multiplicative (Fin n → ZMod p) ⋊[matAut ρ] G

/-- The translations in a subgroup, as a subspace. -/
def inlSub (H : Subgroup SDG) : Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := {v | SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ H}
  add_mem' {a b} ha hb := by
    show SemidirectProduct.inl (Multiplicative.ofAdd (a + b)) ∈ H
    rw [ofAdd_add, map_mul]
    exact H.mul_mem ha hb
  zero_mem' := by
    show SemidirectProduct.inl (Multiplicative.ofAdd 0) ∈ H
    rw [ofAdd_zero, map_one]
    exact H.one_mem
  smul_mem' c v hv := by
    show SemidirectProduct.inl (Multiplicative.ofAdd (c • v)) ∈ H
    have : c • v = c.val • v := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    rw [this, ofAdd_nsmul, map_pow]
    exact H.pow_mem hv _

theorem mem_inlSub {H : Subgroup SDG} {v : Fin n → ZMod p} :
    v ∈ inlSub H ↔ SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ H := Iff.rfl

theorem conj_inl (s : SDG) (v : Fin n → ZMod p) :
    s * SemidirectProduct.inl (Multiplicative.ofAdd v) * s⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd ((ρ s.right).mulVec v)) := by
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    rw [toAdd_mul_left, toAdd_mul_left, toAdd_inv_left]
    simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one,
      SemidirectProduct.left_inl, toAdd_ofAdd]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one,
      Matrix.one_mulVec]
    abel
  · simp

theorem eq_inl_of_right {x : SDG} (h : x.right = 1) :
    x = SemidirectProduct.inl (Multiplicative.ofAdd (Multiplicative.toAdd x.left)) :=
  SemidirectProduct.ext (by simp) (by simp [h])

theorem toAdd_mul_inv_left {x y : SDG} (h : x.right = y.right) :
    Multiplicative.toAdd (x * y⁻¹).left = Multiplicative.toAdd x.left - Multiplicative.toAdd y.left := by
  rw [toAdd_mul_left, toAdd_inv_left, h, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← map_mul,
    mul_inv_cancel, map_one, Matrix.one_mulVec, sub_eq_add_neg]

theorem mul_inv_right {x y : SDG} (h : x.right = y.right) : (x * y⁻¹).right = 1 := by
  simp [h]

/-- The translations by a subspace. -/
def transSub (W : Submodule (ZMod p) (Fin n → ZMod p)) : Subgroup SDG where
  carrier := {x | x.right = 1 ∧ Multiplicative.toAdd x.left ∈ W}
  mul_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    rw [toAdd_mul_left, ha.1, map_one, Matrix.one_mulVec]
    exact W.add_mem ha.2 hb.2
  one_mem' := ⟨rfl, by simp⟩
  inv_mem' {a} ha := by
    refine ⟨by simp [ha.1], ?_⟩
    rw [toAdd_inv_left, ha.1, inv_one, map_one, Matrix.one_mulVec]
    exact W.neg_mem ha.2

theorem mem_transSub {W : Submodule (ZMod p) (Fin n → ZMod p)} {x : SDG} :
    x ∈ transSub W ↔ x.right = 1 ∧ Multiplicative.toAdd x.left ∈ W := Iff.rfl

theorem conj_mem_transSub {W : Submodule (ZMod p) (Fin n → ZMod p)} {s : SDG}
    (hs : ∀ w ∈ W, (ρ s.right).mulVec w ∈ W) {k : SDG} (hk : k ∈ transSub W) :
    s * k * s⁻¹ ∈ transSub W := by
  rw [eq_inl_of_right hk.1, conj_inl]
  exact ⟨by simp, by simpa using hs _ hk.2⟩

/-- The subgroup of `G` preserving `W` contains the closure of elements preserving `W` together
with their inverses. -/
theorem preserves_closure {W : Submodule (ZMod p) (Fin n → ZMod p)} {X : Set G}
    (hX : ∀ g ∈ X, ∀ w ∈ W, (ρ g).mulVec w ∈ W) (hXinv : ∀ g ∈ X, ∀ w ∈ W, (ρ g⁻¹).mulVec w ∈ W) :
    ∀ g ∈ Subgroup.closure X, ∀ w ∈ W, (ρ g).mulVec w ∈ W := by
  intro g hg
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => exact hX x hx
  | inv_mem x hx => exact hXinv x hx
  | one => intro w hw; simpa using hw
  | mul a b _ _ iha ihb =>
    intro w hw
    rw [map_mul, ← Matrix.mulVec_mulVec]
    exact iha _ (ihb w hw)

/-! ### Orders -/

instance instFiniteSD [Finite G] : Finite SDG := by
  have : Finite (Multiplicative (Fin n → ZMod p)) :=
    inferInstanceAs (Finite (Fin n → ZMod p))
  exact Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- `|H| = |π(H)| · |H ∩ M|`. -/
theorem card_eq_mul (H : Subgroup SDG) :
    Nat.card H = Nat.card (H.map SemidirectProduct.rightHom) * Nat.card (inlSub H) := by
  let φ : H →* G := SemidirectProduct.rightHom.comp H.subtype
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have h2 : Nat.card (H ⧸ φ.ker) = Nat.card (H.map SemidirectProduct.rightHom) := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
    congr 1
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have h3 : Nat.card φ.ker = Nat.card (inlSub H) := by
    refine Nat.card_congr ⟨fun k => ⟨Multiplicative.toAdd k.1.1.left, ?_⟩,
      fun v => ⟨⟨_, v.2⟩, ?_⟩, fun k => ?_, fun v => ?_⟩
    · have hk : k.1.1.right = 1 := k.2
      show _ ∈ H
      have := eq_inl_of_right hk
      rw [← this]
      exact k.1.2
    · show SemidirectProduct.rightHom _ = 1
      simp
    · have hk : k.1.1.right = 1 := k.2
      apply Subtype.ext; apply Subtype.ext
      exact (eq_inl_of_right hk).symm
    · rfl
  rw [h1, h2, h3]

end GroupIso.W4DMisc
