import GroupIso.Prelim.ModuleExtension
import Mathlib

/-!
# Module action compatibility: lifting the triples

`group:lifting-the-triples` ("Lifting the triples", in the proof of `group:module-transport`). These are
not numbered environments.

Choosing linear sections identifies `M = U ⊕ V` and `M' = U' ⊕ V'` as vector spaces, with
`U` the socle of `M` and `V = M/U` (any invariant `U` works here). The action is block upper
triangular, `θ(q) = [[a_q, d_q], [0, b_q]]`, written `θ(q) = [[θ_U(q), c(q)], [0, θ_V(q)]]`; this is
a representation exactly when `c(qr) = θ_U(q) c(r) + c(q) θ_V(r)` (`BlockRep`). The cocycle is
`z(q) = c(q) θ_V(q)⁻¹ ∈ X = Hom(V, U)`, with `q · t = θ_U(q) t θ_V(q)⁻¹` (`GroupIso.homAct`).

The paper writes the condition on a triple `h = (u, v, g)` with target cocycle `z'` as
`h z - z' = δ(t v⁻¹)`, `(h z)(q) = u z(β_g⁻¹ q) v⁻¹`. Here it is pulled back to the source:
`z(q) - u⁻¹ z'(β_g q) v = q · b - b` with `b = u⁻¹ t`, which is the same equation after the
substitution `q ↦ β_g q` and composition with `u⁻¹` and `v`.

* `BlockRep.z_mul`, `BlockRep.z_shift`: `z` is a cocycle, and changing the section by `t`
  changes `z` by the coboundary of `t`;
* `pullback_cocycle`, `pullback_coboundary`: `z'_0(q) = u₀⁻¹ z'(β q) v₀` is a source cocycle;
  this also gives the action of the diagonal group on `H^1(Q, X)`;
* `blk_eq_of_preserves`, `blk_bijective`: a map lifting a diagonal triple is block upper
  triangular, and invertible;
* `lift_iff_pointwise`, `blockLift_iff_cocycleLift`: the remaining block of the compatibility
  condition `group:module-condition` is the cocycle equation;
* `liftable_triples_transport`: the liftable triples in `h₀Δ` are `h₀ Trans_Δ([z], [z'₀])`;
* `liftable_triples_kernel`: the kernel of the map to triples consists of the shears by
  `Hom_Q(V, U)`, i.e. the exact sequence `1 → Hom_Q(V, U) → K_θ → K → 1`.
-/

namespace GroupIso.GroupIsoSec

open LinearMap

variable {k : Type*} [Field k] {Q : Type*} [Group Q]
variable {U V U' V' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V']

/-- The block map `[[a, t], [0, d]] : U × V → U' × V'`. -/
def blk (a : U →ₗ[k] U') (t : V →ₗ[k] U') (d : V →ₗ[k] V') : U × V →ₗ[k] U' × V' :=
  LinearMap.prod (a ∘ₗ LinearMap.fst k U V + t ∘ₗ LinearMap.snd k U V) (d ∘ₗ LinearMap.snd k U V)

@[simp] theorem blk_apply (a : U →ₗ[k] U') (t : V →ₗ[k] U') (d : V →ₗ[k] V') (x : U × V) :
    blk a t d x = (a x.1 + t x.2, d x.2) := rfl

/-- A block upper-triangular representation on `U × V`. -/
structure BlockRep (k Q U V : Type*) [Field k] [Group Q] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] where
  θU : Representation k Q U
  θV : Representation k Q V
  c : Q → V →ₗ[k] U
  hc : ∀ q r, c (q * r) = θU q ∘ₗ c r + c q ∘ₗ θV r

namespace BlockRep

variable (B : BlockRep k Q U V)

/-- The action `θ(q) = [[θ_U(q), c(q)], [0, θ_V(q)]]`. -/
def θ (q : Q) : U × V →ₗ[k] U × V := blk (B.θU q) (B.c q) (B.θV q)

theorem c_one : B.c 1 = 0 := by
  have := B.hc 1 1
  simp only [mul_one, map_one] at this
  have h : B.c 1 + B.c 1 = B.c 1 + 0 := by
    rw [add_zero]; conv_rhs => rw [this]
    rfl
  exact add_left_cancel h

theorem θ_mul (q r : Q) : B.θ (q * r) = B.θ q ∘ₗ B.θ r := by
  ext x <;> simp [θ, B.hc, map_mul, mul_apply_eq_comp]

theorem θ_one : B.θ 1 = LinearMap.id := by
  ext x <;> simp [θ, B.c_one]

/-- The cocycle `z(q) = c(q) θ_V(q)⁻¹` (`group:lifting-the-triples`). -/
def z (q : Q) : V →ₗ[k] U := B.c q ∘ₗ B.θV q⁻¹

theorem θV_inv_apply (q : Q) (v : V) : B.θV q (B.θV q⁻¹ v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

theorem θV_inv_apply' (q : Q) (v : V) : B.θV q⁻¹ (B.θV q v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- **`z` is a cocycle** for the action `q · b = θ_U(q) b θ_V(q)⁻¹` on `Hom(V, U)`. -/
theorem z_mul (q r : Q) : B.z (q * r) = B.z q + homAct B.θU B.θV q (B.z r) := by
  ext v
  simp only [z, homAct, LinearMap.comp_apply, LinearMap.add_apply, B.hc, mul_inv_rev,
    map_mul, mul_apply_eq_comp, θV_inv_apply]
  abel

/-- Changing the section by `t : V → U` conjugates `θ` by the shear `[[1, t], [0, 1]]`; the new
upper-right block is `c(q) + θ_U(q) t - t θ_V(q)`. -/
def shift (t : V →ₗ[k] U) : BlockRep k Q U V where
  θU := B.θU
  θV := B.θV
  c q := B.c q + B.θU q ∘ₗ t - t ∘ₗ B.θV q
  hc q r := by
    ext v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, B.hc, map_mul,
      mul_apply_eq_comp, map_add, map_sub]
    abel

theorem shift_θ (t : V →ₗ[k] U) (q : Q) :
    (B.shift t).θ q = blk LinearMap.id (-t) LinearMap.id ∘ₗ B.θ q ∘ₗ blk LinearMap.id t LinearMap.id := by
  ext x <;> simp [shift, θ, map_add]
  abel

/-- **Independence of the section** (`group:lifting-the-triples`): changing the section by
`t` changes `z` by the coboundary `q · t - t`. -/
theorem z_shift (t : V →ₗ[k] U) (q : Q) :
    (B.shift t).z q = B.z q + (homAct B.θU B.θV q t - t) := by
  ext v
  simp only [z, shift, homAct, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    θV_inv_apply]
  abel

end BlockRep

/-! ## Pulling back cocycles along diagonal triples -/

section Pullback

variable (B : BlockRep k Q U V) (B' : BlockRep k Q U' V')

/-- A diagonal triple `(u, v, σ)`: `u θ_U(q) = θ'_U(σ q) u` and `v θ_V(q) = θ'_V(σ q) v`. -/
def IsDiag (u : U ≃ₗ[k] U') (v : V ≃ₗ[k] V') (σ : Q ≃* Q) : Prop :=
  (∀ q, (u : U →ₗ[k] U') ∘ₗ B.θU q = B'.θU (σ q) ∘ₗ u) ∧
    ∀ q, (v : V →ₗ[k] V') ∘ₗ B.θV q = B'.θV (σ q) ∘ₗ v

/-- `z'_0(q) = u⁻¹ z'(σ q) v`. -/
def pullZ (u : U ≃ₗ[k] U') (v : V ≃ₗ[k] V') (σ : Q ≃* Q) (q : Q) : V →ₗ[k] U :=
  (u.symm : U' →ₗ[k] U) ∘ₗ B'.z (σ q) ∘ₗ (v : V →ₗ[k] V')

variable {B B'}

theorem IsDiag.u_symm {u : U ≃ₗ[k] U'} {v : V ≃ₗ[k] V'} {σ : Q ≃* Q} (h : IsDiag B B' u v σ)
    (q : Q) (x : U') : u.symm (B'.θU (σ q) x) = B.θU q (u.symm x) := by
  apply u.injective
  rw [LinearEquiv.apply_symm_apply]
  have := congrArg (fun f => f (u.symm x)) (h.1 q)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
  exact this.symm

theorem IsDiag.u_apply {u : U ≃ₗ[k] U'} {v : V ≃ₗ[k] V'} {σ : Q ≃* Q} (h : IsDiag B B' u v σ)
    (q : Q) (x : U) : u (B.θU q x) = B'.θU (σ q) (u x) :=
  congrArg (fun f => f x) (h.1 q)

theorem IsDiag.v_apply {u : U ≃ₗ[k] U'} {v : V ≃ₗ[k] V'} {σ : Q ≃* Q} (h : IsDiag B B' u v σ)
    (q : Q) (w : V) : v (B.θV q w) = B'.θV (σ q) (v w) :=
  congrArg (fun f => f w) (h.2 q)

theorem IsDiag.v_inv {u : U ≃ₗ[k] U'} {v : V ≃ₗ[k] V'} {σ : Q ≃* Q} (h : IsDiag B B' u v σ)
    (q : Q) (w : V) : B'.θV (σ q)⁻¹ (v w) = v (B.θV q⁻¹ w) := by
  have := congrArg (fun f => f (B.θV q⁻¹ w)) (h.2 q)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, B.θV_inv_apply] at this
  rw [this, B'.θV_inv_apply']

/-- **The pullback `z'_0` is a cocycle for the source action** (`group:lifting-the-triples`). -/
theorem pullback_cocycle {u : U ≃ₗ[k] U'} {v : V ≃ₗ[k] V'} {σ : Q ≃* Q} (h : IsDiag B B' u v σ)
    (q r : Q) :
    pullZ B' u v σ (q * r) = pullZ B' u v σ q + homAct B.θU B.θV q (pullZ B' u v σ r) := by
  ext w
  simp only [pullZ, map_mul, B'.z_mul, homAct, LinearMap.comp_apply, LinearMap.add_apply,
    LinearEquiv.coe_coe, map_add, h.v_inv, h.u_symm]

/-- Pullbacks of coboundaries are coboundaries; with `pullback_cocycle` this gives the action of
the diagonal group on `H^1(Q, X)`. -/
theorem pullback_coboundary {u : U ≃ₗ[k] U'} {v : V ≃ₗ[k] V'} {σ : Q ≃* Q}
    (h : IsDiag B B' u v σ) (b : V' →ₗ[k] U') (q : Q) :
    (u.symm : U' →ₗ[k] U) ∘ₗ (homAct B'.θU B'.θV (σ q) b - b) ∘ₗ (v : V →ₗ[k] V') =
      homAct B.θU B.θV q ((u.symm : U' →ₗ[k] U) ∘ₗ b ∘ₗ (v : V →ₗ[k] V')) -
        (u.symm : U' →ₗ[k] U) ∘ₗ b ∘ₗ (v : V →ₗ[k] V') := by
  ext w
  simp only [homAct, LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe, map_sub,
    h.u_symm]
  rw [h.v_inv]

end Pullback

/-! ## Lifting a diagonal triple -/

section Lift

variable {B : BlockRep k Q U V} {B' : BlockRep k Q U' V'}

/-- **A map lifting a diagonal triple is block upper triangular** (`group:lifting-the-triples`):
if `α` maps `U × 0` by `u` and induces `v` on the quotients, then `α = [[u, t], [0, v]]`. -/
theorem blk_eq_of_preserves (α : U × V →ₗ[k] U' × V') (u : U →ₗ[k] U') (v : V →ₗ[k] V')
    (hU : ∀ x, α (x, 0) = (u x, 0)) (hV : ∀ w, (α (0, w)).2 = v w) :
    α = blk u ((LinearMap.fst k U' V') ∘ₗ α ∘ₗ LinearMap.inr k U V) v := by
  apply LinearMap.ext
  rintro ⟨x, w⟩
  have hsplit : α (x, w) = α (x, 0) + α (0, w) := by rw [← map_add]; simp
  refine Prod.ext ?_ ?_
  · simp [hsplit, hU]
  · simp [hsplit, hU, hV]

/-- The block map is invertible when its diagonal blocks are. -/
theorem blk_bijective (u : U ≃ₗ[k] U') (t : V →ₗ[k] U') (v : V ≃ₗ[k] V') :
    Function.Bijective (blk (u : U →ₗ[k] U') t (v : V →ₗ[k] V')) := by
  constructor
  · rintro ⟨x, w⟩ ⟨x', w'⟩ h
    simp only [blk_apply, Prod.mk.injEq] at h
    have hw : w = w' := v.injective h.2
    subst hw
    simp only [add_left_inj] at h
    rw [u.injective h.1]
  · rintro ⟨y, y'⟩
    refine ⟨(u.symm (y - t (v.symm y')), v.symm y'), ?_⟩
    simp

/-- The compatibility `α θ(q) = θ'(σ q) α` of a block map `α = [[u, t], [0, v]]` over a diagonal
triple is the off-diagonal equation, pointwise. -/
theorem lift_iff_pointwise {u : U ≃ₗ[k] U'} {v : V ≃ₗ[k] V'} {σ : Q ≃* Q}
    (h : IsDiag B B' u v σ) (t : V →ₗ[k] U') :
    (∀ q, blk (u : U →ₗ[k] U') t v ∘ₗ B.θ q = B'.θ (σ q) ∘ₗ blk (u : U →ₗ[k] U') t v) ↔
      ∀ q w, u (B.c q w) + t (B.θV q w) = B'.θU (σ q) (t w) + B'.c (σ q) (v w) := by
  have hu : ∀ q x, u (B.θU q x) = B'.θU (σ q) (u x) := fun q x =>
    congrArg (fun f => f x) (h.1 q)
  have hv : ∀ q w, v (B.θV q w) = B'.θV (σ q) (v w) := fun q w =>
    congrArg (fun f => f w) (h.2 q)
  constructor
  · intro H q w
    have := congrArg (fun f => (f (0, w)).1) (H q)
    simp only [BlockRep.θ, LinearMap.comp_apply, blk_apply, map_zero, zero_add] at this
    exact this
  · intro H q
    apply LinearMap.ext
    rintro ⟨x, w⟩
    refine Prod.ext ?_ ?_
    · simp only [BlockRep.θ, LinearMap.comp_apply, blk_apply, map_add, LinearEquiv.coe_coe,
        hu, add_assoc]
      rw [H q w]
    · simp [BlockRep.θ, hv]

/-- **The remaining block of `group:module-condition` is the cocycle equation** (`group:lifting-the-triples`): for a diagonal
triple `(u, v, σ)` and `t : V → U'`, with `b = u⁻¹ t`,
`u c(q) + t θ_V(q) = θ'_U(σ q) t + c'(σ q) v` for all `q` exactly when
`z(q) - u⁻¹ z'(σ q) v = q · b - b` for all `q`. -/
theorem blockLift_iff_cocycleLift {u : U ≃ₗ[k] U'} {v : V ≃ₗ[k] V'} {σ : Q ≃* Q}
    (h : IsDiag B B' u v σ) (t : V →ₗ[k] U') :
    (∀ q w, u (B.c q w) + t (B.θV q w) = B'.θU (σ q) (t w) + B'.c (σ q) (v w)) ↔
      ∀ q, B.z q - pullZ B' u v σ q =
        homAct B.θU B.θV q ((u.symm : U' →ₗ[k] U) ∘ₗ t) - (u.symm : U' →ₗ[k] U) ∘ₗ t := by
  have hvz : ∀ q w, B'.z (σ q) (v (B.θV q w)) = B'.c (σ q) (v w) := fun q w => by
    have := congrArg (fun f => f w) (h.2 q)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    simp only [BlockRep.z, LinearMap.comp_apply, this, B'.θV_inv_apply']
  constructor
  · intro H q
    ext w'
    obtain ⟨w, rfl⟩ : ∃ w, B.θV q w = w' := ⟨B.θV q⁻¹ w', B.θV_inv_apply q w'⟩
    apply u.injective
    have hz := hvz q w
    have hu := h.u_apply q (u.symm (t w))
    simp only [LinearMap.sub_apply, BlockRep.z, pullZ, homAct, LinearMap.comp_apply,
      LinearEquiv.coe_coe, map_sub, LinearEquiv.apply_symm_apply, B.θV_inv_apply'] at hz hu ⊢
    rw [hz, hu]
    have := H q w
    rw [← sub_eq_zero] at this ⊢
    rw [← this]; abel
  · intro H q w
    have := congrArg (fun f => u (f (B.θV q w))) (H q)
    have hz := hvz q w
    have hu := h.u_apply q (u.symm (t w))
    simp only [LinearMap.sub_apply, BlockRep.z, pullZ, homAct, LinearMap.comp_apply,
      LinearEquiv.coe_coe, map_sub, LinearEquiv.apply_symm_apply, B.θV_inv_apply'] at this hz hu
    rw [hz, hu] at this
    rw [← sub_eq_zero] at this ⊢
    rw [← this]; abel

end Lift

/-! ## The extension-class test and the complete lift -/

section Main

variable {B : BlockRep k Q U V} {B' : BlockRep k Q U' V'}

theorem IsDiag.trans {u : U ≃ₗ[k] U} {v : V ≃ₗ[k] V} {σ : Q ≃* Q} (hk : IsDiag B B u v σ)
    {u₀ : U ≃ₗ[k] U'} {v₀ : V ≃ₗ[k] V'} {σ₀ : Q ≃* Q} (h₀ : IsDiag B B' u₀ v₀ σ₀) :
    IsDiag B B' (u.trans u₀) (v.trans v₀) (σ.trans σ₀) := by
  constructor
  · intro q; ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      MulEquiv.trans_apply, hk.u_apply, h₀.u_apply]
  · intro q; ext w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      MulEquiv.trans_apply, hk.v_apply, h₀.v_apply]

/-- A compatible block map has compatible diagonal blocks. -/
theorem isDiag_of_lift {u : U ≃ₗ[k] U'} {v : V ≃ₗ[k] V'} {σ : Q ≃* Q} (t : V →ₗ[k] U')
    (H : ∀ q, blk (u : U →ₗ[k] U') t (v : V →ₗ[k] V') ∘ₗ B.θ q =
      B'.θ (σ q) ∘ₗ blk (u : U →ₗ[k] U') t (v : V →ₗ[k] V')) :
    IsDiag B B' u v σ := by
  constructor
  · intro q; ext x
    have := congrArg (fun f => (f (x, 0)).1) (H q)
    simpa [BlockRep.θ] using this
  · intro q; ext w
    have := congrArg (fun f => (f (0, w)).2) (H q)
    simpa [BlockRep.θ] using this

/-- **The liftable triples** (`group:lifting-the-triples`, in the proof of `group:module-transport`). In
block coordinates:

1. `z` is a 1-cocycle, and changing the section by `t` changes `z` by a coboundary;
2. for a diagonal witness `h₀ = (u₀, v₀, β_{g₀})`, `z'₀(q) = u₀⁻¹ z'(β_{g₀} q) v₀` is a cocycle for
   the source action, and pullbacks of coboundaries are coboundaries (so the diagonal group acts
   on `H^1(Q, X)` by the cochain formula);
3. a map lifting a diagonal triple `(u, v, σ)` is `[[u, t], [0, v]]`, it is invertible, and it
   satisfies `group:module-condition` exactly when `z(q) - u⁻¹ z'(σ q) v = q · b - b` with
   `b = u⁻¹ t`;
4. for `k = (u_k, v_k, σ_k) ∈ Δ`, the triple `h₀ k` lifts exactly when
   `z(q) - u_k⁻¹ z'₀(σ_k q) v_k = q · b - b` for some `b`, i.e. `[z] = k⁻¹ [z'₀]`: the liftable
   triples in `h₀ Δ` are `h₀ Trans_Δ([z], [z'₀])`. -/
theorem liftable_triples_transport :
    (∀ q r, B.z (q * r) = B.z q + homAct B.θU B.θV q (B.z r)) ∧
    (∀ t q, (B.shift t).z q = B.z q + (homAct B.θU B.θV q t - t)) ∧
    (∀ (u₀ : U ≃ₗ[k] U') (v₀ : V ≃ₗ[k] V') (σ₀ : Q ≃* Q), IsDiag B B' u₀ v₀ σ₀ →
      ∀ q r, pullZ B' u₀ v₀ σ₀ (q * r) =
        pullZ B' u₀ v₀ σ₀ q + homAct B.θU B.θV q (pullZ B' u₀ v₀ σ₀ r)) ∧
    (∀ (u : U ≃ₗ[k] U') (v : V ≃ₗ[k] V') (σ : Q ≃* Q), IsDiag B B' u v σ →
      ∀ t : V →ₗ[k] U', Function.Bijective (blk (u : U →ₗ[k] U') t (v : V →ₗ[k] V')) ∧
        ((∀ q, blk (u : U →ₗ[k] U') t (v : V →ₗ[k] V') ∘ₗ B.θ q =
            B'.θ (σ q) ∘ₗ blk (u : U →ₗ[k] U') t (v : V →ₗ[k] V')) ↔
          ∀ q, B.z q - pullZ B' u v σ q =
            homAct B.θU B.θV q ((u.symm : U' →ₗ[k] U) ∘ₗ t) - (u.symm : U' →ₗ[k] U) ∘ₗ t)) ∧
    (∀ (u₀ : U ≃ₗ[k] U') (v₀ : V ≃ₗ[k] V') (σ₀ : Q ≃* Q), IsDiag B B' u₀ v₀ σ₀ →
      ∀ (uk : U ≃ₗ[k] U) (vk : V ≃ₗ[k] V) (σk : Q ≃* Q), IsDiag B B uk vk σk →
        ((∃ t : V →ₗ[k] U', ∀ q,
            blk ((uk.trans u₀ : U ≃ₗ[k] U') : U →ₗ[k] U') t
                ((vk.trans v₀ : V ≃ₗ[k] V') : V →ₗ[k] V') ∘ₗ B.θ q =
              B'.θ ((σk.trans σ₀) q) ∘ₗ blk ((uk.trans u₀ : U ≃ₗ[k] U') : U →ₗ[k] U') t
                ((vk.trans v₀ : V ≃ₗ[k] V') : V →ₗ[k] V')) ↔
          ∃ b : V →ₗ[k] U, ∀ q, B.z q -
            (uk.symm : U →ₗ[k] U) ∘ₗ pullZ B' u₀ v₀ σ₀ (σk q) ∘ₗ (vk : V →ₗ[k] V) =
              homAct B.θU B.θV q b - b)) := by
  refine ⟨B.z_mul, B.z_shift, fun u₀ v₀ σ₀ h => pullback_cocycle h,
    fun u v σ h t => ⟨blk_bijective u t v, (lift_iff_pointwise h t).trans
      (blockLift_iff_cocycleLift h t)⟩, ?_⟩
  intro u₀ v₀ σ₀ h₀ uk vk σk hk
  have h := hk.trans h₀
  have hpull : ∀ q, (uk.symm : U →ₗ[k] U) ∘ₗ pullZ B' u₀ v₀ σ₀ (σk q) ∘ₗ (vk : V →ₗ[k] V) =
      pullZ B' (uk.trans u₀) (vk.trans v₀) (σk.trans σ₀) q := fun q => by
    ext w; simp [pullZ]
  simp_rw [hpull]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, ((lift_iff_pointwise h t).trans (blockLift_iff_cocycleLift h t)).1 ht⟩
  · rintro ⟨b, hb⟩
    refine ⟨((uk.trans u₀ : U ≃ₗ[k] U') : U →ₗ[k] U') ∘ₗ b,
      ((lift_iff_pointwise h _).trans (blockLift_iff_cocycleLift h _)).2 ?_⟩
    have hb' : ((uk.trans u₀).symm : U' →ₗ[k] U) ∘ₗ
        (((uk.trans u₀ : U ≃ₗ[k] U') : U →ₗ[k] U') ∘ₗ b) = b := by
      ext w; simp
    rw [hb']
    exact hb

/-- The shear `[[1, b], [0, 1]]`. -/
abbrev shear (b : V →ₗ[k] U) : U × V →ₗ[k] U × V := blk LinearMap.id b LinearMap.id

/-- **The kernel of the map to triples** (`group:lifting-the-triples`, in the proof of
`group:module-transport`). For the source module, with `K` the stabilizer of `[z]` in the
diagonal group:

1. a compatible block map `[[u, t], [0, v]]` over `σ = β_g` restricts to a diagonal triple that
   fixes `[z]` (the map `K_θ → K`);
2. every diagonal triple fixing `[z]` lifts (surjectivity);
3. the kernel: a shear over `σ = id` is compatible exactly when `b ∈ Hom_Q(V, U)`, and shears
   compose by adding parameters, so the kernel is `Hom_Q(V, U)_add`;
4. two lifts of the same triple differ by `u Hom_Q(V, U)`.

This is the exact sequence `1 → Hom_Q(V, U) → K_θ → K → 1`. -/
theorem liftable_triples_kernel :
    (∀ (u : U ≃ₗ[k] U) (v : V ≃ₗ[k] V) (σ : Q ≃* Q) (t : V →ₗ[k] U),
      (∀ q, blk (u : U →ₗ[k] U) t (v : V →ₗ[k] V) ∘ₗ B.θ q = B.θ (σ q) ∘ₗ blk (u : U →ₗ[k] U) t (v : V →ₗ[k] V)) →
      IsDiag B B u v σ ∧ ∃ b : V →ₗ[k] U, ∀ q, B.z q - pullZ B u v σ q =
        homAct B.θU B.θV q b - b) ∧
    (∀ (u : U ≃ₗ[k] U) (v : V ≃ₗ[k] V) (σ : Q ≃* Q), IsDiag B B u v σ →
      (∃ b : V →ₗ[k] U, ∀ q, B.z q - pullZ B u v σ q = homAct B.θU B.θV q b - b) →
      ∃ t : V →ₗ[k] U,
        ∀ q, blk (u : U →ₗ[k] U) t (v : V →ₗ[k] V) ∘ₗ B.θ q = B.θ (σ q) ∘ₗ blk (u : U →ₗ[k] U) t (v : V →ₗ[k] V)) ∧
    (∀ b : V →ₗ[k] U, (∀ q, shear b ∘ₗ B.θ q = B.θ q ∘ₗ shear b) ↔
      ∀ q, b ∘ₗ B.θV q = B.θU q ∘ₗ b) ∧
    (∀ b b' : V →ₗ[k] U, shear b ∘ₗ shear b' = shear (b + b')) ∧
    (∀ (u : U ≃ₗ[k] U) (v : V ≃ₗ[k] V) (σ : Q ≃* Q) (t₁ t₂ : V →ₗ[k] U),
      (∀ q, blk (u : U →ₗ[k] U) t₁ (v : V →ₗ[k] V) ∘ₗ B.θ q = B.θ (σ q) ∘ₗ blk (u : U →ₗ[k] U) t₁ (v : V →ₗ[k] V)) →
      (∀ q, blk (u : U →ₗ[k] U) t₂ (v : V →ₗ[k] V) ∘ₗ B.θ q = B.θ (σ q) ∘ₗ blk (u : U →ₗ[k] U) t₂ (v : V →ₗ[k] V)) →
      ∀ q, ((u.symm : U →ₗ[k] U) ∘ₗ (t₁ - t₂)) ∘ₗ B.θV q =
        B.θU q ∘ₗ ((u.symm : U →ₗ[k] U) ∘ₗ (t₁ - t₂))) := by
  refine ⟨fun u v σ t H => ?_, fun u v σ h ⟨b, hb⟩ => ?_, fun b => ?_, fun b b' => ?_,
    fun u v σ t₁ t₂ H₁ H₂ q => ?_⟩
  · have h := isDiag_of_lift t H
    exact ⟨h, _, ((lift_iff_pointwise h t).trans (blockLift_iff_cocycleLift h t)).1 H⟩
  · refine ⟨(u : U →ₗ[k] U) ∘ₗ b,
      ((lift_iff_pointwise h _).trans (blockLift_iff_cocycleLift h _)).2 ?_⟩
    have hb' : (u.symm : U →ₗ[k] U) ∘ₗ ((u : U →ₗ[k] U) ∘ₗ b) = b := by ext w; simp
    rw [hb']; exact hb
  · have hid : IsDiag B B (LinearEquiv.refl k U) (LinearEquiv.refl k V) (MulEquiv.refl Q) :=
      ⟨fun q => by ext; simp, fun q => by ext; simp⟩
    have := lift_iff_pointwise hid b
    simp only [LinearEquiv.refl_toLinearMap, MulEquiv.refl_apply, LinearEquiv.refl_apply,
      add_comm _ (B.c _ _), add_left_cancel_iff] at this
    rw [this]
    constructor
    · intro H q; ext w; exact (H q w)
    · intro H q w; exact congrArg (fun f => f w) (H q)
  · ext x <;> simp [add_comm]
  · have h := isDiag_of_lift t₁ H₁
    have e₁ := (lift_iff_pointwise h t₁).1 H₁ q
    have e₂ := (lift_iff_pointwise h t₂).1 H₂ q
    ext w
    have := congrArg (fun x => u.symm x) (congrArg₂ (· - ·) (e₁ w) (e₂ w))
    simp only [map_sub, add_sub_add_left_eq_sub, add_sub_add_right_eq_sub] at this
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe, map_sub]
    rw [this, h.u_symm, h.u_symm]

end Main

end GroupIso.GroupIsoSec
