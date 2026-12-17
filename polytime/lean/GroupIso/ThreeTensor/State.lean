import GroupIso.ThreeTensor.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The recursive tensor comparison: inputs, splitting and flags

* `tensor:state`: `TensorState`, `TensorState.answer`.
* `tensor:flag-comparison` (`tensor:splitting-argument-along-invariant-subspace`): `tensor_flag_comparison`.
* `tensor:the-group-reductions` (splitting by cosets, unnumbered): `trans_eq_iUnion_cover`, splitting a
  transporter along a cover of `H` by cosets.
* `tensor:algorithm-correctness`, `tensor:algorithm-running-time` (the reset count in the proofs of
  `tensor:algorithm-correctness` and `tensor:algorithm-running-time`, unnumbered):
  `smallerCall_reset_bound`.

Affine actions are `GroupIso.affAct L c` with `L` a `Representation` and `c` a 1-cocycle
(`GroupIso.AffCocycle`), as in `GroupIso.Prelim.AffineCocycle`; the quotient–fibre step used
throughout §8 is `transport:fiber` (`GroupIso.transport_fiber`). The left multiplier `g` of a
comparison `g·Trans_{H,α}(x,y)` is a left translation and is kept as a separate parameter.
-/

namespace GroupIso.ThreeTensor

open GroupIso

section State

variable (k : Type*) [Field k] (Γ : Type*) [Group Γ] (A₁ A₂ A₃ : Type*)
  [AddCommGroup A₁] [Module k A₁] [AddCommGroup A₂] [Module k A₂] [AddCommGroup A₃] [Module k A₃]

/-- **`tensor:state`**. The input to the recursive tensor procedure, over the
field `k` (`F_p` in the paper):

1. a subgroup `H` of the ambient group `Γ = ∏ GL(U_i)` and an element `g ∈ Γ`;
2. the argument modules `A_i` with `H`-actions `ρ_i` and `H`-invariant flags (the paper presents
   `A_i = N_i/P_i` by subspaces `P_i ≤ N_i` of an invariant flag on `U_i^*`, with the quotient
   map `π_i`; here the `A_i` are abstract modules and the flags are the induced flags in `A_i`);
3. the value module `M = F_p` with trivial action and `Z = Hom(A₁ ⊗ A₂ ⊗ A₃, M)`, here
   `Tri k A₁ A₂ A₃ k`, with the induced linear action `ρ` (`triRep` with the trivial action on
   the values);
4. a `ρ(H)`-invariant subspace `N ≤ Z`;
5. a cocycle `c : H → Z` (the paper gives its values on generators), defining the affine action
   `α_h(v) = ρ_h(v) + c_h`, which preserves `x + N`: `α_h(x) - x ∈ N` (the paper requires this
   on generators; for a cocycle and an invariant `N` this is equivalent to requiring it for all
   `h`, by `AffCocycle.mem_of_closure` applied to `fiberCocycle`);
6. two tensors `x, y ∈ Z` with `y - x ∈ N`.

The task is `C(gH; 𝐀; Z, ρ; N; c; x, y) = g·Trans_{H,α}(x, y)` (`TensorState.answer`). -/
structure TensorState where
  H : Subgroup Γ
  g : Γ
  ρ₁ : Representation k H A₁
  ρ₂ : Representation k H A₂
  ρ₃ : Representation k H A₃
  flag₁ : List (Submodule k A₁)
  flag₂ : List (Submodule k A₂)
  flag₃ : List (Submodule k A₃)
  flag₁_inv : ∀ F ∈ flag₁, ∀ h, ∀ v ∈ F, ρ₁ h v ∈ F
  flag₂_inv : ∀ F ∈ flag₂, ∀ h, ∀ v ∈ F, ρ₂ h v ∈ F
  flag₃_inv : ∀ F ∈ flag₃, ∀ h, ∀ v ∈ F, ρ₃ h v ∈ F
  flag₁_chain : flag₁.Pairwise (· < ·)
  flag₂_chain : flag₂.Pairwise (· < ·)
  flag₃_chain : flag₃.Pairwise (· < ·)
  N : Submodule k (Tri k A₁ A₂ A₃ k)
  N_inv : ∀ h, N ≤ N.comap (triRep ρ₁ ρ₂ ρ₃ (Representation.trivial k H k) h)
  /-- The translations `c_h`. -/
  c : H → Tri k A₁ A₂ A₃ k
  /-- `c` is a cocycle, so `α_h(v) = ρ_h(v) + c_h` is an action on `Z`. -/
  cocycle : AffCocycle (triRep ρ₁ ρ₂ ρ₃ (Representation.trivial k H k)) c
  x : Tri k A₁ A₂ A₃ k
  y : Tri k A₁ A₂ A₃ k
  /-- The target lies in the affine space `x + N`. -/
  sub_mem : y - x ∈ N
  /-- `α_h` preserves the affine space `x + N`. -/
  preserves : ∀ h, affAct (triRep ρ₁ ρ₂ ρ₃ (Representation.trivial k H k)) c h x - x ∈ N

variable {k Γ A₁ A₂ A₃}

namespace TensorState

variable (S : TensorState k Γ A₁ A₂ A₃)

/-- The induced linear action `ρ` of `H` on `Z = Hom(A₁ ⊗ A₂ ⊗ A₃, F_p)`. -/
abbrev ρ : Representation k S.H (Tri k A₁ A₂ A₃ k) :=
  triRep S.ρ₁ S.ρ₂ S.ρ₃ (Representation.trivial k S.H k)

/-- The affine action `α_h(v) = ρ_h(v) + c_h`. -/
def α (h : S.H) (v : Tri k A₁ A₂ A₃ k) : Tri k A₁ A₂ A₃ k := affAct S.ρ S.c h v

/-- The required output `C(gH; 𝐀; Z, ρ; N; c; x, y) = g·Trans_{H,α}(x, y)`. -/
def answer : Set Γ := (S.g * ·) '' (Subtype.val '' ATrans S.ρ S.c S.x S.y)

end TensorState

end State

section Restriction

variable {k A W : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup W] [Module k W]

/-- Restriction `Hom(A, W) → Hom(F, W)` to a subspace `F ≤ A`. For `A = A₁` and
`W = Hom(A₂, Hom(A₃, M))` it is restriction of trilinear maps to `F × A₂ × A₃`
(`tensor:splitting-argument-along-invariant-subspace`). -/
def restr (F : Submodule k A) : (A →ₗ[k] W) →ₗ[k] (F →ₗ[k] W) := LinearMap.lcomp k W F.subtype

@[simp] theorem restr_apply (F : Submodule k A) (f : A →ₗ[k] W) (v : F) :
    restr F f v = f v := rfl

/-- The kernel of restriction to `F` consists of the maps that descend to `A/F`
(`tensor:splitting-argument-along-invariant-subspace`). -/
theorem restr_eq_zero_iff (F : Submodule k A) (f : A →ₗ[k] W) :
    restr F f = 0 ↔ ∃ g : (A ⧸ F) →ₗ[k] W, f = g ∘ₗ F.mkQ := by
  constructor
  · intro hf
    refine ⟨F.liftQ f fun v hv => ?_, by ext; simp⟩
    simpa using LinearMap.congr_fun hf ⟨v, hv⟩
  · rintro ⟨g, rfl⟩
    ext ⟨v, hv⟩
    simp [(Submodule.Quotient.mk_eq_zero F).2 hv]

/-- The two spaces in `tensor:flag-comparison` (`tensor:splitting-argument-along-invariant-subspace`). Restriction identifies
the quotient of `N` by its kernel with its image on `F`. The maps in the kernel descend to `A/F`.
Step G1 applies `transport_fiber` to this kernel. -/
theorem tensor_flag_comparison (F : Submodule k A) (N : Submodule k (A →ₗ[k] W)) :
    let q := (restr (W := W) F).domRestrict N
    (∃ e : (N ⧸ LinearMap.ker q) ≃ₗ[k] LinearMap.range q,
      ∀ f : N, (e ((LinearMap.ker q).mkQ f) : F →ₗ[k] W) = q f) ∧
    ∀ f : N, f ∈ LinearMap.ker q ↔ ∃ g : (A ⧸ F) →ₗ[k] W, f.val = g ∘ₗ F.mkQ := by
  intro q
  exact ⟨⟨q.quotKerEquivRange, fun _ => rfl⟩, fun f => restr_eq_zero_iff F f.val⟩

end Restriction

section Cover

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]
  {L : Representation k G W} {c : G → W}

/-- Splitting a transporter along a cover of the group by cosets `u_ν K` (`tensor:the-group-reductions`):
`Trans_α(x, y) = ⋃_ν u_ν·Trans_{K,α}(x, α_{u_ν⁻¹}(y))`. -/
theorem trans_eq_iUnion_cover (hc : AffCocycle L c) {ι : Type*} (K : Subgroup G) (u : ι → G)
    (hcover : ∀ h, ∃ ν, ∃ κ ∈ K, h = u ν * κ) (x y : W) :
    ATrans L c x y = ⋃ ν, (u ν * ·) '' {κ | κ ∈ K ∧ affAct L c κ x = affAct L c (u ν)⁻¹ y} := by
  ext h
  simp only [ATrans, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hh
    obtain ⟨ν, κ, hκ, rfl⟩ := hcover h
    refine ⟨ν, κ, ⟨hκ, ?_⟩, rfl⟩
    rw [← hh, ← affAct_mul_iff.2 hc, ← mul_assoc, inv_mul_cancel, one_mul]
  · rintro ⟨ν, κ, ⟨-, hκ⟩, rfl⟩
    rw [affAct_mul_iff.2 hc, hκ, affAct_affAct_inv hc]

end Cover

section FlagLayer

/-- The reset condition `(tensor:smaller-call)` (`tensor:smaller-call`): `a' ≤ a` coordinatewise
and `a'_j ≤ 127 a_j / 128` for some `j` with `a_j > 0`. -/
def SmallerCall (a a' : Fin 3 → ℕ) : Prop :=
  (∀ i, a' i ≤ a i) ∧ ∃ j, 0 < a j ∧ 128 * a' j ≤ 127 * a j

/-- The reset count used in the proofs of `tensor:algorithm-correctness` (every reset strictly decreases the reference-dimension sum) and
`tensor:algorithm-running-time` (there are `R = O(log(d + 2))` resets on a
path). If `a'` satisfies `(tensor:smaller-call)` relative to `a`, then `∑ a' < ∑ a` and
`∏ (a'_i + 1) ≤ (255/256) ∏ (a_i + 1)`. Consequently a path with `R` successive resets starting
from `a⁰` has `256^R ≤ 255^R ∏ (a⁰_i + 1)`, so `R = O(log(d + 2))` when `∑ a⁰ ≤ d`. (The
manuscript measures the decrease by the product of the positive `a_i`, by the factor `127/128`;
the shifted product used here gives the same logarithmic count.) -/
theorem smallerCall_reset_bound :
    (∀ a a' : Fin 3 → ℕ, SmallerCall a a' →
      ∑ i, a' i < ∑ i, a i ∧ 256 * ∏ i, (a' i + 1) ≤ 255 * ∏ i, (a i + 1)) ∧
    ∀ (R : ℕ) (as : ℕ → Fin 3 → ℕ), (∀ r < R, SmallerCall (as r) (as (r + 1))) →
      256 ^ R ≤ 255 ^ R * ∏ i, (as 0 i + 1) := by
  have step : ∀ a a' : Fin 3 → ℕ, SmallerCall a a' →
      ∑ i, a' i < ∑ i, a i ∧ 256 * ∏ i, (a' i + 1) ≤ 255 * ∏ i, (a i + 1) := by
    rintro a a' ⟨hle, j, hj, hj'⟩
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    simp only [Fin.sum_univ_three, Fin.prod_univ_three]
    fin_cases j <;> simp at hj hj' <;> refine ⟨by omega, ?_⟩
    · calc 256 * ((a' 0 + 1) * (a' 1 + 1) * (a' 2 + 1))
          = (256 * (a' 0 + 1)) * (a' 1 + 1) * (a' 2 + 1) := by ring
        _ ≤ (255 * (a 0 + 1)) * (a 1 + 1) * (a 2 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ = 255 * ((a 0 + 1) * (a 1 + 1) * (a 2 + 1)) := by ring
    · calc 256 * ((a' 0 + 1) * (a' 1 + 1) * (a' 2 + 1))
          = (a' 0 + 1) * (256 * (a' 1 + 1)) * (a' 2 + 1) := by ring
        _ ≤ (a 0 + 1) * (255 * (a 1 + 1)) * (a 2 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ = 255 * ((a 0 + 1) * (a 1 + 1) * (a 2 + 1)) := by ring
    · calc 256 * ((a' 0 + 1) * (a' 1 + 1) * (a' 2 + 1))
          = (a' 0 + 1) * (a' 1 + 1) * (256 * (a' 2 + 1)) := by ring
        _ ≤ (a 0 + 1) * (a 1 + 1) * (255 * (a 2 + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ = 255 * ((a 0 + 1) * (a 1 + 1) * (a 2 + 1)) := by ring
  refine ⟨step, fun R as hR => ?_⟩
  -- `256^r ∏ (a^r + 1) ≤ 255^r ∏ (a^0 + 1)` by induction, and the product is at least one.
  have key : ∀ r ≤ R, 256 ^ r * ∏ i, (as r i + 1) ≤ 255 ^ r * ∏ i, (as 0 i + 1) := by
    intro r
    induction r with
    | zero => intro; simp
    | succ r ih =>
      intro hr
      have h := (step _ _ (hR r (by omega))).2
      calc 256 ^ (r + 1) * ∏ i, (as (r + 1) i + 1)
          = 256 ^ r * (256 * ∏ i, (as (r + 1) i + 1)) := by ring
        _ ≤ 256 ^ r * (255 * ∏ i, (as r i + 1)) := Nat.mul_le_mul_left _ h
        _ = 255 * (256 ^ r * ∏ i, (as r i + 1)) := by ring
        _ ≤ 255 * (255 ^ r * ∏ i, (as 0 i + 1)) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = 255 ^ (r + 1) * ∏ i, (as 0 i + 1) := by ring
  have hpos : 1 ≤ ∏ i, (as R i + 1) := Finset.one_le_prod fun _ _ => Nat.le_add_left 1 _
  calc 256 ^ R = 256 ^ R * 1 := (mul_one _).symm
    _ ≤ 256 ^ R * ∏ i, (as R i + 1) := Nat.mul_le_mul_left _ hpos
    _ ≤ _ := key R le_rfl

end FlagLayer

end GroupIso.ThreeTensor
