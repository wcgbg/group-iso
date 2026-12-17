import GroupIso.ThreeTensor.Alg3.CubicHomDec

/-!
# The detected equations: the linear algebra of `Ĥ`-maps

Abstract lemmas for `tensor:completing-equation-m` (`G` a group acting linearly on `Z` and on a target `T`
through `L` and `L_T`, `N ≤ Z` and `J ≤ T` invariant, `f : Z → T` a matrix):

* `equiv_*`: the elements `g` with `f(L_g v) ≡ L_T(g) f(v)` modulo `J` for all `v ∈ N` form a
  subgroup, so equivariance on generators gives equivariance on the group;
* `cob_*`: for an equivariant `f` and a cocycle `ĉ` modulo a subspace `K` with `f(K) ≤ J`, the
  elements `g` with `f(ĉ_g) ≡ L_T(g) b - b` modulo `J` form a subgroup (`tensor:completing-equation-m`:
  "the cocycle identity then gives `f(c_M(g)) = g b_f - b_f` for every `g ∈ D`");
* `genGroup_ind`: induction over a group given by generators.
-/

namespace GroupIso.ThreeTensor.W3Cubic

open GroupIso Matrix

/-- **Induction over a group given by generators.** -/
theorem genGroup_ind {m : ℕ} {gens : List (List ℕ)} {Q : genGroup m gens → Prop}
    (hgen : ∀ l (hl : l ∈ gens) σ (hσ : PermRep m l σ), Q ⟨σ, mem_genGroup_of_permRep hl hσ⟩)
    (h1 : Q 1) (hmul : ∀ a b, Q a → Q b → Q (a * b)) (hinv : ∀ a, Q a → Q a⁻¹)
    (g : genGroup m gens) : Q g := by
  obtain ⟨g, hg⟩ := g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hσ⟩ := hx
    exact hgen l hl x hσ
  | one => exact h1
  | mul x y hx hy ihx ihy => exact hmul ⟨x, hx⟩ ⟨y, hy⟩ ihx ihy
  | inv x hx ih => exact hinv ⟨x, hx⟩ ih

section Abstract

variable {K : Type*} [Field K] {G : Type*} [Group G] {D DT : ℕ}
  {L : G → Matrix (Fin D) (Fin D) K} {LT : G → Matrix (Fin DT) (Fin DT) K}
  (hL1 : L 1 = 1) (hLm : ∀ g h, L (g * h) = L g * L h)
  (hT1 : LT 1 = 1) (hTm : ∀ g h, LT (g * h) = LT g * LT h)
  {N : Submodule K (Fin D → K)} (hN : ∀ g, ∀ v ∈ N, L g *ᵥ v ∈ N)
  {J : Submodule K (Fin DT → K)} (hJ : ∀ g, ∀ v ∈ J, LT g *ᵥ v ∈ J)
  (F : Matrix (Fin DT) (Fin D) K)

/-- `f(L_g v) ≡ L_T(g) f(v)` modulo `J` for all `v ∈ N`. -/
def EquivAt (L : G → Matrix (Fin D) (Fin D) K) (LT : G → Matrix (Fin DT) (Fin DT) K)
    (N : Submodule K (Fin D → K)) (J : Submodule K (Fin DT → K)) (g : G) : Prop :=
  ∀ v ∈ N, F *ᵥ (L g *ᵥ v) - LT g *ᵥ (F *ᵥ v) ∈ J

include hL1 hT1 in
theorem equiv_one : EquivAt F L LT N J 1 := by
  intro v _
  rw [hL1, hT1, one_mulVec, one_mulVec, sub_self]
  exact zero_mem _

include hLm hTm hN hJ in
theorem equiv_mul {g h : G} (hg : EquivAt F L LT N J g) (hh : EquivAt F L LT N J h) :
    EquivAt F L LT N J (g * h) := by
  intro v hv
  have e : F *ᵥ (L (g * h) *ᵥ v) - LT (g * h) *ᵥ (F *ᵥ v) =
      (F *ᵥ (L g *ᵥ (L h *ᵥ v)) - LT g *ᵥ (F *ᵥ (L h *ᵥ v))) +
        LT g *ᵥ (F *ᵥ (L h *ᵥ v) - LT h *ᵥ (F *ᵥ v)) := by
    rw [hLm, hTm, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub]; abel
  rw [e]
  exact add_mem (hg _ (hN h v hv)) (hJ g _ (hh v hv))

include hL1 hLm hT1 hTm hN hJ in
theorem equiv_inv {g : G} (hg : EquivAt F L LT N J g) : EquivAt F L LT N J g⁻¹ := by
  intro v hv
  have hv' := hN g⁻¹ v hv
  have h1 := hJ g⁻¹ _ (hg _ hv')
  have hLL : L g *ᵥ (L g⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, ← hLm, mul_inv_cancel, hL1, one_mulVec]
  have hTT : ∀ w, LT g⁻¹ *ᵥ (LT g *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, ← hTm, inv_mul_cancel, hT1, one_mulVec]
  rw [hLL, mulVec_sub, hTT] at h1
  have e : F *ᵥ (L g⁻¹ *ᵥ v) - LT g⁻¹ *ᵥ (F *ᵥ v) =
      -(LT g⁻¹ *ᵥ (F *ᵥ v) - F *ᵥ (L g⁻¹ *ᵥ v)) := by abel
  rw [e]
  exact neg_mem h1

/-- `f(ĉ_g) ≡ L_T(g) b - b` modulo `J`. -/
def CobAt (LT : G → Matrix (Fin DT) (Fin DT) K) (J : Submodule K (Fin DT → K))
    (ch : G → Fin D → K) (b : Fin DT → K) (g : G) : Prop :=
  F *ᵥ ch g - (LT g *ᵥ b - b) ∈ J

variable {K₂ : Submodule K (Fin D → K)} (hK : ∀ v ∈ K₂, F *ᵥ v ∈ J) {ch : G → Fin D → K}
  (hcoc : ∀ g h, ch (g * h) - (ch g + L g *ᵥ ch h) ∈ K₂) (b : Fin DT → K)

include hL1 hT1 hK hcoc in
theorem cob_one : CobAt F LT J ch b 1 := by
  have h := hcoc 1 1
  rw [mul_one, hL1, one_mulVec, sub_add_cancel_left] at h
  have h2 := hK _ (neg_mem h)
  rw [neg_neg] at h2
  rw [CobAt, hT1, one_mulVec, sub_self, sub_zero]
  exact h2

include hTm hJ hK hcoc in
theorem cob_mul (hchN : ∀ g, ch g ∈ N) (hequiv : ∀ g, EquivAt F L LT N J g) {g h : G}
    (hg : CobAt F LT J ch b g) (hh : CobAt F LT J ch b h) : CobAt F LT J ch b (g * h) := by
  have hk := hK _ (hcoc g h)
  have he := hequiv g _ (hchN h)
  have e : F *ᵥ ch (g * h) - (LT (g * h) *ᵥ b - b) =
      F *ᵥ (ch (g * h) - (ch g + L g *ᵥ ch h)) + (F *ᵥ ch g - (LT g *ᵥ b - b)) +
        (F *ᵥ (L g *ᵥ ch h) - LT g *ᵥ (F *ᵥ ch h)) +
        LT g *ᵥ (F *ᵥ ch h - (LT h *ᵥ b - b)) := by
    rw [hTm, ← mulVec_mulVec, mulVec_sub, mulVec_add, mulVec_sub, mulVec_sub]; abel
  rw [CobAt, e]
  exact add_mem (add_mem (add_mem hk hg) he) (hJ g _ hh)

include hL1 hT1 hTm hJ hK hcoc in
theorem cob_inv (hchN : ∀ g, ch g ∈ N) (hequiv : ∀ g, EquivAt F L LT N J g) {g : G}
    (hg : CobAt F LT J ch b g) : CobAt F LT J ch b g⁻¹ := by
  have h1 := hK _ (hcoc g g⁻¹)
  have h0 := cob_one hL1 hT1 F hK hcoc b
  rw [CobAt, hT1, one_mulVec, sub_self, sub_zero] at h0
  have he := hequiv g _ (hchN g⁻¹)
  have hTT : ∀ w, LT g⁻¹ *ᵥ (LT g *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, ← hTm, inv_mul_cancel, hT1, one_mulVec]
  -- `L_T(g) (f(ĉ_{g⁻¹}) - (L_T(g⁻¹) b - b)) ∈ J`
  have hX : LT g *ᵥ (F *ᵥ ch g⁻¹ - (LT g⁻¹ *ᵥ b - b)) ∈ J := by
    have e : LT g *ᵥ (F *ᵥ ch g⁻¹ - (LT g⁻¹ *ᵥ b - b)) =
        -(F *ᵥ (L g *ᵥ ch g⁻¹) - LT g *ᵥ (F *ᵥ ch g⁻¹)) -
          F *ᵥ (ch (g * g⁻¹) - (ch g + L g *ᵥ ch g⁻¹)) + F *ᵥ ch (g * g⁻¹) -
          (F *ᵥ ch g - (LT g *ᵥ b - b)) := by
      have hgg : LT g *ᵥ (LT g⁻¹ *ᵥ b) = b := by
        rw [mulVec_mulVec, ← hTm, mul_inv_cancel, hT1, one_mulVec]
      simp only [mulVec_sub, mulVec_add, hgg]
      abel
    rw [e, mul_inv_cancel]
    exact sub_mem (add_mem (sub_mem (neg_mem he) (by rw [← mul_inv_cancel g]; exact h1)) h0) hg
  have := hJ g⁻¹ _ hX
  rwa [hTT] at this

end Abstract

end GroupIso.ThreeTensor.W3Cubic
