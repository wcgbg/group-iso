import GroupIso.ThreeTensor.TTI2.Deep.G6.Exit

/-!
# The measure `ν` of the distinct selected natural types

The progress measure of the proof of `tensor:tensor-reduction` (`tensor:tensor-details`): "let `E` be
the represented semisimple algebra of the distinct selected natural types on the current arguments
and their required duals ... `ν(E) := Σ_τ [𝕂_τ : F_p] n_τ`. Thus `ν(E)` is the dimension of one
copy of each distinct selected natural module; repeated occurrences are counted once." It is used
in `tensor:g7-offdiagonal-progress` (`tensor:what-matching-contraction-operators-forces`) and in the path argument of
`tensor:g7-image-budget`, where "at the first contraction comparison, tag
the three natural arguments and their formal duals, giving at most six occurrences" (`tensor:g7-image-budget`)
and "types mean types for the selected classical product" (`tensor:g7-image-budget`).

For a call `f` listing the arguments `V_0, V_1, V_2` (`V_i = A_i^*`):

* the **occurrences** `a : Fin 6` are the three arguments (`a = 0, 1, 2`: `V_a`) and their formal
  duals (`a = 3, 4, 5`: `V_{a-3}^*`); `occMat f ρ a h` is the matrix of `h ∈ H` on the occurrence
  `a` (`ρ_{a mod 3}(h)`, or its inverse transpose `ρ_{a mod 3}(h⁻¹)ᵀ` on the dual), and
  `occDim f a = dim V_{a mod 3}`;
* `SameType C f a b`: the occurrences `a` and `b` have the same type **for the selected classical
  product** `D` of `thm:large-component`(3) for the joint action (`W9Deep.dG`, the group of Step G6;
  `W11Deep.InD` says that `h ∈ H` lies in its preimage `D̂`): there is an `F_p`-linear bijection
  between them intertwining the actions of every element of `D̂` (for the representation with the
  listed matrices). This is the notion of type of Step T0 (`tensor:T0`) extended to the six
  occurrences;
* `reps C f`: the occurrences not of the same type as an earlier one (one representative of each
  type); `nu C f = Σ_{a ∈ reps C f} occDim f a` is `ν` (each distinct type counted once with its
  prime-field dimension), and the number of distinct types is `(reps C f).card ≤ 6`.

The required duals of `tensor:tensor-details` are taken to be all three formal duals, as in the tagging of
`tensor:g7-image-budget`; on the calls reaching Step G6 the arguments are single natural modules of large
classical components (`W11Deep.G2Exit`), so the types of the occurrences are the selected natural
types of the paper.

The elementary facts used by the path argument (`TTI2/Deep/W14Run/Path.lean`):

* `reps_mono`: if every two occurrences of the same type at `h` have the same type at `g` (the
  types "can only merge", `tensor:g7-image-budget`), then `reps C g ⊆ reps C h`;
* `nu_le_of_reps_eq`: if moreover no classes merge (`reps C g = reps C h`) and the dimensions do not
  increase, then `ν(h) ≤ ν(g) + 2 Σ_i (dim A_i(h) - dim A_i(g))` ("between mergers, the decrease in
  `ν` is at most twice the decrease in `Σ_i dim A_i`, since each distinct type is represented by an
  argument or its formal dual", `tensor:g7-image-budget`).
-/

namespace GroupIso.W14Run

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)

/-- The argument of the occurrence `a` (`a mod 3`). -/
def occIdx (a : Fin 6) : ℕ := a.val % 3

/-- The dimension of the occurrence `a`: `dim V_{a mod 3}`. -/
def occDim (f : CallSt) (a : Fin 6) : ℕ := f.1.d (occIdx a)

/-- **The matrix of `h ∈ H` on the occurrence `a`**: `ρ_a(h)` on the argument `V_a` (`a < 3`),
and the contragredient `ρ_{a-3}(h⁻¹)ᵀ` on the formal dual `V_{a-3}^*` (`a ≥ 3`; `tensor:T0`:
`σ_3(d)^{-T}` is the action on the dual). -/
noncomputable def occMat (f : CallSt)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))) (a : Fin 6)
    (h : f.1.H) : Matrix (Fin (f.1.d (occIdx a))) (Fin (f.1.d (occIdx a))) (ZMod (pOf f)) :=
  if a.val < 3 then ρ (occIdx a) h else (ρ (occIdx a) h⁻¹)ᵀ

/-- **The occurrences `a` and `b` have the same type for the selected classical product**
(`tensor:T0`, `tensor:g7-image-budget`; `W11Deep.InD`): for the representation `ρ` with the listed
matrices, there is an `F_p`-linear bijection from the occurrence `a` to the occurrence `b`
intertwining the actions of every element of the preimage `D̂` of the selected classical product
`D` of Step G6 (`W9Deep.dG C`). -/
def SameType (C : ℕ) (f : CallSt) (a b : Fin 6) : Prop :=
  ∀ (_ : Fact f.1.field.p.Prime)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
    f.1.RepOK (decFp (pOf f)) ρ →
      ∃ e : (Fin (f.1.d (occIdx a)) → ZMod (pOf f)) ≃ₗ[ZMod (pOf f)]
          (Fin (f.1.d (occIdx b)) → ZMod (pOf f)),
        ∀ h, GroupIso.W11Deep.InD C f ρ h → ∀ v, e (occMat f ρ a h *ᵥ v) = occMat f ρ b h *ᵥ e v

/-- **One representative of each type**: the occurrences not of the same type as an earlier
occurrence. -/
noncomputable def reps (C : ℕ) (f : CallSt) : Finset (Fin 6) := by
  classical exact Finset.univ.filter fun a => ∀ b : Fin 6, b < a → ¬ SameType C f b a

theorem mem_reps {C : ℕ} {f : CallSt} {a : Fin 6} :
    a ∈ reps C f ↔ ∀ b : Fin 6, b < a → ¬ SameType C f b a := by
  classical
  simp [reps]

/-- **The measure `ν`** (`tensor:tensor-details`): the sum of the prime-field dimensions of the
distinct types of the six occurrences, each counted once. -/
noncomputable def nu (C : ℕ) (f : CallSt) : ℕ := ∑ a ∈ reps C f, occDim f a

/-- The sum `Σ_i dim A_i` of the current argument dimensions. -/
def dimSum (f : CallSt) : ℕ := f.1.d 0 + f.1.d 1 + f.1.d 2

theorem card_reps_le (C : ℕ) (f : CallSt) : (reps C f).card ≤ 6 := by
  simpa using Finset.card_le_univ (reps C f)

/-- **Types only merge**: if two occurrences of the same type at `h` have the same type at `g`,
every representative at `g` is a representative at `h`. -/
theorem reps_mono {C : ℕ} {h g : CallSt} (hm : ∀ a b, SameType C h a b → SameType C g a b) :
    reps C g ⊆ reps C h := by
  intro a ha
  rw [mem_reps] at ha ⊢
  exact fun b hb hs => ha b hb (hm b a hs)

/-- The sum over all six occurrences of the dimension losses is twice the loss of `Σ_i dim A_i`. -/
theorem sum_occ_loss {h g : CallSt} (hd : ∀ i < 3, g.1.d i ≤ h.1.d i) :
    ∑ a : Fin 6, (occDim h a - occDim g a) = 2 * (dimSum h - dimSum g) := by
  have h0 := hd 0 (by norm_num)
  have h1 := hd 1 (by norm_num)
  have h2 := hd 2 (by norm_num)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, occDim, occIdx, dimSum]
  simp
  omega

/-- **Between mergers `ν` decreases by at most twice the dimension loss** (`tensor:g7-image-budget`):
with the same representatives and argument dimensions that do not increase,
`ν(h) ≤ ν(g) + 2 (Σ_i dim A_i(h) - Σ_i dim A_i(g))`. -/
theorem nu_le_of_reps_eq {C : ℕ} {h g : CallSt} (he : reps C g = reps C h)
    (hd : ∀ i < 3, g.1.d i ≤ h.1.d i) : nu C h ≤ nu C g + 2 * (dimSum h - dimSum g) := by
  have hle : ∀ a : Fin 6, occDim g a ≤ occDim h a := fun a => hd _ (Nat.mod_lt _ (by norm_num))
  have hpt : ∀ a ∈ reps C h, occDim h a = occDim g a + (occDim h a - occDim g a) :=
    fun a _ => (Nat.add_sub_cancel' (hle a)).symm
  have hsplit : nu C h = nu C g + ∑ a ∈ reps C h, (occDim h a - occDim g a) := by
    unfold nu
    rw [he, Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  have hsub : ∑ a ∈ reps C h, (occDim h a - occDim g a) ≤
      ∑ a : Fin 6, (occDim h a - occDim g a) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [hsplit, ← sum_occ_loss hd]
  omega

end GroupIso.W14Run
