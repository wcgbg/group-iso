import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.KerRun
import GroupIso.ThreeTensor.TTI2.Deep.W17Ker.Kernel
import GroupIso.ThreeTensor.TTI2.Deep.W18KerC.Core
import GroupIso.ThreeTensor.TTI2.Deep.W18KerC.Orig
import GroupIso.ThreeTensor.TTI2.Deep.W18KerC.DComp

/-!
# `[D̂, K] ≤ R [K, K]`: the glue

The proof of `W16RunFacts.kerComm_mod_R` (the passage from `R` to the kernel `K` of the action on
the arguments in the proof of `tensor:affine-normalization`, `tensor:restriction-c-r`), stated here
with the hypothesis `W16RunFacts.OrigEq f` unfolded (it is defined in the file of the target).

* `kSub_le_rSub_of_three`: on a call listing three modules the original spaces are the arguments,
  so `K ≤ R`, and `[d, k] ∈ K ≤ R`.
* `kerComm_mod_R_glue`: on a call listing six modules, `thm:large-component` on the original
  spaces (`orig_structure`) gives a normal central product `C = O ∏ Q_i` of components with
  `O ≤ R`, of small index in the preimage `N` of the block kernel, with `H/N` a permutation group
  of degree `≤ dim U`; the selected classical product is generated modulo `K` by large
  quasisimple sections `A_j/K` (`d_structure`), which lie in `C K` because they are too large to
  be sections of `H/C` (`le_sup_of_large`), and `C K` commutes with `K` modulo `O [K, K]`
  (`comm_sup_mem_mod`).
-/

namespace GroupIso.W18KerC

open GroupIso.MatrixGroup GroupIso.MatrixGroup.LCSel
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W12Glue (origSum)

/-- On a call whose original spaces are the arguments (`origIdx f a = a`), the kernel of the
action on the arguments acts trivially on the composition factors of the original spaces. -/
theorem kSub_le_rSub_of_three {f : CallSt} [Fact f.1.field.p.Prime]
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (h6 : f.1.dims.length ≠ 6) :
    GroupIso.W17Ker.kSub ρ ≤ GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f) := by
  intro k hk i hi W' W _ v _
  have e : origIdx f i = i := by simp [origIdx, h6]
  have hk' : ρ (origIdx f i) k = 1 := by rw [e]; exact hk i hi
  rw [hk', Matrix.one_mulVec, sub_self]
  exact Submodule.zero_mem _

/-- **`[D̂, K] ≤ R [K, K]`** (`W16RunFacts.kerComm_mod_R` with `OrigEq f` unfolded; `tensor:restriction-c-r`, not written out in the paper). Proved from `orig_structure` and `d_structure` by
`core_comm`. -/
theorem kerComm_mod_R_glue : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt),
    TInv R f → GroupIso.W12Glue.OrigInv f →
    (Initialized f → ¬ ZeroN f → origDim f = 2 * origSum f) → GroupIso.W13Glue.KerI f →
    Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → (∀ k < 3, PrimArg f k) →
    ¬ SmallerNow f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    ∀ [Fact f.1.field.p.Prime]
      (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
      f.1.RepOK (decFp (pOf f)) ρ →
      ∀ d k : f.1.H, GroupIso.W11Deep.InD C f ρ d → k ∈ GroupIso.W17Ker.kSub ρ →
        d * k * d⁻¹ * k⁻¹ ∈ GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f) ⊔
          ⁅GroupIso.W17Ker.kSub ρ, GroupIso.W17Ker.kSub ρ⁆ := by
  obtain ⟨c, hO⟩ := orig_structure
  obtain ⟨C₂, hD⟩ := d_structure
  refine ⟨max C₂ (max c 2), fun C hC R f hf _ heq _ hi hz hirr hprim _ _ hnp hex => ?_⟩
  intro _ ρ hρ d k hd hk
  have hKn : (GroupIso.W17Ker.kSub ρ).Normal := GroupIso.W17Ker.kSub_normal
  by_cases h6 : f.1.dims.length = 6
  swap
  · -- three modules: `K ≤ R`
    have hdk : d * k * d⁻¹ * k⁻¹ ∈ GroupIso.W17Ker.kSub ρ :=
      (GroupIso.W17Ker.kSub ρ).mul_mem (hKn.conj_mem k hk d) ((GroupIso.W17Ker.kSub ρ).inv_mem hk)
    exact Subgroup.mem_sup_left (kSub_le_rSub_of_three h6 hdk)
  -- six modules
  have hp := Fact.out (p := f.1.field.p.Prime)
  obtain ⟨O, N, r, Q, X, _, φ, hOn, hNn, hOR, hQ, hcomm, hnorm, hidx, hφ, hX⟩ :=
    hO R f hf h6 ρ hρ
  obtain ⟨As, hAs, hDA⟩ := hD C (le_trans (le_max_left _ _) hC) R f hf hi hirr hprim hnp hex ρ hρ
  have hc2 : max c 2 ≤ C := le_trans (le_max_right _ _) hC
  set B := pOf f ^ (max c 2 * origSum f) with hB
  have hp1 : 1 ≤ pOf f := hp.one_lt.le
  have hpow : ∀ a b : ℕ, a ≤ b → pOf f ^ a ≤ pOf f ^ b := fun a b h => Nat.pow_le_pow_right hp1 h
  have hB1 : 3 ^ Fintype.card X ≤ B := by
    calc 3 ^ Fintype.card X ≤ 3 ^ origSum f := Nat.pow_le_pow_right (by norm_num) hX
      _ ≤ (pOf f ^ 2) ^ origSum f := Nat.pow_le_pow_left (by nlinarith [hp.two_le]) _
      _ = pOf f ^ (2 * origSum f) := by rw [← pow_mul]
      _ ≤ B := hpow _ _ (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hB2 : (O ⊔ ⨆ i, Q i).relIndex N ≤ B :=
    le_trans hidx (hpow _ _ (Nat.mul_le_mul_right _ (le_max_left _ _)))
  have hBC : B ≤ pOf f ^ (C * origDim f) := by
    rw [heq hi hz]
    exact hpow _ _ (by nlinarith)
  have hA : ∀ A ∈ As, IsQuasisimpleMod A (GroupIso.W17Ker.kSub ρ) ∧
      CQNonalt A (GroupIso.W17Ker.kSub ρ) ∧ B < centralQuotCard A (GroupIso.W17Ker.kSub ρ) :=
    fun A hA' => by
      obtain ⟨h1, h2, h3⟩ := hAs A hA'
      exact ⟨h1, h2, lt_of_le_of_lt hBC h3⟩
  have hmem := core_comm (K := GroupIso.W17Ker.kSub ρ) Q hQ hcomm hnorm φ hφ hB1 hB2 As hA
    (hDA d hd) hk
  exact (sup_le_sup_right hOR _) hmem

end GroupIso.W18KerC
