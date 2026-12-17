import GroupIso.ThreeTensor.TTI2.Deep.W18KerC.Orig
import GroupIso.ThreeTensor.TTI2.Deep.G6.W13Cover.Joint
import GroupIso.ThreeTensor.TTI2.Deep.W21KerR.Copies

/-!
# The original spaces inside their joint space

Supporting lemma for `W20KerR.orig_blocks` (`tensor:restriction-c-r`): each original space `U_a`
(module `origIdx f a = 3 + a` of a call listing six modules) sits in the joint space
`U_0 ⊕ U_1 ⊕ U_2` of `W18KerC.origI` as a block of coordinates, and the joint action
`W18KerC.psiO` restricts to `ρ_{3+a}` on it.

* `exists_orig_embed`: an injective linear map `ι : U_a → U_0 ⊕ U_1 ⊕ U_2` intertwining
  `ρ_{3+a}` with the joint action.

Not a numbered environment; all proved.
-/

namespace GroupIso.W21KerR

open GroupIso.MatrixGroup Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep GroupIso.W10Deep
open GroupIso.Deg2.R2bStruct (embed embed_injective)

variable {f : CallSt} [Fact (W18KerC.origI f.1).field.p.Prime]
  (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)))

theorem psiO_embed {k : ℕ} (hk : k < 3) (h : f.1.H)
    (u : Fin ((W18KerC.origI f.1).d k) → ZMod (pOf f)) :
    actJ (W18KerC.psiO ρ) h (embed (jDim (W18KerC.origI f.1)) (offJ (W18KerC.origI f.1) k)
      ((W18KerC.origI f.1).d k) u) =
      embed (jDim (W18KerC.origI f.1)) (offJ (W18KerC.origI f.1) k) ((W18KerC.origI f.1).d k)
        (W18KerC.origRho ρ k h *ᵥ u) := by
  have e := rhoJ_apply (I := W18KerC.origI f.1) (W18KerC.origRho ρ) h
  refine (LinearMap.congr_fun e _).trans ?_
  rw [Matrix.toLin'_apply]
  exact GroupIso.W13Cover.jMatZ_mulVec_embed (W18KerC.origI f.1)
    (fun i => W18KerC.origRho ρ i h) hk u

/-- **The original space `U_a` inside the joint space of the original spaces.** -/
theorem exists_orig_embed (h6 : f.1.dims.length = 6) (a : Fin 3) :
    ∃ ι : (Fin (f.1.d (origIdx f a)) → ZMod (pOf f)) →ₗ[ZMod (pOf f)]
        Vec (pOf f) (jDim (W18KerC.origI f.1)),
      Function.Injective ι ∧
        ∀ h u, actJ (W18KerC.psiO ρ) h (ι u) = ι (ρ (origIdx f a) h *ᵥ u) := by
  have hj : origIdx f a = 3 + a := by simp [origIdx, h6]
  generalize origIdx f a = j at hj ⊢
  subst hj
  obtain ⟨k, hk⟩ := a
  have key : ∀ k (hk : k < 3),
      ∃ ι : (Fin ((W18KerC.origI f.1).d k) → ZMod (pOf f)) →ₗ[ZMod (pOf f)]
      Vec (pOf f) (jDim (W18KerC.origI f.1)), Function.Injective ι ∧
        ∀ h u, actJ (W18KerC.psiO ρ) h (ι u) = ι (W18KerC.origRho ρ k h *ᵥ u) :=
    fun k hk => ⟨embed (jDim (W18KerC.origI f.1)) (offJ (W18KerC.origI f.1) k)
      ((W18KerC.origI f.1).d k), embed_injective (offJ_add_le _ hk),
      fun h u => psiO_embed ρ hk h u⟩
  interval_cases k
  · exact key 0 (by norm_num)
  · exact key 1 (by norm_num)
  · exact key 2 (by norm_num)

end GroupIso.W21KerR
