import GroupIso.Deg2.R4.TerminalLarge
import GroupIso.Deg2.Alg.Main

/-!
# `thm:deg2` with a large threshold constant

`thm:deg2`, proof of `thm:deg2`, with `C_*` sufficiently large (`matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`). Not a numbered environment.

`thm_deg2_alg_large` has the statement and the proof of `GroupIso.Deg2.Alg.thm_deg2_alg`: the
threshold constant is `C_* = max(C₁, C₂)` (`recursion_template` allows any `C_*` above its own
constant `C₁`) and the local step is `quadratic_terminal_large`. When it was introduced (wave 3),
this avoided the sub-step `W3R4.classical_gens_gap` (the case `C_* < c` of the recomputation of
the classical product, outside the regime of the paper; deleted in wave 8, when
`Alg.quadratic_terminal` was restated for every `C_* ≥ C₂`); since wave 4, `thm_deg2_alg` itself
is proved this way.
-/

namespace GroupIso.Deg2.W3R4

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-- **`thm:deg2` with a large threshold constant** (`thm:deg2`; proof of `thm:deg2`): the
statement of `Alg.thm_deg2_alg`, from `recursion_template` with `C_* = max(C₁, C₂)` and the local
step `quadratic_terminal_large`. -/
theorem thm_deg2_alg_large : ∃ alg : QTMTInst → TransOut,
    ComputableInPolyTime alg QTMTInst.enc QTMTInst.encOut ∧
      ∀ I : QTMTInst, I.ValidFp 2 → I.SpecFp (alg I) := by
  obtain ⟨C₁, h⟩ := recursion_template 2 le_rfl
  obtain ⟨C₂, hC₂⟩ := quadratic_terminal_large
  obtain ⟨cst, kap, cstab, h⟩ := h (max C₁ C₂) (le_max_left _ _)
  obtain ⟨locT, hpt, hspec⟩ := hC₂ (max C₁ C₂) (le_max_right _ _) 6 cst kap cstab
  refine h 6 (by norm_num) (fun f => (none, locT f)) ⟨?_, fun R hR hk hc hs _ hB f hf hp hb hm =>
    ⟨fun _ => hspec R hR hk hc hs hB f hf hp hb hm, fun w φ h => by simp at h⟩⟩
  polytime

end GroupIso.Deg2.W3R4
