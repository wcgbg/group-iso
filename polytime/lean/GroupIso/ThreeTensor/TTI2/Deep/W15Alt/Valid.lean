import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Defs

/-!
# Step G7: comparisons with new translations and points

For a call `g` satisfying the invariant, with `P = 0` and `N = Z`, the call `withPts g g.1.N c x y`
with new translations `c` and points `x`, `y`:

* `tinv_withPts`: it satisfies the invariant when the new vectors are well formed, there are at
  most `L²` translations, and they extend to a translation cocycle;
* `cocycleOK_shift`: if `c_s = ρ_s(x₀) + ĉ_s - x₀` on the listed generators, then
  `h ↦ ρ_h(x₀) + ĉ_h - x₀` is a translation lift of the new call;
* `mem_tr_withPts`: its transporter, read with a translation lift.

Not a numbered environment; all proved.
-/

namespace GroupIso.W15Alt

open Matrix
open GroupIso.Deg2.Alg (CallSt grp tr pOf instM L_mul L_one)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W12G7 (withPts)

variable {R : TRoot}

/-- **A call with new translations and points satisfies the invariant.** -/
theorem tinv_withPts {g : CallSt} (hg : TInv R g) (hN : g.1.Nsp (decFp (pOf g)) = ⊤)
    {c : List FVec} {x y : FVec} (hc : ∀ v ∈ c, WellFormedVec (pOf g) 1 g.1.D v)
    (hx : WellFormedVec (pOf g) 1 g.1.D x) (hy : WellFormedVec (pOf g) 1 g.1.D y)
    (hcl : c.length ≤ R.L * R.L)
    (hcoc : ∀ ρ, g.1.RepOK (decFp (pOf g)) ρ →
      ∃ ch, (withPts g g.1.N c x y).1.CocycleOK (decFp (pOf g)) ρ ch) :
    TInv R (withPts g g.1.N c x y) := by
  have hdeg : g.1.field.deg = 1 := by rw [hg.ok.1.2.1]; rfl
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  have hval : (withPts g g.1.N c x y).1.ValidOver (decFp (pOf g)) 3 := by
    refine ⟨hv.perms, hv.reps_len, hv.reps_wf, hv.rep, hv.factors, hv.degree, ?_, hv.P_le_N,
      hv.invariant, hcoc, ?_, ?_, hv.budget⟩
    · intro v hvm
      show WellFormedVec g.1.field.p g.1.field.deg g.1.D v
      rw [hdeg]
      simp only [withPts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvm
      rcases hvm with ((hP | hNm) | hcm) | rfl | rfl
      · have := hv.vecs_wf v (by simp [hP]); rwa [hdeg] at this
      · have := hv.vecs_wf v (by simp [hNm]); rwa [hdeg] at this
      · exact hc v hcm
      · exact hx
      · exact hy
    · show _ ∈ g.1.Nsp (decFp (pOf g)); rw [hN]; trivial
    · show _ ∈ g.1.Nsp (decFp (pOf g)); rw [hN]; trivial
  refine ⟨⟨⟨hg.ok.1.1, hg.ok.1.2.1, hval⟩, hg.ok.2⟩, hg.mods, hg.shape, hg.P_nil, hg.m_le,
    hg.p_le, hg.gens_le, hcl, hg.N_le, ?_⟩
  rcases hg.book with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.len, h.rest, h.dim_le, h.ref_le, h.pd_le⟩

/-- **A shifted translation lift**: if the new listed translations are `ρ_s(x₀) + ĉ_s - x₀` on
the listed generators, then `h ↦ ρ_h(x₀) + ĉ_h - x₀` is a translation lift of the new call. -/
theorem cocycleOK_shift {g : CallSt} {p : ℕ} [Fact p.Prime] (hp : pOf g = p) (hP : g.1.P = [])
    (hN : g.1.Nsp (decFp p) = ⊤)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod p)}
    {ch : g.1.H → Fin g.1.D → ZMod p} (hch : g.1.CocycleOK (decFp p) ρ ch)
    (x₀ : Fin g.1.D → ZMod p) {c : List FVec} {x y : FVec}
    (hgen : ∀ (j : ℕ) (hj : j < g.1.gens.length) (σ : Equiv.Perm (Fin g.1.m))
      (hσ : PermRep g.1.m g.1.gens[j] σ),
      decVec (decFp p) g.1.D (c.getD j []) =
        g.1.L ρ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ *ᵥ x₀ +
          ch ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ - x₀) :
    (withPts g g.1.N c x y).1.CocycleOK (decFp p) ρ (fun h => g.1.L ρ h *ᵥ x₀ + ch h - x₀) := by
  have hPb : g.1.Psp (decFp p) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hP p
  have hmul : ∀ a b, ch (a * b) = ch a + g.1.L ρ a *ᵥ ch b := by
    intro a b
    have := hch.2.1 a b
    rwa [hPb, Submodule.mem_bot, sub_eq_zero] at this
  refine ⟨fun h => by show _ ∈ g.1.Nsp (decFp p); rw [hN]; trivial,
    fun (a b : g.1.H) => ?_, fun (j : ℕ) (hj : j < g.1.gens.length) (σ : Equiv.Perm (Fin g.1.m))
      (hσ : PermRep g.1.m g.1.gens[j] σ) => ?_⟩
  · show (g.1.L ρ (a * b) *ᵥ x₀ + ch (a * b) - x₀) - ((g.1.L ρ a *ᵥ x₀ + ch a - x₀) +
      g.1.L ρ a *ᵥ (g.1.L ρ b *ᵥ x₀ + ch b - x₀)) ∈ g.1.Psp (decFp p)
    rw [hPb, Submodule.mem_bot, hmul, L_mul g.1 ρ hp, ← mulVec_mulVec, mulVec_sub, mulVec_add]
    abel
  · show (g.1.L ρ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ *ᵥ x₀ +
      ch ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ - x₀) -
        decVec (decFp p) g.1.D (c.getD j []) ∈ g.1.Psp (decFp p)
    rw [hPb, Submodule.mem_bot, hgen j hj σ hσ, sub_self]

/-- **The transporter of a call**, read with any representation and translation lift. -/
theorem mem_tr_iff {g : CallSt} (hg : TInv R g)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {ch : g.1.H → Fin g.1.D → ZMod (pOf g)}
    (hch : g.1.CocycleOK (decFp (pOf g)) ρ ch) (σ : Equiv.Perm (Fin g.1.m)) :
    σ ∈ tr g g.1.m ↔ ∃ h : g.1.H, h.1 = σ ∧
      g.1.L ρ h *ᵥ decVec (decFp (pOf g)) g.1.D g.1.x + ch h =
        decVec (decFp (pOf g)) g.1.D g.1.y := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  have hPb : g.1.Psp (decFp (pOf g)) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hg.P_nil _
  have e := GroupIso.W9Deep.forall_trans_iff hv rfl hρ hch σ
  refine e.trans ?_
  simp only [QTMTInst.Trans, Set.mem_ofPred_eq, hPb, Submodule.mem_bot, sub_eq_zero]

end GroupIso.W15Alt
