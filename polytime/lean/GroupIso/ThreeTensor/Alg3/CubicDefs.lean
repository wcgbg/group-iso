import GroupIso.ThreeTensor.Alg3.LowPres

/-!
# The detected part of the equation on `M`: common definitions

Definitions shared by the two steps of `Alg3.head_cubic` (`tensor:completing-equation-m`), stated in
`Alg3/CubicSteps.lean`:

* `withGroup G I`: the pairing instance `I` with its group replaced by `G`;
* `PTr I`: the transporter `{h ∈ H : h·t - t' ∈ N}` of a pairing instance (`cubic:pairing-transport`),
  and `PTrG G I`, that of `withGroup G I`;
* `transOutSpec_congr'`: a coset answer in `H` depends only on `T ∩ H`.
-/

namespace GroupIso.ThreeTensor.W3Cubic

open Turing.MultiTapeTM GroupIso Matrix

/-- The pairing instance `I` with its group replaced by `G` (the representations, forms, spaces
and points are unchanged). -/
def withGroup (G : PermGrp) (I : PairingInst) : PairingInst :=
  { I with base := { I.base with m := G.m, gens := G.gens } }

/-- The transporter `{h ∈ H : h·t - t' ∈ N}` of a pairing instance (`cubic:pairing-transport`): the
elements `h` of its group with `L_h x - y ∈ P` for the representations with the listed matrices.
A valid pairing instance has zero translations (`PairingInst.Valid.zero_c`), so this is its
transporter `Trans_H(x + P, y + P)`. -/
def PTr (I : PairingInst) : Set (Equiv.Perm (Fin I.base.m)) :=
  {σ | ∃ h : I.base.H, h.1 = σ ∧ ∀ ρ, I.base.RepOK (decFp I.p) ρ →
    (I.base.L ρ h) *ᵥ decVec (decFp I.p) I.base.D I.base.x -
      decVec (decFp I.p) I.base.D I.base.y ∈ I.base.Psp (decFp I.p)}

/-- The transporter of `withGroup G I`, as a set of permutations of `Fin G.m`. -/
def PTrG (G : PermGrp) (I : PairingInst) : Set (Equiv.Perm (Fin G.m)) := PTr (withGroup G I)

/-- A coset answer in `H` depends only on `T ∩ H`. -/
theorem transOutSpec_congr' {m : ℕ} {H : Subgroup (Equiv.Perm (Fin m))}
    {T T' : Set (Equiv.Perm (Fin m))} (h : ∀ σ ∈ H, σ ∈ T ↔ σ ∈ T') {out : TransOut}
    (hout : TransOutSpec H T out) : TransOutSpec H T' out := by
  rcases out with _ | ⟨w, gs⟩
  · exact fun σ hσ hT => hout σ hσ ((h σ hσ).2 hT)
  · obtain ⟨w', hw, hwH, hwT, gs', hgs, hgsH, hcl⟩ := hout
    refine ⟨w', hw, hwH, (h w' hwH).1 hwT, gs', hgs, hgsH, fun g => ?_⟩
    rw [hcl g]
    constructor
    · rintro ⟨hg, hT⟩
      exact ⟨hg, (h _ (H.mul_mem hwH hg)).1 hT⟩
    · rintro ⟨hg, hT⟩
      exact ⟨hg, (h _ (H.mul_mem hwH hg)).2 hT⟩

end GroupIso.ThreeTensor.W3Cubic
