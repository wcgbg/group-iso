import GroupIso.ThreeTensor.TTI2.Deep.G2.AltCatA
import GroupIso.ThreeTensor.TTI2.Deep.G2.PadPres

/-!
# Step G2 for an alternating component: the presentation is a degree-2 presentation

`tensor:degree-two-exit` (the alternating case, with the presentation
`N ≅ q^{-1}(N)/ker q` of `tensor:degree-two-exit` and the verification of the catalogue conditions,
`tensor:degree-two-exit`).

* `altInst_pres`: from the data of `app:matrix-alternating-realization` (`RealOK`) with
  `3 a m ≤ 4 dim V_k` and `|μ(P)| ≤ p^{5 dim V_k}`, the presentation `altInst f.1 k o` of a call
  satisfying the invariant with `N ≠ 0` is a degree-2 presentation with evaluation arguments
  (`G2Pres κ β C`) for `κ ≥ 2`, `β ≥ 5`, `C ≥ 5`;
* `card_mrange_le_relIndex`: a homomorphism trivial on a normal subgroup `S` has at most
  `[P : S]` values (for `|μ(P)| ≤ [P : S] ≤ p^{5 dim V_k}`).
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2 (TInv ZeroN G2Pres)
open GroupIso.MatrixGroup (AltRealOut)
open GroupIso.W5Deep (matK)

/-- **A homomorphism trivial on a normal subgroup `S` of `P` has at most `[P : S]` values.** -/
theorem card_mrange_le_relIndex {G M : Type*} [Group G] [Monoid M] {P S : Subgroup G}
    [Finite P] (hn : (S.subgroupOf P).Normal) (μ : P →* M)
    (h1 : ∀ x : P, (x : G) ∈ S → μ x = 1) :
    Nat.card (MonoidHom.mrange μ) ≤ S.relIndex P := by
  have hle : S.subgroupOf P ≤ μ.ker := fun x hx => h1 x hx
  let φ := QuotientGroup.lift (S.subgroupOf P) μ hle
  have hsub : (MonoidHom.mrange μ : Set M) ⊆ Set.range φ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(x : P ⧸ S.subgroupOf P), rfl⟩
  calc Nat.card (MonoidHom.mrange μ) = Nat.card (MonoidHom.mrange μ : Set M) := rfl
    _ ≤ Nat.card (Set.range φ) := Nat.card_mono (Set.finite_range φ) hsub
    _ ≤ Nat.card (P ⧸ S.subgroupOf P) := Finite.card_range_le φ
    _ = S.relIndex P := rfl

section Pres

variable {R : TRoot} {f : CallSt} {k : ℕ} {o : AltRealOut}
  {π : (matK f.1 k).H →* Equiv.Perm (Fin o.1)}
  {μ : (matK f.1 k).H →* Matrix (Fin o.2.1) (Fin o.2.1) (ZMod f.1.field.p)}

/-- **The presentation of an alternating argument is a degree-2 presentation with evaluation
arguments** (`tensor:degree-two-exit`), given the data of `app:matrix-alternating-realization`. -/
theorem altInst_pres {κ β C : ℕ} (hκ : 2 ≤ κ) (hβ : 5 ≤ β) (hC : 5 ≤ C) (hf : TInv R f)
    (hz : ¬ ZeroN f) (hk : k < 3) (hr : RealOK f.1 k o π μ)
    (hdim : 3 * (o.1 * o.2.1) ≤ 4 * f.1.d k)
    (hμc : Nat.card (MonoidHom.mrange μ) ≤ f.1.field.p ^ (5 * f.1.d k)) :
    G2Pres κ β C f (altInst f.1 k o) := by
  have hs := GroupIso.W10DeepG2.dims_ge_three hf
  have hdk := GroupIso.W10DeepG2.d_pos hf hz hk
  refine ⟨⟨altBase_valid hf.shape hf.ok.1 hs hk hf.P_nil hr hdim, ?_,
    catA_ok hf.ok.1 hs hk hdk hr hdim hμc hκ hβ hC⟩, rfl, rfl, rfl,
    tr_altBase f.2 hf.ok.1 hf.shape hs hk hf.P_nil hr⟩
  intro c hc
  simp only [altInst, altBase, GroupIso.W10DeepG2.presShape, List.mem_singleton] at hc
  subst hc
  exact active_presShape hk

end Pres

end GroupIso.W11DeepG2
