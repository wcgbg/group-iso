import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadTrans
import GroupIso.ThreeTensor.TTI2.Deep.G7P.Charge
import GroupIso.ThreeTensor.TTI2.Deep.W19NatSmall.Call

/-!
# The bad-tuple family: the progress of the children

The charge of the bad-tuple family of `tensor:affine-reduction` (with `tensor:field-quotient-alternative`(ii), and
`tensor:g7-centralizer-progress`; the charge, `tensor:g7-image-budget`): every new large
natural constituent of the operator argument `V_j` under the stabilizer `K` of a failing triple of
marks and of its observations has dimension at most `f (a - ⌊a/32⌋) ≤ (63/64) f a`.

* `bad_natSmall` (the mathematical core of `tensor:g7-centralizer-progress` with
  `tensor:field-quotient-alternative`(ii) for the balanced one-pair pattern): proved in
  `TTI2/Deep/W19NatSmall/` (`W19NatSmall.natSmall_of`). Its conclusion `W14G7P.NatSmall` is read
  on the outputs of the algorithms of `thm:group-1` (`W5Deep.flagA`) and `thm:large-component`
  (`W9Deep.lcAlg`) for the restricted call, through their specifications.
-/

namespace GroupIso.W18Bal

open GroupIso.W17Bal
open GroupIso.Deg2.Alg (CallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall zeroC)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (pairB balB)

/-- **The stabilizer of a failing triple and its observations has small new natural constituents
on the operator argument** (the mathematical core of
`tensor:g7-centralizer-progress`, statement of `tensor:g7-centralizer-progress`, proof of `tensor:g7-centralizer-progress`, with
`tensor:field-quotient-alternative`(ii), statement of `tensor:field-quotient-alternative`, proof of `tensor:field-quotient-alternative`, as used for the bad-tuple family of `tensor:affine-reduction`, and charged in `tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁`, every root parameter `R` and every
call `f` on which Step G7 runs, at the comparison `g = W9Deep.tCall C f` in the balanced one-pair
pattern (`balB`) after the direct tests, with source and target outside the explicitly tested
domain and with nonzero quotient-value maps, with unpaired argument `i` (paired arguments `j`,
`l`), every representation `ρ` of the call and the setting of `W17Bal.Bridge` (`D̂ = W12Cubic.Dh`,
`N₀` the first listed basis vector of `B_i`, `𝕂 = End_D̂(V_j)`): if `S` is a triple of marks of
`V_i` whose tuple algebra `⟨𝕂, T_x(ξ) N₀^{-1} : ξ ∈ S⟩` has no field quotient whose annihilator has
dimension at least `f (a - ⌊a/32⌋)` (`¬ W17Bal.TPass`), and `gs` generates exactly the stabilizer
`K` in `H` of the marks of `S` and of their contractions `T_x(ξ)` modulo the invariant pairings
`𝕂 N₀` (`W18Bal.FixB`), then for every `u ∈ H` the restricted comparison `qT g gs u` of the coset
`u K` (`(tensor:restricted-call)`) has only large natural constituents of dimension at most `63/64`
of `dim V_j` on the argument `j` (`W14G7P.NatSmall`).

For the complete stabilizer of the marks and observations, `tensor:g7-centralizer-progress`
supplies a subgroup `H₁` commuting with `B`. The new large natural types on the represented
summand occur among its simple `H₁`-subquotients (`tensor:g7-centralizer-progress`). Failure of the field
test bounds their prime-field dimensions by `f (n - r)`, for `n = a` and `r = ⌊a/32⌋`, by
`tensor:field-quotient-alternative`.

Proof (`W19NatSmall.natSmall_of`, `tensor:g7-centralizer-progress`, `tensor:field-quotient-alternative`). The third derived
subgroup `K^{(3)}` of `K` centralizes `B` (`W19NatSmall.derived_comm_tAlg`: `K` acts on the
finite field `𝕂` through its cyclic Galois group, then the multiplier `κ_h` of `N₀` and the shifts
`λ_k(h) ∈ 𝕂` of the operators are homomorphisms to abelian groups; this replaces the subgroup
`H_1 ≤ α^{-1}(Q) ∩ ker β` of the paper, which needs `lem:joint-separation` and
`lem:multiplicity-bound`). A large classical block `W_s ≅ X_s^{⊕ m}` of `K` on `V_j` has a local
component perfect modulo the block kernel, so the first copy of `X_s` is a simple subquotient of
`V_j` for `K^{(3)}` (`W19NatSmall.block_simple`, with `W7Deep.fp_irreducible`). If
`64 dim X_s > 63 d_j`, then `dim X_s > f (a - ⌊a/32⌋)` and `2 dim X_s > d_j`, and the least
`K^{(3)}`-invariant subspace covering this subquotient is killed or mapped bijectively onto itself
by every element of `B`, so `B` acts on it through a field and the triple passes
(`W19NatSmall.qpass_of_simple`, `tensor:field-quotient-alternative`).
The paper assumes `a ≥ 64` (`tensor:affine-reduction`, `tensor:g7-image-budget`); here `d_j = f a` with `a > 68` is
derived (`W19NatSmall.dj_big`): the large classical component of `V_j` (`W11Deep.G2Exit`, of
multiplicity one) consists of matrices commuting with `𝕂`, at most `p^{d_j a}` of them, and has
order above `p^{C d₀} ≥ p^{68 d_j}`.

All proved; no cited axiom beyond those of `thm:group-1` and `thm:large-component`. -/
theorem bad_natSmall : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
    zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
    exitIB C (tCall C f).1 = false → balB C (tCall C f).1 = true →
    inOmA C (tCall C f).1 (tCall C f).1.x = false →
    inOmA C (tCall C f).1 (tCall C f).1.y = false →
    nzA C (tCall C f) (tCall C f).1.x → nzA C (tCall C f) (tCall C f).1.y →
    ∀ i < 3, pairB C (tCall C f).1 i = true →
    ∀ (_ : Fact (tCall C f).1.field.p.Prime)
      (ρ : (i : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d i))
        (Fin ((tCall C f).1.d i)) (ZMod (tCall C f).1.field.p)),
      (tCall C f).1.RepOK (decFp (tCall C f).1.field.p) ρ →
    ∀ S : Fin 3 → Fin ((tCall C f).1.d i) → ZMod (tCall C f).1.field.p,
      ¬ TPass (Dh C (tCall C f) ρ) (ρ (othJ i))
        (vmat (decVec (decFp (tCall C f).1.field.p)
          ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)))
        (needT C (tCall C f).1 i)
        (slcN (tCall C f).1.d i (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D
          (tCall C f).1.x)) S →
    ∀ gs : List (List ℕ), PermsOK (tCall C f).1.m gs →
      (∀ σ, σ ∈ genGroup (tCall C f).1.m gs ↔ σ ∈ (tCall C f).1.H ∧
        ∃ h : (tCall C f).1.H, h.1 = σ ∧ FixB (Dh C (tCall C f) ρ) ρ i h S
          (fun k => con (slcN (tCall C f).1.d i (decVec (decFp (tCall C f).1.field.p)
            (tCall C f).1.D (tCall C f).1.x)) (S k))) →
    ∀ (u : List ℕ) (σ : Equiv.Perm (Fin (tCall C f).1.m)), PermRep (tCall C f).1.m u σ →
      σ ∈ (tCall C f).1.H →
      GroupIso.W14G7P.NatSmall C (tCall C f) (GroupIso.W11DeepT.qT (tCall C f) gs u) (othJ i) := by
  refine ⟨lcC1, fun C hC R f hf _ _ _ _ _ _ _ _ i _ hpB _ ρ hρ S hTP gs hgs hgen u σ hu hσ => ?_⟩
  obtain ⟨a, hda, ha68, hdD⟩ :=
    GroupIso.W19NatSmall.dj_big hC hf hρ (GroupIso.W16Jz.othJ_lt' i)
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have hirr : ∀ k < 3, IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  exact GroupIso.W19NatSmall.natSmall_of hC hg hf.init hirr hρ
    (setting_g hg hC hρ hirr (irrOn_g hC hf hρ) hpB) hda ha68 hdD hTP hgs hgen hu hσ

end GroupIso.W18Bal
