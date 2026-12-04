import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Defs
import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Facts
import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Card
import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Cont
import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Nu
import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.PolyB

/-!
# The unbalanced one-pair pattern: the dimensions and the high-rank marked family

Two sub-steps of `tensor:g7-unbalanced-pairing` (`tensor:paired-pair-larger-unpaired-argument`) that the proof of
`W16Pair.unbalanced_alt` (`TTI2/Deep/W17Unbal/Main.lean`) uses, and the dimension facts
`pair_dims` built from the first:

* `pair_field_dim` (proved): in the unbalanced one-pair pattern, the invariant pairings have
  dimension `f ≤ b / 64` (`tensor:paired-pair-larger-unpaired-argument`, `tensor:g7-unbalanced-pairing`, with the threshold of `tensor:writing-pairing-maps-coordinates`, `tensor:affine-reduction`, and `tensor:pairing-coordinate-formulas`(iii), with
  its proof of `tensor:writing-pairing-maps-coordinates`): the large classical component `S` of `X` acts through the selected product
  (`W18Unbal.cont_D`), so it commutes with the commutant `𝔽` of that product, a field of order
  `p^f`; a matrix commuting with `𝔽` is `𝔽`-linear, so `|S| ≤ p^{b a}` with `b = f a`
  (`W18Unbal.card_comm_le`), while `|S| > p^{C d} ≥ p^{68 b}`; the equality of the dimensions of
  the two paired arguments is proved (`pair_dims_eq`, by Schur), and both together give
  `pair_dims`;
* `high_rank_family` (proved, modulo the degree-2 algorithm of §7): the high-rank marked family
  of case (iii) of the lemma (`tensor:g7-unbalanced-pairing`), proved by the algorithm `W18Unbal.hrWith`
  (`TTI2/Deep/W18Unbal/`: correctness `W18Unbal.hr_ok`, the count `W18Unbal.hr_count`,
  polynomial time `W18Unbal.hrWith_polyTime`, and the loss in `ν` of its cosets
  `W18Unbal.hr_nu_charge`, from `tensor:g7-offdiagonal-progress`).

Their statements follow the paper and keep all its hypotheses: the call reaches Step G7
(`W12G7.G7Hyp`), the direct tests have failed, and the pairing pattern is the unbalanced one-pair
pattern (`W16Pair.unbalB`).
-/

namespace GroupIso.W17Unbal

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL tCall zeroC lcC1)
open GroupIso.W11DeepT (locOf)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W14G7P (AltOut encAlt AltOK G7Charge)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Jz (eB)
open GroupIso.W16Pair (unbalAt unbalB)

/-- **The paired arguments have the same dimension** (`tensor:paired-pair-larger-unpaired-argument`: "let `X, Y` have
dimension `a` over `F`"): a nonzero invariant pairing between the arguments `j` and `l`, both
irreducible under the selected classical product (`W13Cover.arg_D`), is bijective (Schur,
`W16Jz.range_top`, `W16Jz.ker_bot`). -/
theorem pair_dims_eq {R : TRoot} {C : ℕ} (hC : lcC1 ≤ C) {f : CallSt} (hf : G7Hyp R C f)
    {i : ℕ} (hu : unbalAt C f.1 i = true) : f.1.d (othJ i) = f.1.d (othL i) := by
  have hg := hf.inv
  have : Fact f.1.field.p.Prime := ⟨hg.ok.1.1⟩
  have hv : f.1.ValidOver (decFp f.1.field.p) 3 := hg.ok.1.2.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hD : ∀ k < 3, GroupIso.W16Jz.IrrOn (GroupIso.W12Cubic.Dh C f ρ) (ρ k) := by
    intro k hk
    have hmult : ∀ sg w, GroupIso.W6Deep.locK f.1 k = some (sg, w) → w.length < 2 := by
      intro sg w hloc
      by_contra h2
      obtain ⟨-, -, -, hcls, hbig⟩ := hf.exit2 k hk
      exact hf.paper k hk ⟨sg, w, hloc, hcls, hbig, by omega⟩
    obtain ⟨hD, -⟩ := GroupIso.W13Cover.arg_D hg hk (hf.irr k hk) (hf.prim k hk) hC hf.init
      (hf.exit2 k hk) hmult hρ
    exact GroupIso.W16Jz.irrOn_of hD
  -- a nonzero invariant pairing
  have hpos : 0 < (GroupIso.W16Jz.bB C f.1 i).length := by
    unfold unbalAt at hu
    simp only [Bool.and_eq_true] at hu
    have := hu.1.1
    unfold GroupIso.W16Pair.pairB at this
    simpa [GroupIso.W16Jz.bB] using this
  set η := decVec (decFp f.1.field.p) (GroupIso.W16Jz.nB f.1 i)
    (GroupIso.W16Jz.bB C f.1 i)[0] with hη
  have hmem : η ∈ spanVecs (decFp f.1.field.p) (GroupIso.W16Jz.nB f.1 i)
      (GroupIso.W16Jz.bB C f.1 i) := Submodule.subset_span ⟨_, List.getElem_mem hpos, rfl⟩
  have hη0 : η ≠ 0 := by
    have hli := FpLA.kernel_linearIndependent (p := f.1.field.p)
      (GroupIso.W9Deep.bRows C f.1 (othJ i) (othL i)).length
      (f.1.d (othJ i) * f.1.d (othL i)) (GroupIso.W9Deep.bRows C f.1 (othJ i) (othL i))
    exact hli.ne_zero ⟨0, hpos⟩
  have hN := (GroupIso.W16Jz.span_bB hg hC hρ hf.irr i η).1 hmem
  have hN0 : GroupIso.W12Cubic.vmat η ≠ 0 := fun h => hη0 (GroupIso.W12Cubic.vmat.injective
    (by rw [h, map_zero]))
  have hj := othJ_lt i
  have hl := othL_lt i
  have hsurj := GroupIso.W16Jz.range_top (hD _ hj) hN hN0
  have hinj := GroupIso.W16Jz.ker_bot (hD _ hl) hN hN0
  have h1 : f.1.d (othJ i) ≤ f.1.d (othL i) := by
    have := LinearMap.finrank_range_le (Matrix.toLin' (GroupIso.W12Cubic.vmat η))
    rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at this
    exact this
  have h2 : f.1.d (othL i) ≤ f.1.d (othJ i) := by
    have := LinearMap.finrank_le_finrank_of_injective (f := Matrix.toLin'
      (GroupIso.W12Cubic.vmat η)) (fun x y h => hinj (by simpa [Matrix.toLin'_apply] using h))
    simpa using this
  omega

/-- **The invariant pairings have dimension at most `b/64`** (elementary: `tensor:paired-pair-larger-unpaired-argument`,
"let `F/F_p` have degree `f`, let `X, Y` have dimension `a` over `F` [...] Write `b = f a`"; the
threshold of `tensor:writing-pairing-maps-coordinates`, `tensor:affine-reduction`, "Choose the absolute large-component threshold
so that every paired natural space used below has dimension at least `64` over its defining
field"; and `tensor:pairing-coordinate-formulas`(iii), with its proof of `tensor:writing-pairing-maps-coordinates`: the invariant `F_p`-bilinear forms of a paired pair are `(y, z) ↦ Tr(t Q(y, z))`,
`t ∈ F`, so the space `B_i` of invariant pairings has dimension `f`).

For every threshold constant `C ≥ W9Deep.lcC1` and every call `f` on which Step G7 runs, if the
arguments `j = othJ i` and `l = othL i` are paired with the argument `i` of greater prime-field
dimension (`W16Pair.unbalAt`), then `64 dim B_i ≤ dim V_j` (`64 f ≤ f a`). In the paper, `V_j` is
the natural module of a large classical component `S` (`tensor:pairing-map-its-parameters`, `tensor:the-group-reductions`, with
multiplicity one since Step G5 does not apply); `dim B_i` is the `F_p`-dimension of the commutant
`F` of the selected classical product on `V_j` (`W16Jz.mulRight_bijective`), and `S` embeds in
`GL_a(F)`, of order below `p^{f a²} = p^{b a}`, while its central quotient has order above
`p^{C d} ≥ p^{68 b}`; so `a > 68`. In the proof, `S` acts through the selected product
(`W18Unbal.cont_D`), so it consists of matrices commuting with `F`, of which there are at most
`p^{b a}` (`W18Unbal.card_comm_le`). -/
theorem pair_field_dim {R : TRoot} {C : ℕ} (hC : lcC1 ≤ C) {f : CallSt} (hf : G7Hyp R C f)
    {i : ℕ} (hi : i < 3) (hu : unbalAt C f.1 i = true) :
    64 * eB C f.1 i ≤ f.1.d (othJ i) := by
  classical
  have _hi3 : i < 3 := hi
  have hg := hf.inv
  have : Fact f.1.field.p.Prime := ⟨hg.ok.1.1⟩
  have hp2 : 2 ≤ f.1.field.p := (Fact.out : f.1.field.p.Prime).two_le
  have hv : f.1.ValidOver (decFp f.1.field.p) 3 := hg.ok.1.2.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hmult : ∀ k < 3, ∀ sg w, GroupIso.W6Deep.locK f.1 k = some (sg, w) → w.length < 2 := by
    intro k hk sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hf.exit2 k hk
    exact hf.paper k hk ⟨sg, w, hloc, hcls, hbig, by omega⟩
  have hD : ∀ k < 3, GroupIso.W16Jz.IrrOn (GroupIso.W12Cubic.Dh C f ρ) (ρ k) := by
    intro k hk
    obtain ⟨hD, -⟩ := GroupIso.W13Cover.arg_D hg hk (hf.irr k hk) (hf.prim k hk) hC hf.init
      (hf.exit2 k hk) (hmult k hk) hρ
    exact GroupIso.W16Jz.irrOn_of hD
  have hj := othJ_lt i
  have hl := othL_lt i
  -- a nonzero invariant pairing
  have hpos : 0 < (GroupIso.W16Jz.bB C f.1 i).length := by
    unfold unbalAt at hu
    simp only [Bool.and_eq_true] at hu
    have := hu.1.1
    unfold GroupIso.W16Pair.pairB at this
    simpa [GroupIso.W16Jz.bB] using this
  set η := decVec (decFp f.1.field.p) (GroupIso.W16Jz.nB f.1 i)
    (GroupIso.W16Jz.bB C f.1 i)[0] with hη
  have hmem : η ∈ spanVecs (decFp f.1.field.p) (GroupIso.W16Jz.nB f.1 i)
      (GroupIso.W16Jz.bB C f.1 i) := Submodule.subset_span ⟨_, List.getElem_mem hpos, rfl⟩
  have hη0 : η ≠ 0 := by
    have hli := FpLA.kernel_linearIndependent (p := f.1.field.p)
      (GroupIso.W9Deep.bRows C f.1 (othJ i) (othL i)).length
      (f.1.d (othJ i) * f.1.d (othL i)) (GroupIso.W9Deep.bRows C f.1 (othJ i) (othL i))
    exact hli.ne_zero ⟨0, hpos⟩
  have hN := (GroupIso.W16Jz.span_bB hg hC hρ hf.irr i η).1 hmem
  have hN0 : GroupIso.W12Cubic.vmat η ≠ 0 := fun h => hη0 (GroupIso.W12Cubic.vmat.injective
    (by rw [h, map_zero]))
  -- the commutant `𝕂` of `D̂` on `V_j`: `|𝕂| = |B_i| = p^{dim B_i}`
  set E := GroupIso.W16Jz.commSub (GroupIso.W12Cubic.Dh C f ρ) (ρ (othJ i)) with hE
  have hEu : ∀ X : E, IsUnit X ∨ X = 0 := fun X => by
    by_cases hX : X = 0
    · exact Or.inr hX
    · exact Or.inl (GroupIso.W16Jz.isUnit_of_mem_comm (hD _ hj) X hX)
  have hcardE : Nat.card E = f.1.field.p ^ eB C f.1 i := by
    rw [Nat.card_congr (Equiv.ofBijective _
      (GroupIso.W16Jz.mulRight_bijective (hD _ hj) (hD _ hl) hN hN0))]
    have := Fintype.ofFinite (GroupIso.W16Jz.pairSp (GroupIso.W12Cubic.Dh C f ρ) (ρ (othJ i))
      (ρ (othL i)))
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod f.1.field.p), ZMod.card,
      GroupIso.W16Jz.eB_eq_finrank hg hC hρ hf.irr i]
  obtain ⟨a, hpa, hcomm⟩ := GroupIso.W18Unbal.card_comm_le E hEu
  rw [ZMod.card, hcardE, ← pow_mul] at hpa
  have hda : f.1.d (othJ i) = eB C f.1 i * a := Nat.pow_right_injective hp2 hpa
  rw [ZMod.card] at hcomm
  -- the large classical component `S` of `V_j` acts through `D̂`, so commutes with `𝕂`
  obtain ⟨hbig, hdD, hcont⟩ := GroupIso.W18Unbal.cont_D hg hj (hf.irr _ hj) (hf.prim _ hj) hC
    hf.init (hf.exit2 _ hj) (hmult _ hj) hρ
  let lin : GroupIso.W13Cover.locS f (othJ i) →
      ((Fin (f.1.d (othJ i)) → ZMod f.1.field.p) →ₗ[ZMod f.1.field.p]
        (Fin (f.1.d (othJ i)) → ZMod f.1.field.p)) := fun q => q.1.val
  let φ : GroupIso.W13Cover.locS f (othJ i) →
      {M : Matrix (Fin (f.1.d (othJ i))) (Fin (f.1.d (othJ i))) (ZMod f.1.field.p) //
        ∀ X ∈ E, M * X = X * M} := fun q =>
    ⟨LinearMap.toMatrix' (lin q), by
      obtain ⟨h, hDh, hq⟩ := hcont q q.2
      have e : lin q = Matrix.toLin' (ρ (othJ i) h) := by
        rw [← GroupIso.W5Deep.rhoU_apply]; exact congrArg Units.val hq.symm
      rw [e, LinearMap.toMatrix'_toLin']
      intro X hX
      exact hX h ((GroupIso.W12Cubic.mem_Dh).2 hDh)⟩
  have hφ : Function.Injective φ := by
    intro q q' hqq
    have e := LinearMap.toMatrix'.injective (congrArg Subtype.val hqq)
    exact Subtype.ext (Units.ext e)
  have hfin : Finite {M : Matrix (Fin (f.1.d (othJ i))) (Fin (f.1.d (othJ i))) (ZMod f.1.field.p) //
      ∀ X ∈ E, M * X = X * M} := Subtype.finite
  have hlt : f.1.field.p ^ (68 * f.1.d (othJ i)) < f.1.field.p ^ (f.1.d (othJ i) * a) := by
    calc f.1.field.p ^ (68 * f.1.d (othJ i))
        ≤ f.1.field.p ^ (C * GroupIso.Deg2.Alg.origDim f) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (le_trans GroupIso.W9Deep.le_lcC1 hC) hdD)
      _ < Nat.card (GroupIso.W13Cover.locS f (othJ i)) := hbig
      _ ≤ _ := Nat.card_le_card_of_injective φ hφ
      _ ≤ _ := hcomm
  have h68 : 68 * f.1.d (othJ i) < f.1.d (othJ i) * a :=
    (Nat.pow_lt_pow_iff_right (by omega)).1 hlt
  have ha : 68 < a := by
    rw [Nat.mul_comm] at h68
    exact Nat.lt_of_mul_lt_mul_left h68
  rw [hda]
  exact Nat.mul_le_mul_left _ (by omega) |>.trans_eq' (Nat.mul_comm _ _)

/-- **The dimensions of the paired arguments and of the invariant pairings** (`tensor:paired-pair-larger-unpaired-argument`, `tensor:writing-pairing-maps-coordinates`): `dim V_j = dim V_l = b` (`pair_dims_eq`) and
`64 dim B_i ≤ b` (`pair_field_dim`). -/
theorem pair_dims {R : TRoot} {C : ℕ} (hC : lcC1 ≤ C) {f : CallSt} (hf : G7Hyp R C f) {i : ℕ}
    (hi : i < 3) (hu : unbalAt C f.1 i = true) :
    f.1.d (othJ i) = f.1.d (othL i) ∧ 64 * eB C f.1 i ≤ f.1.d (othJ i) :=
  ⟨pair_dims_eq hC hf hu, pair_field_dim hC hf hi hu⟩

/-- **The high-rank marked family** (`tensor:g7-unbalanced-pairing`(iii),
proof of `tensor:g7-unbalanced-pairing`; with `tensor:g7-offdiagonal-progress` and
`transport:degree-two-evaluation`; the charge, `tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `algH` such that, for every root parameter `R` and every call `f` on which Step G7 runs,
at the comparison `g = W9Deep.tCall C f`, if the listed translations are not all zero, both
direct tests of `tensor:affine-direct-exits` fail, the pairing pattern is the unbalanced one-pair
pattern (`W16Pair.unbalB`), and both tensors have a mark `v ∈ X` of compressed rank at least
`dim X / 64` (`hiB`; `tensor:g7-unbalanced-pairing`: "If precisely one tensor has such a pair, return
emptiness. Otherwise, if one exists, fix a source pair `(v, w)` and enumerate its orbit under
`H`"), then `algH g` is a correct outcome (`W14G7P.AltOK`) with the charge of the paper
(`W14G7P.G7Charge`): at most `p^{2b}` candidate cosets `r_ξ u K` of one proper subgroup of `H`,
found by the degree-2 comparisons of the compressed observations
`D_{v,w}(ρ_k T + c_k) = k_C D_{v,w}(T) k_Y^{-1}` under `H_0 = Stab_H(v, w)`, with the whole
tensor equation retained in each coset (`(tensor:restricted-call)`), and in each of them the
distinct-natural-type dimension sum `ν` decreases by at least `r / 2 ≥ b / 128`
(`W14G7P.NuCharge`, `tensor:g7-unbalanced-pairing`), or emptiness.

Proved with `C₁ = max lcC1 C_ν` by the algorithm `W18Unbal.hrWith alg2 C`, for an algorithm
`alg2` of `transport:degree-two-evaluation` (`r = 2`, `κ = β = 0`): one degree-2 comparison of
`(v, D_{v,w}(T))` with `(v', D_{v',w'}(T'))` per candidate target pair, as in Step T1 (in place
of the orbit enumeration with lifts `r_ξ`; the common group `K = Stab_H(v, D_{v,w}(T))` of the
cosets contains the group `Stab_{H_0}(D_{v,w}(T))` of the paper, possibly strictly, see
`TTI2/Deep/W18Unbal/Alg.lean`), with
`D_{v,w}(T) = T(v, -) ∘ P_{v,w}` computed through the `𝔽`-line `{x : N₀ x ∈ 𝔅 w}`
(`TTI2/Deep/W18Unbal/Proj.lean`). Correctness is `W18Unbal.hr_ok` (with `pair_dims`), the count
of cosets `W18Unbal.hr_count`, polynomial time `W18Unbal.hrWith_polyTime`, and the loss in `ν`
`W18Unbal.hr_nu_charge` (proved). -/
theorem high_rank_family : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ algH : CallSt → AltOut,
    ComputableInPolyTime algH encCallSt encAlt ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → unbalB C (tCall C f).1 = true →
      hiB C (tCall C f).1 (tCall C f).1.x = true → hiB C (tCall C f).1 (tCall C f).1.y = true →
      AltOK R (tCall C f) (algH (tCall C f)) ∧
        ((algH (tCall C f)).1 = none →
          G7Charge C (tCall C f) (locOf (tCall C f) (algH (tCall C f)).2)) := by
  obtain ⟨C₁, hν⟩ := GroupIso.W18Unbal.hr_nu_charge
  obtain ⟨C₀, hC₀⟩ := GroupIso.Deg2.transport_degree_two_evaluation 2 0 0
  obtain ⟨alg2, hpt, hspec⟩ := hC₀ C₀ le_rfl
  refine ⟨max lcC1 C₁, fun C hC => ?_⟩
  have hC1 : lcC1 ≤ C := le_trans (le_max_left _ _) hC
  refine ⟨GroupIso.W18Unbal.hrWith alg2 C, GroupIso.W18Unbal.hrWith_polyTime hC1 hpt,
    fun R f hf hz hx hexit hun hbx hby => ?_⟩
  obtain ⟨hi, hu⟩ := GroupIso.W17Unbal.uIdx_spec hun
  obtain ⟨hdl, hdim⟩ := pair_dims hC1 hf hi hu
  refine ⟨GroupIso.W18Unbal.hr_ok C₀ hspec hC1 hf hun hdim hbx, fun _ pl hpl => ?_⟩
  right; right
  exact ⟨GroupIso.W18Unbal.hr_count hun hdl pl hpl,
    hν C (le_trans (le_max_right _ _) hC) C₀ alg2 hspec R f hf hz hx hexit hun hbx hby pl hpl⟩

end GroupIso.W17Unbal
