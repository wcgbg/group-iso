import GroupIso.ThreeTensor.Alg3.CubicDefs
import GroupIso.ThreeTensor.Alg3.CubicTgtDetect

/-!
# The cubic targets (`cubic:detection`)

`tensor:cubic-targets-semisimple-comparison` (`cubic:detection`), as used at `tensor:completing-equation-m` in the proof of
`thm:deg3`, for the comparison on the semisimple head in the cover (`Alg3.HeadInst`).

* `tgtOf y T`: a pairing instance `T` read over the field and the group `Ĥ` of `y` (as
  `withGroup`); its tensor module is a target `T_j = X₁^* ⊗ X₂^* ⊗ X₃^*` and its denominator `P` is
  the pairing submodule `J(T_j)`, so `C_j = T_j/J(T_j)`.
* `HomOK y ρ T ρT f`: the matrix `f : Z → T_j` induces an `Ĥ`-map `M = N/P → C_j`: `f(P) ≤ J(T_j)`
  and `f(L_g v) ≡ g·f(v)` modulo `J(T_j)` for `v ∈ N`.
* `cubic_detection` (reduced): the targets of `cubic:detection` are computable in polynomial
  time, are valid instances of `cubic:pairing-transport`, have vanishing first cohomology for the
  cocycles that occur, and detect every simple type of `M` outside `𝓛₂`. The construction and its
  polynomial time, the validity of the targets and the detection argument of
  `cubic:head-detection` are proved (`Alg3/CubicTgt*.lean`, namespace `GroupIso.W4Cubic`); the
  natural modules are irreducible over `F_p` (`W4Cubic.natural_module_irreducible`, which bounds
  the dimension of the invariant forms), and `W4Cubic.cubic_targets_h1` (`H^1(D, C_j) = 0`) is
  proved from the defining-field statement `GroupIso.Classical.tensor_cubic_one_factor` by
  prime-field descent (`W5Cubic.fp_cubic_h1`, `W5Cubic.fp_cubic_h1_one`);
  `W4Cubic.cubic_targets_detect` (every simple type outside `𝓛₂` embeds in a target) is proved
  modulo `W8Cubic.fp_detect_two_one` (targets with two positions on one factor and the third
  on another, `cubic:independent-factors`; `ThreeTensor/Alg3/W8Cubic/*.lean`).
* `targets_h1`: the second property, from `W4Cubic.cubic_targets_h1`.

`GroupIso.ThreeTensor.cubic_detection_L2` (`ThreeTensor/F2Tens/DetectL2.lean`) further adds the
clause "no type in `𝓛₂` embeds in any `C_j`" (`cubic:detection`; `F2Tens.tgt_no_L2`).
`GroupIso.ThreeTensor.cubic_detection_full` (`ThreeTensor/F1Tens/CubicH0.lean`) adds the clause
`C_j^D = 0` (`cubic:detection`; `F1Tens.tgt_h0`, from `W12Cubic.fp_cubic_h0`).
-/

namespace GroupIso.ThreeTensor.W3Cubic

open Turing.MultiTapeTM GroupIso Matrix
open GroupIso.ThreeTensor.Alg3 (HeadInst)

/-- The pairing instance `T` read over the field and the group `Ĥ` of `y`. -/
abbrev tgtOf (y : HeadInst) (T : PairingInst) : PairingInst :=
  withGroup (Alg2.hGrp y.base) { T with base := { T.base with field := y.base.field } }

/-- **An `Ĥ`-map `M = N/P → C = T/J`, as a matrix** `f : Z → T`: `f(P) ≤ J` and, for `v ∈ N` and
`g ∈ Ĥ`, `f(L_g v) - g·f(v) ∈ J`, where `J` is the denominator of the target `tgtOf y T` and
`g·` its action (the representations `ρT`). -/
def HomOK (y : HeadInst)
    (ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p))
    (T : PairingInst)
    (ρT : (i : ℕ) → (tgtOf y T).base.H →* Matrix (Fin ((tgtOf y T).base.d i))
      (Fin ((tgtOf y T).base.d i)) (ZMod y.p))
    (f : Matrix (Fin (tgtOf y T).base.D) (Fin y.base.D) (ZMod y.p)) : Prop :=
  (∀ v ∈ y.base.Psp (decFp y.p), f *ᵥ v ∈ (tgtOf y T).base.Psp (decFp y.p)) ∧
    ∀ g : y.base.H, ∀ v ∈ y.base.Nsp (decFp y.p),
      f *ᵥ (y.base.L ρ g *ᵥ v) - (tgtOf y T).base.L ρT g *ᵥ (f *ᵥ v) ∈
        (tgtOf y T).base.Psp (decFp y.p)

/-- A computed target, read over the field and the group of `y`, is itself. -/
theorem tgtOf_tgtInst (y : HeadInst) (τ : W4Cubic.Trip) :
    tgtOf y (W4Cubic.tgtInst y τ) = W4Cubic.tgtInst y τ := rfl

/-- **The second property of `cubic:detection` for a computed target**: for an `Ĥ`-map
`f : M → C_j` and a translation lift `ĉ` of `y`, `f ∘ ĉ` is a coboundary modulo `J(T_j)`
(`tensor:completing-equation-m`), from `W4Cubic.cubic_targets_h1`: `f ∘ ĉ` is a cocycle modulo `J`
(`HomOK`), and it lies in `J` on the elements acting trivially on the natural modules
(`HeadInst.Valid.kernel`), so it is inflated from `D`. -/
theorem targets_h1 {y : HeadInst} (hy : y.Valid) (hnt : y.NonTrivial) {τ : W4Cubic.Trip}
    (hτ : W4Cubic.TripOK y.natDims.length τ)
    {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p)}
    (hρ : y.base.RepOK (decFp y.p) ρ)
    {ρT : (i : ℕ) → (W4Cubic.tgtInst y τ).base.H →*
      Matrix (Fin ((W4Cubic.tgtInst y τ).base.d i))
        (Fin ((W4Cubic.tgtInst y τ).base.d i)) (ZMod y.p)}
    (hρT : (W4Cubic.tgtInst y τ).base.RepOK (decFp y.p) ρT)
    {f : Matrix (Fin (W4Cubic.tgtInst y τ).base.D) (Fin y.base.D) (ZMod y.p)}
    (hf : HomOK y ρ (W4Cubic.tgtInst y τ) ρT f) {ch : y.base.H → Fin y.base.D → ZMod y.p}
    (hch : y.base.CocycleOK (decFp y.p) ρ ch) :
    ∃ b, ∀ g : y.base.H, f *ᵥ ch g - ((W4Cubic.tgtInst y τ).base.L ρT g *ᵥ b - b) ∈
      (W4Cubic.tgtInst y τ).base.Psp (decFp y.p) := by
  obtain ⟨ρN, hρN⟩ := hy.natRep
  refine W4Cubic.cubic_targets_h1 hy hnt hτ hρN hρT (fun g => f *ᵥ ch g) (fun g h => ?_)
    (fun g hg => ?_)
  · have e : f *ᵥ ch (g * h) - (f *ᵥ ch g + (W4Cubic.tgtInst y τ).base.L ρT g *ᵥ (f *ᵥ ch h)) =
        f *ᵥ (ch (g * h) - (ch g + y.base.L ρ g *ᵥ ch h)) +
          (f *ᵥ (y.base.L ρ g *ᵥ ch h) - (W4Cubic.tgtInst y τ).base.L ρT g *ᵥ (f *ᵥ ch h)) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add]
      abel
    rw [e]
    exact Submodule.add_mem _ (hf.1 _ (hch.2.1 g h)) (hf.2 g _ (hch.1 h))
  · exact hf.1 _ ((hy.kernel ρ hρ ρN hρN g hg).2 ch hch)

/-- **The cubic targets** (`cubic:detection`, proof of `cubic:detection`, in the
setting of the head, `thm:deg3`, `tensor:completing-equation-m`; with `cubic:head-detection`, and the annihilator argument of `cubic:low-presentation`).
There is a polynomial-time algorithm that computes, from a valid `HeadInst` `y` with `D ≠ 1`, a
list of targets `C_j = T_j/J(T_j)`: instances of `cubic:pairing-transport` over
the field and the group `Ĥ` of `y`, whose tensor module `T_j` is a tensor product of three natural
or dual modules and whose denominator is the pairing submodule `J(T_j)` (`tensor:defining-fields-prime-field-pairing-coordinates`:
`B_i = (X_j^* ⊗ X_k^*)^D`, so that `Σ_i dim B_i = O(d)`). Their points are irrelevant. They
satisfy:

1. each target is a valid instance of `cubic:pairing-transport` over `Ĥ`;
2. `H^1(D, C_j) = 0` for the cocycles that occur: for an `Ĥ`-map `f : M → C_j` (`HomOK`) and a
   translation lift `ĉ` of `y` (a cocycle modulo `P`), `f ∘ ĉ` is a coboundary modulo `J(T_j)`
   (`cubic:detection`; the covering kernel acts trivially on `M` with zero cocycle,
   `HeadInst.Valid.kernel`, so `f ∘ ĉ` is inflated from `D`);
3. detection: the common kernel `M₂` of all `Ĥ`-maps `M → C_j` (over all targets) consists of the
   simple summands of `M` whose types lie in `𝓛₂` (`cubic:head-detection`, since every simple type
   of the degree-three tensor modules outside `𝓛₂` embeds in some `C_j`, `cubic:detection`),
   so that every element of the group algebra annihilating the tensor module `W₂` of degree at
   most two on the natural modules annihilates `M₂` (the hypothesis `LowOK` of
   `cubic:low-presentation`).

Proof (reduced): the algorithm is `W4Cubic.cubicTargets` (all triples of natural or dual slots,
`cubic:detection`; the invariant forms and the pairing submodule by linear algebra), in
polynomial time by `W4Cubic.cubicTargets_polyTime`. (1) is `W4Cubic.tgt_valid`, from the
dimension bound `W4Cubic.natural_forms_finrank` (Schur's bound, from the irreducibility
`W4Cubic.natural_module_irreducible` of the natural modules over `F_p`, proved); (2) is
`targets_h1`,
from `W4Cubic.cubic_targets_h1` (proved, through `GroupIso.Classical.tensor_cubic_one_factor`);
(3) is `W4Cubic.targets_detect` (the argument of
`cubic:head-detection` on the semisimple head) with `W₂ = W4Cubic.lowShape`, from
`W4Cubic.cubic_targets_detect` (proved modulo `W8Cubic.fp_detect_two_one`). -/
theorem cubic_detection :
    ∃ targ : HeadInst → List PairingInst,
      ComputableInPolyTime targ HeadInst.enc (encList PairingInst.enc) ∧
      ∀ y : HeadInst, y.Valid → y.NonTrivial →
        (∀ T ∈ targ y, (tgtOf y T).Valid) ∧
        (∀ T ∈ targ y, ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ρT,
          (tgtOf y T).base.RepOK (decFp y.p) ρT → ∀ f, HomOK y ρ T ρT f → ∀ ch,
            y.base.CocycleOK (decFp y.p) ρ ch → ∃ b, ∀ g : y.base.H,
              f *ᵥ ch g - ((tgtOf y T).base.L ρT g *ᵥ b - b) ∈ (tgtOf y T).base.Psp (decFp y.p)) ∧
        ∃ shape₂ : TensorShape, shape₂.degree ≤ 2 ∧
          (∀ c ∈ shape₂, ∀ f ∈ c, f.idx < y.natDims.length) ∧
          ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ρN, y.NatRepOK ρN → ∀ c : y.base.H →₀ ZMod y.p,
            (c.sum fun g a => a • shapeMat y.p y.nd (fun k => ρN k g) shape₂) = 0 →
            ∀ v ∈ y.base.Nsp (decFp y.p),
              (∀ T ∈ targ y, ∀ ρT, (tgtOf y T).base.RepOK (decFp y.p) ρT → ∀ f,
                HomOK y ρ T ρT f → f *ᵥ v ∈ (tgtOf y T).base.Psp (decFp y.p)) →
              (c.sum fun g a => a • (y.base.L ρ g).mulVec v) ∈ y.base.Psp (decFp y.p) := by
  refine ⟨W4Cubic.cubicTargets, W4Cubic.cubicTargets_polyTime, fun y hy hnt => ⟨?_, ?_, ?_⟩⟩
  · intro T hT
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    exact W4Cubic.tgt_valid hy (W4Cubic.tripOK_of_mem hτ)
  · intro T hT ρ hρ ρT hρT f hf ch hch
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    exact targets_h1 hy hnt (W4Cubic.tripOK_of_mem hτ) hρ hρT hf hch
  · refine ⟨W4Cubic.lowShape y.natDims.length, W4Cubic.lowShape_degree _,
      W4Cubic.lowShape_factors _, fun ρ hρ ρN hρN c hc v hv hall => ?_⟩
    refine W4Cubic.targets_detect hy hnt hρ hρN c hc hv fun τ hτ ρT hρT f hfP hfeq => ?_
    exact hall (W4Cubic.tgtInst y τ) (List.mem_map.2 ⟨τ, hτ, rfl⟩) ρT hρT f ⟨hfP, hfeq⟩

end GroupIso.ThreeTensor.W3Cubic
