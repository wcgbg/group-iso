import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.KerRun
import GroupIso.ThreeTensor.TTI2.Deep.W17Ker.Kernel
import GroupIso.ThreeTensor.TTI2.Deep.W18KerC.Glue
import GroupIso.ThreeTensor.TTI2.Deep.W18KerR.Insert

/-!
# The translations of the kernel on the calls of a run: the local statement

The restriction of the translations to the kernel in the proof of `tensor:affine-normalization`
(`tensor:restriction-c-r`, with `struct:flag-translations`, and `tensor:insertion-support`(ii)), used by `W3Deep.g7_run_facts` (field `RunCore.kern`).

The paper proves `KerTrans` (`W11Deep.KerTrans`: the translation of every `h ∈ H` acting trivially
on the three arguments lies in `J(Z)`) on a call reaching Step G6 from two facts about the call: the
group acts on the original spaces `U_a^*`, the arguments being subquotients of them with the
induced action and the translations induced from the call's data (`tensor:state`), and the
selected classical product `D` acts on every composition factor of the original spaces by natural,
dual or twisted natural modules and trivial modules (`thm:large-component`, `tensor:restriction-c-r`).
On the calls of a run the first fact is the invariant `W13Glue.KerI` (the elements acting
trivially on the original spaces act trivially on the arguments and have translations in `P`), and
the second needs the original spaces to be small compared with the threshold `T_cl = p^{C d}`: the
stored original dimension is `d = 2 Σ_a dim U_a` (`OrigEq`; `tensor:tensor-reduction`, `tensor:group-details`:
`d = 2e(n_1+n_2+n_3)` for the initial arguments, whose dimensions are the initial reference
dimensions, `tensor:the-tensor-reductions`).

* `OrigEq f`: on an initialized call with `N ≠ 0`, the stored original dimension is exactly twice
  the total dimension of the modules carrying the original spaces (`W12Glue.origSum`). The
  invariant `W12Glue.OrigInv` asserts the inequality `d ≤ 2 Σ_a dim U_a`; the equality holds as
  well, and the reverse inequality is what the local statement needs.
* `origEq_root`, `origEq_initChild`, `origEq_resetChild`, `origEq_of_carries`, `origEq_trivFib`,
  `origEq_of_zero`, `child_origEq`: the invariant holds along a run (as `W12Glue.child_origInv`).
* `kerR_trans`: the translations of the kernel `R` of the action on the composition factors of
  the original spaces (`W17Ker.rSub`) lie in `J(Z)` (`tensor:restriction-c-r`); proved (wave 18) as
  `W18KerR.kerR_trans_core` from the composition factors of the translations of `R`
  (`W18KerR.kerR_compFactors`, `struct:flag-translations`, proved) and the step
  `W18KerR.kerR_insertion` (`thm:large-component` and `tensor:insertion-support`(ii)), proved
  since wave 21.
* `kerComm_mod_R` (proved, wave 18, `TTI2/Deep/W18KerC/`): `[D̂, K] ≤ R [K, K]`, the large
  classical components centralizing `K/R` (the passage from `R` to `K`, not written out in the
  paper).
* `kerComm_local`: the commutators `[d, k]` of the preimage `D̂` of the selected classical product
  with the kernel `K` of the action on the arguments have translations in `J(Z)`; proved (wave 17)
  from `kerR_trans` and `kerComm_mod_R`, with `R ≤ K` (`W17Ker.rSub_trivial`, `tensor:pairing-map-its-parameters`) and the additivity of the translations on `K` (`W17Ker.ch_sup_mem`).
* `ch_comm`: `ĉ_{d k d⁻¹ k⁻¹} = ρ_d(ĉ_k) - ĉ_k` for an exact cocycle and `k` acting trivially on `Z`.
* `kerTrans_local`: the local statement, proved from `kerComm_local` by `(Z/J(Z))^D = 0`
  (`W11Deep.g6_cubic`, `tensor:cubic-cohomology`).
-/

namespace GroupIso.W16RunFacts

open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ plR IsRoot rootBook)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (initChild resetChild G5Stage)
open GroupIso.W12Glue (OrigInv origSum OrigKids)
open Matrix

/-- **The stored original dimension is twice the dimension of the original spaces**
(`tensor:tensor-reduction`, `tensor:group-details`: `d = 2e(n_1+n_2+n_3)` is twice the total dimension of the initial
arguments, which are the original spaces, `tensor:the-tensor-reductions`: `a_i = dim A_i` in the initial call; `tensor:state`:
later calls carry the original spaces): on an initialized
call with `N ≠ 0`, `d₀ = 2 Σ_a dim U_a`, the dimensions of the modules carrying the original spaces
(`W12Glue.origSum`). -/
def OrigEq (f : CallSt) : Prop :=
  Initialized f → ¬ ZeroN f → origDim f = 2 * origSum f

/-- An initial call is not initialized. -/
theorem origEq_root {R : TRoot} {f : CallSt} (h : IsRoot R f) : OrigEq f := fun hi _ => by
  exfalso; rw [Initialized, h.book] at hi; simp [rootBook] at hi

/-- The comparison of the first step of an uninitialized call listing its three arguments:
`d₀ = 2 Σ_i dim A_i`. -/
theorem origEq_initChild {f : CallSt} (h : OrigInv f) (hi : ¬ Initialized f) :
    OrigEq (initChild f) := by
  intro _ hz
  have hz' : ¬ ZeroN f := hz
  have h3 := h.1 hi hz'
  simp only [origDim, initChild, bookWith, origSum, origIdx]
  have h6 : ¬ f.1.dims.length = 6 := by omega
  simp [h6]

/-- The call of Step G3 keeps the comparison and `d₀`. -/
theorem origEq_resetChild {f : CallSt} (h : OrigEq f) (hi : Initialized f) :
    OrigEq (resetChild f) := fun _ hz => h hi hz

/-- **A call carrying the original spaces of its parent, with the bookkeeping of the parent,
inherits the invariant.** -/
theorem origEq_of_carries {R : TRoot} {f q : CallSt} (h : OrigEq f) (hi : Initialized f)
    (hz : ¬ ZeroN f) (hc : CarriesOrig R f q) (hb : q.2 = f.2) : OrigEq q := by
  intro _ _
  have hd : origDim q = origDim f := by simp only [origDim, hb]
  have hs : origSum q = origSum f := by
    simp only [origSum, origIdx, hc.len, ↓reduceIte]
    rw [hc.dim 0 (by norm_num), hc.dim 1 (by norm_num), hc.dim 2 (by norm_num)]
    rfl
  rw [hd, hs]
  exact h hi hz

/-- A trivial fibre has stored original dimension `0` and zero arguments. -/
theorem origEq_trivFib (x : FibIn) : OrigEq (trivFib x) := fun _ _ => by
  simp [origDim, origSum, origIdx, trivFib, trivBook, trivInst, QTMTInst.d]

theorem origEq_of_zero {f : CallSt} (hz : ZeroN f) : OrigEq f := fun _ h => absurd hz h

/-- **The children of a call with the invariants `OrigInv` and `OrigEq` have `OrigEq`**, for a
dispatcher whose Steps G1 and G4 meet their specifications and whose Steps G5–G7 and T0–T4 have
children carrying the original spaces (`W12Glue.OrigKids`) on the calls satisfying `P`; as
`W12Glue.child_origInv`. -/
theorem child_origEq {R : TRoot} {A : Algs} (P : CallSt → Prop) (h1 : G1Spec A.g1 A.fib1)
    (h4 : G4Spec A.g4 A.fib4)
    (h5 : ∀ f, TInv R f → P f → OrigInv f → G5Stage A f → OrigKids R A.g5 A.fib5 f)
    {g : CallSt} (hg : TInv R g) (hP : P g) (hinv : OrigInv g) (heq : OrigEq g) {pl : TPlan}
    (hpl : (A.loc g).1 = some pl) :
    (∀ j < pl.1.length, OrigEq (plQ g pl j)) ∧
    (∀ j < pl.1.length, ∀ a gs, PostT R (plQ g pl j) (some (a, gs)) →
      OrigEq (A.fib (g, j, (a, gs)))) := by
  by_cases hib : initB g = true
  swap
  · have hi : ¬ Initialized g := fun h => hib (initB_iff.2 h)
    have hpl' : pl = ([idL g.1.m], [initChild g]) := by
      simp [Algs.loc, hib, initLoc, oneLoc] at hpl; rw [← hpl]; rfl
    subst hpl'
    refine ⟨fun j hj => ?_, fun j hj a gs _ => ?_⟩
    · have : j = 0 := by simpa using hj
      subst this
      exact origEq_initChild hinv hi
    · have : A.fib (g, j, (a, gs)) = trivFib (g, j, (a, gs)) := by simp [Algs.fib, hib]
      rw [this]; exact origEq_trivFib _
  have hi : Initialized g := initB_iff.1 hib
  have hz : zeroB g = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    simp [Algs.loc, hib, h, zeroLoc] at hpl
  have hnz : ¬ ZeroN g := fun h => by rw [(zeroB_iff hg).2 h] at hz; cases hz
  have hloc : A.loc g = A.afterZero g := by simp [Algs.loc, hib, hz]
  have hfib : ∀ x : FibIn, x.1 = g → A.fib x = A.fibZero x := fun x hx => by
    subst hx; simp [Algs.fib, hib, hz]
  have hcar : ∀ q, CarriesOrig R g q → q.2 = g.2 → OrigEq q := fun q hc hb =>
    origEq_of_carries heq hi hnz hc hb
  obtain ⟨-, -, h1f⟩ := h1
  obtain ⟨h1n, h1s⟩ := h1f R g hg hi hnz
  rw [hloc] at hpl
  unfold Algs.afterZero at hpl
  rcases hg1 : A.g1 g with _ | o
  · rw [hg1] at hpl
    simp only [Option.elim_none] at hpl
    have hirr := h1n.1 hg1
    unfold Algs.afterG1 at hpl
    rcases hg2 : A.g2p g with _ | J
    · rw [hg2] at hpl
      simp only [Option.elim_none] at hpl
      unfold Algs.afterG2 at hpl
      by_cases hs : smallerB g = true
      · simp only [hs, ↓reduceIte] at hpl
        have hpl' : pl = ([idL g.1.m], [resetChild g]) := by
          simp [resetLoc, oneLoc] at hpl; exact hpl.symm
        subst hpl'
        refine ⟨fun j hj => ?_, fun j hj a gs _ => ?_⟩
        · have : j = 0 := by simpa using hj
          subst this
          exact origEq_resetChild heq hi
        · rw [hfib _ rfl]
          simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hs,
            ↓reduceIte]
          exact origEq_trivFib _
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hpl
        have hns : ¬ SmallerNow g := fun h => hs (smallerB_iff.2 h)
        obtain ⟨-, -, h4f⟩ := h4
        obtain ⟨h4n, h4s⟩ := h4f R g hg hi hnz hirr
        rcases hg4 : A.g4 g with _ | o
        · rw [hg4] at hpl
          simp only [Option.elim_none] at hpl
          have hst : G5Stage A g := ⟨hi, hnz, hirr, hg2, hns, h4n.1 hg4⟩
          obtain ⟨hq, hf⟩ := h5 g hg hP hinv hst pl hpl
          refine ⟨fun j hj => hcar _ (hq j hj).1 (hq j hj).2, fun j hj a gs hpost => ?_⟩
          rw [hfib _ rfl]
          simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hs,
            Bool.false_eq_true, ↓reduceIte, hg4]
          rcases hf j hj a gs hpost with h0 | ⟨hc, hb⟩
          · exact origEq_of_zero h0
          · exact hcar _ hc hb
        · rw [hg4] at hpl
          simp only [Option.elim_some, id] at hpl
          obtain ⟨k, s, -, -, -, hsh⟩ := (h4s o hg4).2 pl hpl
          refine ⟨fun j hj => hcar _ (hsh j hj).1.2.2 (hsh j hj).1.1.book,
            fun j hj a gs hpost => ?_⟩
          rw [hfib _ rfl]
          simp only [Algs.fibZero, hg1, Option.elim_none, Algs.fibG1, hg2, Algs.fibG2, hs,
            Bool.false_eq_true, ↓reduceIte, hg4, Option.elim_some]
          obtain ⟨hfl, -, hco⟩ := (hsh j hj).2 a gs hpost
          exact hcar _ hco hfl.1.book
    · rw [hg2] at hpl
      simp at hpl
  · rw [hg1] at hpl
    simp only [Option.elim_some, id] at hpl
    obtain ⟨hlen, -, -, k, ⟨hqL, hqc⟩, hfb⟩ := (h1s o hg1).2 pl hpl
    have hj0 : ∀ j < pl.1.length, j = 0 := fun j hj => by omega
    refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
    · obtain rfl := hj0 j hj
      exact hcar _ hqc hqL.book
    · obtain rfl := hj0 j hj
      rw [hfib _ rfl]
      simp only [Algs.fibZero, hg1, Option.elim_some]
      obtain ⟨hfl, hco⟩ := hfb a gs hpost
      exact hcar _ hco hfl.1.book

/-- **The translations of the kernel on the composition factors of the original spaces lie in
`J(Z)` on a call reaching Step G6** (the paragraph "The restriction of `c` to `R`" of the proof of
`tensor:affine-normalization`, `tensor:restriction-c-r`, from `struct:flag-translations`
(its proof in Appendix `app:preliminary-flag-translations`, `struct:flag-translations`), `thm:large-component`, for the action on the composition factors of the original spaces, `tensor:restriction-c-r`, and `tensor:insertion-support`(ii), applied over `F_p` to
`Z = V_0 ⊗ V_1 ⊗ V_2`, `tensor:restriction-c-r`).

There is `C₁` such that for every threshold constant `C ≥ C₁`, on every call `f` with the
hypotheses of `kerComm_local`, for every representation `ρ` and translation lift `ĉ` consistent
with the listed data, the translation `ĉ_κ` of every element `κ` of the kernel `R` of the action
on the composition factors of the three original spaces (`W17Ker.rSub`: `κ` acts trivially on
every irreducible `H`-invariant subquotient of the modules `origIdx f a`; `tensor:pairing-map-its-parameters`)
lies in `J(Z)`.

The paper's argument: `R` acts trivially on `Z` (`W17Ker.rSub_trivial`), so `c|_R` is a
homomorphism whose image `E = c(R)` is `H`-invariant; every composition factor of `E` occurs in
some `Hom_{F_p}(X_{a,j}, X_{a,i})` between flag quotients of the original spaces
(`struct:flag-translations`). Since `|S/Z(S)| > p^{C d₀}` with `d₀ = 2 Σ_a dim U_a` (`OrigEq`)
for the selected classical factors, each `X_{a,j}` restricted to `D` is a sum of natural, dual or
twisted natural modules and trivial modules (`thm:large-component`), so every composition factor
of `E` occurs in degree at most two, and `tensor:insertion-support`(ii) gives `E ≤ J(Z)`.

Proof (wave 18; `W18KerR.kerR_insertion` proved in wave 21): `W18KerR.kerR_trans_core`, the
same statement with `OrigEq` unfolded. The span `E` of the translations of `R` is `H`-invariant
(`W18KerR.kerR_span_inv`), and each of its composition factors is isomorphic to a composition
factor of the conjugation module `∏_a End_{F_p}(U_a)` of the original spaces
(`W18KerR.kerR_compFactors`: the composition-factor part of `struct:flag-translations`, proved
without flags through the nilpotent span of the `ρ(r) - 1`, `r ∈ R`); the remaining step,
`thm:large-component` with `tensor:insertion-support`(ii), is `W18KerR.kerR_insertion`. -/
theorem kerR_trans : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt),
    TInv R f → OrigInv f → OrigEq f → GroupIso.W13Glue.KerI f →
    Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → (∀ k < 3, PrimArg f k) →
    ¬ SmallerNow f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    ∀ [Fact f.1.field.p.Prime]
      (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
      f.1.RepOK (decFp (pOf f)) ρ → ∀ ch, f.1.CocycleOK (decFp (pOf f)) ρ ch →
      ∀ κ ∈ GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f), ch κ ∈ GroupIso.W10Deep.jSpan C f :=
  GroupIso.W18KerR.kerR_trans_core

/-- **The commutators of `D̂` with the kernel `K` lie in `R [K, K]` on a call reaching Step G6**
(the passage from `R` to the kernel `K` of the action on the arguments in the proof of
`tensor:affine-normalization`, `tensor:restriction-c-r`, which the paper does not write out; from
`thm:large-component`, for the image of `H` on the composition factors of the original
spaces, small compared with `T_cl` by `OrigEq`).

There is `C₁` such that for every threshold constant `C ≥ C₁`, on every call `f` with the
hypotheses of `kerComm_local`, for every representation `ρ` with the listed matrices, every `d` in
the preimage `D̂` of the selected classical product (`W11Deep.InD`) and every `k` in the kernel `K`
of the action on the three arguments (`W17Ker.kSub`), `d k d⁻¹ k⁻¹ ∈ R [K, K]`, where `R` is the
kernel of the action on the composition factors of the original spaces (`W17Ker.rSub`).

The argument: `R ≤ K` (`W17Ker.rSub_trivial`) are normal in `H`, and `K/R` is a normal subgroup of
`G = H/R`. The components of the selected classical product `D` are the images of large classical
components of `G` (`thm:large-component` for the action on the original composition factors,
whose dimension `d₀/2` is small compared with `T_cl` by `OrigEq`); they act nontrivially on the
arguments, so they do not lie in `K/R` and therefore centralize it. Hence `D̂ ≤ D̂₀ K` with `D̂₀`
centralizing `K/R`, and `[d, k] ∈ R [K, K]` for `d ∈ D̂`, `k ∈ K`.

Proof (wave 18, `W18KerC.kerComm_mod_R_glue`): with three listed modules the original spaces are
the arguments and `K ≤ R`. With six, `thm:large-component`(2) on the original spaces gives a
normal central product `C = O ∏ Q_i` (`O = O_p` of the image, `O ≤ R`) with
`[N_blk : C] ≤ p^{(c₀+1) d₀/2}` and `H/N_blk` permuting at most `d₀/2` blocks
(`W18KerC.orig_structure`); `D̂` is generated modulo `K` by sections `A_j/K`, quasisimple with
nonalternating central quotient of order `> p^{C d₀}` (`W18KerC.d_structure`), too large to be
sections of `H/C` ([GMP17, Prop 6.1] for `H/N_blk`), so `A_j ≤ C K`
(`W18KerC.le_sup_of_large`); and a factor `Q_i` either lies in `K O` or is normalised by `K` with
`Q_i ∩ K` central, so the three-subgroup lemma gives `[C K, K] ≤ O [K, K]`
(`W18KerC.comm_sup_mem_mod`). -/
theorem kerComm_mod_R : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt),
    TInv R f → OrigInv f → OrigEq f → GroupIso.W13Glue.KerI f →
    Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → (∀ k < 3, PrimArg f k) →
    ¬ SmallerNow f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    ∀ [Fact f.1.field.p.Prime]
      (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
      f.1.RepOK (decFp (pOf f)) ρ →
      ∀ d k : f.1.H, GroupIso.W11Deep.InD C f ρ d → k ∈ GroupIso.W17Ker.kSub ρ →
        d * k * d⁻¹ * k⁻¹ ∈ GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f) ⊔
          ⁅GroupIso.W17Ker.kSub ρ, GroupIso.W17Ker.kSub ρ⁆ :=
  GroupIso.W18KerC.kerComm_mod_R_glue

/-- **The commutators of `D̂` with the kernel have translations in `J(Z)` on a call reaching Step
G6** (the restriction of `c` to the kernel in the proof of `tensor:affine-normalization`, `tensor:restriction-c-r`, from `struct:flag-translations` (its proof in Appendix
`app:preliminary-flag-translations`), `tensor:insertion-support`(ii), and
`thm:large-component`, for the action on the composition factors of the original
spaces, `tensor:restriction-c-r`; the passage from `R = O_p(H)` to the kernel of the action on the
arguments is not written out in the paper).

There is `C₁` such that for every threshold constant `C ≥ C₁`, on every call `f` satisfying the
invariant `TInv`, listing its original spaces with `d₀ = 2 Σ_a dim U_a` (`W12Glue.OrigInv`,
`OrigEq`), on which the elements acting trivially on the original spaces act trivially on the
arguments and have translations in `P` (`W13Glue.KerI`; `tensor:state`), initialized, with
`N ≠ 0`, irreducible primitive arguments, failing the reset test, on which Step G5 does not apply
(`W6Deep.g5A C f = none`, `¬ W7Deep.G5Paper`) and whose three arguments have a large classical
component (`W11Deep.G2Exit`): for every representation `ρ` and translation lift `ĉ` consistent
with the listed data, every `d` in the preimage `D̂` of the selected classical product
(`W11Deep.InD`) and every `k ∈ H` acting trivially on the three arguments, the translation of the
commutator `d k d⁻¹ k⁻¹` lies in `J(Z)`.

The paper's argument (`tensor:restriction-c-r`): let `R` be the kernel of the action of `H` on the
composition factors `X_{a,j}` of the original spaces (`R = O_p` of the image of `H` on the original
spaces, `thm:group-1`). By `KerI` the actions on the arguments and the translations factor through
the image of `H` on the original spaces, `R` acts trivially on the irreducible arguments, hence on
`Z`, and `c|_R` is a homomorphism whose image `E` is `H`-invariant; by `struct:flag-translations`
every composition factor of `E` occurs in some `Hom(X_{a,j}, X_{a,i})`. Since
`|S/Z(S)| > p^{C d₀}` with `d₀ = 2 Σ_a dim U_a` for each selected factor `S` of `D`, `S` acts on
each `X_{a,j}` by natural, dual or twisted natural modules and trivial modules
(`thm:large-component`), so every composition factor of `E` occurs in degree at most two, and
`tensor:insertion-support`(ii) gives `E ≤ J(Z)`. The kernel `K ⊇ R` of the action on the
arguments is normal, and the components of `D` (images of the large classical components of `H/R`
on the original composition factors, since the original spaces are small compared with `T_cl` by
`OrigEq`) do not lie in `K/R`, so they centralize `K/R`; hence `D̂ ≤ D̂₀ K` with `D̂₀` centralizing
`K/R`, and every commutator `[d, k]` (`d ∈ D̂`, `k ∈ K`) lies in `R [K, K]`. As `c|_K` is a
homomorphism into the abelian group `Z`, `c([K, K]) = 0`, and `c([d, k]) ∈ c(R) ≤ J(Z)`.

The hypothesis `OrigEq` is needed: without a bound on the dimensions of the modules carrying the
original spaces in terms of `d₀`, a large classical factor can act on them by a non-natural module
(for instance `Sym²` of its natural module), and the translations of the unipotent radical can then
reach a composition factor of `Z` of degree three outside `J(Z)`.

Proof (wave 17; `kerComm_mod_R` proved in wave 18, `kerR_trans` in wave 21): `P = 0`, so `ĉ` is
a cocycle; `K` acts trivially on `Z` (`W13Glue.L_eq_one`), so `ĉ` is additive on `K` and vanishes
on `[K, K]`; `R ≤ K` (`W17Ker.rSub_trivial`: the image of `R` on an irreducible argument is a
normal `p`-subgroup); so
`ĉ` maps `R [K, K]` into `J(Z)` (`W17Ker.ch_sup_mem`, with `kerR_trans`), and `[d, k] ∈ R [K, K]`
(`kerComm_mod_R`). -/
theorem kerComm_local : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt),
    TInv R f → OrigInv f → OrigEq f → GroupIso.W13Glue.KerI f →
    Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → (∀ k < 3, PrimArg f k) →
    ¬ SmallerNow f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    ∀ [Fact f.1.field.p.Prime]
      (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
      f.1.RepOK (decFp (pOf f)) ρ → ∀ ch, f.1.CocycleOK (decFp (pOf f)) ρ ch →
      ∀ d k : f.1.H, GroupIso.W11Deep.InD C f ρ d → (∀ i < 3, ρ i k = 1) →
        ch (d * k * d⁻¹ * k⁻¹) ∈ GroupIso.W10Deep.jSpan C f := by
  obtain ⟨C₁, hA⟩ := kerR_trans
  obtain ⟨C₂, hB⟩ := kerComm_mod_R
  refine ⟨max C₁ C₂, fun C hC R f hf horig heq hkI hi hz hirr hprim hs h5 hnp hex => ?_⟩
  intro _ ρ hρ ch hch d k hd hk
  have hPI : f.1.Psp (decFp f.1.field.p) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hf.P_nil _
  have hmul : ∀ g h, ch (g * h) = ch g + f.1.L ρ g *ᵥ ch h := by
    intro g h
    have := hch.2.1 g h
    rwa [hPI, Submodule.mem_bot, sub_eq_zero] at this
  have hL : ∀ x ∈ GroupIso.W17Ker.kSub ρ, f.1.L ρ x = 1 := fun x hx =>
    GroupIso.W13Glue.L_eq_one hf.shape hx
  have hRK : GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f) ≤ GroupIso.W17Ker.kSub ρ :=
    fun κ hκ j hj => GroupIso.W17Ker.rSub_trivial hkI hρ hch hj (hirr j hj) hκ
  exact (GroupIso.W17Ker.ch_sup_mem hmul hL hRK
    (hA C (le_trans (le_max_left _ _) hC) R f hf horig heq hkI hi hz hirr hprim hs h5 hnp hex
      ρ hρ ch hch)
    (hB C (le_trans (le_max_right _ _) hC) R f hf horig heq hkI hi hz hirr hprim hs h5 hnp hex
      ρ hρ d k hd hk)).2

/-- **The translation of an element of the kernel, moved by `d`, differs from its image by the
translation of the commutator**: for an exact cocycle `ĉ` (`P = 0`) and `k` acting trivially on
`Z`, `ĉ_{d k d⁻¹ k⁻¹} = ρ_d(ĉ_k) - ĉ_k`. -/
theorem ch_comm {I : QTMTInst} [Fact I.field.p.Prime]
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    {ch : I.H → Fin I.D → ZMod I.field.p} (hmul : ∀ g h, ch (g * h) = ch g + I.L ρ g *ᵥ ch h)
    {d k : I.H} (hk : I.L ρ k = 1) :
    ch (d * k * d⁻¹ * k⁻¹) = I.L ρ d *ᵥ ch k - ch k := by
  have hL : ∀ g h, I.L ρ (g * h) = I.L ρ g * I.L ρ h := GroupIso.Deg2.Alg.L_mul I ρ rfl
  have hL1 : I.L ρ 1 = 1 := by
    unfold QTMTInst.L
    simp only [map_one]
    exact shapeMat_one _
  have h1 : ch 1 = 0 := by
    have e := hmul 1 1
    rw [mul_one, hL1, Matrix.one_mulVec] at e
    have : ch 1 + ch 1 - ch 1 = ch 1 - ch 1 := by rw [← e]
    simpa using this
  have hinv : ∀ g, ch g + I.L ρ g *ᵥ ch g⁻¹ = 0 := fun g => by
    rw [← hmul, mul_inv_cancel, h1]
  have hk' : ch k⁻¹ = - ch k := by
    have := hinv k
    rw [hk, Matrix.one_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  have hc : I.L ρ (d * k * d⁻¹) = 1 := by
    rw [hL, hL, hk, mul_one, ← hL, mul_inv_cancel, hL1]
  rw [hmul (d * k * d⁻¹), hc, Matrix.one_mulVec, hmul (d * k), hmul d k, hL, hk, mul_one, hk']
  have := hinv d
  calc ch d + I.L ρ d *ᵥ ch k + I.L ρ d *ᵥ ch d⁻¹ + -ch k
      = (ch d + I.L ρ d *ᵥ ch d⁻¹) + (I.L ρ d *ᵥ ch k - ch k) := by abel
    _ = I.L ρ d *ᵥ ch k - ch k := by rw [this, zero_add]

/-- **The translations of the kernel lie in `J(Z)` on a call reaching Step G6** (the restriction
of `c` to the kernel in the proof of `tensor:affine-normalization`, `tensor:restriction-c-r`; the
descent from the commutators to the kernel by `(Z/J(Z))^D = 0`, `tensor:cubic-cohomology`, as used at `tensor:change-origin-h`).

There is `C₁` such that for every threshold constant `C ≥ C₁`, on every call `f` satisfying the
invariant `TInv`, listing its original spaces with `d₀ = 2 Σ_a dim U_a` (`W12Glue.OrigInv`,
`OrigEq`), on which the elements acting trivially on the original spaces act trivially on the
arguments and have translations in `P` (`W13Glue.KerI`; `tensor:state`), initialized, with
`N ≠ 0`, irreducible primitive arguments, failing the reset test, on which Step G5 does not apply
(`W6Deep.g5A C f = none`, `¬ W7Deep.G5Paper`) and whose three arguments have a large classical
component (`W11Deep.G2Exit`), the translation of every element of `H` acting trivially on the
three arguments lies in `J(Z)` (`W11Deep.KerTrans`).

Proof (wave 16; `kerComm_local` proved in wave 21): `P = 0`, so the translation lift `ĉ` is a
cocycle, and for `k` acting trivially on the arguments (hence on `Z`) and `d ∈ D̂`,
`ρ_d(ĉ_k) - ĉ_k = ĉ_{d k d⁻¹ k⁻¹} ∈ J(Z)` (`ch_comm`, `kerComm_local`); by `(Z/J(Z))^D = 0`
(`W11Deep.g6_cubic`, its second part) `ĉ_k ∈ J(Z)`. -/
theorem kerTrans_local : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt),
    TInv R f → OrigInv f → OrigEq f → GroupIso.W13Glue.KerI f →
    Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → (∀ k < 3, PrimArg f k) →
    ¬ SmallerNow f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    GroupIso.W11Deep.KerTrans C f := by
  obtain ⟨C₁, hcomm⟩ := kerComm_local
  refine ⟨max C₁ GroupIso.W9Deep.lcC1,
    fun C hC R f hf horig heq hkI hi hz hirr hprim hs h5 hnp hex => ?_⟩
  have hC₁ : C₁ ≤ C := le_trans (le_max_left _ _) hC
  have hCl : GroupIso.W9Deep.lcC1 ≤ C := le_trans (le_max_right _ _) hC
  have : Fact f.1.field.p.Prime := ⟨hf.ok.1.1⟩
  intro ρ hρ ch hch k hk
  have hPI : f.1.Psp (decFp f.1.field.p) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hf.P_nil _
  have hmul : ∀ g h, ch (g * h) = ch g + f.1.L ρ g *ᵥ ch h := by
    intro g h
    have := hch.2.1 g h
    rwa [hPI, Submodule.mem_bot, sub_eq_zero] at this
  have hLk : f.1.L ρ k = 1 := GroupIso.W13Glue.L_eq_one hf.shape hk
  refine (GroupIso.W11Deep.g6_cubic hf hCl hi hirr hprim hex hnp ρ hρ).2 (ch k) fun d hd => ?_
  rw [← ch_comm hmul hLk]
  exact hcomm C hC₁ R f hf horig heq hkI hi hz hirr hprim hs h5 hnp hex ρ hρ ch hch d k hd hk

end GroupIso.W16RunFacts
