import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.Coset
import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.Grades
import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.GradePolyTime
import GroupIso.GroupIsoSec.CohomTransport.Filtration.Loop

/-!
# Degree two with trivial coefficients: the recursion

`group:degree-two` (the paragraph "Degree two" of the proof of `group:h2-transport`) and
`prelim:successive-equations` (`transport:successive`). For a `p`-group `R` acting trivially on `D`, the paper
compares, at each current quotient `R/M` with `C = Ω_1(Z(R/M)) = M'/M`, the top grade of the flag
`0 ≤ im(inf) ≤ ker κ ≤ H^2(R/M, D)` through `κ`, the middle grade through `λ`, both by
`thm:deg3`, and recurses once on `R/M'` with the bottom grade. Each recursive call is made after
the two comparisons, and its answer is only multiplied by their witnesses, so the recursion is a
loop. Its state `(M, st, a, hs, alive)` is the current subgroup `M` (a list of elements of `R`),
the stage `st` (`false` before the comparison through `κ`, `true` before the comparison through
`λ`), and a description `(a, hs)` of the transporter modulo the current level
(`Desc`, as in `CohomAlg2.Desc`): `a` lies in it and `⟨hs⟩` is its source stabilizer in `Γ`.

One round works on the coset `a ⟨hs⟩`: it restricts the instance to `⟨hs⟩` with target
`ψ_{a⁻¹}(y)` (`CohomAlg2.cosetInst`), computes the degree-3 instance of the grade
(`kapInst_exists`, `lamInst_exists`), solves it with `thm:deg3`,
multiplies the returned witness into `a`, keeps a succinct generating set of the returned
stabilizer (`succGens`), and moves to the next level. The loop starts at `M = 1` (`tl_init`) and
stops when `M = R`, where the level is `Trans_Γ(x, y)` (`tl_final`); since `M` grows at every
second round (`length_lt_nextL`), `2 |R| + 1` rounds suffice (`loopFuel`, `Algo/Budget.lean`).

* `kapInst_exists`, `lamInst_exists`: the instances of `def:QTMT-deg3` of the grades through `κ`
  and through `λ` (constructed in `Deg2Triv/KapInst.lean`, `Deg2Triv/LamInst.lean`).
* `Desc`, `DInv`: the invariant of the loop.
* `dStep`, `dInit`, `dDone`, `dAlg`: the loop.
* `CohomAlg.solvesCohom_two_pGroup_trivialCoeff`: the theorem, moved here from
  `CohomTransport/Reduction.lean` with its statement unchanged.
-/

namespace GroupIso.GroupIsoSec.CohomAlg4

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable GroupIso.Layer

/-! ### The grade instances -/

/-- The encoding of an instance with a listed subgroup of its table group. -/
noncomputable abbrev encInstM : CohomTransInst × List ℕ ↪ List Bool :=
  encPair CohomTransInst.enc encL

/-- **The grade through `κ`** (`group:degree-two`). Given an instance `I`
of degree two over a `p`-group `R` with trivial coefficients `D`, and a characteristic subgroup
`M` of `R` such that every element of `Γ` lies in the transporter modulo the level `lev0 M`
(`Full I M false`), compute in polynomial time an instance of `def:QTMT-deg3` whose complete
answers are complete answers for the transporter modulo `lev1 M M'`, `M' = nextL M`
(`LSpec I M true`).

The construction (`CohomAlg6.kapInst`, `Deg2Triv/KapInst.lean`): the tensor module
`(D ⊗ V_{M'}^*) ⊗ V_R^*` over the arguments `D` (with `α`), `V_{M'} = M'/[M', M']M'^p` and
`V_R = R/[R, R]R^p` (with the actions induced by `β`); the map `f ↦ (κ_f(s_l, c_m))_{a, m, l}`
for elements `s_l ∈ R` and `c_m ∈ M'` dual to bases of `Hom(R, F_p)` and `Hom(M', F_p)` (`CohomAlg.homBasis`,
`CohomAlg6.homBasisK`); numerator and denominator the images of `N ∩ infl M` and `P ∩ infl M`,
spanned by elimination; translations and target the images of representatives of `ψ_g(x) - x` and
`y - x` in `N ∩ infl M` modulo `P` (`transport:fiber`), and source `0`; budget
`budget · |R|^2 ≥ p^{d + dim V_R + dim V_{M'}}`. The paper uses `V_{R/M}` and `C = M'/M`; since
`κ_f` vanishes on `M` in both arguments, the larger spaces `V_R` and `V_{M'}` carry the same
images. Correctness: the transporter identity `kap_grade` with the denominator `κ(P ∩ infl M)`
(not `κ(P)`: inflation from `R/M` is not injective), biadditivity and the expansion of `κ_f` over
the dual elements (`CohomAlg6.kapF_expand`), and equivariance (`CohomAlg6.kap_equiv`). -/
theorem kapInst_exists : ∃ inst : CohomTransInst × List ℕ → QTMTInst,
    ComputableInPolyTime inst encInstM QTMTInst.enc ∧
    ∀ (I : CohomTransInst) (M : List ℕ), I.Valid → I.j = 2 → I.IsPGroup → I.TrivialCoeff →
      CharL I.base.Q M → Full I M false →
      ThreeTensor.def_QTMT_deg3 (inst (I, M)) ∧
        ∀ out, (inst (I, M)).SpecFp out → LSpec I M true out :=
  CohomAlg6.kapInst_exists'

/-- **The grade through `λ`** (`group:degree-two`). Given an instance `I`
of degree two over a `p`-group `R` with trivial coefficients `D`, and a characteristic subgroup
`M` of `R` such that every element of `Γ` lies in the transporter modulo the level `lev1 M M'`,
`M' = nextL M` (`Full I M true`), compute in polynomial time an instance of `def:QTMT-deg3`
whose complete answers are complete answers for the transporter modulo `lev0 M'`
(`LSpec I M' false`).

The construction (`CohomAlg6.lamInst`, `Deg2Triv/LamInst.lean`): the tensor module
`D ⊗ V_{M'}^*`; the map `f ↦ (λ_f(c_m))_{a, m}`, `λ_f(c) = Σ_{i<p} f(c^i, c)`, for elements
`c_m ∈ M'` dual to a basis of `Hom(M', F_p)`; numerator and denominator the images of
`N ∩ X` and `P ∩ X`, `X = infl M ∩ kapZero M'`; translations and target from representatives in
`N ∩ X` modulo `P`, and source `0`; budget `budget · |R| ≥ p^{d + dim V_{M'}}`. As for `κ`,
`V_{M'}` replaces `C = M'/M` (`λ_f` vanishes on `M`). Correctness: the transporter identity
`lam_grade` with the denominator `λ(P ∩ X)`, additivity and the expansion of `λ_f` over the dual
elements (`CohomAlg6.lamF_expand`), and equivariance (`CohomAlg6.lam_equiv`). -/
theorem lamInst_exists : ∃ inst : CohomTransInst × List ℕ → QTMTInst,
    ComputableInPolyTime inst encInstM QTMTInst.enc ∧
    ∀ (I : CohomTransInst) (M : List ℕ), I.Valid → I.j = 2 → I.IsPGroup → I.TrivialCoeff →
      CharL I.base.Q M → Full I M true →
      ThreeTensor.def_QTMT_deg3 (inst (I, M)) ∧
        ∀ out, (inst (I, M)).SpecFp out → LSpec I (nextL I.base.Q I.base.p M) false out :=
  CohomAlg6.lamInst_exists'

/-! ### The coset instance -/

section CosetInst

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {I : CohomTransInst}
  (hI : I.Valid) {hs : List (List ℕ)}
  (hK : ∀ l ∈ hs, ∃ σ, PermRep I.base.m l σ ∧ σ ∈ I.base.Γ) {a : List ℕ}
  {τ : Equiv.Perm (Fin I.base.m)} (ha : PermRep I.base.m a τ) (hτ : τ ∈ I.base.Γ)
include hmemb hI hK ha hτ

omit ha hτ in
/-- The coset instance has trivial coefficients when `I` has. -/
theorem cosetInst_trivialCoeff (htriv : I.TrivialCoeff) :
    (cosetInst memb I hs a).TrivialCoeff := by
  intro hQ ρJ αJ βJ hAJ q v hv
  obtain ⟨ρ₀, α₀, β₀, hA₀⟩ := hI.actions
  obtain ⟨ch₀, hch₀⟩ := (hI.subquotient ρ₀ α₀ β₀ hA₀).2.2.2.2.1
  obtain ⟨gs, hgs⟩ := dataOf_ok hmemb hI hK hQ ρ₀ α₀ β₀ hA₀ ch₀ hch₀
  obtain ⟨e1, -, -⟩ := actionsOK_unique (I := restrictInst I (dataOf memb I hs))
    hI.base.gens hAJ (restrict_actionsOK hA₀ hgs)
  subst e1
  exact htriv hQ ρJ α₀ β₀ hA₀ q v hv

end CosetInst

/-! ### The invariant -/

/-- `(a, hs)` describes the transporter modulo the level of the stage `st` at `M`: `hs` lists
permutations generating a subgroup of `Γ`, and for all action data and lifts of the translations,
`a` lists an element `a'` of the transporter with `⟨hs⟩ = {h ∈ Γ : a' h ∈ TLs M st}`. -/
def Desc (I : CohomTransInst) (M : List ℕ) (st : Bool) (a : List ℕ) (hs : List (List ℕ)) :
    Prop :=
  PermsOK I.base.m hs ∧ genGroup I.base.m hs ≤ I.base.Γ ∧
    ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
      I.CocycleOK hQ ρ α β ch →
      ∃ a', PermRep I.base.m a a' ∧ a' ∈ TLs I hQ ρ α β ch M st ∧
        ∀ h ∈ I.base.Γ, (h ∈ genGroup I.base.m hs ↔ a' * h ∈ TLs I hQ ρ α β ch M st)

/-- The state of the loop: the subgroup `M`, the stage, the element `a`, the generators `hs`, and
whether the transporter can still be nonempty. -/
abbrev DState : Type := List ℕ × Bool × List ℕ × List (List ℕ) × Bool

/-- The encoding of states. -/
abbrev encDState : DState ↪ List Bool :=
  encPair encL (encPair encBool (encPair encPermL (encPair encPermLs encBool)))

/-- The invariant of the loop: size bounds, and on valid instances of degree two over a `p`-group
with trivial coefficients, `M` is characteristic, it is proper at the stage `λ`, and the state
describes the transporter modulo the current level, or the transporter is empty. -/
def DInv (I : CohomTransInst) (s : DState) : Prop :=
  (IsFilt I.base.Q.length s.1 ∧ (encPermL s.2.2.1).length ≤ I.base.m * (2 * I.base.m + 1) ∧
      (encPermLs s.2.2.2.1).length ≤ hsBound I) ∧
    (I.Valid → I.j = 2 → I.IsPGroup → I.TrivialCoeff →
      CharL I.base.Q s.1 ∧ (s.2.1 = true → s.1.length < I.base.Q.length) ∧
      (s.2.2.2.2 = true → Desc I s.1 s.2.1 s.2.2.1 s.2.2.2.1) ∧
      (s.2.2.2.2 = false → ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
        I.CocycleOK hQ ρ α β ch → ∀ h ∈ I.base.Γ, h ∉ I.Trans hQ ρ α β ch))

/-! ### The loop -/

/-- The grade instance of the stage `st`. -/
def stageInst (kapI lamI : CohomTransInst × List ℕ → QTMTInst) (J : CohomTransInst)
    (M : List ℕ) (st : Bool) : QTMTInst :=
  if st then lamI (J, M) else kapI (J, M)

/-- One round: compare the grade of the stage `st` at `M` on the coset `a ⟨hs⟩`. -/
def dStep (deg3 : QTMTInst → TransOut) (kapI lamI : CohomTransInst × List ℕ → QTMTInst)
    (memb : PermGrp × List ℕ → Option SLP) (succ : PermGrp → List ℕ) (I : CohomTransInst)
    (s : DState) : DState :=
  (deg3 (stageInst kapI lamI (cosetInst memb I s.2.2.2.1 s.2.2.1) s.1 s.2.1)).elim
    (s.1, s.2.1, s.2.2.1, s.2.2.2.1, false)
    fun wg => (if s.2.1 then nextL I.base.Q I.base.p s.1 else s.1, !s.2.1,
      pmul I.base.m s.2.2.1 wg.1, succGens succ I.base.m wg.2, true)

/-- The initial state: `M = 1`, the stage `κ`, the identity and the generators of `Γ`. -/
def dInit (I : CohomTransInst) : DState :=
  (initL I.base.Q, false, List.range I.base.m, I.base.Γgens, true)

/-- The loop stops when the transporter is empty, or at the stage `κ` with `M = R`. -/
def dDone (I : CohomTransInst) (s : DState) : Bool :=
  !s.2.2.2.2 || (!s.2.1 && s.1.length == I.base.Q.length)

/-- The final state. -/
def dFinal (deg3 : QTMTInst → TransOut) (kapI lamI : CohomTransInst × List ℕ → QTMTInst)
    (memb : PermGrp × List ℕ → Option SLP) (succ : PermGrp → List ℕ) (I : CohomTransInst) :
    DState :=
  loopFuel (dDone I) (dStep deg3 kapI lamI memb succ I) (2 * I.base.Q.length + 1) (dInit I)

/-- The answer. -/
def dAlg (deg3 : QTMTInst → TransOut) (kapI lamI : CohomTransInst × List ℕ → QTMTInst)
    (memb : PermGrp × List ℕ → Option SLP) (succ : PermGrp → List ℕ) (I : CohomTransInst) :
    TransOut :=
  if (dFinal deg3 kapI lamI memb succ I).2.2.2.2 then
    some ((dFinal deg3 kapI lamI memb succ I).2.2.1,
      (dFinal deg3 kapI lamI memb succ I).2.2.2.1)
  else none

/-- The measure of the loop. -/
def dMeasure (I : CohomTransInst) (s : DState) : ℕ :=
  if s.2.2.2.2 then 2 * (I.base.Q.length - s.1.length) + (if s.2.1 then 0 else 1) else 0

/-! ### Correctness of a round -/

section Round

variable {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 2) (htriv : I.TrivialCoeff)
include hI

/-- The initial state describes the first level. -/
theorem desc_init : Desc I (initL I.base.Q) false (List.range I.base.m) I.base.Γgens := by
  refine ⟨hI.base.perms, le_rfl, fun hQ ρ α β hA ch hch => ⟨1, permRep_range, ?_, ?_⟩⟩
  · exact tl_init hI hA hch 1
  · intro h hh
    rw [one_mul]
    exact ⟨fun _ => tl_init hI hA hch ⟨h, hh⟩, fun _ => hh⟩

omit hI in
/-- An empty grade: the transporter is empty. -/
theorem round_none {M M' : List ℕ} {st st' : Bool} {a : List ℕ} {hs : List (List ℕ)}
    (hD : Desc I M st a hs) {hQ : IsGroupTable I.base.Q}
    {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
    {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
    {β : I.base.Γ →* TableAut hQ} {ch : I.base.Γ → I.Cochain hQ}
    (hA : I.ActionsOK hQ ρ α β) (hch : I.CocycleOK hQ ρ α β ch) {a' : Equiv.Perm (Fin I.base.m)}
    (ha' : PermRep I.base.m a a')
    (hout : ∀ h ∈ genGroup I.base.m hs,
      h ∉ {h : Equiv.Perm (Fin I.base.m) | a' * h ∈ TLs I hQ ρ α β ch M' st'}) :
    ∀ h ∈ I.base.Γ, h ∉ I.Trans hQ ρ α β ch := by
  intro h hh hT
  obtain ⟨a'', ha'', haT, hiff⟩ := hD.2.2 hQ ρ α β hA ch hch
  rw [ha'.unique ha''] at hout
  -- the transporter lies in every level
  have hlev : ∀ M st, I.Trans hQ ρ α β ch ⊆ TLs I hQ ρ α β ch M st := by
    rintro M st σ ⟨g, rfl, hg⟩
    exact ⟨g, rfl, P_le_lvU _ hg⟩
  have hT' : a'' * (a''⁻¹ * h) ∈ TLs I hQ ρ α β ch M st := by
    rw [mul_inv_cancel_left]
    exact hlev M st hT
  have hmem := (hiff _ (I.base.Γ.mul_mem (I.base.Γ.inv_mem (TLs_subset M st haT)) hh)).2 hT'
  refine hout _ hmem ?_
  show a'' * (a''⁻¹ * h) ∈ TLs I hQ ρ α β ch M' st'
  rw [mul_inv_cancel_left]
  exact hlev M' st' hT

include hj htriv in
/-- A nonempty grade: the next state describes the next level. -/
theorem round_some {succ : PermGrp → List ℕ}
    (hsucc : ∀ G : PermGrp, G.Valid → G.SuccinctSpec (succ G)) {M : List ℕ}
    (hM : CharL I.base.Q M) {st : Bool} {a : List ℕ} {hs : List (List ℕ)} (hD : Desc I M st a hs)
    {w : List ℕ} {gs : List (List ℕ)}
    (hout : ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
      I.CocycleOK hQ ρ α β ch → ∀ a', PermRep I.base.m a a' →
        TransOutSpec (genGroup I.base.m hs)
          {h | a' * h ∈ TLs I hQ ρ α β ch (if st then nextL I.base.Q I.base.p M else M) (!st)}
          (some (w, gs))) :
    Desc I (if st then nextL I.base.Q I.base.p M else M) (!st) (pmul I.base.m a w)
      (succGens succ I.base.m gs) := by
  obtain ⟨ρ₀, α₀, β₀, hA₀⟩ := hI.actions
  obtain ⟨ch₀, hch₀⟩ := (hI.subquotient ρ₀ α₀ β₀ hA₀).2.2.2.2.1
  obtain ⟨a₀, ha₀, -, -⟩ := hD.2.2 _ ρ₀ α₀ β₀ hA₀ ch₀ hch₀
  obtain ⟨w₀, -, hw₀, -, gs₀, hgs₀, hgsK₀, hcl₀⟩ := hout _ ρ₀ α₀ β₀ hA₀ ch₀ hch₀ a₀ ha₀
  obtain ⟨hperms, hgen⟩ := succGens_spec hsucc hgs₀
  refine ⟨hperms, ?_, fun hQ ρ α β hA ch hch => ?_⟩
  · rw [hgen, Subgroup.closure_le]
    exact fun g hg => hD.2.1 (hgsK₀ g hg)
  obtain ⟨a', ha', haT, hiff⟩ := hD.2.2 hQ ρ α β hA ch hch
  obtain ⟨w', hw', hwH, hwT, gs', hgs', hgsK, hcl⟩ := hout hQ ρ α β hA ch hch a' ha'
  have hgs'eq : gs' = gs₀ := forall₂_permRep_unique hgs' hgs₀
  subst hgs'eq
  refine ⟨a' * w', permRep_pmul ha' hw', hwT, fun h hh => ?_⟩
  rw [hgen, hcl, mul_assoc]
  constructor
  · rintro ⟨-, hT⟩; exact hT
  · intro hT
    refine ⟨?_, hT⟩
    have hwh : w' * h ∈ genGroup I.base.m hs :=
      (hiff _ (I.base.Γ.mul_mem (hD.2.1 hwH) hh)).2
        (tls_next_subset hI hj htriv hA hM st hT)
    have : h = w'⁻¹ * (w' * h) := by group
    rw [this]
    exact (genGroup I.base.m hs).mul_mem ((genGroup I.base.m hs).inv_mem hwH) hwh

end Round

/-! ### The invariant is preserved -/

section Step

variable {deg3 : QTMTInst → TransOut} {kapI lamI : CohomTransInst × List ℕ → QTMTInst}
  {memb : PermGrp × List ℕ → Option SLP} {succ : PermGrp → List ℕ}

theorem dInv_init (I : CohomTransInst) : DInv I (dInit I) := by
  refine ⟨⟨isFilt_initL _, length_range_le _, Nat.le_add_right _ _⟩, fun hI _ _ _ =>
    ⟨charL_initL, fun h => absurd h Bool.false_ne_true, fun _ => desc_init hI,
      fun h => absurd h.symm Bool.false_ne_true⟩⟩

theorem isFilt_le_length {n : ℕ} {M : List ℕ} (h : IsFilt n M) :
    (encL M).length ≤ n * (2 * n + 1) := by
  obtain ⟨q, rfl⟩ := h
  exact length_encList_filter_range n q

/-- The answers of the grades, on valid instances: the hypotheses of the grade sub-steps hold on
the coset instance, and its answers describe the next level on the coset. -/
theorem stage_answer (hdeg3 : ∀ Q : QTMTInst, ThreeTensor.def_QTMT_deg3 Q → Q.SpecFp (deg3 Q))
    (hkap : ∀ (I : CohomTransInst) (M : List ℕ), I.Valid → I.j = 2 → I.IsPGroup →
      I.TrivialCoeff → CharL I.base.Q M → Full I M false →
      ThreeTensor.def_QTMT_deg3 (kapI (I, M)) ∧
        ∀ out, (kapI (I, M)).SpecFp out → LSpec I M true out)
    (hlam : ∀ (I : CohomTransInst) (M : List ℕ), I.Valid → I.j = 2 → I.IsPGroup →
      I.TrivialCoeff → CharL I.base.Q M → Full I M true →
      ThreeTensor.def_QTMT_deg3 (lamI (I, M)) ∧
        ∀ out, (lamI (I, M)).SpecFp out → LSpec I (nextL I.base.Q I.base.p M) false out)
    (hmemb : MembOK memb) {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 2)
    (hP : I.IsPGroup) (htriv : I.TrivialCoeff) {M : List ℕ} (hM : CharL I.base.Q M) {st : Bool}
    {a : List ℕ} {hs : List (List ℕ)} (hD : Desc I M st a hs) :
    ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
      I.CocycleOK hQ ρ α β ch → ∀ a', PermRep I.base.m a a' →
        TransOutSpec (genGroup I.base.m hs)
          {h | a' * h ∈ TLs I hQ ρ α β ch (if st then nextL I.base.Q I.base.p M else M) (!st)}
          (deg3 (stageInst kapI lamI (cosetInst memb I hs a) M st)) := by
  intro hQ ρ α β hA ch hch a' ha'
  have hK : ∀ l ∈ hs, ∃ σ, PermRep I.base.m l σ ∧ σ ∈ I.base.Γ := fun l hl => by
    obtain ⟨σ, hσ⟩ := hD.1 l hl
    exact ⟨σ, hσ, hD.2.1 (mem_genGroup_of_permRep hl hσ)⟩
  obtain ⟨a'', ha'', haT, hiff⟩ := hD.2.2 hQ ρ α β hA ch hch
  have hτ : a' ∈ I.base.Γ := (ha'.unique ha'') ▸ TLs_subset M st haT
  obtain ⟨hJv, hJj, -⟩ := cosetInst_spec hmemb hI hK ha' hτ
  have hJj2 : (cosetInst memb I hs a).j = 2 := hJj.trans hj
  have hJP : (cosetInst memb I hs a).IsPGroup := hP
  have hJt := cosetInst_trivialCoeff (a := a) hmemb hI hK htriv
  -- the current level is full on the coset
  have hfull : Full (cosetInst memb I hs a) M st := by
    refine cosetInst_full hmemb hI hK ha' hτ hM st fun hQ' ρ' α' β' hA' ch' hch' k hk => ?_
    obtain ⟨a₁, ha₁, -, hiff₁⟩ := hD.2.2 hQ' ρ' α' β' hA' ch' hch'
    rw [ha'.unique ha₁]
    exact (hiff₁ k (hD.2.1 hk)).1 hk
  cases st with
  | false =>
    obtain ⟨hv, hs'⟩ := hkap _ M hJv hJj2 hJP hJt hM hfull
    exact cosetInst_lspec hmemb hI hK ha' hτ hM true (hs' _ (hdeg3 _ hv)) hA hch
  | true =>
    obtain ⟨hv, hs'⟩ := hlam _ M hJv hJj2 hJP hJt hM hfull
    exact cosetInst_lspec hmemb hI hK ha' hτ (charL_nextL _ hM) false (hs' _ (hdeg3 _ hv)) hA hch

theorem dInv_step (hdeg3 : ∀ Q : QTMTInst, ThreeTensor.def_QTMT_deg3 Q → Q.SpecFp (deg3 Q))
    (hkap : ∀ (I : CohomTransInst) (M : List ℕ), I.Valid → I.j = 2 → I.IsPGroup →
      I.TrivialCoeff → CharL I.base.Q M → Full I M false →
      ThreeTensor.def_QTMT_deg3 (kapI (I, M)) ∧
        ∀ out, (kapI (I, M)).SpecFp out → LSpec I M true out)
    (hlam : ∀ (I : CohomTransInst) (M : List ℕ), I.Valid → I.j = 2 → I.IsPGroup →
      I.TrivialCoeff → CharL I.base.Q M → Full I M true →
      ThreeTensor.def_QTMT_deg3 (lamI (I, M)) ∧
        ∀ out, (lamI (I, M)).SpecFp out → LSpec I (nextL I.base.Q I.base.p M) false out)
    (hmemb : MembOK memb) (hsucc : ∀ G : PermGrp, G.Valid → G.SuccinctSpec (succ G))
    (I : CohomTransInst) (s : DState) (hs : DInv I s) (hd : dDone I s = false) :
    DInv I (dStep deg3 kapI lamI memb succ I s) := by
  obtain ⟨M, st, a, hs', alive⟩ := s
  simp only [dDone, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hd
  obtain ⟨rfl, hd⟩ := hd
  obtain ⟨⟨hM1, ha1, hs1⟩, hcorr⟩ := hs
  -- the answer of the grade, on valid instances
  have hans : I.Valid → I.j = 2 → I.IsPGroup → I.TrivialCoeff →
      ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
        I.CocycleOK hQ ρ α β ch → ∀ a', PermRep I.base.m a a' →
          TransOutSpec (genGroup I.base.m hs')
            {h | a' * h ∈ TLs I hQ ρ α β ch (if st then nextL I.base.Q I.base.p M else M) (!st)}
            (deg3 (stageInst kapI lamI (cosetInst memb I hs' a) M st)) := by
    intro hI hj hP ht
    obtain ⟨hM, -, hD, -⟩ := hcorr hI hj hP ht
    exact stage_answer hdeg3 hkap hlam hmemb hI hj hP ht hM (hD rfl)
  unfold dStep
  rcases hsol : deg3 (stageInst kapI lamI (cosetInst memb I hs' a) M st) with _ | ⟨w, gs⟩
  · show DInv I (M, st, a, hs', false)
    refine ⟨⟨hM1, ha1, hs1⟩, fun hI hj hP ht => ?_⟩
    obtain ⟨hM, hlt, hD, -⟩ := hcorr hI hj hP ht
    refine ⟨hM, hlt, fun h => absurd h Bool.false_ne_true, fun _ => ?_⟩
    intro hQ ρ α β hA ch hch
    obtain ⟨a', ha', -, -⟩ := (hD rfl).2.2 hQ ρ α β hA ch hch
    have hout := hans hI hj hP ht hQ ρ α β hA ch hch a' ha'
    rw [hsol] at hout
    exact round_none (hD rfl) hA hch ha' hout
  · show DInv I (if st then nextL I.base.Q I.base.p M else M, !st, pmul I.base.m a w,
      succGens succ I.base.m gs, true)
    refine ⟨⟨?_, length_pmul_le _ _ _, (length_succGens_le _ _).trans (Nat.le_add_left _ _)⟩,
      fun hI hj hP ht => ?_⟩
    · cases st
      · exact hM1
      · exact isFilt_nextL _ _ _
    obtain ⟨hM, hlt, hD, -⟩ := hcorr hI hj hP ht
    refine ⟨?_, ?_, fun _ => ?_, fun h => absurd h.symm Bool.false_ne_true⟩
    · cases st
      · exact hM
      · exact charL_nextL _ hM
    · cases st
      · intro _
        exact lt_of_le_of_ne hM1.length_le (hd.resolve_left Bool.false_ne_true)
      · intro h; exact absurd h Bool.false_ne_true
    · refine round_some hI hj ht hsucc hM (hD rfl) fun hQ ρ α β hA ch hch a' ha' => ?_
      have := hans hI hj hP ht hQ ρ α β hA ch hch a' ha'
      rwa [hsol] at this

theorem dStep_decrease (I : CohomTransInst) (hI : I.Valid) (hj : I.j = 2) (hP' : I.IsPGroup) (ht : I.TrivialCoeff)
    (s : DState) (hs : DInv I s) (hd : dDone I s = false) :
    dMeasure I (dStep deg3 kapI lamI memb succ I s) < dMeasure I s := by
  obtain ⟨M, st, a, hs', alive⟩ := s
  simp only [dDone, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hd
  obtain ⟨rfl, hd⟩ := hd
  obtain ⟨⟨hM1, -, -⟩, hcorr⟩ := hs
  obtain ⟨hM, hlt, -, -⟩ := hcorr hI hj hP' ht
  have hle := hM1.length_le
  unfold dStep dMeasure
  cases st with
  | false =>
    have hne := hd.resolve_left Bool.false_ne_true
    rcases deg3 (stageInst kapI lamI (cosetInst memb I hs' a) M false) with _ | wg
    · simp
    · simp
  | true =>
    have hlt' : M.length < I.base.Q.length := hlt rfl
    rcases deg3 (stageInst kapI lamI (cosetInst memb I hs' a) M true) with _ | wg
    · simp; omega
    · have hgrow : M.length < (nextL I.base.Q I.base.p M).length :=
        length_lt_nextL hI.base.table hI.base.prime hP' hM (Nat.ne_of_lt hlt')
      have hle' := (isFilt_nextL I.base.Q I.base.p M).length_le
      simp
      omega

/-- The answer at a final state. -/
theorem dAnswer_spec (I : CohomTransInst) (hI : I.Valid) (hj : I.j = 2) (hP : I.IsPGroup)
    (ht : I.TrivialCoeff) (s : DState) (hs : DInv I s) (hd : dDone I s = true) :
    I.Spec (if s.2.2.2.2 then some (s.2.2.1, s.2.2.2.1) else none) := by
  obtain ⟨M, st, a, hs', alive⟩ := s
  obtain ⟨-, hcorr⟩ := hs
  obtain ⟨hM, -, hD, hE⟩ := hcorr hI hj hP ht
  intro hQ ρ α β hA ch hch
  cases alive with
  | false => exact hE rfl hQ ρ α β hA ch hch
  | true =>
    simp only [dDone, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, beq_iff_eq] at hd
    obtain ⟨rfl, hlen⟩ := hd
    have hall := mem_of_length_eq hQ hM hlen
    have hD' := hD rfl
    obtain ⟨a', ha', haT, hiff⟩ := hD'.2.2 hQ ρ α β hA ch hch
    have hfin : TLs I hQ ρ α β ch M false = I.Trans hQ ρ α β ch := tl_final hI hj ht hA hall
    rw [hfin] at haT hiff
    have hrep := forall₂_decPerm hD'.1
    refine ⟨a', ha', ?_, haT, hs'.map (decPerm I.base.m), hrep, fun g hg => ?_, fun h => ?_⟩
    · obtain ⟨g, rfl, -⟩ := haT; exact g.2
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      obtain ⟨σ, hσ⟩ := hD'.1 l hl
      rw [decPerm_eq hσ]
      exact hD'.2.1 (mem_genGroup_of_permRep hl hσ)
    · rw [← genGroup_eq_closure_decPerm hD'.1]
      constructor
      · intro hh
        have hhΓ := hD'.2.1 hh
        exact ⟨hhΓ, (hiff h hhΓ).1 hh⟩
      · rintro ⟨hhΓ, hT⟩
        exact (hiff h hhΓ).2 hT

end Step

end GroupIso.GroupIsoSec.CohomAlg4
