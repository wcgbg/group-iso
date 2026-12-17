import GroupIso.GroupIsoSec.CohomTransport.Filtration.Desc
import GroupIso.GroupIsoSec.CohomTransport.Grade.Main
import GroupIso.GroupIsoSec.CohomTransport.Filtration.Succinct
import GroupIso.Algo.Budget

/-!
# Reduction to trivial coefficients: the top-down loop

`group:reduction-to-trivial-coefficients` ("Reduction to trivial coefficients", in the proof of `group:h1-transport` and
`group:h2-transport`) and `prelim:successive-equations` (`transport:successive`). For an instance whose table group
`Q` is a `p`-group, the filtration `W_0 = 0 ≤ W_1 ≤ … ≤ W_D = W` of `W = N/P` induced by the
fixed-point filtration of the coefficients (`Filtration/Levels.lean`, `D = dim Z_B`) is processed
from the top down. The state is a level `i`, an element `a` and generators `hs`, describing the
transporter `T_i` modulo `W_i` (`Desc`): `a ∈ T_i` and `⟨hs⟩ = {h ∈ Γ : a h ∈ T_i}`. One round
solves the grade `W_i / W_{i-1}` on the coset `a ⟨hs⟩` with an algorithm for trivial coefficients
(`gradeInst_exists`), multiplies the returned witness into `a`, and keeps
a succinct generating set of the returned stabilizer (`succGens`). At `i = 0` the state describes
`Trans_Γ(x, y)` (`Filt.transLevel_zero`). `Desc` and the encoding of grade inputs are in
`Filtration/Desc.lean`.

* `Desc` (in `Filtration/Desc.lean`): the invariant of the loop.
* `gradeInst_exists`: the instance with trivial coefficients for one grade, proved in
  `CohomTransport/Grade/` (`CohomAlg3.gradeInst_exists'`).
* `lStep`, `lInit`, `lAlg`: the loop, with `loopFuel` (`Algo/Budget.lean`) and fuel `dim Z_B + 1`.
* `CohomAlg.solvesCohom_pGroup_of_trivialCoeff`: the reduction.
-/

namespace GroupIso.GroupIsoSec.CohomAlg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg GroupIso.CayleyTable

/-- **The grade instances** (`group:reduction-to-trivial-coefficients`, `group:cost`). Given an instance `I`
over a `p`-group, a level `i > 0` and a description `(a, hs)` of the transporter `T_i` modulo
`W_i` (`Desc`), compute in polynomial time an instance of `group:cohomology-problem` with trivial
coefficients over the group `⟨hs⟩`, whose complete answers describe `{h ∈ ⟨hs⟩ : a h ∈ T_{i-1}}`.

The construction (`CohomTransport/Grade/`): the bases of `NBi i` and `NBi (i - 1)` by linear
algebra (`CohomAlg3.gBi`), from the matrices `L_q` of all `q ∈ Q` (`CohomAlg3.lqAll`, along
straight-line programs of the regular representation); the coefficient module
`D_i = NBi i / NBi (i - 1)`, presented inside `Z_B` for `j = 1` (`CohomAlg3.gradeOne`, `group:reduction-to-trivial-coefficients`) and in the coordinates of a complement, as the single argument space, for `j = 2`
(`CohomAlg3.gradeTwo`); numerator and denominator spanned by `Z_i ∩ N` and `Z_i ∩ P`
(`CohomAlg3.gZN`, `CohomAlg3.gZP`); the action data of `hs` along straight-line programs
(`dataOf`); the translations `ψ_h(x) - x` and the target `ψ_{a⁻¹}(y) - x`, as representatives in
`Z_i ∩ N` modulo `P` (`CohomAlg3.gTr`, `transport:fiber`); the source `0`.
Correctness: for `w ∈ Z_i ∩ N`, `w ∈ U_{i-1}` exactly when `w ∈ (Z_i ∩ P) + TJ`
(`CohomAlg3.mem_Ui_pred_iff`, using `δ ∘ δ = 0`), so the grade instance is valid and its
transporter is the next level (`CohomAlg3.mkJ_valid`, `CohomAlg3.mkJ_spec`). Proved as
`CohomAlg3.gradeInst_exists'`. -/
theorem gradeInst_exists : ∃ grade : CohomTransInst × ℕ × List ℕ × List (List ℕ) → CohomTransInst,
    ComputableInPolyTime grade encGradeIn CohomTransInst.enc ∧
    ∀ (I : CohomTransInst) (i : ℕ) (a : List ℕ) (hs : List (List ℕ)), I.Valid → I.IsPGroup →
      0 < i → Desc I i a hs →
      (grade (I, i, a, hs)).Valid ∧ (grade (I, i, a, hs)).j = I.j ∧
      (grade (I, i, a, hs)).IsPGroup ∧ (grade (I, i, a, hs)).TrivialCoeff ∧
      ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
        I.CocycleOK hQ ρ α β ch → ∀ a', PermRep I.base.m a a' → ∀ out,
          (grade (I, i, a, hs)).Spec out →
          TransOutSpec (genGroup I.base.m hs)
            {h | a' * h ∈ Filt.TransLevel I hQ ρ α β ch (i - 1)} out :=
  CohomAlg3.gradeInst_exists'

/-! ### The loop -/

/-- The state of the loop: the level `i`, the element `a`, the generators `hs`, and whether the
transporter can still be nonempty. -/
abbrev LState : Type := ℕ × List ℕ × List (List ℕ) × Bool

/-- The encoding of states. -/
abbrev encLState : LState ↪ List Bool :=
  encPair encUnary (encPair encPermL (encPair encPermLs encBool))

/-- The loop stops at level `0` or when the transporter is empty. -/
def lDone (s : LState) : Bool := !s.2.2.2 || s.1 == 0

/-- One round: solve the grade `W_i / W_{i-1}` on the coset `a ⟨hs⟩`. -/
def lStep (grade : CohomTransInst × ℕ × List ℕ × List (List ℕ) → CohomTransInst)
    (solver : CohomTransInst → TransOut) (succ : PermGrp → List ℕ) (I : CohomTransInst)
    (s : LState) : LState :=
  (solver (grade (I, s.1, s.2.1, s.2.2.1))).elim (s.1, s.2.1, s.2.2.1, false)
    fun wg => (s.1 - 1, pmul I.base.m s.2.1 wg.1, succGens succ I.base.m wg.2, true)

/-- The initial state: the top level `dim Z_B`, the identity and the generators of `Γ`. -/
def lInit (I : CohomTransInst) : LState :=
  (H1Triv.dimZ I.x, List.range I.base.m, I.base.Γgens, true)

/-- The final state. -/
def lFinal (grade : CohomTransInst × ℕ × List ℕ × List (List ℕ) → CohomTransInst)
    (solver : CohomTransInst → TransOut) (succ : PermGrp → List ℕ) (I : CohomTransInst) :
    LState :=
  loopFuel lDone (lStep grade solver succ I) (H1Triv.dimZ I.x + 1) (lInit I)

/-- The answer of the reduction. -/
def lAlg (grade : CohomTransInst × ℕ × List ℕ × List (List ℕ) → CohomTransInst)
    (solver : CohomTransInst → TransOut) (succ : PermGrp → List ℕ) (I : CohomTransInst) :
    TransOut :=
  if (lFinal grade solver succ I).2.2.2 then
    some ((lFinal grade solver succ I).2.1, (lFinal grade solver succ I).2.2.1)
  else none

/-- The bound on the generators kept in the state. -/
def hsBound (I : CohomTransInst) : ℕ :=
  (encPermLs I.base.Γgens).length +
    I.base.m * I.base.m * (2 * (I.base.m * (2 * I.base.m + 1)) + 1)

/-- The invariant of the loop: size bounds, and on valid instances of degree `j` over a
`p`-group, the description of the transporter modulo the current level, or its emptiness. -/
def LInv (j : ℕ) (I : CohomTransInst) (s : LState) : Prop :=
  (s.1 ≤ H1Triv.dimZ I.x ∧ (encPermL s.2.1).length ≤ I.base.m * (2 * I.base.m + 1) ∧
      (encPermLs s.2.2.1).length ≤ hsBound I) ∧
    (I.Valid → I.IsPGroup → I.j = j →
      (s.2.2.2 = true → Desc I s.1 s.2.1 s.2.2.1) ∧
      (s.2.2.2 = false → ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
        I.CocycleOK hQ ρ α β ch → ∀ h ∈ I.base.Γ, h ∉ I.Trans hQ ρ α β ch))

/-! ### Size bounds -/

theorem length_encPermL_le {m : ℕ} {l : List ℕ} (hl : l.length ≤ m) (h : ∀ x ∈ l, x ≤ m) :
    (encPermL l).length ≤ m * (2 * m + 1) :=
  (length_encList_le _ l (b := m) fun x hx => by simpa using h x hx).trans
    (Nat.mul_le_mul_right _ hl)

theorem length_pmul_le (m : ℕ) (σ τ : List ℕ) :
    (encPermL (pmul m σ τ)).length ≤ m * (2 * m + 1) := by
  refine length_encPermL_le (by simp [pmul]) fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact (Nat.mod_lt _ (by have := List.mem_range.1 hi; omega)).le

theorem length_range_le (m : ℕ) : (encPermL (List.range m)).length ≤ m * (2 * m + 1) :=
  length_encPermL_le (by simp) fun x hx => (List.mem_range.1 hx).le

/-! ### Correctness of a round -/

theorem forall₂_permRep_unique {m : ℕ} {l : List (List ℕ)} {l₁ l₂ : List (Equiv.Perm (Fin m))}
    (h₁ : List.Forall₂ (PermRep m) l l₁) (h₂ : List.Forall₂ (PermRep m) l l₂) : l₁ = l₂ := by
  induction h₁ generalizing l₂ with
  | nil => cases h₂; rfl
  | cons ha _ ih =>
    cases h₂ with
    | cons hb h₃ => rw [ha.unique hb, ih h₃]

section Round

variable {j : ℕ} {I : CohomTransInst} (hI : I.Valid)

include hI in
/-- The initial state describes the top level. -/
theorem desc_init (hP : I.IsPGroup) :
    Desc I (H1Triv.dimZ I.x) (List.range I.base.m) I.base.Γgens := by
  refine ⟨hI.base.perms, le_rfl, fun hQ ρ α β hA ch hch => ⟨1, permRep_range, ?_, ?_⟩⟩
  · rw [dimZ_eq' hI]
    exact Filt.transLevel_top hI hP hA hch 1
  · intro h hh
    rw [one_mul, dimZ_eq' hI]
    exact ⟨fun _ => Filt.transLevel_top hI hP hA hch ⟨h, hh⟩, fun _ => hh⟩

include hI in
/-- An empty grade: the transporter is empty. -/
theorem round_none {i : ℕ} {a : List ℕ} {hs : List (List ℕ)} (hD : Desc I i a hs)
    {hQ : IsGroupTable I.base.Q}
    {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
    {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
    {β : I.base.Γ →* TableAut hQ} {ch : I.base.Γ → I.Cochain hQ}
    (hA : I.ActionsOK hQ ρ α β) (hch : I.CocycleOK hQ ρ α β ch) {a' : Equiv.Perm (Fin I.base.m)}
    (ha' : PermRep I.base.m a a')
    (hout : ∀ h ∈ genGroup I.base.m hs,
      h ∉ {h : Equiv.Perm (Fin I.base.m) | a' * h ∈ Filt.TransLevel I hQ ρ α β ch (i - 1)}) :
    ∀ h ∈ I.base.Γ, h ∉ I.Trans hQ ρ α β ch := by
  intro h hh hT
  obtain ⟨a'', ha'', haT, hiff⟩ := hD.2.2 hQ ρ α β hA ch hch
  rw [ha'.unique ha''] at hout
  rw [← Filt.transLevel_zero] at hT
  have hT' : a'' * (a''⁻¹ * h) ∈ Filt.TransLevel I hQ ρ α β ch i := by
    rw [mul_inv_cancel_left]
    exact Filt.transLevel_mono' hI hA (Nat.zero_le _) hT
  have hmem := (hiff _ (I.base.Γ.mul_mem (I.base.Γ.inv_mem (Filt.transLevel_subset i haT)) hh)).2
    hT'
  refine hout _ hmem ?_
  show a'' * (a''⁻¹ * h) ∈ Filt.TransLevel I hQ ρ α β ch (i - 1)
  rw [mul_inv_cancel_left]
  exact Filt.transLevel_mono' hI hA (Nat.zero_le _) hT

include hI in
/-- A nonempty grade: the next state describes the next level. -/
theorem round_some {succ : PermGrp → List ℕ}
    (hsucc : ∀ G : PermGrp, G.Valid → G.SuccinctSpec (succ G)) {i : ℕ}
    {a : List ℕ} {hs : List (List ℕ)} (hD : Desc I i a hs) {w : List ℕ} {gs : List (List ℕ)}
    (hout : ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
      I.CocycleOK hQ ρ α β ch → ∀ a', PermRep I.base.m a a' →
        TransOutSpec (genGroup I.base.m hs)
          {h | a' * h ∈ Filt.TransLevel I hQ ρ α β ch (i - 1)} (some (w, gs))) :
    Desc I (i - 1) (pmul I.base.m a w) (succGens succ I.base.m gs) := by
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
        (Filt.transLevel_mono' hI hA (Nat.sub_le i 1) hT)
    have : h = w'⁻¹ * (w' * h) := by group
    rw [this]
    exact (genGroup I.base.m hs).mul_mem ((genGroup I.base.m hs).inv_mem hwH) hwh

end Round

end GroupIso.GroupIsoSec.CohomAlg2

/-! ### Polynomial time -/

namespace GroupIso.GroupIsoSec.CohomAlg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg GroupIso.CayleyTable

section Alg

variable {grade : CohomTransInst × ℕ × List ℕ × List (List ℕ) → CohomTransInst}
  {solver : CohomTransInst → TransOut} {succ : PermGrp → List ℕ}

theorem dimZx_polyTime : ComputableInPolyTime (fun I : CohomTransInst => H1Triv.dimZ I.x)
    CohomTransInst.enc encUnary := by
  have h : ComputableInPolyTime (fun t : CohomTransInst.Tuple =>
      H1Triv.dimZ t.2.2.2.2.2.2.2.2.2.2.2.1) encCohomT encUnary := by polytime
  exact h.comp cohomTuple_polyTime

theorem gammaGens_polyTime : ComputableInPolyTime (fun I : CohomTransInst => I.base.Γgens)
    CohomTransInst.enc encPermLs := by
  have h : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.1.2.2.2.2.1) encCohomT
      encPermLs := by polytime
  exact h.comp cohomTuple_polyTime

theorem lInit_polyTime : ComputableInPolyTime lInit CohomTransInst.enc encLState := by
  have h1 := dimZx_polyTime
  have h2 := base_m_polyTime
  have h3 := gammaGens_polyTime
  unfold lInit
  polytime

theorem lStep_polyTime (hgrade : ComputableInPolyTime grade encGradeIn CohomTransInst.enc)
    (hsolver : ComputableInPolyTime solver CohomTransInst.enc QTMTInst.encOut)
    (hsucc : ComputableInPolyTime succ PermGrp.enc (encList encUnary)) :
    ComputableInPolyTime (fun p : CohomTransInst × LState => lStep grade solver succ p.1 p.2)
      (encPair CohomTransInst.enc encLState) encLState := by
  have hm : ComputableInPolyTime (fun p : CohomTransInst × LState => p.1.base.m)
      (encPair CohomTransInst.enc encLState) encUnary := base_m_polyTime.comp (fst _ _)
  have hJ : ComputableInPolyTime
      (fun p : CohomTransInst × LState => grade (p.1, p.2.1, p.2.2.1, p.2.2.2.1))
      (encPair CohomTransInst.enc encLState) CohomTransInst.enc :=
    hgrade.comp (g := fun p : CohomTransInst × LState => (p.1, p.2.1, p.2.2.1, p.2.2.2.1))
      ((fst _ _).prod (by polytime))
  have hout := hsolver.comp hJ
  have hfb : ComputableInPolyTime
      (fun p : CohomTransInst × LState => ((p.2.1, p.2.2.1, p.2.2.2.1, false) : LState))
      (encPair CohomTransInst.enc encLState) encLState := by polytime
  have hbody : ComputableInPolyTime
      (fun q : (CohomTransInst × LState) × (List ℕ × List (List ℕ)) =>
        ((q.1.2.1 - 1, pmul q.1.1.base.m q.1.2.2.1 q.2.1, succGens succ q.1.1.base.m q.2.2, true) :
          LState))
      (encPair (encPair CohomTransInst.enc encLState) (encPair encPermL encPermLs)) encLState := by
    have hm' := hm.comp (fst (encPair CohomTransInst.enc encLState) (encPair encPermL encPermLs))
    have hsg := (succGens_polyTime hsucc).comp
      (g := fun q : (CohomTransInst × LState) × (List ℕ × List (List ℕ)) =>
        (q.1.1.base.m, q.2.2)) (hm'.prod (snd _ _).snd')
    have hpm : ComputableInPolyTime
        (fun q : (CohomTransInst × LState) × (List ℕ × List (List ℕ)) =>
          pmul q.1.1.base.m q.1.2.2.1 q.2.1)
        (encPair (encPair CohomTransInst.enc encLState) (encPair encPermL encPermLs))
        encPermL :=
      pmul_polyTime' hm' (fst _ _).snd'.snd'.fst' (snd _ _).fst'
    polytime
  unfold lStep
  exact optionElimWithInput hout hfb hbody

end Alg

end GroupIso.GroupIsoSec.CohomAlg2

/-! ### The reduction -/

namespace GroupIso.GroupIsoSec.CohomAlg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg GroupIso.CayleyTable

section Spec

variable {j : ℕ} {grade : CohomTransInst × ℕ × List ℕ × List (List ℕ) → CohomTransInst}
  {solver : CohomTransInst → TransOut} {succ : PermGrp → List ℕ}

/-- The measure of the loop. -/
def lMeasure (s : LState) : ℕ := if s.2.2.2 then s.1 + 1 else 0

theorem lInv_init (I : CohomTransInst) : LInv j I (lInit I) := by
  refine ⟨⟨le_rfl, length_range_le _, Nat.le_add_right _ _⟩, fun hI hP _ => ⟨fun _ => ?_, ?_⟩⟩
  · exact desc_init hI hP
  · intro h; cases h

theorem lStep_decrease (I : CohomTransInst) (s : LState) (hd : lDone s = false) :
    lMeasure (lStep grade solver succ I s) < lMeasure s := by
  obtain ⟨i, a, hs, alive⟩ := s
  simp only [lDone, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, beq_eq_false_iff_ne,
    ne_eq] at hd
  obtain ⟨rfl, hi⟩ := hd
  unfold lStep lMeasure
  cases solver (grade (I, i, a, hs)) with
  | none => simp
  | some wg => simp; omega

theorem lInv_step (hsolver : ∀ I : CohomTransInst, I.Valid → I.j = j → I.IsPGroup ∧ I.TrivialCoeff →
      I.Spec (solver I))
    (hgrade : ∀ (I : CohomTransInst) (i : ℕ) (a : List ℕ) (hs : List (List ℕ)), I.Valid →
      I.IsPGroup → 0 < i → Desc I i a hs →
      (grade (I, i, a, hs)).Valid ∧ (grade (I, i, a, hs)).j = I.j ∧
      (grade (I, i, a, hs)).IsPGroup ∧ (grade (I, i, a, hs)).TrivialCoeff ∧
      ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
        I.CocycleOK hQ ρ α β ch → ∀ a', PermRep I.base.m a a' → ∀ out,
          (grade (I, i, a, hs)).Spec out →
          TransOutSpec (genGroup I.base.m hs)
            {h | a' * h ∈ Filt.TransLevel I hQ ρ α β ch (i - 1)} out)
    (hsucc : ∀ G : PermGrp, G.Valid → G.SuccinctSpec (succ G))
    (I : CohomTransInst) (s : LState) (hs : LInv j I s) (hd : lDone s = false) :
    LInv j I (lStep grade solver succ I s) := by
  obtain ⟨i, a, hs', alive⟩ := s
  simp only [lDone, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, beq_eq_false_iff_ne,
    ne_eq] at hd
  obtain ⟨rfl, hi⟩ := hd
  obtain ⟨⟨hi1, ha1, hs1⟩, hcorr⟩ := hs
  have hi0 : 0 < i := Nat.pos_of_ne_zero hi
  -- the answer of the solver on the grade, on valid instances
  have hans : I.Valid → I.IsPGroup → I.j = j →
      Desc I i a hs' ∧ (grade (I, i, a, hs')).Spec (solver (grade (I, i, a, hs'))) := by
    intro hI hP hj
    have hD := (hcorr hI hP hj).1 rfl
    obtain ⟨hv, hjj, hp, ht, -⟩ := hgrade I i a hs' hI hP hi0 hD
    exact ⟨hD, hsolver _ hv (hjj.trans hj) ⟨hp, ht⟩⟩
  unfold lStep
  rcases hsol : solver (grade (I, i, a, hs')) with _ | ⟨w, gs⟩
  · show LInv j I (i, a, hs', false)
    refine ⟨⟨hi1, ha1, hs1⟩, fun hI hP hj => ⟨fun h => (by cases h), fun _ => ?_⟩⟩
    intro hQ ρ α β hA ch hch
    obtain ⟨hD, hsp⟩ := hans hI hP hj
    rw [hsol] at hsp
    obtain ⟨a', ha', -, -⟩ := hD.2.2 hQ ρ α β hA ch hch
    have hout := (hgrade I i a hs' hI hP hi0 hD).2.2.2.2 hQ ρ α β hA ch hch a' ha' none hsp
    exact round_none hI hD hA hch ha' hout
  · show LInv j I (i - 1, pmul I.base.m a w, succGens succ I.base.m gs, true)
    refine ⟨⟨by simp only; omega, length_pmul_le _ _ _,
      (length_succGens_le _ _).trans (Nat.le_add_left _ _)⟩, fun hI hP hj => ⟨fun _ => ?_,
      fun h => by cases h⟩⟩
    obtain ⟨hD, hsp⟩ := hans hI hP hj
    rw [hsol] at hsp
    exact round_some hI hsucc hD fun hQ ρ α β hA ch hch a' ha' =>
      (hgrade I i a hs' hI hP hi0 hD).2.2.2.2 hQ ρ α β hA ch hch a' ha' _ hsp

/-- The answer at a final state. -/
theorem lAnswer_spec (I : CohomTransInst) (hI : I.Valid) (hP : I.IsPGroup) (hj : I.j = j)
    (s : LState) (hs : LInv j I s) (hd : lDone s = true) :
    I.Spec (if s.2.2.2 then some (s.2.1, s.2.2.1) else none) := by
  obtain ⟨i, a, hs', alive⟩ := s
  obtain ⟨-, hcorr⟩ := hs
  intro hQ ρ α β hA ch hch
  cases alive with
  | false => exact (hcorr hI hP hj).2 rfl hQ ρ α β hA ch hch
  | true =>
    simp only [lDone, Bool.not_true, Bool.false_or, beq_iff_eq] at hd
    subst hd
    have hD := (hcorr hI hP hj).1 rfl
    obtain ⟨a', ha', haT, hiff⟩ := hD.2.2 hQ ρ α β hA ch hch
    rw [Filt.transLevel_zero] at haT hiff
    have hrep := forall₂_decPerm hD.1
    refine ⟨a', ha', ?_, haT, hs'.map (decPerm I.base.m), hrep, fun g hg => ?_, fun h => ?_⟩
    · obtain ⟨g, rfl, -⟩ := haT; exact g.2
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      obtain ⟨σ, hσ⟩ := hD.1 l hl
      rw [decPerm_eq hσ]
      exact hD.2.1 (mem_genGroup_of_permRep hl hσ)
    · rw [← genGroup_eq_closure_decPerm hD.1]
      constructor
      · intro hh
        have hhΓ := hD.2.1 hh
        exact ⟨hhΓ, (hiff h hhΓ).1 hh⟩
      · rintro ⟨hhΓ, hT⟩
        exact (hiff h hhΓ).2 hT

end Spec

end GroupIso.GroupIsoSec.CohomAlg2

namespace GroupIso.GroupIsoSec.CohomAlg

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.CayleyTable GroupIso.GroupIsoSec.CohomAlg2

/-- **Reduction to trivial coefficients** (`group:reduction-to-trivial-coefficients`, in the proof of
`group:h1-transport` and `group:h2-transport`). For instances whose table group is a `p`-group,
an algorithm for trivial coefficients gives an algorithm for all coefficients, of the same
degree.

The reduction filters `B` by `B_0 = 0`, `B_{i+1}/B_i = (B/B_i)^Q` (`fixed_filtration`), and
processes the induced grades of `W = N/P` from the top down by `transport:successive`
(`Filtration/Loop.lean`): the state `(i, a, hs)` describes the transporter modulo `W_i`
(`CohomAlg2.Desc`); each round solves one grade, an instance with trivial coefficients
(`CohomAlg2.gradeInst_exists`), and keeps a succinct generating set of the returned stabilizer
(`Cited.sims71_succinctGens`). The loop runs `dim Z_B + 1` rounds with `loopFuel`
(`Algo/Budget.lean`). -/
theorem solvesCohom_pGroup_of_trivialCoeff (j : ℕ)
    (h : SolvesCohom j fun I => I.IsPGroup ∧ I.TrivialCoeff) :
    SolvesCohom j CohomTransInst.IsPGroup := by
  obtain ⟨solver, hsolverPT, hsolver⟩ := h
  obtain ⟨grade, hgradePT, hgrade⟩ := gradeInst_exists
  obtain ⟨succ, hsuccPT, hsucc⟩ := Cited.sims71_succinctGens
  have hbudget : ComputableInPolyTime (fun I : CohomTransInst => H1Triv.dimZ I.x + 1)
      CohomTransInst.enc encUnary := by
    have := dimZx_polyTime
    polytime
  have hdone : ComputableInPolyTime (fun p : CohomTransInst × LState => lDone p.2)
      (encPair CohomTransInst.enc encLState) encBool := by
    unfold lDone; polytime
  have hsize : PolyBounded (fun I : CohomTransInst => (CohomTransInst.enc I).length)
      (fun I => 2 * H1Triv.dimZ I.x + 2 * (I.base.m * (2 * I.base.m + 1)) + 2 * hsBound I + 4) := by
    have h1 := dimZx_polyTime.polyBounded
    have h2 := base_m_polyTime.polyBounded
    have h3 := gammaGens_polyTime.polyBounded_length
    have hmm : PolyBounded (fun I : CohomTransInst => (CohomTransInst.enc I).length)
        (fun I => I.base.m * (2 * I.base.m + 1)) :=
      h2.mul (((PolyBounded.const 2).mul h2).add (PolyBounded.const 1))
    have hhs : PolyBounded (fun I : CohomTransInst => (CohomTransInst.enc I).length) hsBound :=
      h3.add ((h2.mul h2).mul (((PolyBounded.const 2).mul hmm).add (PolyBounded.const 1)))
    exact ((((PolyBounded.const 2).mul h1).add ((PolyBounded.const 2).mul hmm)).add
      ((PolyBounded.const 2).mul hhs)).add (PolyBounded.const 4)
  have hloop := GroupIso.loopFuelWith_spec (encPar := CohomTransInst.enc) (encState := encLState)
    (par := fun I : CohomTransInst => I) (budget := fun I => H1Triv.dimZ I.x + 1) (init := lInit)
    (done := fun _ s => lDone s) (step := lStep grade solver succ)
    ComputableInPolyTime.id' hbudget lInit_polyTime hdone
    (lStep_polyTime hgradePT hsolverPT hsuccPT)
    (fun _ => True) (fun I _ s => LInv j I s) (fun _ s => lMeasure s)
    (fun I => lInv_init I)
    (fun I _ s _ hs hd => lInv_step hsolver hgrade hsucc I s hs hd)
    (fun I _ => by simp [lMeasure, lInit])
    (fun I _ s _ _ hd => lStep_decrease I s hd) hsize
    (fun I _ s _ hs => by
      obtain ⟨⟨h1, h2, h3⟩, -⟩ := hs
      simp only [encLState, length_encPair, encUnary_apply, List.length_replicate]
      have h4 : (encBool s.2.2.2).length ≤ 1 := by cases s.2.2.2 <;> rfl
      omega)
  refine ⟨lAlg grade solver succ, ?_, fun I hI hj hP => ?_⟩
  · have hfin : ComputableInPolyTime (lFinal grade solver succ) CohomTransInst.enc encLState :=
      hloop.1
    unfold lAlg
    polytime
  · obtain ⟨⟨i, -, hinv⟩, hd⟩ := hloop.2 I
    exact lAnswer_spec I hI hP hj _ hinv (hd trivial)

end GroupIso.GroupIsoSec.CohomAlg
