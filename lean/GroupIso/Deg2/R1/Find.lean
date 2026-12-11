import GroupIso.Deg2.R1.BaseOK
import GroupIso.Deg2.R1.GradeOK
import GroupIso.Deg2.R1.AdaptOK
import GroupIso.Deg2.R1.PT4

/-!
# Step R1 of the recursive transporter: `flag_find`

`rewrite:step-flag` (step R1(a)–(b) of `rewrite:common-algorithm`), with the induced flags of
`transport:the-induced-flag`, `thm:group-1`(1) and `transport:current-filtration` (`transport:from-factor-flags-filtration-z-q`).
The algorithm `findR1` (`Deg2/R1/Defs.lean`) proves `GroupIso.Deg2.Alg2.flag_find`
(`flag_find'`), from its parts:

* `adData_ok`: the adapted data of the modules (composition flags and adapted bases);
* `bcCall_ok`, `bcCall_mid`: the call in adapted coordinates is a call with the same group,
  transporter and parameters, its representations are adapted, and invariant intermediate
  subspaces map back;
* `midθ_ok`, `jumpθ_ok`, `jumpθ_isSome`: the search along the induced flag of `Q`;
* `gradeCall_ok`: the call of the single grade (`FlagSingle`);
* `findR1_polyTime`: polynomial time (`Deg2/R1/PT1.lean`–`Deg2/R1/PT4.lean`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 Turing.MultiTapeTM

variable {R : RootPar}

/-- **The adapted data** (`thm:group-1`(1), `thm:group-1`, and the greedy bases of
`thm:group-1`): `adData f` satisfies `AdOK`. -/
theorem adData_ok {f : CallSt} (hf : Pre f R) : AdOK R f (adData f) :=
  adData_ok' hf

/-- **The call in adapted coordinates** (`transport:the-induced-flag`: the composition flags give block
triangular coordinates). -/
theorem bcCall_ok {f : CallSt} {ad : List (FMat × FMat × List ℕ)} (hf : Pre f R)
    (had : AdOK R f ad) : BcOK R f (bcCall f ad) ∧ Adapted R (bcCall f ad) (levsOf ad) :=
  bcCall_ok' hf had

/-- Invariant intermediate subspaces in adapted coordinates map back to the original
coordinates. -/
theorem bcCall_mid {f : CallSt} {ad : List (FMat × FMat × List ℕ)} (hf : Pre f R)
    (had : AdOK R f ad) {F : List FVec} (hF : MidOK R (bcCall f ad) F) :
    MidOK R f (backVecs f ad F) :=
  bcCall_mid' hf had hF

/-- **A term of the induced flag strictly between `P` and `N`** (`transport:the-induced-flag`, `ℓ ≥ 2`). -/
theorem midθ_ok {g : CallSt} {lv : List (List ℕ)} {θ : ℕ} (hg : Pre g R) (ha : Adapted R g lv)
    (h : midθ g (kaps g lv) = some θ) : MidOK R g (wOf g (kaps g lv) θ) :=
  midθ_ok' hg ha h

/-- **The single grade** (`rewrite:step-flag`, `ℓ = 1`). -/
theorem jumpθ_ok {g : CallSt} {lv : List (List ℕ)} {θ : ℕ} (hg : Pre g R)
    (h : jumpθ g (kaps g lv) = some θ) : GradeHyp R g lv θ :=
  jumpθ_ok' hg h

/-- If no term of the induced flag is strictly between `P` and `N`, then `Q` lies in a single
grade. -/
theorem jumpθ_isSome {g : CallSt} {lv : List (List ℕ)} (hg : Pre g R) (ha : Adapted R g lv)
    (hm : 1 ≤ mOf g) (h : midθ g (kaps g lv) = none) : ∃ θ, jumpθ g (kaps g lv) = some θ :=
  jumpθ_isSome' hg ha hm h

/-- **The call of the single grade** (R1(b), `rewrite:step-flag`, with
`transport:current-filtration`): the same group and transporter, the same `m`, `b' ≤ b`,
`v' ≤ v`, and irreducible active factors. -/
theorem gradeCall_ok {g : CallSt} {lv : List (List ℕ)} {θ : ℕ} (hB : R.Bounds) (hg : Pre g R)
    (ha : Adapted R g lv) (hθ : GradeHyp R g lv θ) (hm : 1 ≤ mOf g) (hr : 1 ≤ R.r) :
    FlagSingle R g (gradeCall g lv θ R.r) :=
  gradeCall_ok' hB hg ha hθ hm hr

/-- **`findR1` runs in polynomial time** (`Deg2/R1/PT1.lean`–`Deg2/R1/PT4.lean`). -/
theorem findR1_polyTime (r : ℕ) : ComputableInPolyTime (findR1 r) encCallSt
    (encPair (encOption (encList QTMTInst.encFVec)) encCallSt) :=
  PT.findR1_pt r

theorem flagSingle_trans {f J f1 : CallSt} (hJ : BcOK R f J) (h : FlagSingle R J f1) :
    FlagSingle R f f1 :=
  ⟨h.pre, h.grp_eq.trans hJ.grp_eq, h.tr_eq.trans hJ.tr_eq, h.m_eq.trans hJ.m_eq,
    hJ.b_eq ▸ h.b_le, hJ.v_eq ▸ h.v_le, h.irred⟩

/-- **The specification of `findR1`.** -/
theorem findR1_spec {r : ℕ} (hR : R.r = r) (hr : 1 ≤ r) (hB : R.Bounds) {f : CallSt}
    (hf : Pre f R) (hm : 1 ≤ mOf f) :
    (∀ F, (findR1 r f).1 = some F → MidOK R f F) ∧
      ((findR1 r f).1 = none → FlagSingle R f (findR1 r f).2) := by
  have had := adData_ok hf
  obtain ⟨hbc, hadp⟩ := bcCall_ok hf had
  set J := bcCall f (adData f) with hJ
  set lv := levsOf (adData f) with hlv
  have hmJ : 1 ≤ mOf J := hbc.m_eq ▸ hm
  unfold findR1
  rw [← hJ, ← hlv]
  cases hmid : midθ J (kaps J lv) with
  | some θ =>
    simp only [Option.elim_some, Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, and_true]
    rintro F rfl
    exact bcCall_mid hf had (midθ_ok hbc.pre hadp hmid)
  | none =>
    simp only [Option.elim_none, reduceCtorEq, IsEmpty.forall_iff, forall_const, true_and]
    obtain ⟨θ, hθ⟩ := jumpθ_isSome hbc.pre hadp hmJ hmid
    rw [hθ, Option.getD_some, ← hR]
    exact flagSingle_trans hbc (gradeCall_ok hB hbc.pre hadp (jumpθ_ok hbc.pre hθ) hmJ
      (hR ▸ hr))

/-- **`GroupIso.Deg2.Alg2.flag_find`**, from `findR1`. -/
theorem flag_find' (r : ℕ) (hr : 2 ≤ r) : ∃ find : CallSt → Option (List FVec) × CallSt,
    ComputableInPolyTime find encCallSt (encPair (encOption (encList QTMTInst.encFVec)) encCallSt) ∧
    ∀ R : RootPar, R.r = r → R.Bounds → ∀ f, Pre f R → 1 ≤ mOf f →
      (∀ F, (find f).1 = some F → MidOK R f F) ∧ ((find f).1 = none → FlagSingle R f (find f).2) :=
  ⟨findR1 r, findR1_polyTime r, fun _ hR hB _ hf hm => findR1_spec hR (by omega) hB hf hm⟩

end GroupIso.Deg2.R1
