import GroupIso.ThreeTensor.Alg3.HeadTrivial
import GroupIso.ThreeTensor.Alg3.CoverPull
import GroupIso.ThreeTensor.Alg3.Quadratic
import GroupIso.ThreeTensor.Alg3.CubicSteps

/-!
# Completing the equation on `M`: the reduction

`tensor:completing-equation-m` ("Completing the equation on `M`"), for one coset `a H_D`, in the cover `Ĥ`.

* `head_solve_nontrivial`: the case `D ≠ 1`, from `head_cubic` (the detected equations by
  pairing insertions, giving `M₂ = N₂/P` of degree at most two, `LowOK`, and the transporter
  modulo `N₂`; proved in `Alg3/CubicSteps.lean` and the files it imports from the algorithmic
  sub-step `W3Cubic.cubic_detection`, `cubic:detection`, and `cubic:pairing-transport`) and
  `head_quadratic` (a polynomial-time reduction to `thm:deg2`: the fibre on `M₂`, its quadratic
  presentation and one degree-2 instance; proved in `Quadratic.lean` from
  `cubic_low_presentation_alg`, which is proved in `ThreeTensor/Alg4/`).
* `head_solve`: all comparisons on `M` in the cover, from the equality test of `D = 1`
  (`HeadTrivial.lean`) and `head_solve_nontrivial`.
* `deg3_cover_solve_alg`: the statement of `GroupIso.ThreeTensor.Alg.deg3_cover_solve`, from
  `head_solve` and the pull-back to the cover (`CoverPull.lean`).
-/

namespace GroupIso.ThreeTensor.Alg3

open Turing.MultiTapeTM ComputableInPolyTime GroupIso
open GroupIso.ThreeTensor.Alg (CosetInst PairingSolver Deg2Solver)

/-- **The detected part of the equation on `M`** (`tensor:completing-equation-m`; proved from
the algorithmic sub-step `W3Cubic.cubic_detection`, which states `cubic:detection`, and from `cubic:pairing-transport`). On a valid `HeadInst` with `D ≠ 1`, compute an
`Ĥ`-invariant `N₂` with `P ≤ N₂ ≤ N` such that `M₂ = N₂/P` is of degree at most two (`LowOK`),
and the complete transporter modulo `N₂` (the transporter on `M/M₂`). It composes two steps
(`Alg3/CubicSteps.lean`):

1. `W3Cubic.detected_equations` (`Alg3/CubicHom*.lean`): `cubic:detection` gives the cubic targets
   `C_j = T_j/J(T_j)`, `T_j` a tensor product of three natural or dual modules, as instances of
   `cubic:pairing-transport` over `Ĥ` (`W3Cubic.cubic_detection`). Bases of `Hom_D(M, C_j)` are
   computed by linear algebra (the matrices `f : Z → T_j` with `f(P) ≤ J(T_j)` that are
   equivariant modulo `J(T_j)` on `N` for the generators of `Ĥ`, hence for all of `Ĥ`); `N₂` is
   the common kernel in `N` of all of them, so `M₂ = ker F` consists of the simple summands of
   `M` with types in `𝓛₂` (`cubic:head-detection`, `GroupIso.ThreeTensor.cubic_head_detection`,
   and the third property of `cubic_detection`). For every basis map `f`, the generator
   equations `f(c_M(s)) = (ρ_{C_j}(s) - 1) b_f` are solved (consistent by `H^1(D, C_j) = 0`), so
   that `f(c_M(g)) = g b_f - b_f` for all `g`; the condition `f(c_M(g)) = f(t)` becomes the
   pairing instance with points `f(x) + b_f` and `f(y) + b_f` modulo `J(T_j)`.
2. `W3Cubic.successive_pairing` (`Alg3/CubicSucc.lean`): impose these equations successively
   (`transport:successive`), each on the coset returned by the previous ones, solved by
   `cubic:pairing-transport` (its budget covers `p^{Σ dim X_i + Σ dim B_i}`, part of the validity
   of the targets in `cubic_detection`).

The covering kernel and the elements of `Ĥ` mapping to `1 ∈ D` act trivially on `M` with zero
cocycle (`HeadInst.Valid.kernel`), so every target equation contains them in its source
stabilizer (`tensor:completing-equation-m`). -/
theorem head_cubic (hP : PairingSolver) :
    ∃ alg : HeadInst → List FVec × TransOut,
      ComputableInPolyTime alg HeadInst.enc (encPair (encList QTMTInst.encFVec) QTMTInst.encOut) ∧
      ∀ y : HeadInst, y.Valid → y.NonTrivial →
        Alg.FibPre y.base (alg y).1 ∧ LowOK y (alg y).1 ∧
          (Alg.quotInst y.base (alg y).1).SpecFp (alg y).2 := by
  obtain ⟨det, hdetPT, hdet⟩ := W3Cubic.detected_equations
  obtain ⟨suc, hsucPT, hsuc⟩ := W3Cubic.successive_pairing hP
  refine ⟨fun y => ((det y).1, suc ((det y).2, Alg2.hGrp y.base)), ?_, fun y hy hD => ?_⟩
  · exact ((fst _ _).comp hdetPT).prod (hsucPT.comp
      (g := fun y : HeadInst => ((det y).2, Alg2.hGrp y.base))
      (((snd _ _).comp hdetPT).prod (Alg2.hGrp_polyTime.comp headBase_polyTime)))
  · obtain ⟨hpre, hlow, hval, htr⟩ := hdet y hy hD
    refine ⟨hpre, hlow, fun ρ hρ ch hch => ?_⟩
    exact W3Cubic.transOutSpec_congr' (fun σ hσ => (htr ρ hρ ch hch σ hσ).symm)
      (hsuc (det y).2 (Alg2.hGrp y.base) hy.base.2.2.perms hval)

/-- **The quadratic fibre** (`tensor:completing-equation-m`, `tensor:cubic-targets-semisimple-comparison`; proved in `Quadratic.lean` from
`cubic_low_presentation_alg`, the construction of `cubic:low-presentation`). Given a valid `HeadInst`, an
`Ĥ`-invariant `N₂` with `P ≤ N₂ ≤ N` such that `M₂ = N₂/P` is of degree at most two (`LowOK`),
and the complete answer `w ⟨gs⟩` of the comparison modulo `N₂`, compute the complete
transporter: `transport:fiber` (`Alg2.fibInst`) leaves one affine comparison on `M₂` under the
stabilizer `K = ⟨gs⟩`; `cubic:low-presentation` presents `M₂` inside `N'/P'`, `P' ≤ N' ≤ W'`,
`W'` a degree-≤2 tensor module on the natural modules (`Ĥ`-equivariant, hence `K`-equivariant);
transfer the two points and the generator translations, with the matrices of the generators of
`K` on the natural modules (by straight-line programs in `Ĥ`), and solve the resulting degree-2
instance by `thm:deg2` (its budget `p^{Σ dim X_k}` is `HeadInst.Valid.natBudget`). The answer
is `w` times the fibre answer. -/
theorem head_quadratic (h2 : Deg2Solver) :
    ∃ alg : HeadInst × List FVec × (List ℕ × List (List ℕ)) → TransOut,
      ComputableInPolyTime alg
        (encPair HeadInst.enc (encPair (encList QTMTInst.encFVec) (encPair encPermL encPermLs)))
        QTMTInst.encOut ∧
      ∀ (y : HeadInst) (N₂ : List FVec) (w : List ℕ) (gs : List (List ℕ)), y.Valid →
        Alg.FibPre y.base N₂ → LowOK y N₂ → (Alg.quotInst y.base N₂).SpecFp (some (w, gs)) →
          y.base.SpecFp (alg (y, N₂, (w, gs))) :=
  head_quadratic_alg h2

/-- **Completing the equation on `M` in the cover when `D ≠ 1`** (`tensor:completing-equation-m`): the
detected part (`head_cubic`) gives `N₂` and the transporter modulo `N₂`; if it is empty, so is the
complete transporter (`Alg.specFp_none_of_quot`); otherwise the quadratic fibre
(`head_quadratic`) completes it. -/
theorem head_solve_nontrivial (hP : PairingSolver) (h2 : Deg2Solver) :
    ∃ alg : HeadInst → TransOut, ComputableInPolyTime alg HeadInst.enc QTMTInst.encOut ∧
      ∀ y : HeadInst, y.Valid → y.NonTrivial → y.base.SpecFp (alg y) := by
  obtain ⟨cub, hcubPT, hcub⟩ := head_cubic hP
  obtain ⟨quad, hquadPT, hquad⟩ := head_quadratic h2
  refine ⟨fun y => (cub y).2.elim none fun wg => quad (y, (cub y).1, wg), ?_, fun y hy hD => ?_⟩
  · have hv : ComputableInPolyTime (fun y : HeadInst => (cub y).2) HeadInst.enc
        QTMTInst.encOut := (snd _ _).comp hcubPT
    have hb : ComputableInPolyTime (fun q : HeadInst × (List ℕ × List (List ℕ)) =>
        quad (q.1, (cub q.1).1, q.2))
        (encPair HeadInst.enc (encPair encPermL encPermLs)) QTMTInst.encOut :=
      hquadPT.comp (g := fun q : HeadInst × (List ℕ × List (List ℕ)) => (q.1, (cub q.1).1, q.2))
        ((fst _ _).prod ((((fst _ _).comp hcubPT).comp (fst _ _)).prod (snd _ _)))
    exact optionElimWithInput hv (const _) hb
  · obtain ⟨hpre, hlow, hq⟩ := hcub y hy hD
    show y.base.SpecFp ((cub y).2.elim none fun wg => quad (y, (cub y).1, wg))
    rcases hc : (cub y).2 with _ | ⟨w, gs⟩
    · rw [hc] at hq
      exact Alg.specFp_none_of_quot y.base _ hpre.P_le hq
    · rw [hc] at hq
      exact hquad y _ w gs hy hpre hlow hq

/-- **Completing the equation on `M` in the cover** (`tensor:completing-equation-m`): the equality test when
`D = 1` (`trivAlg`, `tensor:completing-equation-m`), and `head_solve_nontrivial` otherwise. -/
theorem head_solve (hP : PairingSolver) (h2 : Deg2Solver) :
    ∃ alg : HeadInst → TransOut, ComputableInPolyTime alg HeadInst.enc QTMTInst.encOut ∧
      ∀ y : HeadInst, y.Valid → y.base.SpecFp (alg y) := by
  obtain ⟨a1, h1, s1⟩ := head_solve_nontrivial hP h2
  refine ⟨fun y => if natTriv y then trivAlg y else a1 y,
    ite' natTriv_polyTime trivAlg_polyTime h1, fun y hy => ?_⟩
  show y.base.SpecFp (if natTriv y = true then trivAlg y else a1 y)
  cases ht : natTriv y
  · exact s1 y hy (HeadInst.natTriv_false hy ht)
  · exact HeadInst.trivAlg_spec hy ht

/-- **Completing the equation on `M` in one coset, in the cover** (`tensor:completing-equation-m`): the
statement of `GroupIso.ThreeTensor.Alg.deg3_cover_solve`. Pull the comparison back to the cover
(`coverInst`, with the straight-line programs of `GroupIso.Cited.sims71_membership`) and solve
it by `head_solve`. -/
theorem deg3_cover_solve_alg (hP : PairingSolver) (h2 : Deg2Solver) :
    ∃ alg : CosetInst → TransOut, ComputableInPolyTime alg CosetInst.enc QTMTInst.encOut ∧
      ∀ x : CosetInst, x.Valid → x.CoverSpec (alg x) := by
  obtain ⟨hd, hdPT, hdS⟩ := head_solve hP h2
  obtain ⟨memb, hmembPT, hmemb⟩ := GroupIso.Cited.sims71_membership
  have hmemb' : Alg2.MembOK memb := fun G σ hG hσ => hmemb G σ hG hσ
  exact ⟨fun x => hd (coverInst memb x), hdPT.comp (coverInst_polyTime hmembPT),
    fun x hx => coverBase_spec hmemb' hx (hdS _ (coverInst_valid hmemb' hx))⟩

end GroupIso.ThreeTensor.Alg3
