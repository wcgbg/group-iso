import GroupIso.ThreeTensor.Alg2.Fibre
import GroupIso.ThreeTensor.Alg2.Cover
import GroupIso.ThreeTensor.Alg2.DimZero
import GroupIso.ThreeTensor.Alg2.HeadMain
import GroupIso.ThreeTensor.Alg3.HeadSolve

/-!
# The named steps of the proof of `thm:deg3` proved in `ThreeTensor/Alg2/`

The statements below are those of `ThreeTensor/Alg/Interface.lean` and `ThreeTensor/Alg/Local.lean`
(unchanged, in the namespace `GroupIso.ThreeTensor.Alg`); they were moved here because their
proofs use the files of `ThreeTensor/Alg2/`, which import `Local.lean`.

* `deg3_dim_zero` (`thm:deg3`): from `Alg2.deg3_dim_zero_alg` (`DimZero.lean`).
* `deg3_head` (`thm:deg3`): from `Alg2.deg3_head_alg` (`HeadMain.lean`).
* `cover_image`: from `Alg2.cover_image_alg` (`Cover.lean`).
* `qtmt_fibre` (`transport:fiber`, used at `thm:deg3`): from
  `Alg2.qtmt_fibre_alg` (`Fibre.lean`).
* `deg3_cover_solve` (`tensor:completing-equation-m`): from `Alg3.deg3_cover_solve_alg`
  (`ThreeTensor/Alg3/HeadSolve.lean`), which reduces it, through `Alg3.head_cubic`, to the
  algorithmic sub-step `W3Cubic.cubic_detection` (`cubic:detection`, `Alg3/CubicDetect.lean`),
  and uses `Alg3.cubic_low_presentation_alg` (proved in `ThreeTensor/Alg4/`).
* `deg3_coset_solve` and `deg3_local_step`, which consume them (moved unchanged from
  `Local.lean`).
-/

namespace GroupIso.ThreeTensor.Alg

open Turing.MultiTapeTM GroupIso Matrix ComputableInPolyTime

/-- **The case `d = 0` of `thm:deg3`**. When every argument space has
dimension `0`, the linear action on `Q` is trivial and `h ↦ c_h` is an additive homomorphism
`H → Q`. Its image, lifts and kernel are computed as in `struct:permutation-operations` and
`struct:additive-kernel`; membership of `y - x` in the image gives the complete answer in
polynomial time (base case B2 of `rewrite:common-algorithm`, with core
`GroupIso.Deg2.atrans_trivial_linear`). The algorithm is `Alg2.dimZeroAlg`. -/
theorem deg3_dim_zero : SolvesDeg3 fun I => I.dims.sum = 0 :=
  Alg2.deg3_dim_zero_alg

/-- **Images under the cover map** (`GroupIso.Cited.sims71_membership` in `Ĥ`, then the returned
straight-line program evaluated on the listed images `κ(s)` of the generators, by products and
inverses of permutations): for `g ∈ Ĥ`, the image list of `κ(g)`. The algorithm is
`Alg2.coverImg`. -/
theorem cover_image : ∃ img : LocInst × List ℕ → List ℕ,
    ComputableInPolyTime img (encPair LocInst.enc encPermL) encPermL ∧
      ∀ (J : LocInst) (l : List ℕ) (g : Equiv.Perm (Fin J.cm)) (hg : g ∈ J.Hc), J.Valid →
        PermRep J.cm l g → ∀ κ, J.CoverOK κ → PermRep J.base.m (img (J, l)) (κ ⟨g, hg⟩) :=
  Alg2.cover_image_alg

/-- **The remaining affine fibre** (`transport:fiber`, as used at `thm:deg3` and
in step R1(e) of `rewrite:common-algorithm`, `rewrite:step-flag`). Given a valid instance `I` over
`F_p` of degree at most `k`, an `H`-invariant `N_U` with `P ≤ N_U ≤ N`, and the complete answer
`w ⟨gs⟩` of the comparison modulo `N_U`, construct the fibre on `U = N_U/P`: group `K = ⟨gs⟩`
(reduced to a succinct generating set, `GroupIso.Cited.sims71_succinctGens`), the matrices of its
generators under the representations of `I` and one translation `β_k = α_k(x) - x` per generator
(by straight-line programs from `GroupIso.Cited.sims71_membership`), the listed spanning vectors
of `N_U`, source `0` and target `α_{w⁻¹}(y) - x`. Then `Trans = w · Trans_F`. The algorithm is
`Alg2.fibInst`. -/
theorem qtmt_fibre (k : ℕ) : ∃ alg : QTMTInst × List FVec × (List ℕ × List (List ℕ)) → QTMTInst,
    ComputableInPolyTime alg
      (encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encPair encPermL encPermLs)))
      QTMTInst.enc ∧
    ∀ (I : QTMTInst) (NU : List FVec) (w : List ℕ) (gs : List (List ℕ)), I.ValidFp k →
      FibPre I NU → (quotInst I NU).SpecFp (some (w, gs)) →
        FibreOK k I (alg (I, NU, (w, gs))) w ∧
          Module.finrank (ZMod (alg (I, NU, (w, gs))).field.p)
              ((alg (I, NU, (w, gs))).Nsp (decFp (alg (I, NU, (w, gs))).field.p)) =
            Module.finrank (ZMod I.field.p) (NUsp I NU) :=
  Alg2.qtmt_fibre_alg k

/-- **Removing the translations of the action kernel, and the semisimple head** (`thm:deg3`; reduced in `ThreeTensor/Alg2/HeadMain.lean` to `Alg2.head_radical`). Centre the source (`c_h := α_h(x) - x`, `t := y - x`;
`GroupIso.Deg2.atrans_center`). By `transport:translation-kernel` (cores
`GroupIso.translationKernel_add`, `GroupIso.GroupIsoSec.translationKernel_reconstruct`), compute
`E = c(R₀) ≤ Q`, which is invariant under `H` since `R₀ ⊴ H` (`LocInst.Valid.ker_normal`), with
the affine action on `Q̄ = Q/E` factoring through `J`. If `Q̄ = 0`, the same lemma gives the
complete transporter. Otherwise compute `A = span ρ_{Q̄}(D)`, its radical `𝔯`
(`struct:algebra`, `GroupIso.Cited.ron90_radical`) and `M = Q̄/𝔯Q̄`: `M ≠ 0` since `𝔯` is
nilpotent, `M` is semisimple for `D`, and `𝔯Q̄` is `J`-invariant since `D ⊴ J`; return `N_U`, the
preimage of `𝔯Q̄`. The matrices of the elements of `R₀`, `Ĥ` and `H_D` come from straight-line
programs (`GroupIso.Cited.sims71_membership`). -/
theorem deg3_head : ∃ alg : LocInst → HeadOut,
    ComputableInPolyTime alg LocInst.enc encHeadOut ∧ ∀ J : LocInst, J.Valid → HeadSpec J (alg J) :=
  Alg2.deg3_head_alg

/-- **Completing the equation on `M` in one coset, in the cover** (`tensor:completing-equation-m`; reduced
in `ThreeTensor/Alg3/`, through `Alg3.head_cubic` (proved from `cubic:pairing-transport`), to the
algorithmic sub-step `W3Cubic.cubic_detection` (`cubic:detection`), and to
`Alg3.cubic_low_presentation_alg`, the construction of `cubic:low-presentation`, proved in
`ThreeTensor/Alg4/`; the quadratic fibre `Alg3.head_quadratic` calls `thm:deg2`). On the coset `a H_D`, pull the target back by `α_{a⁻¹}` and work in the cover `Ĥ`, acting through
`κ` (the matrices of `κ(s)` by straight-line programs): `Alg3.coverInst`. The covering kernel,
the elements of `Ĥ` acting trivially on the natural modules, maps into `R₀`
(`LocInst.Valid.cover_ker`); so it acts trivially on `M` and has zero cocycle there
(`LocInst.Valid.ker_trivial`, `HeadOK.ker_transl`), and the action and cocycle on `M` descend to
the image `D` of `Ĥ` on the natural modules (`tensor:completing-equation-m`; `Alg3.coverInst_valid`). If
`D = 1`, the comparison is an equality test (`tensor:completing-equation-m`; `Alg3.trivAlg`). Otherwise:

1. `cubic:detection` gives the cubic targets `C_j = T_j/J(T_j)`, `T_j` a tensor product of three
   natural or dual modules, with `C_j^D = 0` and `H^1(D, C_j) = 0`. Bases of `Hom_D(M, C_j)` are
   computed by linear algebra, and `M₂ = ker F` is the sum of the summands of `M` with types of
   degree at most two (`cubic:head-detection`, `GroupIso.ThreeTensor.cubic_head_detection`).
2. For every basis map `f`, solve `f(c_M(s)) = (ρ_{C_j}(s) - 1) b_f` on the generators `s`
   (consistent by `H^1(D, C_j) = 0`), so `f(c_M(g)) = g b_f - b_f`. The transporter on `M/M₂` is
   the system `g b_f = b_f + f(t_a)`; impose the equations successively
   (`transport:successive`), each a `PairingInst` with group the current stabilizer, `X_i` the
   duals of the three factors of `T_j`, `B_i = (X_j^* ⊗ X_k^*)^D`, `N = J(T_j) = im φ`, zero
   translations, `x = b_f` and `y` the pulled-back `b_f + f(t_a)`; each is solved by
   `cubic:pairing-transport`.
3. On the fibre `M₂` (`transport:fiber`), `cubic:low-presentation` presents `M₂ ≅ N₂/P₂`,
   `P₂ ≤ N₂ ≤ W₂^{⊕k}`, with `W₂` the degree-≤2 tensor module on the natural modules; transfer
   the points and generator translations and solve one degree-2 instance by `thm:deg2`
   (its budget `p^{Σ dim X_k}` is `LocInst.Valid.natBudget`).

The projection to `H` (`tensor:completing-equation-m`) is `coverProj`. The paper refers to
`prop:deg2-classical` only for the convention of projecting answers from the product cover
(`tensor:completing-equation-m`); that algorithm is not called. -/
theorem deg3_cover_solve (hP : PairingSolver) (h2 : Deg2Solver) : ∃ alg : CosetInst → TransOut,
    ComputableInPolyTime alg CosetInst.enc QTMTInst.encOut ∧
      ∀ x : CosetInst, x.Valid → x.CoverSpec (alg x) :=
  Alg3.deg3_cover_solve_alg hP h2

/-- **Completing the equation on `M` in one coset** (`tensor:completing-equation-m`): the cover comparison
`deg3_cover_solve`, projected to `H` by `coverProj`. -/
theorem deg3_coset_solve (hP : PairingSolver) (h2 : Deg2Solver) : ∃ alg : CosetInst → TransOut,
    ComputableInPolyTime alg CosetInst.enc QTMTInst.encOut ∧
      ∀ x : CosetInst, x.Valid → x.Spec (alg x) := by
  obtain ⟨cover, hcover, scover⟩ := deg3_cover_solve hP h2
  obtain ⟨img, himg, simg⟩ := cover_image
  exact ⟨coverProj img cover, coverProj_polyTime hcover himg,
    fun x hx => coverProj_spec simg x hx (scover x hx)⟩

/-- **The local step of `thm:deg3` exists** (`thm:deg3`), given solvers for
`cubic:pairing-transport` and `thm:deg2`: `locAlg` from `deg3_head`, `deg3_coset_solve` and
`qtmt_fibre`. -/
theorem deg3_local_step (hP : PairingSolver) (h2 : Deg2Solver) :
    ∃ loc : LocInst → LocOut, LocalStepOK loc := by
  obtain ⟨head, hhead, shead⟩ := deg3_head
  obtain ⟨coset, hcoset, scoset⟩ := deg3_coset_solve hP h2
  obtain ⟨fib, hfib, sfib⟩ := qtmt_fibre 3
  exact ⟨locAlg head coset fib, locAlg_polyTime hhead hcoset hfib,
    locAlg_spec shead scoset (fun I NU w gs hI hNU hq => sfib I NU w gs hI hNU hq)⟩

end GroupIso.ThreeTensor.Alg
