import GroupIso
import GroupIso.Verification.Audit
import GroupIso.Verification.Algo
import GroupIso.Verification.MTC
import GroupIso.Verification.MatrixGroup
import GroupIso.Verification.Classical
import GroupIso.Verification.Deg2
import GroupIso.Verification.ThreeTensor
import GroupIso.Verification.GroupIsoSec
import GroupIso.Verification.W2Cent
import GroupIso.Verification.W2Sel
import GroupIso.Verification.W2Links
import GroupIso.Verification.W2Struct
import GroupIso.Verification.W2Index
import GroupIso.Verification.W3Local
import GroupIso.Verification.W3Layer
import GroupIso.Verification.W3Coords
import GroupIso.Verification.W3AltDom
import GroupIso.Verification.W3Cogen
import GroupIso.Verification.W3Convert
import GroupIso.Verification.W3R4
import GroupIso.Verification.W3Cl
import GroupIso.Verification.W3Bridge
import GroupIso.Verification.W3Eval
import GroupIso.Verification.W3Cubic
import GroupIso.Verification.W3Deep
import GroupIso.Verification.P6Orth
import GroupIso.Verification.P6Unit
import GroupIso.Verification.P6Sym
import GroupIso.Verification.P6UGen
import GroupIso.Verification.P6Ext
import GroupIso.Verification.P6NormRes
import GroupIso.Verification.P6Dual
import GroupIso.Verification.P6Flip
import GroupIso.Verification.P6bPrCubB
import GroupIso.Verification.P6bDerTr
import GroupIso.Verification.P6bPrCubA
import GroupIso.Verification.P6bC2Sq
import GroupIso.Verification.P6bC2BA
import GroupIso.Verification.P6bPrSteps
import GroupIso.Verification.P6bC2Adj
import GroupIso.Verification.P6bC2Dens
import GroupIso.Verification.P6bC2OrthH1
import GroupIso.Verification.P6bC2Img
import GroupIso.Verification.P6bOddImg
import GroupIso.Verification.W4Convert
import GroupIso.Verification.W4AltDom
import GroupIso.Verification.W4R4
import GroupIso.Verification.W4Bridge
import GroupIso.Verification.W4Eval
import GroupIso.Verification.W4Cl
import GroupIso.Verification.W4Cogen
import GroupIso.Verification.W4Deep
import GroupIso.Verification.W4Cubic
import GroupIso.Verification.W4MTC
import GroupIso.Verification.W4DMisc
import GroupIso.Verification.W4OddR
import GroupIso.Verification.W4AdjR
import GroupIso.Verification.W4SqR
import GroupIso.Verification.W4ImgR
import GroupIso.Verification.W4PrA
import GroupIso.Verification.W4PrB
import GroupIso.Verification.W5AltDom
import GroupIso.Verification.W5MG
import GroupIso.Verification.W5OrthImg
import GroupIso.Verification.W5HomRange
import GroupIso.Verification.W5Deep
import GroupIso.Verification.W5R4
import GroupIso.Verification.W5Cubic
import GroupIso.Verification.W5Cogen
import GroupIso.Verification.W5Cl
import GroupIso.Verification.W5MTC
import GroupIso.Verification.W5CubH1
import GroupIso.Verification.W6CubH1
import GroupIso.Verification.W6R4
import GroupIso.Verification.W6Cubic
import GroupIso.Verification.W6Cogen
import GroupIso.Verification.W6Cl
import GroupIso.Verification.W6MTC
import GroupIso.Verification.W6Deep
import GroupIso.Verification.W7MTC
import GroupIso.Verification.W7ClOdd
import GroupIso.Verification.W7ClTwo
import GroupIso.Verification.W7Cogen
import GroupIso.Verification.W7Cubic
import GroupIso.Verification.W7Deep
import GroupIso.Verification.W8Gap
import GroupIso.Verification.W8ClOdd
import GroupIso.Verification.W8MTC
import GroupIso.Verification.W8Cubic
import GroupIso.Verification.W8Cogen
import GroupIso.Verification.W8ClTwo
import GroupIso.Verification.W8Deep
import GroupIso.Verification.W9Forms
import GroupIso.Verification.W9Cubic
import GroupIso.Verification.W9Cogen
import GroupIso.Verification.W9Deep
import GroupIso.Verification.W10Shifts
import GroupIso.Verification.W10Ax
import GroupIso.Verification.W10Cogen
import GroupIso.Verification.W10Deep
import GroupIso.Verification.W10DeepG2
import GroupIso.Verification.W11DeepG2
import GroupIso.Verification.W11DeepT
import GroupIso.Verification.W11Ax
import GroupIso.Verification.W11Cogen
import GroupIso.Verification.W11Deep
import GroupIso.Verification.W12Glue
import GroupIso.Verification.W12Cubic
import GroupIso.Verification.W12G7
import GroupIso.Verification.W12Ax
import GroupIso.Verification.W13Cover
import GroupIso.Verification.W13G7
import GroupIso.Verification.W13T
import GroupIso.Verification.W13Cogen
import GroupIso.Verification.W13Ax
import GroupIso.Verification.W13Glue
import GroupIso.Verification.W14G7P
import GroupIso.Verification.W14T23
import GroupIso.Verification.W14Cogen
import GroupIso.Verification.W14Ax
import GroupIso.Verification.W14Run
import GroupIso.Verification.W15Alt
import GroupIso.Verification.W15T23
import GroupIso.Verification.W15Cogen
import GroupIso.Verification.W15Ax
import GroupIso.Verification.W15Glue
import GroupIso.Verification.W16Jz
import GroupIso.Verification.W16Pair
import GroupIso.Verification.W16T3b
import GroupIso.Verification.W16Cogen
import GroupIso.Verification.W16Ax
import GroupIso.Verification.W16RunFacts
import GroupIso.Verification.W17FMaps
import GroupIso.Verification.W17Unbal
import GroupIso.Verification.W17Bal
import GroupIso.Verification.W17Paired
import GroupIso.Verification.W17Cogen
import GroupIso.Verification.W17Ax
import GroupIso.Verification.W17Ker
import GroupIso.Verification.W17Nu
import GroupIso.Verification.W18KerC
import GroupIso.Verification.W18KerR
import GroupIso.Verification.W18Unbal
import GroupIso.Verification.W18Nu
import GroupIso.Verification.W18FMaps
import GroupIso.Verification.W18Bal
import GroupIso.Verification.W18Paired
import GroupIso.Verification.W18Cogen
import GroupIso.Verification.W18Ax
import GroupIso.Verification.W19NatSmall
import GroupIso.Verification.W19FSys
import GroupIso.Verification.W19Paired
import GroupIso.Verification.W19CogenTy
import GroupIso.Verification.W19Ax
import GroupIso.Verification.W19KerR
import GroupIso.Verification.W19Nu
import GroupIso.Verification.W20Cent
import GroupIso.Verification.W20PNat
import GroupIso.Verification.W20PNoFail
import GroupIso.Verification.W20CogenSL
import GroupIso.Verification.W20CogenSU
import GroupIso.Verification.W20CogenSpO
import GroupIso.Verification.W20Ax
import GroupIso.Verification.W20KerR
import GroupIso.Verification.W21KerR
import GroupIso.Verification.W21PGL
import GroupIso.Verification.W21CogenSU
import GroupIso.Verification.W21CogenO
import GroupIso.Verification.W21CogenSp
import GroupIso.Verification.W21Ax
import GroupIso.Verification.W22Ax
import GroupIso.Verification.W23Clean
import GroupIso.Verification.W23DV
import GroupIso.Verification.F1Prelim
import GroupIso.Verification.F1Flags
import GroupIso.Verification.F1MGrp
import GroupIso.Verification.F1Deg2
import GroupIso.Verification.F1ClCoh
import GroupIso.Verification.F1ClInj
import GroupIso.Verification.F1ClMod
import GroupIso.Verification.F1Tens
import GroupIso.Verification.F2Enc
import GroupIso.Verification.F2SLP
import GroupIso.Verification.F2ClCoh
import GroupIso.Verification.F2RepAlg
import GroupIso.Verification.F2ClMod
import GroupIso.Verification.F2Tens
import GroupIso.Verification.F3Enc
import GroupIso.Verification.F3ReprRed
import GroupIso.Verification.F4Alg8
import GroupIso.Verification.F4Cubic
import GroupIso.Verification.F4Inj
import GroupIso.Verification.F4Transp

/-!
# Verification

Checked on every build (`defaultTargets` includes this module):

* every declaration listed under "proved" depends only on the core axioms and cited axioms
  (`GroupIso.Cited.*`), never on `sorryAx`;
* the only project axioms are the cited ones;
* the axioms of `headline`, recorded exactly. Since wave 21 `sorryAx` no longer appears: every
  non-cited step is proved.
-/

namespace GroupIso.Verification

#assert_project_axioms_cited

#list_cited_axioms

/-! ## Formerly cited results, now proved

These keep their `GroupIso.Cited` names and types but are theorems, proved from vendored
third-party code (`GroupIso/Vendor/`). They depend on the core axioms only. -/

-- [Wil09, Thm 2.3], from AxiomMath/CFSG (`GroupIso/Vendor/CFSG/`).
#assert_proved GroupIso.Cited.wil09_aut_alternating
#assert_axioms GroupIso.Cited.wil09_aut_alternating [propext, Classical.choice, Quot.sound]

/-! ## Proved results -/

/-! ## The headline theorem

`headline` is proved from `group_main`, which is proved from the layer lemma `group_main_layer`
and the cited Babai–Codenotti–Qiao algorithm (`bcq12_isoCoset`, which depends on the
classification of finite simple groups). The proof in §9 builds on `thm:deg3` and reaches
the following cited axioms.

* the permutation-group operations of `struct:permutation-operations` (`sims71_membership`,
  `sims71_normalClosure`, `sims71_order`, `sims71_pointwiseStabilizer`, `sims71_transporter`),
  used throughout; succinct generating sets (`sims71_succinctGens`) are proved from
  `sims71_membership` since wave 23;
* the radical of `struct:algebra` (`ron90_radical`), in the semisimple head of the local step of
  `thm:deg3`;
* the quasisimplicity of the stable classical groups (`kleidmanLiebeck90_classical_quasisimple`),
  in the classical solver `prop:deg2-classical` (the unused factors of the product cover are
  perfect, `Deg2.Cl.cl_good`) and in the index of the selected classical product
  (`Deg2.R2b.selected_index`) in step R2 of `thm:deg2`;
* the large primitive linear groups (`jzp11_largePrimitive`, which depends on the classification
  of finite simple groups), in the local components of `thm:large-component`, reached through
  step R2 of `thm:deg2`;
* the automorphisms of the classical groups (`steinberg60_iso_semilinear`, [Ste60] with [Art55]
  and [KL90], derived form), in the diagonal links of `thm:large-component`, item 4;
* the composition factors of permutation groups (`gmp17_simpleSection_bound`, which depends on
  the classification of finite simple groups), in item 3 of `thm:large-component`
  (`LC.selected_covers`, `thm:large-component`);
* the outer automorphism count of the classical groups (`steinberg60_out_classical`, [Ste60]), in
  the index of the selected classical product (`Deg2.R2b.selected_index`, `lem:multiplicity-bound`)
  in step R2 of `thm:deg2`;
* the Kantor–Luks composition series and centralisers of normal subgroups
  (`kl90_compositionSeries`, `kl90_centralizer`, both depending on the classification of finite
  simple groups), in the components of a matrix group (`app:matrix-layer`, `app:matrix-components`),
  reached through the local components of `thm:large-component`;
* the first cohomology of the odd-characteristic target models (`family:odd-whole-hom`), in step 1 of `family:representation-reduction` (through
  `Classical.Alg.reprRed_cogenerator_odd`, Step C1 of the classical solver): the general linear
  groups (`ffss99_gl_h1_short`, with the stable range of `putman23_sl_stabilization_injective`,
  both in derived form), perfectness and split central extensions
  (`steinberg81_derived_perfect_centralExt_split`, derived form), and the orthogonal
  results of [Taylor92] (`taylor92_omega_odd`, `taylor92_omega_siegel`); the unitary generation
  `taylor92_su_transvections` left the path in wave 23 (it was an unused hypothesis of
  `odd_whole_hom_unitary`);
* the absolute irreducibility and composition-disjointness inputs of `family:odd-image`
  (`family:matrix-enveloping-algebras-injective-quotients`, `family:odd-image`): `steinberg_twistProduct_absIrred`,
  `steinberg_eqTwist_disjoint` ([SteinbergLectures, Thms 41, 43], derived form),
  `guralnickTiep05_adjoint_absIrred`, `guralnickTiep05_formAdjoint_absIrred` ([GuralnickTiep2005,
  §3.2], derived form) and `guralnickTiep05_square_absIrred` ([Lubeck01, Thm 5.1, Table 2], derived
  form), in the cogeneration of the odd-characteristic cogenerator (step 1 of
  `family:representation-reduction`, through `W4OddR.univ_detect` and
  `W5Cogen.cogenerates_of_univEmb`, since wave 5);
* the multiplicativity of the spinor norm in odd characteristic (`taylor92_spinor_mul`,
  [Taylor92, Thm 11.32]), with `taylor92_omega_odd`, in the odd-characteristic index bound of
  `family:classical-characters` used for the index of `D` in the ambient
  group of the classical solver (`Deg2.W5Cl.gInv_index`, `family:derived-filter-construction`, Steps C3–C4);
* the characteristic-two cohomology inputs of `tensor:cubic-cohomology` (assembled
  at `tensor:cubic-cohomology`), reached since wave 6 through `H^1(D, C_j) = 0` in `cubic:detection` (`W5Cubic.fp_cubic_h1_one`, the prime-field descent of
  `Classical.tensor_cubic_one_factor`): the general linear groups (`ffss99_gl_h1_cubic_char2`,
  `ffss99_gl_h2_natural_char2`, [FFSS99] with [PutmanTwisted], derived form, in
  `tensor:gl-cohomology`), the symplectic groups
  (`djamentVespa10_sp_h1_ext`, [DjamentVespa2010, Cor 3.33], cited literally since wave 23;
  `djamentVespa10_sp_stabilization`, [DjamentVespa2010, Cors 3.32–3.33], derived form; in
  `tensor:sp-cubic-cohomology`; until wave 22 the first was bundled with
  the manuscript's functor computation of `tensor:sp-cubic-cohomology`, now proved in Lean, in the
  derived-form axiom `djamentVespa10_sp_cubic_h1_finrank`), and
  Witt's extension theorem (`taylor92_witt_extension`, [Taylor92, Thm 7.4], in
  `tensor:binary-insertion-support`, `family:char2-invariant-tools`);
* the matrix factors of `struct:algebra` (`ron90_quotient`, `struct:algebra`), reached since
  wave 7 through the augmented equivalence step of §4.2 (`linear:framework-reduction`, by
  `struct:corner-isomorphism`) in the odd-characteristic matrix tuple congruence
  (`W5Cl.matrix_tuple_coset_odd`, `family:projected-equation-construction`, Steps C3–C4 of the classical solver);
* the characteristic-two description `Ω(Q) = ker Δ` of the orthogonal groups
  (`taylor92_omega_two`, [Taylor92, Thms 11.43, 11.51]), in the index bound of
  `family:classical-characters` used for the index of `D` in the ambient
  group `W7ClTwo.qInv` of the characteristic-two classical solver (`W7ClTwo.qInv_index_of_valid`,
  `family:derived-filter-construction`, Steps C3–C4; since wave 7);
* the unit-group generators of `struct:algebra` (`ron90_unitGenerators`, [IQ19, Thm 18],
  [Ron90]), reached since wave 8 through the exchanged pairs of factors of `F/J` (`lem:semisimple-quotient`, used in odd characteristic at `linear:represented-algebra-outputs`) in the odd-characteristic semisimple step
  `W7ClOdd.ssq_odd` (`W8ClOdd.starq_pair_g`) of the matrix tuple congruence over `F_p`
  (`W5Cl.matrix_tuple_coset_odd`, Steps C3–C4 of the classical solver);
* the restriction to `SU_n(3)` of the simple layer `Kp / Ap` (type `2ω₁ + ω_{n-1}`) of the mixed
  product `V ⊗ V ⊗ V^*` (`steinberg_su_mixed_restrict`, derived form of [SteinbergLectures,
  Thm 43], `cubic:mixed-powers`, `cubic:finite-restriction`), in the detection property of `cubic:detection`
  (`cubic:detection`, `cubic:socle-witness`; `W4Cubic.target_simple_detect` through
  `W8Cubic.comp_detect_K`, `W10Ax.cubic_witness`, `W11Ax.cubic_witness_eqTwist` and
  `W22Ax.cubic_witness_unitary_three`). Until wave 21 this was the derived-form axiom
  `steinberg_cubic_witness_eqTwist_rest` (the actual submodules of the cubic products of one
  stable classical factor in one twist class, the manuscript's highest-weight construction of
  `cubic:detection`; since wave 8 for all exponents as `steinberg_cubic_witness`, restricted in
  waves 10–21 to `SU(σ, H)` over `F_4` and `F_9`); in wave 22 the remaining cases are proved by
  root elements of `SU` in standard coordinates (`W22Ax.cubic_witness_unitary_two` over `F_4`;
  over `F_9` all layers but `Kp / Ap`), and the old axiom is removed;
* Steinberg's tensor-product theorem for a square type outside degree one times an occurrence at
  a new twist exponent (`steinberg_squareLayer_simple`, [SteinbergLectures, Thms 41, 43], derived
  form of `cubic:different-twists`, `cubic:finite-restriction`), with `steinberg_square_witness_eqTwist` below, in
  the cases of `cubic:detection` for one classical factor with two or three twist classes
  (`cubic:different-twists`; `W10Ax.cubic_witness`, consumed by `W8Cubic.comp_detect_K`; since
  wave 10);
* the square constituents of one stable classical factor over its defining field: every simple
  subquotient of a product of two twisted natural or dual modules with exponents congruent
  modulo the twist period, outside degree one, is absolutely irreducible and lies in an actual
  square submodule with no other such type (`steinberg_square_witness_eqTwist`,
  [GuralnickTiep2005, §3.2] with [SteinbergLectures, Thms 41, 43],
  derived form of `cubic:highest-weight-setup`, `cubic:different-twists`, `cubic:finite-restriction`), in the detection property of
  `cubic:detection` for two positions on one factor of the central product and the third on
  another (`cubic:socle-witness`, `cubic:detection`; `W8Cubic.fp_detect_two_one` through
  `W9Cubic.two_one_detect` and `W10Ax.cubic_witness_two_one`, whose descent to `F_p`, `cubic:field-descent`, is proved; since wave 10, replacing the wave-9 axiom
  `steinberg_cubic_witness_two_one`), and, with `steinberg_squareLayer_simple`, in the cases of
  one classical factor with two or three twist classes (`cubic:different-twists`,
  `W10Ax.cubic_witness`; since wave 10). The case of distinct twists is proved from
  `steinberg_twistProduct_absIrred` (`W10Ax.square_witness`); the first wave-10 version of the
  axiom, `steinberg_square_witness`, covered all exponents;
* the maximum-deficiency subspace algorithm for matrix spaces over finite fields
  (`iqs18_maxDeficiency`, [IQS18, Thm 1.5, Cor 1.7(2)]), cited at `tensor:g7-canonical-boundary` for the
  canonical common zero block of `tensor:g7-canonical-boundary`, in Step T4 of
  `tensor:algorithm` (`tensor:tensor-reductions`; `W12T.canon`, `W13Glue.t4A`, plugged into `W3Deep.g7_run`
  since wave 13);
* the composition-disjointness of the square and the adjoint module of `SL_m(K)` in characteristic
  two at twist `0` (`steinberg_leviSquare_disjoint`, [SteinbergLectures, Thms 41, 43], derived
  form), with `steinberg_eqTwist_disjoint` and `steinberg_twistProduct_absIrred`, in the separation
  of the square, dual-square and adjoint components of a special linear factor by the two-sided
  Chinese remainder argument (`family:binary-images`: the square has no trivial composition factor;
  `W20CogenSL.slSquare_nontriv`, `W20CogenSL.sq_compDisjoint`, consumed by
  `W17Cogen.envCoverK_fqOut_linear`; since wave 20);
* degree-two Schur–Weyl duality for `SL_n(K)`, `|K| > 2` (`bensonDoty09_schurWeyl_two`,
  [BensonDoty09, Cor 4.4], cited at `family:general-linear-symplectic-unitary-tensor-squares` for `family:gl-square`): the enveloping
  algebra of `SL_n(K)` on `T = V ⊗ V` is `End_{K[x]}(T)` (`W15Cogen.sl_square_envAlg`), in the
  square block of a special linear factor (`family:binary-images`: the injectives `T`, `T/A`;
  `W20CogenSL.exists_lift`, consumed by `W17Cogen.envCoverK_fqOut_square`; since wave 20);
* degree-two Schur–Weyl duality for `Sp(J)` over an algebraically closed field
  (`dipperDotyHu_sp_schurWeyl_two`, [DipperDotyHu, Prop 1.3, Eq. (1.1)], cited at `family:general-linear-symplectic-unitary-tensor-squares`, `family:sp-square`) and the non-isomorphism of the nontrivial composition factors of the
  Frobenius twists of the symplectic square (`steinberg_spSquare_twist_disjoint`,
  [SteinbergLectures, Thms 41, 43], derived form, `family:sp-square`), through
  `Classical.family_sp_square` (the prime-field enveloping algebra `F_2 I + 𝒜₀` of the square of a
  symplectic factor), in the maps from the dual of the enveloping algebra for a symplectic factor in
  characteristic two (`family:binary-images`, `family:combined-characteristic-two-action`, `family:representation-reduction`;
  `W21CogenSp.exists_liftB0`, consumed by `W19CogenTy.envCover0_symplectic`; since wave 21). -/

#assert_axioms GroupIso.headline
  [propext, Classical.choice, Quot.sound, GroupIso.Cited.bcq12_isoCoset,
    GroupIso.Cited.ron90_radical, GroupIso.Cited.sims71_membership,
    GroupIso.Cited.sims71_normalClosure, GroupIso.Cited.sims71_order,
    GroupIso.Cited.sims71_pointwiseStabilizer, GroupIso.Cited.sims71_transporter,
    GroupIso.Cited.kleidmanLiebeck90_classical_quasisimple, GroupIso.Cited.jzp11_largePrimitive,
    GroupIso.Cited.steinberg60_iso_semilinear, GroupIso.Cited.gmp17_simpleSection_bound,
    GroupIso.Cited.steinberg60_out_classical, GroupIso.Cited.kl90_compositionSeries,
    GroupIso.Cited.kl90_centralizer, GroupIso.Cited.ffss99_gl_h1_short,
    GroupIso.Cited.putman23_sl_stabilization_injective,
    GroupIso.Cited.steinberg81_derived_perfect_centralExt_split, GroupIso.Cited.taylor92_omega_odd,
    GroupIso.Cited.taylor92_omega_siegel, GroupIso.Cited.steinberg_twistProduct_absIrred,
    GroupIso.Cited.steinberg_eqTwist_disjoint, GroupIso.Cited.guralnickTiep05_adjoint_absIrred,
    GroupIso.Cited.guralnickTiep05_formAdjoint_absIrred,
    GroupIso.Cited.guralnickTiep05_square_absIrred, GroupIso.Cited.taylor92_spinor_mul,
    GroupIso.Cited.ffss99_gl_h1_cubic_char2, GroupIso.Cited.ffss99_gl_h2_natural_char2,
    GroupIso.Cited.djamentVespa10_sp_h1_ext, GroupIso.Cited.djamentVespa10_sp_stabilization,
    GroupIso.Cited.taylor92_witt_extension, GroupIso.Cited.ron90_quotient,
    GroupIso.Cited.taylor92_omega_two, GroupIso.Cited.ron90_unitGenerators,
    GroupIso.Cited.steinberg_su_mixed_restrict, GroupIso.Cited.steinberg_square_witness_eqTwist,
    GroupIso.Cited.steinberg_squareLayer_simple, GroupIso.Cited.iqs18_maxDeficiency,
    GroupIso.Cited.steinberg_leviSquare_disjoint, GroupIso.Cited.bensonDoty09_schurWeyl_two,
    GroupIso.Cited.dipperDotyHu_sp_schurWeyl_two, GroupIso.Cited.steinberg_spSquare_twist_disjoint]

/-! ## Reductions recorded by the audit

`#assert_proved_modulo d [s₁, …]` audits the dependencies of `d` while treating the listed
statements as inputs. These checks record how the paper's algorithms build on one another. -/

#assert_proved_modulo GroupIso.headline
  [GroupIso.GroupIsoSec.group_module_transport, GroupIso.GroupIsoSec.group_h2_transport]
-- All of §9 is proved from `thm:deg3` (§8) and cited axioms.
#assert_proved_modulo GroupIso.headline [GroupIso.ThreeTensor.thm_deg3]
#assert_proved_modulo GroupIso.group_main_layer
  [GroupIso.GroupIsoSec.group_module_transport, GroupIso.GroupIsoSec.group_h2_transport]
#assert_proved_modulo GroupIso.GroupIsoSec.group_h1_transport [GroupIso.ThreeTensor.thm_deg3]
#assert_proved_modulo GroupIso.GroupIsoSec.group_h2_transport [GroupIso.ThreeTensor.thm_deg3]
#assert_proved_modulo GroupIso.GroupIsoSec.group_module_transport
  [GroupIso.GroupIsoSec.group_h1_transport]

-- Spine: Cayley tables and their validity check.
#assert_proved GroupIso.CayleyTable.isGroupTableB_iff GroupIso.CayleyTable.isGroupTableB_polyTime
  GroupIso.CayleyTable.IsoCosetSpec.isSome_iff

-- Representations: straight-line programs and permutation-group outputs (`struct:permutation-operations`).
#assert_proved GroupIso.SLP.eval_map GroupIso.SLP.eval_mem GroupIso.SLP.eval_mem_closure
  GroupIso.decPerm_eq GroupIso.genGroup_eq_closure_decPerm GroupIso.subset_conjClosureIn
  GroupIso.normalIn_conjClosureIn GroupIso.conjClosureIn_le

-- Preliminaries (main.tex §3, Appendix A).
#assert_proved GroupIso.trans_eq_smul_stabilizer GroupIso.stabilizer_eq_closure_of_trans_eq_iUnion
  GroupIso.trans_inter_smul_subgroup GroupIso.trans_comap_equivariant
  GroupIso.stabilizer_comap_equivariant
  GroupIso.affAct_mul_iff GroupIso.affAct_shift GroupIso.exists_fixed_iff
  GroupIso.AffCoboundary.affCocycle
  GroupIso.transport_fiber GroupIso.translationKernel_add GroupIso.translationKernel_conj
  GroupIso.translationKernel_factor
  GroupIso.gamma_mul GroupIso.gamma_add GroupIso.gamma_eq_zero_iff GroupIso.gamma_comp
  GroupIso.exists_equivariant_section_iff GroupIso.observation_ker
  GroupIso.extCocycle_mem GroupIso.extCocycle_cocycle GroupIso.extCocycle_normalised
  GroupIso.extAct_indep GroupIso.extCocycle_change GroupIso.exists_hom_section_iff
  GroupIso.shapeMat_mul GroupIso.shapeMat_one GroupIso.TensorShape.length_le_degree

-- Preliminaries, continued: `group:restriction-average`, used in §9 and
-- Appendix C (`GroupIso/Prelim/RestrictionAverage.lean`).
#assert_proved GroupIso.group_restriction_average_one GroupIso.group_restriction_average_two
  GroupIso.restriction_average_one_of_isUnit GroupIso.restriction_average_two_of_isUnit
  GroupIso.RestrictionAverage.cocycle₁_eq_average_term
  GroupIso.RestrictionAverage.averageTerm_cocycle
  GroupIso.RestrictionAverage.isCocycle₁_restrict GroupIso.RestrictionAverage.isCoboundary₁_restrict
  GroupIso.RestrictionAverage.isCocycle₂_restrict GroupIso.RestrictionAverage.isCoboundary₂_restrict

end GroupIso.Verification
