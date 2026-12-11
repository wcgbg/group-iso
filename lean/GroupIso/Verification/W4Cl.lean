import GroupIso.Deg2.Cl.Main
import GroupIso.Verification.Audit

/-!
Axiom audit for wave 4, key `Cl`:

* Steps C3–C4 of the classical solver, the matrix part `Deg2.W3Cl.cl_projected_mat` (`transport:two-reductions-before-solving-matrices`, `app:classical-transporter`), reduced in `Deg2/Cl2/ProjMat.lean` to the ambient matrix step
  `Deg2.W3Cl.cl_ambient` (Subsubsection `family:projected-equation-construction`; see `Deg2/W5Cl/Glue.lean`). The derived-group filter and the reunion
  (Subsubsection `family:derived-filter-construction`, with
  `transport:union`, `prelim:transporter-unions`) are proved in `Deg2/W4Cl/` (namespace `GroupIso.W4Cl`), from
  `Cited.sims71_membership`, which `GroupIso.headline` already depends on.
-/

namespace GroupIso.Verification

-- `W4Cl/Bfs`: orbit and kernel on the right cosets of a subgroup (`family:derived-filter-construction`).
#assert_proved GroupIso.W4Cl.pairsN GroupIso.W4Cl.length_pairsN GroupIso.W4Cl.getElem_pairsN
  GroupIso.W4Cl.mem_pairsN GroupIso.W4Cl.mem_pairsN_of GroupIso.W4Cl.same GroupIso.W4Cl.img
  GroupIso.W4Cl.bStep GroupIso.W4Cl.orbit GroupIso.W4Cl.repIdx GroupIso.W4Cl.schreierG
  GroupIso.W4Cl.filtOf GroupIso.W4Cl.filt GroupIso.W4Cl.bStep_prefix GroupIso.W4Cl.bStep_of_le
  GroupIso.W4Cl.img_prefix GroupIso.W4Cl.exists_same_bStep GroupIso.W4Cl.foldK
  GroupIso.W4Cl.foldK_succ GroupIso.W4Cl.foldK_prefix GroupIso.W4Cl.foldK_stop
  GroupIso.W4Cl.foldK_full GroupIso.W4Cl.exists_same_foldl GroupIso.W4Cl.foldl_prefix'
  GroupIso.W4Cl.foldl_inv' GroupIso.W4Cl.mem_submonoid_closure_of_mem_closure
  GroupIso.W4Cl.OrbInv GroupIso.W4Cl.forall₂_getD GroupIso.W4Cl.not_mem_of_pairwise
  GroupIso.W4Cl.same_iff GroupIso.W4Cl.orbInv_init GroupIso.W4Cl.orbInv_step
  GroupIso.W4Cl.orbInv_orbit GroupIso.W4Cl.orbit_closed GroupIso.W4Cl.FiltSpec
  GroupIso.W4Cl.filt_spec

-- `W4Cl/Tup`: tuples of matrices and membership in `D` (`family:derived-filter-construction`).
#assert_proved GroupIso.W4Cl.tmulL GroupIso.W4Cl.inDB GroupIso.W4Cl.tupRep_tmulL
  GroupIso.W4Cl.tupRep_invsOfL GroupIso.W4Cl.grpV_le_map GroupIso.W4Cl.inDB_iff
  GroupIso.W4Cl.tupRepOK

-- `W4Cl/Join`: the reunion of the branches (`transport:union`, `prelim:transporter-unions`, `family:derived-filter-construction`).
#assert_proved GroupIso.W4Cl.joinStep GroupIso.W4Cl.joinL GroupIso.W4Cl.CosetClosed
  GroupIso.W4Cl.stabT GroupIso.W4Cl.mem_stabT GroupIso.W4Cl.unionSet GroupIso.W4Cl.JoinInv
  GroupIso.W4Cl.unionSet_append GroupIso.W4Cl.joinInv_step GroupIso.W4Cl.joinInv_foldl
  GroupIso.W4Cl.joinL_spec

-- `W4Cl/AmbDefs`, `W4Cl/Correct`: the ambient answer, and the filter and the reunion are correct.
#assert_proved GroupIso.Deg2.W3Cl.AmbSpec GroupIso.Deg2.W3Cl.ProjAmbSpec GroupIso.W4Cl.filtJ
  GroupIso.W4Cl.projOf GroupIso.W4Cl.length_le_index GroupIso.W4Cl.presRep_unique
  GroupIso.W4Cl.transD_cosetClosed GroupIso.W4Cl.projOf_spec

-- `W4Cl/PolyTime`: the polynomial-time certificate.
#assert_proved GroupIso.W4Cl.findIdxWithInput' GroupIso.W4Cl.tmulL_polyTime
  GroupIso.W4Cl.tupBound GroupIso.W4Cl.length_matMulP_le GroupIso.W4Cl.length_tmulL_le
  GroupIso.W4Cl.img_eq GroupIso.W4Cl.img_polyTime GroupIso.W4Cl.ctxI_polyTime
  GroupIso.W4Cl.inDB_polyTime GroupIso.W4Cl.bStepJ GroupIso.W4Cl.sameImg_polyTime
  GroupIso.W4Cl.bStepJ_polyTime GroupIso.W4Cl.size_bStepJ GroupIso.W4Cl.pairsN_polyTime
  GroupIso.W4Cl.orbit_polyTime GroupIso.W4Cl.witIdx_polyTime GroupIso.W4Cl.wit_polyTime
  GroupIso.W4Cl.repIdx_polyTime GroupIso.W4Cl.schreierG_polyTime GroupIso.W4Cl.filtOfJ
  GroupIso.W4Cl.filtOfJ_polyTime GroupIso.W4Cl.filtJ_polyTime GroupIso.W4Cl.joinStep_polyTime
  GroupIso.W4Cl.size_joinStep GroupIso.W4Cl.projOf_polyTime

-- The target: the matrix part of Steps C3–C4 from the ambient matrix step, and the classical
-- solver.
#assert_proved_modulo GroupIso.Deg2.W3Cl.cl_projected_mat [GroupIso.Deg2.W3Cl.cl_ambient]
#assert_proved_modulo GroupIso.Deg2.Cl.cl_projected [GroupIso.Deg2.W3Cl.cl_ambient]
#assert_proved_modulo GroupIso.Deg2.prop_deg2_classical
  [GroupIso.Classical.family_representation_reduction, GroupIso.Deg2.W3Cl.cl_ambient]

end GroupIso.Verification
