import GroupIso.Classical.OddWhole.External
import GroupIso.Verification.Audit

/-!
Axiom audit for step P6 of Phase 2, key `Ext`: two elementary steps of `family:odd-whole-hom`
(`family:odd-whole-hom`), in `Classical/OddWhole/External.lean`.

* `odd_whole_hom_restrictScalars` (restriction of scalars for one factor, `family:odd-whole-hom`) is
  proved from the explicit splitting of restriction of scalars in
  `Classical/OddWhole/ExtSemilinear.lean` (semilinear parts of additive maps, average over `L^×`);
  hence `odd_whole_hom_oneFactor` is proved.
* `odd_whole_hom_external` (independent factors, `family:odd-whole-hom`) is proved from
  `family:product-cocycles` and the irreducibility of the natural modules of the stable classical
  groups (`GroupIso.Deg2.R2bIndex.classical_natural_irreducible`, proved), through
  `Classical/OddWhole/ExtBase.lean`.

Neither uses a cited axiom.
-/

namespace GroupIso.Verification

-- `OddWhole/ExtBase`: coordinates, irreducibility and fixed vectors of basic modules, retracts,
-- one-sided matrix modules, the tensor basis.
#assert_proved GroupIso.Classical.P6Ext.isBasicOf_coords GroupIso.Classical.P6Ext.nat_mulSingle
  GroupIso.Classical.P6Ext.IrredFam GroupIso.Classical.P6Ext.irredFam_map
  GroupIso.Classical.P6Ext.IrredFam.fixed_eq_zero GroupIso.Classical.P6Ext.isClassical_of_clForm
  GroupIso.Classical.P6Ext.clForm_irredFam GroupIso.Classical.P6Ext.h0Zero_matRep_of_isBasicOf
  GroupIso.Classical.P6Ext.isBasicOf_dual GroupIso.Classical.P6Ext.h1Zero_of_retract
  GroupIso.Classical.P6Ext.h1Zero_sideRep_cols GroupIso.Classical.P6Ext.h1Zero_sideRep_rows
  GroupIso.Classical.P6Ext.tensorMat GroupIso.Classical.P6Ext.tensorMat_tmul
  GroupIso.Classical.P6Ext.tensorMat_prodTensorRep

-- `OddWhole/ExtSemilinear`: the absolute trace and power sums.
#assert_proved GroupIso.Classical.P6Ext.fdeg GroupIso.Classical.P6Ext.card_eq_pow_fdeg
  GroupIso.Classical.P6Ext.fdeg_pos GroupIso.Classical.P6Ext.sum_frob_natCast
  GroupIso.Classical.P6Ext.sum_units_frob_mul

-- `OddWhole/ExtSemilinear`: semilinear parts of additive maps.
#assert_proved GroupIso.Classical.P6Ext.frobV GroupIso.Classical.P6Ext.frobV_eq
  GroupIso.Classical.P6Ext.frobV_mulVec GroupIso.Classical.P6Ext.frobV_single
  GroupIso.Classical.P6Ext.frobV_add GroupIso.Classical.P6Ext.frobV_zero
  GroupIso.Classical.P6Ext.semiPart GroupIso.Classical.P6Ext.semiPart_add
  GroupIso.Classical.P6Ext.semiPart_smul GroupIso.Classical.P6Ext.semiMat
  GroupIso.Classical.P6Ext.semiPart_eq GroupIso.Classical.P6Ext.recon
  GroupIso.Classical.P6Ext.recon_add GroupIso.Classical.P6Ext.recon_zero
  GroupIso.Classical.P6Ext.recon_add_left GroupIso.Classical.P6Ext.recon_zero_left
  GroupIso.Classical.P6Ext.recon_semiMat GroupIso.Classical.P6Ext.actHom
  GroupIso.Classical.P6Ext.actHom_apply GroupIso.Classical.P6Ext.semiPart_actHom
  GroupIso.Classical.P6Ext.semiMat_actHom GroupIso.Classical.P6Ext.recon_act

-- `OddWhole/ExtSemilinear`: averaging over `L^×`, twists, perfect groups, the retract.
#assert_proved GroupIso.Classical.P6Ext.avg GroupIso.Classical.P6Ext.avg_apply
  GroupIso.Classical.P6Ext.avg_add GroupIso.Classical.P6Ext.avg_zero
  GroupIso.Classical.P6Ext.avg_smul GroupIso.Classical.P6Ext.avg_eq_self
  GroupIso.Classical.P6Ext.avg_actHom GroupIso.Classical.P6Ext.twistHom_twistHom
  GroupIso.Classical.P6Ext.twistHom_dualHom GroupIso.Classical.P6Ext.dualHom_twistHom_twistDualHom
  GroupIso.Classical.P6Ext.h1Zero_of_trivial_perfect
  GroupIso.Classical.P6Ext.dualHom_twistHom_transpose GroupIso.Classical.P6Ext.semiMat_add_left
  GroupIso.Classical.P6Ext.semiMat_zero_left GroupIso.Classical.P6Ext.h1Zero_restrictScalars_hom

-- The targets (`OddWhole/External`), and the one-factor step that rests on the first.
#assert_proved GroupIso.Classical.odd_whole_hom_restrictScalars
  GroupIso.Classical.odd_whole_hom_external GroupIso.Classical.odd_whole_hom_oneFactor
#assert_axioms GroupIso.Classical.odd_whole_hom_restrictScalars
  [propext, Classical.choice, Quot.sound]
#assert_axioms GroupIso.Classical.odd_whole_hom_external [propext, Classical.choice, Quot.sound]

end GroupIso.Verification
