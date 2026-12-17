import GroupIso.MTC.Lifting
import GroupIso.MTC.Basic
import GroupIso.MTC.Instances
import GroupIso.MTC.Congruence
import GroupIso.MTC.RadLayer
import GroupIso.MTC.Obstruction
import GroupIso.MTC.Semisimple
import GroupIso.MTC.AffineTransporter
import GroupIso.MTC.Deg1
import GroupIso.Prelim.Corner
import GroupIso.MTC.Alg.Arith
import GroupIso.MTC.Alg.ArithPolyTime
import GroupIso.MTC.Alg.SLPEval
import GroupIso.MTC.Alg.Digits
import GroupIso.MTC.Alg.DigitsPolyTime
import GroupIso.MTC.Alg.AffAct
import GroupIso.MTC.Alg.Layer
import GroupIso.MTC.Alg.LayerList
import GroupIso.MTC.Alg.Combined
import GroupIso.MTC.Alg.StepDefs
import GroupIso.MTC.Alg.StepSpec
import GroupIso.MTC.Alg.Main
import GroupIso.MTC.Alg.StepPolyTime
import GroupIso.MTC.Alg.FormReduce
import GroupIso.MTC.Alg.Deg1Defs
import GroupIso.MTC.Alg.Deg1PolyTime
import GroupIso.MTC.Alg.Deg1Red
import GroupIso.MTC.Leaves.SSQInst
import GroupIso.MTC.Leaves.Restrict
import GroupIso.MTC.Leaves.RestrictPolyTime
import GroupIso.MTC.Leaves.SemisimpleStep
import GroupIso.MTC.Leaves.Coords
import GroupIso.MTC.Leaves.CoordsPolyTime
import GroupIso.MTC.Leaves.CornerInst
import GroupIso.MTC.Leaves.CornerMath
import GroupIso.MTC.Leaves.CornerAlg
import GroupIso.MTC.Leaves.CornerSpec
import GroupIso.MTC.Leaves.StarQ
import GroupIso.MTC.Leaves.QuotCoords
import GroupIso.MTC.Leaves.SSQGlue
import GroupIso.MTC.Leaves.SSQGlueSpec
import GroupIso.MTC.Leaves.SSQAssemble
import GroupIso.MTC.Deg1Enc
import GroupIso.MTC.RepAlg

/-! Aggregator for `GroupIso.MTC`: imports every module of this section (main.tex `sec:matrix-tuple-congruence`,
the introduction's 273 and 283, and the preliminary `struct:corner-isomorphism`, `prelim:algebra-structures`, which
§4.2 uses). -/
