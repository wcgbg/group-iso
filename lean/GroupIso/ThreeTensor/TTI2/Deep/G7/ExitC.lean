import GroupIso.ThreeTensor.TTI2.Deep.G7.Defs

/-!
# Step G7: the direct test (ii) of `tensor:affine-direct-exits`(ii) (`tensor:affine-direct-exits`, proof of `tensor:affine-direct-exits`): "If the linear
equations `(ρ_s - I_Z) b = c_s` (`s ∈ S_H`) have a solution `b ∈ Z`, the original comparison is
equivalent to the ordinary comparison `g Trans_{H,ρ}(x + b, y + b)`, giving exit (c) with unchanged
group and argument spaces."

* `tC_zero`: for the solution `u` returned by `FpLA.solve` on the system `sysMatC` and `b` its
  first `D` coordinates, every listed translation `c_s + b - ρ_s(b)` of `W9Deep.tInst I b` is
  zero (the computation of `W9Deep.tC_mem_span` with no pairing vectors);
* `exitC_ordOK`: the comparison of the direct test is an equivalent ordinary comparison
  (`OrdOK`): it satisfies the invariant (`W9Deep.tinv_tInst`), its translations vanish, and it has
  the transporter of the call (`W9Deep.tr_tInst`, `tensor:change-origin-h`).

(The cocycle identity that extends the equations from the generators to all of `H`, `tensor:affine-direct-exits`, is in `W11DeepT.ch_eq_zero`, which `W11DeepT.trans_ordinary` uses.)
-/

namespace GroupIso.W12G7

open Matrix
open GroupIso.Deg2.Alg (CallSt grp tr pOf)
open GroupIso.Deg2.Alg2 (affSub parQ QRel decVec_affSub xlen_eq' decMat_tensorMatQ)
open GroupIso.Deg2.Alg2.FpA (md elt vel vecNegP getD_map_range cast_md decFp_singleton)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (sysRow lZ sysRhs tInst zeroC gData gData_rel ucF wF sysRow_dot
  getD_flatMap_range decVec_negX)

section Solve

variable {p : ℕ} [Fact p.Prime] {I : QTMTInst} (hv : I.ValidOver (decFp p) 3) (hp : I.field.p = p)
  (hP : I.P = [])
include hv hp hP

/-- **The translations of the comparison of the direct test vanish** (`tensor:affine-direct-exits`): if
the system `(ρ_s - I_Z) b = c_s` has the solution `u`, with `b` its first `D` coordinates, then
every listed translation `c_s + b - ρ_s(b)` of `W9Deep.tInst I b` is zero. -/
theorem tC_zero {u : FVec} (hsol : solC I = some u) {s : ℕ} (hs : s < I.gens.length) :
    decVec (decFp p) I.D ((tInst I (u.take I.x.length)).c.getD s []) = 0 := by
  have hD : I.x.length = I.D := xlen_eq' hv
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  obtain ⟨σ, hσ⟩ := hv.perms _ (List.getElem_mem hs)
  have hσH : σ ∈ I.H := mem_genGroup_of_permRep (List.getElem_mem hs) hσ
  have hrel : QRel I p ρ ch (gData I s) ⟨σ, hσH⟩ := gData_rel hv hp hρ hch hs hσ
  have hPI : I.Psp (decFp p) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hP p
  have hc : decVec (decFp p) I.D (I.c.getD s []) = ch ⟨σ, hσH⟩ := by
    have := hch.2.2 s hs σ hσ
    rw [hPI, Submodule.mem_bot, sub_eq_zero] at this
    exact this.symm
  have hL : decMat (decFp p) I.D I.D (lZ I s) = I.L ρ ⟨σ, hσH⟩ := by
    unfold lZ
    rw [hp, hD]
    exact decMat_tensorMatQ hp hrel.1
  have hbh : decVec (decFp p) I.D (u.take I.x.length) = fun c : Fin I.D => ucF p u c := by
    funext c
    have hc' : (c : ℕ) < I.x.length := by have := c.2; omega
    simp [decVec, ucF, List.getD_eq_getElem?_getD, hc']
  have hw0 : ∀ n z, wF p I.x.length 0 I.gens.length u [] s n z = 0 := fun n z => by
    simp [wF]
  have key : ∀ z : Fin I.D, ((I.L ρ ⟨σ, hσH⟩) *ᵥ fun c : Fin I.D => ucF p u c) z - ucF p u z =
      ch ⟨σ, hσH⟩ z := by
    intro z
    have hz : (z : ℕ) < I.x.length := by have := z.2; omega
    have hb : s * I.x.length + z < I.gens.length * I.x.length := by nlinarith
    have hsol' := hsol
    unfold solC at hsol'
    rw [hp] at hsol'
    have heq := congrFun (FpLA.solve_some hsol').1 ⟨s * I.x.length + z, hb⟩
    simp only [mulVec, dotProduct, decMat, decVec] at heq
    have hblk : ∀ s' < I.gens.length, ((List.range I.x.length).map fun z =>
        sysRow I.field.p I.x.length 0 I.gens.length (lZ I s') [] s' z).length = I.x.length :=
      fun s' _ => by simp
    have hrow : (sysMatC I).getD (s * I.x.length + z) [] =
        sysRow I.field.p I.x.length 0 I.gens.length (lZ I s) [] s z := by
      unfold sysMatC
      rw [getD_flatMap_range _ _ hblk hs hz, getD_map_range _ _ hz]
    have hrhs : (sysRhs I).getD (s * I.x.length + z) [] =
        [md I.field.p (vel (I.c.getD s []) z)] := by
      unfold sysRhs
      rw [getD_flatMap_range _ _ (D := I.x.length)
        (fun s' _ => by simp [GroupIso.W9Deep.rhsG]) hs hz]
      unfold GroupIso.W9Deep.rhsG
      rw [getD_map_range _ _ hz]
    rw [hrow, hrhs, hp] at heq
    have hdot := sysRow_dot (p := p) I.x.length 0 I.gens.length (lZ I s) [] s z hz u
    have e := hdot.symm.trans heq
    have e1 : ((I.L ρ ⟨σ, hσH⟩) *ᵥ fun c : Fin I.D => ucF p u c) z =
        ∑ i ∈ Finset.range I.x.length, decFp p (((lZ I s).getD z []).getD i []) * ucF p u i := by
      rw [← hL]
      simp only [mulVec, dotProduct, decMat]
      rw [hD]
      exact Fin.sum_univ_eq_sum_range
        (fun i => decFp p (((lZ I s).getD z []).getD i []) * ucF p u i) I.D
    rw [e1, ← hc]
    rw [hw0, sub_zero] at e
    refine e.trans ?_
    simp only [decFp_singleton, cast_md, decVec]
    rfl
  have hjc : s < ((List.range I.gens.length).map fun t =>
      affSub (parQ I) (gData I t) (vecNegP I.field.p I.x.length (u.take I.x.length))
        (vecNegP I.field.p I.x.length (u.take I.x.length))).length := by simpa using hs
  show decVec (decFp p) I.D (((List.range I.gens.length).map fun t =>
    affSub (parQ I) (gData I t) (vecNegP I.field.p I.x.length (u.take I.x.length))
      (vecNegP I.field.p I.x.length (u.take I.x.length))).getD s []) = _
  have hdc := hrel.2.2
  rw [hPI, Submodule.mem_bot, sub_eq_zero] at hdc
  rw [List.getD_eq_getElem _ _ hjc, List.getElem_map, List.getElem_range,
    decVec_affSub hv hp hrel.1, hdc, decVec_negX hv hp, hbh]
  funext z
  have := key z
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, mulVec_neg, Pi.zero_apply]
  linear_combination -this

end Solve

/-! ### The comparison of the direct test is an equivalent ordinary comparison -/

variable {R : TRoot}

/-- The comparison `W9Deep.tInst g.1 b` is the call `g` with new `N`, translations and points. -/
theorem tInst_withPts (g : CallSt) (b : FVec) :
    ∃ N c x y, (tInst g.1 b, g.2) = withPts g N c x y :=
  ⟨_, _, _, _, rfl⟩

/-- **Exit (c) by the direct test** (`tensor:affine-direct-exits`(ii),
proof of `tensor:affine-direct-exits`): the comparison of the direct test is an equivalent ordinary comparison under
the same group and with the same argument spaces. -/
theorem exitC_ordOK {g g' : CallSt} (hg : TInv R g) (he : exitC g = some g') : OrdOK R g g' := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 he
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  refine ⟨tInst_withPts g _, GroupIso.W9Deep.tinv_tInst hg _, fun j hj => ?_,
    GroupIso.W9Deep.tr_tInst hg.ok hg.P_nil _⟩
  exact tC_zero hv rfl hg.P_nil hu hj

/-- **An input with zero listed translations is ordinary**, and equivalent to itself. -/
theorem self_ordOK {g : CallSt} (hg : TInv R g) (hz : zeroC g.1 = true) : OrdOK R g g :=
  ⟨⟨g.1.N, g.1.c, g.1.x, g.1.y, rfl⟩, hg,
    fun _ _ => GroupIso.W10Deep.decVec_eq_zero_of_allZero hz _ _, rfl⟩

end GroupIso.W12G7
