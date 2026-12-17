import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Defs

/-!
# Step G7: the direct test (ii) finds every solution

The direct test (ii) of `tensor:affine-direct-exits` solves the linear
system `(ρ_s - I_Z) b = c_s` on the listed generators (`W12G7.solC`, by `FpLA.solve`). Its
completeness:

* `solC_ne_none`: if some `b ∈ Z` satisfies `ρ_h(b) - b = ĉ_h` for every `h ∈ H`, the test
  returns a solution.

This is the converse of `W12G7.tC_zero`. It is used to show that the parameter comparison of
`tensor:affine-parameter-separation` has a proper source stabilizer once the direct test has
failed (`tensor:affine-parameter-separation`: for `K = H` the parameter answer is a fixed point, which solves the
system of the direct test).

Not a numbered environment; all proved.
-/

namespace GroupIso.W15Alt

open Matrix
open GroupIso.Deg2.Alg2 (QRel xlen_eq' decMat_tensorMatQ)
open GroupIso.Deg2.Alg2.FpA (md elt vel getD_map_range cast_md decFp_singleton)
open GroupIso.W9Deep (sysRow lZ sysRhs gData gData_rel ucF wF sysRow_dot getD_flatMap_range)
open GroupIso.W12G7 (sysMatC solC)

variable {p : ℕ} [Fact p.Prime] {I : QTMTInst} (hv : I.ValidOver (decFp p) 3) (hp : I.field.p = p)
  (hP : I.P = [])
include hv hp hP

/-- **The direct test (ii) finds a solution when there is one** (`tensor:affine-direct-exits`): if
`ρ_h(b) - b = ĉ_h` for every `h ∈ H`, then `W12G7.solC I` is not `none`. -/
theorem solC_ne_none {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (hρ : I.RepOK (decFp p) ρ) {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch)
    (b : Fin I.D → ZMod p) (hb : ∀ h : I.H, I.L ρ h *ᵥ b - b = ch h) : solC I ≠ none := by
  have hD : I.x.length = I.D := xlen_eq' hv
  have hPI : I.Psp (decFp p) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hP p
  -- the solution as a list
  set b' : ℕ → ZMod p := fun i => if h : i < I.D then b ⟨i, h⟩ else 0 with hb'
  set u : FVec := (List.range I.x.length).map fun i => [(b' i).val] with hu
  have hucF : ∀ i < I.x.length, ucF p u i = b' i := by
    intro i hi
    simp only [ucF, hu, getD_map_range _ _ hi, decFp_singleton, ZMod.natCast_zmod_val]
  intro hnone
  unfold solC at hnone
  rw [hp] at hnone
  refine (FpLA.solve_eq_none_iff _ _ _ _).1 hnone ⟨fun c => ucF p u c, ?_⟩
  funext ⟨r, hrlt⟩
  have hn0 : 0 < I.x.length := by
    rcases Nat.eq_zero_or_pos I.x.length with h0 | h0
    · rw [h0, Nat.mul_zero] at hrlt; omega
    · exact h0
  set s := r / I.x.length with hs
  set z := r % I.x.length with hz
  have hz' : z < I.x.length := Nat.mod_lt _ hn0
  have hs' : s < I.gens.length := by
    rw [hs, Nat.div_lt_iff_lt_mul hn0]; exact hrlt
  have hr : r = s * I.x.length + z := by rw [hs, hz, mul_comm]; exact (Nat.div_add_mod _ _).symm
  obtain ⟨σ, hσ⟩ := hv.perms _ (List.getElem_mem hs')
  have hσH : σ ∈ I.H := mem_genGroup_of_permRep (List.getElem_mem hs') hσ
  have hrel : QRel I p ρ ch (gData I s) ⟨σ, hσH⟩ := gData_rel hv hp hρ hch hs' hσ
  have hc : decVec (decFp p) I.D (I.c.getD s []) = ch ⟨σ, hσH⟩ := by
    have := hch.2.2 s hs' σ hσ
    rw [hPI, Submodule.mem_bot, sub_eq_zero] at this
    exact this.symm
  have hL : decMat (decFp p) I.D I.D (lZ I s) = I.L ρ ⟨σ, hσH⟩ := by
    unfold lZ
    rw [hp, hD]
    exact decMat_tensorMatQ hp hrel.1
  have hblk : ∀ s' < I.gens.length, ((List.range I.x.length).map fun z =>
      sysRow I.field.p I.x.length 0 I.gens.length (lZ I s') [] s' z).length = I.x.length :=
    fun s' _ => by simp
  have hrow : (sysMatC I).getD r [] =
      sysRow I.field.p I.x.length 0 I.gens.length (lZ I s) [] s z := by
    unfold sysMatC
    rw [hr, getD_flatMap_range _ _ hblk hs' hz', getD_map_range _ _ hz']
  have hrhs : (sysRhs I).getD r [] = [md I.field.p (vel (I.c.getD s []) z)] := by
    unfold sysRhs
    rw [hr, getD_flatMap_range _ _ (D := I.x.length)
      (fun s' _ => by simp [GroupIso.W9Deep.rhsG]) hs' hz']
    unfold GroupIso.W9Deep.rhsG
    rw [getD_map_range _ _ hz']
  have hdot := sysRow_dot (p := p) I.x.length 0 I.gens.length (lZ I s) [] s z hz' u
  have hw0 : wF p I.x.length 0 I.gens.length u [] s I.x.length ⟨z, hz'⟩ = 0 := by simp [wF]
  -- the row of the product
  show ∑ c : Fin (I.x.length + I.gens.length * 0),
      decFp p (((sysMatC I).getD r []).getD c []) * ucF p u c = decFp p ((sysRhs I).getD r [])
  rw [hrow, hrhs, hp, hdot, hw0, sub_zero]
  have hzD : z < I.D := by omega
  have e1 : ∑ i ∈ Finset.range I.x.length, decFp p (((lZ I s).getD z []).getD i []) * ucF p u i =
      ((I.L ρ ⟨σ, hσH⟩) *ᵥ b) ⟨z, hzD⟩ := by
    rw [← hL]
    simp only [mulVec, dotProduct, decMat]
    rw [← Fin.sum_univ_eq_sum_range (fun i => decFp p (((lZ I s).getD z []).getD i []) *
      ucF p u i) I.x.length]
    rw [hD]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hucF i (by rw [hD]; exact i.2)]
    simp [hb', i.2]
  have e2 : ucF p u z = b ⟨z, hzD⟩ := by rw [hucF z hz']; simp [hb', hzD]
  have e3 := congrFun (hb ⟨σ, hσH⟩) ⟨z, hzD⟩
  rw [e1, e2]
  simp only [Pi.sub_apply] at e3
  rw [e3, ← hc]
  simp only [decFp_singleton, cast_md, decVec]
  rfl

end GroupIso.W15Alt
