import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Zero
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Glue
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.TupAlg

/-!
# The balanced one-pair pattern: nonzero quotient values on the calls of Step G7

`W17Bal.nz_of_not_om` on the comparison `g = W9Deep.tCall C f` of a call `f` on which Step G7
runs, in the balanced one-pair pattern with unpaired argument `i` (`tensor:affine-reduction`):

* `fK_eq`: the listed basis of `𝕂 = End_D(V_j)` has `dim_{F_p} 𝕂` vectors;
* `three_sub_needT_lt`: `3 (d_j - f (a - ⌊a/32⌋)) < d_j` for `f = dim 𝕂` and `a = d_j / f`, since
  `f` divides `d_j` (`W17Bal.finrank_comm_dvd`);
* `nzA C g t`: for the paired arguments `j`, `l` other than `i`, some mark `ξ` of `V_i` has a
  nonzero quotient-value map for the tensor `t`: every field quotient `φ` of `⟨𝕂, T(ξ) N₀^{-1}⟩`
  whose annihilator has dimension at least `f (a - ⌊a/32⌋)` maps `T(ξ) N₀^{-1}` outside `φ(𝕂)`;
* `nzA_of`: a source or target outside the explicitly tested domain (`inOmA = false`) has this
  property.

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Bal

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W16Jz (commSub)
open GroupIso.W16Pair (pairB balB)
open GroupIso.MatrixGroup.Alg (unvecR vecR unvecRLin)

section Spec

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {i : ℕ} (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))

include hg hC hρ hirr in
/-- **The listed basis of `𝕂` has `dim 𝕂` vectors.** -/
theorem fK_eq : fK C g.1 i = finrank (ZMod g.1.field.p) (commSub (Dh C g ρ) (ρ (othJ i))) := by
  set v : Fin (kBas C g.1 i).length → (Fin (g.1.d (othJ i) * g.1.d (othJ i)) → ZMod g.1.field.p) :=
    fun t => decVec (decFp g.1.field.p) _ (kBas C g.1 i)[t]
  have hli : LinearIndependent (ZMod g.1.field.p) v := by
    have := FpLA.kernel_linearIndependent (p := g.1.field.p)
      (GroupIso.MatrixGroup.Alg.interRows g.1.field.p (g.1.d (othJ i)) (g.1.d (othJ i))
        (kPairs C g.1 i)).length (g.1.d (othJ i) * g.1.d (othJ i))
      (GroupIso.MatrixGroup.Alg.interRows g.1.field.p (g.1.d (othJ i)) (g.1.d (othJ i))
        (kPairs C g.1 i))
    exact this
  have hsp : spanVecs (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othJ i)) (kBas C g.1 i) =
      Submodule.span (ZMod g.1.field.p) (Set.range v) :=
    GroupIso.MatrixGroup.LC.vecSpan_eq_span_range (p := g.1.field.p) _ _
  have hmap : Subalgebra.toSubmodule (commSub (Dh C g ρ) (ρ (othJ i))) =
      (Submodule.span (ZMod g.1.field.p) (Set.range v)).map
        (unvecRLin (ZMod g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))).toLinearMap := by
    ext X
    constructor
    · intro hX
      refine ⟨vecR X, ?_, GroupIso.MatrixGroup.Alg.unvecR_vecR X⟩
      rw [← hsp]
      exact (mem_kSpan_iff hg hC hρ hirr _).2
        (by rw [GroupIso.MatrixGroup.Alg.unvecR_vecR]; exact hX)
    · rintro ⟨y, hy, rfl⟩
      rw [← hsp] at hy
      exact (mem_kSpan_iff hg hC hρ hirr y).1 hy
  rw [← Subalgebra.finrank_toSubmodule, hmap, LinearEquiv.finrank_map_eq,
    finrank_span_eq_card hli, Fintype.card_fin]
  rfl

include hg hC hρ hirr hS in
/-- **`3 (d_j - f (a - ⌊a/32⌋)) < d_j`** (`tensor:affine-reduction`: a scalar of `𝕂` up
to rank at most `f ⌊a/32⌋` lies below a third of `d_j`). -/
theorem three_sub_needT_lt : 3 * (g.1.d (othJ i) - needT C g.1 i) < g.1.d (othJ i) := by
  have hd0 : g.1.d (othJ i) ≠ 0 := fun h0 => hS.ne (Matrix.ext fun r _ =>
    absurd r.2 (by have := r.2; omega))
  have hdvd := finrank_comm_dvd hS.irrA
  rw [← fK_eq hg hC hρ hirr] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  set f := fK C g.1 i
  have hf : 0 < f := Nat.pos_of_ne_zero fun h => hd0 (by rw [hq, h, Nat.zero_mul])
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => hd0 (by rw [hq, h, Nat.mul_zero])
  have hn : needT C g.1 i = f * (q - q / 32) := by
    rw [needT, hq, Nat.mul_div_cancel_left _ hf]
  rw [hn, hq]
  have h1 : q / 32 ≤ q := Nat.div_le_self _ _
  have h2 : f * q = f * (q - q / 32) + f * (q / 32) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel h1]
  have h3 : 3 * (q / 32) < q := by omega
  have h4 : f * (3 * (q / 32)) < f * q := Nat.mul_lt_mul_of_pos_left h3 hf
  have h5 : f * q - f * (q - q / 32) = f * (q / 32) := by omega
  rw [h5]
  calc 3 * (f * (q / 32)) = f * (3 * (q / 32)) := by ring
    _ < f * q := h4

end Spec

/-- **Some mark has a nonzero quotient-value map for the tensor `t`** at the call `g` (`tensor:affine-reduction` for one pair): for the paired arguments `j`, `l` other than the unpaired argument `i`
(`B_i ≠ 0`), every representation `ρ` of the call and the setting of `W17Bal.Bridge`
(`D̂ = W12Cubic.Dh`, `N₀` the first listed basis vector of `B_i`), `W17Bal.NZ` holds for the slices
of `t` at `i` with the required annihilator dimension `f (a - ⌊a/32⌋)` (`W17Bal.needT`). -/
def nzA (C : ℕ) (g : CallSt) (t : FVec) : Prop :=
  ∀ i < 3, pairB C g.1 i = true → ∀ (_ : Fact g.1.field.p.Prime)
    (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)),
    g.1.RepOK (decFp g.1.field.p) ρ →
    NZ (Dh C g ρ) (ρ (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (needT C g.1 i) (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))

/-- **Outside the explicitly tested domain some quotient-value map is nonzero** (`tensor:affine-reduction`, for one pair: "If every orientation has zero quotient-value map ... The source
belongs to the explicitly tested domain `Ω`"). -/
theorem nzA_of {R : TRoot} {C : ℕ} {f : CallSt} (hC : lcC1 ≤ C) (hf : G7Hyp R C f)
    (hb : balB C (tCall C f).1 = true) {t : FVec} (ht : inOmA C (tCall C f).1 t = false) :
    nzA C (tCall C f) t := by
  intro i hi hpi _ ρ hρ
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have hirr : ∀ k < 3, IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  have hS := setting_g hg hC hρ hirr (irrOn_g hC hf hρ) hpi
  obtain ⟨i₀, hi₀, hp₀, hpo, hin, -⟩ := balB_unique hb
  have hii : i = i₀ := by
    by_contra hne
    have := hpo i hi hne
    rw [hpi] at this
    exact absurd this (by decide)
  subst hii
  have hom : inOm C (tCall C f).1 i t = false := by rw [← hin]; exact ht
  have hT : slcN (tCall C f).1.d i (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D t) ∉
      Om (ρ (othJ i)) (Dh C (tCall C f) ρ)
        (vmat (decVec (decFp (tCall C f).1.field.p)
          ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i))) := by
    intro hm
    rw [(inOm_iff hg hC hρ hi hirr hS t).2 hm] at hom
    exact absurd hom (by decide)
  exact nz_of_not_om (three_sub_needT_lt hg hC hρ hirr hS) hT

end GroupIso.W17Bal
