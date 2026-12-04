import GroupIso.MTC.Alg.Deg1PolyTime
import GroupIso.MTC.Alg.W4.RedValid
import GroupIso.MTC.Alg.W4.Zero

/-!
# The degree-1 quotient tensor module transporter: the algorithm

`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter` (`thm:deg1`; proof of `thm:deg1`). For `d = ∑ dim V_i ≥ 1` the instance is reduced to
`prop:affine-transporter-flag` by `deg1Red` (`Deg1Defs.lean`, polynomial-time by
`deg1Red_polyTime`); for `d = 0` the paper uses additive images and kernels instead.

* `deg1Red_validFq`: the reduced instance of a valid instance with `d ≥ 1` is a valid instance of
  `prop:affine-transporter-flag` (`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`); proved in `MTC/Alg/W4/RedValid.lean`.
* `deg1Red_spec`: its complete transporter is the complete transporter of the original instance
  (`thm:deg1`); proved in `MTC/Alg/W4/Red.lean`.
* `deg1_dim_zero`: the case `d = 0` (`thm:deg1`), from `struct:additive-kernel`
  (`GroupIsoSec/AddKer/`, from `Cited.sims71_normalClosure`); the algorithm is
  `W4MTC.zAlg` (`MTC/Alg/W4/Zero.lean`).

`deg1_alg_exists` assembles them.
-/

namespace GroupIso.MTC.Alg

open Turing.MultiTapeTM GroupIso.FqLA ComputableInPolyTime

/-- **The reduced instance is valid** (linear algebra; `linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`,
`lem:deg1-invariant-flag` with its proof, and the construction of the matrices of `L_h` on `Q`).
For a valid instance of `def:QTMT-deg1` with `d = ∑ dim V_i ≥ 1`, `deg1Red x` is a valid instance of
`prop:affine-transporter-flag`: the matrices `lbarL` are those of the induced action on
`Q = N/P` in the coordinates of the basis `cplL N P` of `N` modulo `P` (a representation of `H`),
the translations are those of the induced 1-cocycle, and `flagL` is the flag
`((N ∩ Z_j) + P)/P` of `lem_deg1_invariant_flag` with the repeated terms deleted: strict, invariant,
ending at `Q`, with quotients of dimension at most `d`. -/
theorem deg1Red_validFq (x : QTMTInst) (hx : x.ValidFq 1) (hd : 1 ≤ x.dims.sum) :
    (deg1Red x).ValidFq := by
  rw [W4MTC.deg1Red_eq_redNF (W4MTC.dimL_eqD hx.2)]
  exact W4MTC.redNF_validFq hx hd

/-- **The transporter is preserved** (linear algebra; `thm:deg1`). For a valid
instance of `def:QTMT-deg1` with `d ≥ 1`, every complete transporter of `deg1Red x` is a complete
transporter of `x`: for a representation `ρ` and a lift `ĉ` of the translations, the coordinates
`π : N → Q` modulo `P` send the action `ψ_h(z) = L_h z + ĉ_h` to the affine action of the reduced
instance, and `Trans_H(x + P, y + P) = Trans_{H,α}(π x, π y)`. -/
theorem deg1Red_spec (x : QTMTInst) (hx : x.ValidFq 1) (_hd : 1 ≤ x.dims.sum) (out : TransOut)
    (hout : (deg1Red x).SpecFq out) : x.SpecFq out := by
  intro ρ hρ ch hch
  obtain ⟨hF, V⟩ := hx
  rw [W4MTC.deg1Red_eq_redNF (W4MTC.dimL_eqD V)] at hout
  have h := hout (W4MTC.LbarHom hF V hρ) (W4MTC.linOK_redNF hF V hρ) _
    (W4MTC.cocOK_redNF hF V hρ hch)
  have e := W4MTC.trans_redNF hF V hρ hch
  exact e ▸ h

/-- **The case `d = 0` of `thm:deg1`**. When every
original representation has dimension `0`, every `L_h` is the identity on `Q`, so `h ↦ c_h` is a
homomorphism `H → (Q, +)`; the paper computes its image and kernel over `F_p` with
`struct:additive-kernel` and tests `y - x` against the image by Gaussian elimination, in time
`poly(ℓ, log q)`. -/
theorem deg1_dim_zero : ∃ alg : QTMTInst → TransOut,
    ComputableInPolyTime alg QTMTInst.enc QTMTInst.encOut ∧
      ∀ x : QTMTInst, x.ValidFq 1 → x.dims.sum = 0 → x.SpecFq (alg x) := by
  obtain ⟨nc, hncP, hnc⟩ := GroupIso.Cited.sims71_normalClosure
  exact ⟨W4MTC.zAlg (GroupIso.GroupIsoSec.AddKer.addKerAlg nc),
    W4MTC.zAlg_polyTime (GroupIso.GroupIsoSec.AddKer.addKerAlg_polyTime hncP),
    fun x hx hd => W4MTC.zAlg_spec (fun I hI => GroupIso.GroupIsoSec.AddKer.addKerAlg_spec hnc I hI)
      x hx hd⟩

/-- `0 < ∑ dim V_i`, computed from an instance. -/
theorem dimsPos_polyTime : ComputableInPolyTime (fun x : QTMTInst => decide (0 < sumL x.dims))
    QTMTInst.enc encBool := by
  have hin : ComputableInPolyTime QTMTInst.equivTuple QTMTInst.enc encQTup :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => decide (0 < sumL t.2.2.2.1)) encQTup
      encBool := unary_lt' (const 0) (sumL_polyTime' (snd _ _).snd'.snd'.fst')
  exact h.comp hin

/-- **`thm:deg1`**, assembled from the reduction to `prop:affine-transporter-flag` and the case
`d = 0`. -/
theorem deg1_alg_exists : ∃ alg : QTMTInst → TransOut,
    ComputableInPolyTime alg QTMTInst.enc QTMTInst.encOut ∧
      ∀ x : QTMTInst, x.ValidFq 1 → x.SpecFq (alg x) := by
  obtain ⟨algA, hA, sA⟩ := prop_affine_transporter_flag
  obtain ⟨alg0, h0, s0⟩ := deg1_dim_zero
  refine ⟨fun x => if decide (0 < sumL x.dims) = true then algA (deg1Red x) else alg0 x,
    ComputableInPolyTime.ite dimsPos_polyTime (hA.comp deg1Red_polyTime) h0, fun x hx => ?_⟩
  by_cases hd : 0 < x.dims.sum
  · have hd' : decide (0 < sumL x.dims) = true := by rw [sumL_eq]; exact decide_eq_true hd
    simp only [hd', ↓reduceIte]
    exact deg1Red_spec x hx hd _ (sA _ (deg1Red_validFq x hx hd))
  · have hd' : decide (0 < sumL x.dims) = false := by
      rw [sumL_eq]; exact decide_eq_false hd
    simp only [hd', Bool.false_eq_true, ↓reduceIte]
    exact s0 x hx (by omega)

end GroupIso.MTC.Alg
