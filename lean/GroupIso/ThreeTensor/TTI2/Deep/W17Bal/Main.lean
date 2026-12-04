import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Spec
import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Valid

/-!
# The balanced one-pair pattern: the explicitly tested domain

The final branch of the balanced one-pair pattern of `tensor:affine-reduction` ("The source belongs to the explicitly tested domain `Ω` in Lemma
`tensor:scalar-pairing-extraction` or its mixed general-linear or one-pair version. Test the
target as well. The domain is preserved by the whole `H`-action and by all `J(Z)`-translations,
so failure of the target test proves emptiness. Otherwise compute `s(x)` and `s(y)`"), with the
one-pair version `tensor:balanced-pairing-contractions` (proof of `tensor:balanced-pairing-contractions`), on
the comparison `W9Deep.tCall C f` of a call `f` on which Step G7 runs, with unpaired argument `i`.

The domain is `Ω = {t : every mark ξ has a scalar c ∈ 𝕂 with 3 rank(t(ξ) - c N₀) < d_j}`
(`W17Bal.Om` on the slices), and `π(t)` is the tensor with slices `c_t(e_k) N₀` (`W17Bal.piT`).
This domain contains the explicitly tested domain of the paper (all tested tuples have the field
quotient `𝔽` with annihilator of `𝔽`-dimension at least `a - ⌊a/32⌋`, `tensor:balanced-pairing-contractions`, `tensor:affine-reduction`; the operator of a mark is then its quotient value on that annihilator, of
codimension at most `a/32`), so the paper's branch outside it is exhausted by the tuple tests and
the field-value exits.

* `extI C i g`: the output `(none, [y ∈ Ω], π(x), π(y))`;
* `extI_ok`: if the source lies in `Ω` (`inOm`), this output meets `W16Pair.ExtOK`: `Ω ∋ x` with
  the map `π` satisfies `W16Pair.DomOK` (`W17Bal.om_act`, `piT_act`, `om_addJ`, `piT_addJ`,
  `piT_inJ`, through the slices of `TTI2/Deep/W17Bal/Bridge.lean`), the target test decides
  `y ∈ Ω`, and the listed parameters are `π(x)`, `π(y)`;
* `emptyExt_ok`: if the target lies in `Ω` and the source does not, the transporter is empty
  (the domain and its complement are preserved by the action and by `J(Z)`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Bal

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall)
open GroupIso.W10Deep (jSpan)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W14G7P (AltOut AltOK G7Charge)
open GroupIso.W11DeepT (locOf)
open GroupIso.W16Pair (ExtOut ExtOK DomOK pairB)
open GroupIso.W15Alt (emptyOut)

/-- **The output of the explicitly tested domain**: the target test and the scalar pairing
parameters `π(x)`, `π(y)`. -/
noncomputable def extI (C i : ℕ) (g : CallSt) : ExtOut :=
  (none, inOm C g.1 i g.1.y, piL C g.1 i g.1.x, piL C g.1 i g.1.y)

/-- Emptiness, as an outcome before the target test. -/
def emptyExt : ExtOut := (some emptyOut, false, [], [])

variable {R : TRoot} {C : ℕ} {f : CallSt}

/-- The data of the setting on the comparison of Step G7 in the one-pair pattern. -/
theorem setup (hC : lcC1 ≤ C) (hf : G7Hyp R C f) {i : ℕ}
    (hpi : pairB C (tCall C f).1 i = true) :
    ∃ (_ : Fact (tCall C f).1.field.p.Prime)
      (ρ : (i : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d i))
        (Fin ((tCall C f).1.d i)) (ZMod (tCall C f).1.field.p)),
      (tCall C f).1.RepOK (decFp (tCall C f).1.field.p) ρ ∧
      Setting (Dh C (tCall C f) ρ) (ρ (othJ i)) (ρ (othL i))
        (vmat (decVec (decFp (tCall C f).1.field.p)
          ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i))) := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have : Fact (tCall C f).1.field.p.Prime := ⟨hg.ok.1.1⟩
  obtain ⟨ρ, hρ⟩ := hg.ok.1.2.2.rep
  exact ⟨inferInstance, ρ, hρ, setting_g hg hC hρ (fun k hk => hf.irr k hk) (irrOn_g hC hf hρ) hpi⟩

section Gen

variable {g : CallSt} (hg : TInv R g) (hC : lcC1 ≤ C) [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg g k)
  {i : ℕ} (hi : i < 3) (hpo : ∀ i' < 3, i' ≠ i → pairB C g.1 i' = false)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
include hg hC hρ hirr hi hpo hS

/-- **The domain and the map**, on a call with the setting of `W17Bal.Bridge`: the conditions of
`W16Pair.DomOK` at `g`, the source and target tests, and the listed parameters. -/
theorem dom_gen (hx : inOm C g.1 i g.1.x = true) :
    ∃ (Ω : Set (Fin g.1.D → ZMod g.1.field.p))
      (π : (Fin g.1.D → ZMod g.1.field.p) → Fin g.1.D → ZMod g.1.field.p),
      ((∀ ρ', g.1.RepOK (decFp g.1.field.p) ρ' → ∀ h, ∀ t ∈ Ω,
          (g.1.L ρ' h) *ᵥ t ∈ Ω ∧ π ((g.1.L ρ' h) *ᵥ t) = (g.1.L ρ' h) *ᵥ π t) ∧
        (∀ j ∈ jSpan C g, ∀ t ∈ Ω, t + j ∈ Ω ∧ π (t + j) = π t + j) ∧
        (∀ t ∈ Ω, π t ∈ jSpan C g)) ∧
      decVec (decFp g.1.field.p) g.1.D g.1.x ∈ Ω ∧
      (inOm C g.1 i g.1.y = true ↔ decVec (decFp g.1.field.p) g.1.D g.1.y ∈ Ω) ∧
      (inOm C g.1 i g.1.y = true →
        decVec (decFp g.1.field.p) g.1.D (piL C g.1 i g.1.x) =
          π (decVec (decFp g.1.field.p) g.1.D g.1.x) ∧
        decVec (decFp g.1.field.p) g.1.D (piL C g.1 i g.1.y) =
          π (decVec (decFp g.1.field.p) g.1.D g.1.y)) := by
  have hD := D_eq hg.shape
  set N₀ := vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))
  let Ω : Set (Fin g.1.D → ZMod g.1.field.p) :=
    {t | slcN g.1.d i t ∈ Om (ρ (othJ i)) (Dh C g ρ) N₀}
  let π : (Fin g.1.D → ZMod g.1.field.p) → Fin g.1.D → ZMod g.1.field.p :=
    fun t => unslcN g.1.d i g.1.D (piT (Dh C g ρ) (ρ (othJ i)) N₀ (slcN g.1.d i t))
  have hslcπ : ∀ t, slcN g.1.d i (π t) = piT (Dh C g ρ) (ρ (othJ i)) N₀ (slcN g.1.d i t) :=
    fun t => slcN_unslcN hi hD _
  have hjs := mem_jSpan_iff hg hC hρ hirr hi hpo
  have hL : ∀ h u, slcN g.1.d i (g.1.L ρ h *ᵥ u) =
      act (ρ i) (ρ (othJ i)) (ρ (othL i)) h (slcN g.1.d i u) :=
    fun h u => slcN_L hg.shape hi ρ h u
  refine ⟨Ω, π, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro ρ' hρ' h t ht
    have e : ρ' = ρ := GroupIso.Deg2.Alg.rep_unique hρ' hρ
    subst e
    refine ⟨?_, slcN_injective hi hD ?_⟩
    · show slcN g.1.d i (g.1.L ρ' h *ᵥ t) ∈ Om (ρ' (othJ i)) (Dh C g ρ') N₀
      rw [hL]; exact om_act hS ht h
    · rw [hslcπ, hL, hL, hslcπ, piT_act hS ht h]
  · intro j hj t ht
    have hJ := (hjs j).1 hj
    refine ⟨?_, slcN_injective hi hD ?_⟩
    · show slcN g.1.d i (t + j) ∈ Om (ρ (othJ i)) (Dh C g ρ) N₀
      rw [slcN_add]; exact om_addJ hS ht hJ
    · rw [hslcπ, slcN_add, slcN_add, hslcπ, piT_addJ hS ht hJ]
  · intro t ht
    refine (hjs (π t)).2 ?_
    rw [hslcπ]
    exact piT_inJ hS ht
  · exact (inOm_iff hg hC hρ hi hirr hS _).1 hx
  · exact inOm_iff hg hC hρ hi hirr hS _
  · intro hy
    exact ⟨decVec_piL hg hC hρ hi hirr hS _ ((inOm_iff hg hC hρ hi hirr hS _).1 hx),
      decVec_piL hg hC hρ hi hirr hS _ ((inOm_iff hg hC hρ hi hirr hS _).1 hy)⟩

/-- **The transporter is empty** if the target lies in the domain and the source does not. -/
theorem empty_gen (hx : inOm C g.1 i g.1.x = false) (hy : inOm C g.1 i g.1.y = true)
    (hcJ : ∀ ρ', g.1.RepOK (decFp g.1.field.p) ρ' → ∀ ch, g.1.CocycleOK (decFp g.1.field.p) ρ' ch →
      ∀ h, ch h ∈ jSpan C g) :
    PostT R g none := by
  have hjs := mem_jSpan_iff hg hC hρ hirr hi hpo
  have hL : ∀ h u, slcN g.1.d i (g.1.L ρ h *ᵥ u) =
      act (ρ i) (ρ (othJ i)) (ρ (othL i)) h (slcN g.1.d i u) :=
    fun h u => slcN_L hg.shape hi ρ h u
  have hm : g.1.m = R.m := hg.ok.2
  refine ⟨fun σ _ hσ => ?_, fun w gs h => by simp at h⟩
  obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  obtain ⟨h, -, he⟩ := (GroupIso.W15Alt.mem_tr_iff hg hρ hch σ).1 hσ
  have hyΩ := (inOm_iff hg hC hρ hi hirr hS _).1 hy
  rw [← he, slcN_add] at hyΩ
  have hcJ' := (hjs (ch h)).1 (hcJ ρ hρ ch hch h)
  have h1 := om_addJ hS hyΩ (inJ_neg hcJ')
  rw [add_neg_cancel_right, hL] at h1
  have h2 := om_act (Cm := ρ i) hS h1 h⁻¹
  have e : act (ρ i) (ρ (othJ i)) (ρ (othL i)) h⁻¹
      (act (ρ i) (ρ (othJ i)) (ρ (othL i)) h
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x))) =
      slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x) := by
    rw [← hL, ← hL, Matrix.mulVec_mulVec, ← GroupIso.Deg2.Alg.L_mul g.1 ρ rfl,
      inv_mul_cancel, GroupIso.Deg2.Alg.L_one g.1 ρ rfl, Matrix.one_mulVec]
  rw [e] at h2
  have := (inOm_iff hg hC hρ hi hirr hS _).2 h2
  rw [hx] at this
  exact Bool.false_ne_true this

end Gen

/-- **The explicitly tested domain is correct**: if the source lies in `Ω`, the output `extI`
meets `W16Pair.ExtOK` (`tensor:affine-reduction`). -/
theorem extI_ok (hC : lcC1 ≤ C) (hf : G7Hyp R C f) {i : ℕ} (hi : i < 3)
    (hpi : pairB C (tCall C f).1 i = true)
    (hpo : ∀ i' < 3, i' ≠ i → pairB C (tCall C f).1 i' = false)
    (hx : inOm C (tCall C f).1 i (tCall C f).1.x = true) :
    ExtOK R C f (extI C i (tCall C f)) := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨_, ρ, hρ, hS⟩ := setup hC hf hpi
  obtain ⟨Ω, π, hdom, hxΩ, hyΩ, hπ⟩ :=
    dom_gen hg hC hρ (fun k hk => hf.irr k hk) hi hpo hS hx
  exact ⟨fun o ho => by simp [extI] at ho, fun _ => ⟨Ω, π, hdom, hxΩ, hyΩ, hπ⟩⟩

/-- **The target in the domain and the source outside it**: the transporter is empty. -/
theorem emptyExt_ok (hC : lcC1 ≤ C) (hf : G7Hyp R C f) {i : ℕ} (hi : i < 3)
    (hpi : pairB C (tCall C f).1 i = true)
    (hpo : ∀ i' < 3, i' ≠ i → pairB C (tCall C f).1 i' = false)
    (hx : inOm C (tCall C f).1 i (tCall C f).1.x = false)
    (hy : inOm C (tCall C f).1 i (tCall C f).1.y = true) :
    ExtOK R C f emptyExt := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨_, ρ, hρ, hS⟩ := setup hC hf hpi
  have hE : PostT R (tCall C f) none :=
    empty_gen hg hC hρ (fun k hk => hf.irr k hk) hi hpo hS hx hy
      (fun ρ' hρ' ch hch h => hf.input.2 ρ' hρ' ch hch h)
  refine ⟨fun o ho => ?_, fun h => by simp [emptyExt] at h⟩
  simp only [emptyExt, Option.some.injEq] at ho
  subst ho
  refine ⟨⟨fun g' h' => by simp [emptyOut] at h', fun _ => ⟨fun a' ha => ?_,
    fun h' => by simp [emptyOut] at h', fun h' => by simp [emptyOut] at h'⟩⟩,
    fun _ pl hpl => by simp [emptyOut, locOf] at hpl⟩
  simp only [emptyOut, Option.some.injEq] at ha
  exact ha ▸ hE

end GroupIso.W17Bal
