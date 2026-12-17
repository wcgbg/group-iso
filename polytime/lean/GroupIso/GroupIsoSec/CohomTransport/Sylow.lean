import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.PolyTime
import GroupIso.GroupIsoSec.CohomTransport.Reduction
import GroupIso.GroupIsoSec.CohomTransport.Union

/-!
# Restriction to a Sylow subgroup

`group:restriction-sylow-subgroup` (the paragraph "Restriction to a Sylow subgroup" of the proof of
`group:h1-transport` and `group:h2-transport`).

* `trans_cosetClosed`: the transporter `Trans_Γ(x, y)` of the affine action `ψ_g(w) = g w + ĉ_g`
  on `N/P` is closed under `(a, b, c) ↦ a b⁻¹ c`, so `transport:union` applies to it.
* `SplitSpec`: the specification of the split of the problem along the cosets `t K` of the
  stabilizer `K` of a Sylow `p`-subgroup `S`, into instances over `S`. The split `sylowSplit`
  and the reduction to `p`-groups `solvesCohom_of_pGroup` are in `CohomTransport/SylowSplit.lean`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg

open Turing.MultiTapeTM GroupIso.CayleyTable Matrix

/-! ### The transporter is a coset -/

section Coset

variable {I : CohomTransInst} (hI : I.Valid) (hQ : IsGroupTable I.base.Q)
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}

include hI in
theorem LΓ_mul (g h : I.base.Γ) : I.LΓ α (g * h) = I.LΓ α g * I.LΓ α h := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  exact (congrArg (shapeMat I.base.p I.d · I.shape) (funext fun k => map_mul (α k) g h)).trans
    (shapeMat_mul _ _ _)

include hI in
theorem LΓ_one : I.LΓ α 1 = 1 := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  exact (congrArg (shapeMat I.base.p I.d · I.shape) (funext fun k => map_one (α k))).trans
    (shapeMat_one _)

include hI in
theorem act_mul (g h : I.base.Γ) (f : I.Cochain hQ) :
    I.act hQ α β (g * h) f = I.act hQ α β g (I.act hQ α β h f) := by
  funext q
  simp only [CohomTransInst.act]
  rw [LΓ_mul hI, ← Matrix.mulVec_mulVec, map_mul, _root_.mul_inv_rev]
  rfl

include hI in
theorem act_one (f : I.Cochain hQ) : I.act hQ α β 1 f = f := by
  funext q
  simp only [CohomTransInst.act]
  rw [LΓ_one hI, Matrix.one_mulVec, map_one, inv_one]
  rfl

theorem act_sub (g : I.base.Γ) (f₁ f₂ : I.Cochain hQ) :
    I.act hQ α β g (f₁ - f₂) = I.act hQ α β g f₁ - I.act hQ α β g f₂ := by
  funext q
  simp only [CohomTransInst.act, Pi.sub_apply, Matrix.mulVec_sub]

theorem act_add (g : I.base.Γ) (f₁ f₂ : I.Cochain hQ) :
    I.act hQ α β g (f₁ + f₂) = I.act hQ α β g f₁ + I.act hQ α β g f₂ := by
  funext q
  simp only [CohomTransInst.act, Pi.add_apply, Matrix.mulVec_add]

include hI in
/-- **The transporter of the affine action is a coset**: `a, b, c ∈ Trans_Γ(x, y)` implies
`a b⁻¹ c ∈ Trans_Γ(x, y)`, from the cocycle identity of `ĉ` modulo `P` and the invariance of
`P` (`group:problem-and-main-results`). -/
theorem trans_cosetClosed (hA : I.ActionsOK hQ ρ α β) {ch : I.base.Γ → I.Cochain hQ}
    (hch : I.CocycleOK hQ ρ α β ch) : CosetClosed I.base.Γ (I.Trans hQ ρ α β ch) := by
  have hsub := hI.subquotient ρ α β hA
  set P := I.Psp hQ ρ
  let ψ : I.base.Γ → I.Cochain hQ → I.Cochain hQ := fun g f => I.act hQ α β g f + ch g
  have hcomp : ∀ g h f, ψ (g * h) f - ψ g (ψ h f) ∈ P := by
    intro g h f
    have e : ψ (g * h) f - ψ g (ψ h f) = ch (g * h) - (ch g + I.act hQ α β g (ch h)) := by
      simp only [ψ, act_mul hI, act_add]; abel
    rw [e]; exact hch.2.1 g h
  have hpres : ∀ g f₁ f₂, f₁ - f₂ ∈ P → ψ g f₁ - ψ g f₂ ∈ P := by
    intro g f₁ f₂ hf
    have := hsub.2.2.2.1 g _ hf
    rw [act_sub] at this
    convert this using 1
    simp only [ψ]; abel
  have hrefl : ∀ g z, I.act hQ α β g z ∈ P → z ∈ P := by
    intro g z hz
    have := hsub.2.2.2.1 g⁻¹ _ hz
    rwa [← act_mul hI, inv_mul_cancel, act_one hI] at this
  refine ⟨fun σ ⟨g, hg, _⟩ => hg ▸ g.2, ?_⟩
  rintro _ ⟨ga, rfl, ha⟩ _ ⟨gb, rfl, hb⟩ _ ⟨gc, rfl, hc⟩
  refine ⟨ga * (gb⁻¹ * gc), by simp [mul_assoc], ?_⟩
  set u := gb⁻¹ * gc
  set X := I.decCochain hQ I.x
  set Y := I.decCochain hQ I.y
  have hgu : gb * u = gc := by simp [u]
  have hA' : ψ u X - X ∈ P := by
    refine hrefl gb _ ?_
    have h1 := hcomp gb u X
    rw [hgu] at h1
    have : ψ gb (ψ u X) - ψ gb X = (ψ gc X - Y) - (ψ gb X - Y) - (ψ gc X - ψ gb (ψ u X)) := by
      abel
    have hmem : ψ gb (ψ u X) - ψ gb X ∈ P := by
      rw [this]; exact sub_mem (sub_mem hc hb) h1
    convert hmem using 1
    simp only [ψ, act_sub]; abel
  have := add_mem (add_mem (hcomp ga u X) (hpres ga _ _ hA')) ha
  convert this using 1
  simp only [ψ]; abel

end Coset

/-! ### The split along the cosets of the stabilizer of a Sylow subgroup -/

/-- The output of the split: generators of `K ≤ Γ`, and for each coset `t K` its representative
`t` and an instance over the Sylow subgroup. -/
abbrev SplitOut : Type := List (List ℕ) × List (List ℕ × CohomTransInst)

/-- The encoding of split outputs. -/
noncomputable abbrev encSplitOut : SplitOut ↪ List Bool :=
  encPair encPermLs (encList (encPair (encList encUnary) CohomTransInst.enc))

/-- The specification of the split of an instance `I`: `K = ⟨Kgens⟩ ≤ Γ`; the instances are
valid, of the same degree, and over `p`-groups; the representatives `t` cover `Γ` modulo `K`;
and every complete answer of the instance attached to `t` describes `{k ∈ K : t k ∈ T}`, where
`T = Trans_Γ(x, y)`. -/
def SplitSpec (I : CohomTransInst) (out : SplitOut) : Prop :=
  PermsOK I.base.m out.1 ∧ genGroup I.base.m out.1 ≤ I.base.Γ ∧
  (∀ x ∈ out.2, x.2.Valid ∧ x.2.j = I.j ∧ x.2.IsPGroup) ∧
  ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch, I.CocycleOK hQ ρ α β ch →
    (∀ g ∈ I.base.Γ, ∃ x ∈ out.2, ∃ t, PermRep I.base.m x.1 t ∧
      t⁻¹ * g ∈ genGroup I.base.m out.1) ∧
    ∀ x ∈ out.2, ∃ t, PermRep I.base.m x.1 t ∧ t ∈ I.base.Γ ∧
      ∀ o, x.2.Spec o → TransOutSpec (genGroup I.base.m out.1) {k | t * k ∈ I.Trans hQ ρ α β ch} o

/-- The degree of the permutation domain, from the encoding of instances. -/
theorem base_m_polyTime : ComputableInPolyTime (fun I : CohomTransInst => I.base.m)
    CohomTransInst.enc encUnary :=
  (by polytime : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.1.2.2.2.1) encCohomT
    encUnary).comp cohomTuple_polyTime

end GroupIso.GroupIsoSec.CohomAlg
