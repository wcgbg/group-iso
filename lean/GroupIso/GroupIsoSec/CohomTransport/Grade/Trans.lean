import GroupIso.GroupIsoSec.CohomTransport.Grade.Theory

/-!
# The transporter of one grade

`transport:fiber` and `group:reduction-to-trivial-coefficients` ("Lemma `transport:fiber` processes these
grades from the top down. At each match it supplies the next affine translation and target under
the full returned source stabilizer"). For the affine action `ψ_g(w) = g w + ĉ_g` on cochains and a
`Γ`-invariant subspace `U ⊇ P`:

* `shift_iff`: `ψ_{a h}(x) - y ∈ U ↔ ψ_h(x) - ψ_{a⁻¹}(y) ∈ U`;
* `transLevel_iff`: the case `U = U_t`, for the levels of `Filt.TransLevel`;
* `sub_x_mem`, `x_sub_mem`: on the coset `a ⟨hs⟩` described at level `i`, the translations
  `ψ_h(x) - x` and the moved target `ψ_{a⁻¹}(y) - x` lie in `U_i`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable Matrix
open GroupIso.GroupIsoSec.CohomAlg2.Filt

section Trans

variable {I : CohomTransInst} (hI : I.Valid) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β) {ch : I.base.Γ → I.Cochain hQ}
  (hch : I.CocycleOK hQ ρ α β ch)
include hI hA hch

omit hA in
/-- **Moving along a coset.** For a `Γ`-invariant subspace `U ⊇ P`,
`ψ_{a h}(x) - y ∈ U ↔ ψ_h(x) - ψ_{a⁻¹}(y) ∈ U`. -/
theorem shift_iff {U : Submodule (ZMod I.base.p) (I.Cochain hQ)} (hPU : I.Psp hQ ρ ≤ U)
    (hU : ∀ g f, f ∈ U → I.act hQ α β g f ∈ U) (a h : I.base.Γ) (X Y : I.Cochain hQ) :
    I.act hQ α β (a * h) X + ch (a * h) - Y ∈ U ↔
      (I.act hQ α β h X + ch h) - (I.act hQ α β a⁻¹ Y + ch a⁻¹) ∈ U := by
  set D2 := (I.act hQ α β h X + ch h) - (I.act hQ α β a⁻¹ Y + ch a⁻¹)
  have hdiff : I.act hQ α β (a * h) X + ch (a * h) - Y - I.act hQ α β a D2 ∈ I.Psp hQ ρ := by
    have h1 := hch.2.1 a h
    have h2 := ch_inv_mem hI hch a⁻¹
    rw [inv_inv] at h2
    have e : I.act hQ α β (a * h) X + ch (a * h) - Y - I.act hQ α β a D2 =
        (ch (a * h) - (ch a + I.act hQ α β a (ch h))) + (ch a + I.act hQ α β a (ch a⁻¹)) := by
      simp only [D2, act_sub, act_add, ← act_mul hI, mul_inv_cancel, act_one hI]
      abel
    have h3 : ch a + I.act hQ α β a (ch a⁻¹) ∈ I.Psp hQ ρ := by
      have h4 := hch.2.1 a a⁻¹
      rw [mul_inv_cancel] at h4
      have h5 := ch_one_mem hI hch
      have : ch a + I.act hQ α β a (ch a⁻¹) = ch 1 - (ch 1 - (ch a + I.act hQ α β a (ch a⁻¹))) := by
        abel
      rw [this]
      exact sub_mem h5 h4
    rw [e]
    exact add_mem h1 h3
  constructor
  · intro h0
    have h6 : I.act hQ α β a D2 ∈ U := by
      have := sub_mem h0 (hPU hdiff)
      rwa [sub_sub_cancel] at this
    have := hU a⁻¹ _ h6
    rwa [← act_mul hI, inv_mul_cancel, act_one hI] at this
  · intro h0
    have := add_mem (hPU hdiff) (hU a _ h0)
    rwa [sub_add_cancel] at this

/-- **The levels along a coset**: `a h ∈ T_t ↔ ψ_h(x) - ψ_{a⁻¹}(y) ∈ U_t`. -/
theorem transLevel_iff (t : ℕ) (a h : I.base.Γ) :
    (a * h).1 ∈ TransLevel I hQ ρ α β ch t ↔
      (I.act hQ α β h (I.decCochain hQ I.x) + ch h) -
        (I.act hQ α β a⁻¹ (I.decCochain hQ I.y) + ch a⁻¹) ∈ Ui I hQ ρ t := by
  have hPU : I.Psp hQ ρ ≤ Ui I hQ ρ t := le_sup_right
  rw [← shift_iff hI hch hPU (fun g f hf => act_Ui hI hA g t hf)]
  constructor
  · rintro ⟨g, hg, hmem⟩
    rwa [show g = a * h from Subtype.ext hg] at hmem
  · intro hmem
    exact ⟨a * h, rfl, hmem⟩

/-- The moved target lies in the current level: `x - ψ_{a⁻¹}(y) ∈ U_i` for `a ∈ T_i`. -/
theorem x_sub_mem {i : ℕ} {a : I.base.Γ} (ha : a.1 ∈ TransLevel I hQ ρ α β ch i) :
    I.decCochain hQ I.x - (I.act hQ α β a⁻¹ (I.decCochain hQ I.y) + ch a⁻¹) ∈ Ui I hQ ρ i := by
  have h := (transLevel_iff hI hA hch i a 1).1 (by rwa [mul_one])
  have h1 := ch_one_mem hI hch
  have e : I.decCochain hQ I.x - (I.act hQ α β a⁻¹ (I.decCochain hQ I.y) + ch a⁻¹) =
      ((I.act hQ α β 1 (I.decCochain hQ I.x) + ch 1) -
        (I.act hQ α β a⁻¹ (I.decCochain hQ I.y) + ch a⁻¹)) - ch 1 := by
    rw [act_one hI]; abel
  rw [e]
  exact sub_mem h (le_sup_right (b := I.Psp hQ ρ) h1)

/-- The translations of the coset lie in the current level: `ψ_h(x) - x ∈ U_i` when `a, a h ∈ T_i`. -/
theorem sub_x_mem {i : ℕ} {a h : I.base.Γ} (ha : a.1 ∈ TransLevel I hQ ρ α β ch i)
    (hah : (a * h).1 ∈ TransLevel I hQ ρ α β ch i) :
    I.act hQ α β h (I.decCochain hQ I.x) + ch h - I.decCochain hQ I.x ∈ Ui I hQ ρ i := by
  have h1 := (transLevel_iff hI hA hch i a h).1 hah
  have h2 := x_sub_mem hI hA hch ha
  have := sub_mem h1 h2
  convert this using 1
  abel

end Trans

end GroupIso.GroupIsoSec.CohomAlg3
