import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.Levels
import GroupIso.GroupIsoSec.CohomTransport.SylowSplit

/-!
# Degree two with trivial coefficients: the levels on a coset

`transport:fiber` and `group:h1-transport`. After a comparison returns the coset
`a ⟨hs⟩` of the transporter modulo a level, the next comparison works on the instance restricted
to `⟨hs⟩` with target `ψ_{a⁻¹}(y)` (`CohomAlg2.cosetInst`, built with straight-line programs for
the generators `hs`). The levels of that instance are the levels of the original one moved by `a`:

* `cosetInst_levels`: for all action data and lifts of the translations of both instances,
  `k ∈ TLs J M st ↔ a k ∈ TLs I M st` for `k ∈ ⟨hs⟩` (by `coset_level`, the uniqueness of the
  action data `actionsOK_unique`, and of the lifts modulo `P`, `ch_sub_mem`);
* `cosetInst_full`: if `a ⟨hs⟩` lies in the transporter modulo a level, every element of the group
  of the restricted instance lies in its transporter modulo that level;
* `cosetInst_lspec`: a complete answer for the restricted instance modulo a level describes
  `{k ∈ ⟨hs⟩ : a k ∈ TLs I M st}`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg4

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable Matrix

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {I : CohomTransInst}
  (hI : I.Valid) {hs : List (List ℕ)}
  (hK : ∀ l ∈ hs, ∃ σ, PermRep I.base.m l σ ∧ σ ∈ I.base.Γ) {a : List ℕ}
  {τ : Equiv.Perm (Fin I.base.m)} (ha : PermRep I.base.m a τ) (hτ : τ ∈ I.base.Γ)
include hmemb hI hK ha hτ

/-- **The levels on a coset.** For the instance `J` restricted to `⟨hs⟩` with target
`ψ_{a⁻¹}(y)`, and characteristic `M`, the transporter of `J` modulo the level of the stage `st`
at `M` is `{k ∈ ⟨hs⟩ : a k ∈ TLs I M st}`, for all action data and lifts of the translations of
`I` and of `J`. -/
theorem cosetInst_levels {hQ : IsGroupTable I.base.Q}
    {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
    {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
    {β : I.base.Γ →* TableAut hQ} {ch : I.base.Γ → I.Cochain hQ}
    (hA : I.ActionsOK hQ ρ α β) (hch : I.CocycleOK hQ ρ α β ch) {ρJ αJ βJ}
    (hAJ : (cosetInst memb I hs a).ActionsOK hQ ρJ αJ βJ) {chJ}
    (hchJ : (cosetInst memb I hs a).CocycleOK hQ ρJ αJ βJ chJ) {M : List ℕ}
    (hM : CharL I.base.Q M) (st : Bool) (k : Equiv.Perm (Fin I.base.m))
    (hk : k ∈ (cosetInst memb I hs a).base.Γ) :
    k ∈ TLs (cosetInst memb I hs a) hQ ρJ αJ βJ chJ M st ↔
      τ * k ∈ TLs I hQ ρ α β ch M st := by
  have hJ := (cosetInst_spec hmemb hI hK ha hτ).1
  have hes := dataOf_ok hmemb hI hK
  obtain ⟨gs, hgs⟩ := hes hQ ρ α β hA ch hch
  have hle := restrictInst_le hgs
  have hA' := restrict_actionsOK hA hgs
  have hch' := restrict_cocycleOK hch hgs
  obtain ⟨e1, e2, e3⟩ := actionsOK_unique (I := restrictInst I (dataOf memb I hs))
    hI.base.gens hAJ hA'
  subst ρJ
  subst αJ
  subst βJ
  -- the lift `chJ` agrees with the restriction of `ch` modulo `P`
  have hTL : TLs (cosetInst memb I hs a) hQ ρ (resAlpha' α hle) (resBeta β hle) chJ M st =
      TLs (cosetInst memb I hs a) hQ ρ (resAlpha' α hle) (resBeta β hle) (resCh ch hle) M st :=
    TL_congr_ch (I := cosetInst memb I hs a) (α := resAlpha' α hle) (β := resBeta β hle)
      (ch_sub_mem (I := cosetInst memb I hs a) hJ hA' hchJ hch') _
  rw [hTL]
  -- the coset equation modulo the level
  set t : I.base.Γ := ⟨τ, hτ⟩
  have hy' := decCochain_psiC hI (eRel_inv hI hA hch (elemOf_rel hmemb hI ha hτ hA hch)) I.y
  have hcos := coset_level hI hA hch (t := t) hy' (P_le_lvU _) (lvU_act hI hA hM st)
  constructor
  · rintro ⟨g, rfl, hg⟩
    have := (hcos (Subgroup.inclusion hle g)).1 hg
    exact ⟨_, rfl, this⟩
  · rintro ⟨g, hg1, hg⟩
    refine ⟨⟨k, hk⟩, rfl, ?_⟩
    have hg' : g = (⟨τ, hτ⟩ : I.base.Γ) * (⟨k, hle hk⟩ : I.base.Γ) := Subtype.ext hg1
    rw [hg'] at hg
    exact (hcos (Subgroup.inclusion hle ⟨k, hk⟩)).2 hg

/-- **A full level on the coset.** If, for all action data and lifts, `a ⟨hs⟩` lies in the
transporter of `I` modulo the level of the stage `st` at `M`, then every element of the group of
the restricted instance lies in its transporter modulo that level. -/
theorem cosetInst_full {M : List ℕ} (hM : CharL I.base.Q M) (st : Bool)
    (hD : ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
      I.CocycleOK hQ ρ α β ch → ∀ k ∈ genGroup I.base.m hs, τ * k ∈ TLs I hQ ρ α β ch M st) :
    Full (cosetInst memb I hs a) M st := by
  intro hQ ρJ αJ βJ hAJ chJ hchJ k hk
  obtain ⟨ρ₀, α₀, β₀, hA₀⟩ := hI.actions
  obtain ⟨ch₀, hch₀⟩ := (hI.subquotient ρ₀ α₀ β₀ hA₀).2.2.2.2.1
  have hΓ : (cosetInst memb I hs a).base.Γ = genGroup I.base.m hs := restrictTo_Γ hmemb hI hK
  refine (cosetInst_levels hmemb hI hK ha hτ hA₀ hch₀ hAJ hchJ hM st k hk).2 ?_
  exact hD _ ρ₀ α₀ β₀ hA₀ ch₀ hch₀ k (hΓ ▸ hk)

/-- **Answers on the coset.** A complete answer for the restricted instance modulo the level of
the stage `st` at `M` describes `{k ∈ ⟨hs⟩ : a k ∈ TLs I M st}`. -/
theorem cosetInst_lspec {M : List ℕ} (hM : CharL I.base.Q M) (st : Bool) {out : TransOut}
    (hout : LSpec (cosetInst memb I hs a) M st out) {hQ : IsGroupTable I.base.Q}
    {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
    {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
    {β : I.base.Γ →* TableAut hQ} {ch : I.base.Γ → I.Cochain hQ}
    (hA : I.ActionsOK hQ ρ α β) (hch : I.CocycleOK hQ ρ α β ch) :
    TransOutSpec (genGroup I.base.m hs) {k | τ * k ∈ TLs I hQ ρ α β ch M st} out := by
  have hes := dataOf_ok hmemb hI hK
  obtain ⟨gs, hgs⟩ := hes hQ ρ α β hA ch hch
  have hA' := restrict_actionsOK hA hgs
  have hch' := restrict_cocycleOK hch hgs
  have hΓ : (cosetInst memb I hs a).base.Γ = genGroup I.base.m hs := restrictTo_Γ hmemb hI hK
  have h := hout hQ ρ _ _ hA' _ hch'
  rw [← hΓ]
  refine (transOutSpec_congr (fun σ hσ => ?_) out).1 h
  exact cosetInst_levels hmemb hI hK ha hτ hA hch hA' hch' hM st σ hσ

end GroupIso.GroupIsoSec.CohomAlg4
