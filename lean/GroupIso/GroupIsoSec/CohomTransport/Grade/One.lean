import GroupIso.GroupIsoSec.CohomTransport.Grade.Generic
import GroupIso.GroupIsoSec.CohomTransport.Filtration.Desc

/-!
# The grade instance in degree one

`group:reduction-to-trivial-coefficients`: "In degree one, each `D_i` inherits the tensor presentation of `B` by taking
inverse images of `B_i, B_{i-1}` in `N_B`." The grade instance for `j = 1` keeps the tensor
module `Z_B`, its arguments and their actions, with `P_B := B_{i-1}` and `N_B := B_i`; the
coordinate map is the identity.

* `gradeOne`: the instance.
* `gradeOne_spec`: it is valid, of degree one, over the same table group, with trivial
  coefficients, and its complete answers describe `{h ∈ ⟨hs⟩ : a h ∈ T_{i-1}}`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable Matrix
open GroupIso.GroupIsoSec.CohomAlg2.Filt

/-- **The grade instance in degree one.** -/
abbrev gradeOne (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (i : ℕ) (a : List ℕ)
    (hs : List (List ℕ)) : CohomTransInst :=
  gradeJ memb I i a hs I.dims I.rhoQ (·.2.2.1) (gBi memb I (i - 1)) (gBi memb I i) id
    (cochZeroP I.base.p (gD I) (gL I))

/-! ### Well-formedness of listed data -/

section WF

variable {p : ℕ} [Fact p.Prime]

theorem wf_nbiList (n D : ℕ) (lq : List FMat) (NB PB : List FVec) (t : ℕ) :
    ∀ v ∈ nbiList p n D lq NB PB t, WellFormedVec p 1 D v := by
  induction t with
  | zero =>
    simp only [nbiList, List.range_zero, List.foldl_nil]
    exact FpLA.spanBasis_wellFormed D PB
  | succ t _ =>
    rw [nbiList, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    intro v hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
    exact wellFormed_normVecP (p := p) D w

theorem wf_unflatC (D L : ℕ) (v : FVec) :
    (unflatC p D L v).length = L ∧ ∀ w ∈ unflatC p D L v, WellFormedVec p 1 D w := by
  refine ⟨by simp [unflatC], fun w hw => ?_⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hw
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact md_lt _⟩

theorem wf_convC {D JD L : ℕ} {conv : FVec → FVec}
    (hconv : ∀ w, WellFormedVec p 1 D w → WellFormedVec p 1 JD (conv w)) (v : FVec) :
    (convC p D L conv v).length = L ∧ ∀ w ∈ convC p D L conv v, WellFormedVec p 1 JD w := by
  obtain ⟨h1, h2⟩ := wf_unflatC (p := p) D L v
  refine ⟨by simp [convC, h1], fun w hw => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
  exact hconv u (h2 u hu)

end WF

/-! ### Correctness -/

section Spec

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {I : CohomTransInst}
  (hI : I.Valid) {i : ℕ} (hi : 0 < i) {a : List ℕ} {hs : List (List ℕ)} (hD : Desc I i a hs)

set_option quotPrecheck false in
local notation "J" => gradeOne memb I i a hs

include hD in
theorem hhs_of : ∀ l ∈ hs, ∃ σ, PermRep I.base.m l σ ∧ σ ∈ I.base.Γ := fun l hl => by
  obtain ⟨σ, hσ⟩ := hD.1 l hl
  exact ⟨σ, hσ, hD.2.1 (mem_genGroup_of_permRep hl hσ)⟩

include hmemb hI hD in
theorem gradeOne_Γ : (J).base.Γ = genGroup I.base.m hs :=
  restrictTo_Γ hmemb hI (hhs_of hD)

include hmemb hI hD in
theorem gradeOne_le : (J).base.Γ ≤ I.base.Γ := by
  rw [gradeOne_Γ hmemb hI hD]
  exact hD.2.1

include hmemb hI hD in
/-- The semantic data of the grade instance in degree one. -/
theorem gradeOne_sem {hQ : IsGroupTable I.base.Q}
    {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
    {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
    {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β) :
    GradeSem I hI hQ ρ α β (dataOf memb I hs) I.dims I.rhoQ
      ((dataOf memb I hs).map (·.2.2.1)) I.shape (gBi memb I (i - 1)) (gBi memb I i) (J).N (J).P
      (J).c (J).x (J).y i LinearMap.id ρ (fun k => (α k).comp
        (Subgroup.inclusion (gradeOne_le hmemb hI hD))) (gradeOne_le hmemb hI hD) := by
  have hconv : ConvOK I hQ ρ i id (LinearMap.id : I.Vec →ₗ[ZMod I.base.p] (J).Vec) :=
    fun _ _ => rfl
  obtain ⟨ch₀, hch₀⟩ := (hI.subquotient ρ α β hA).2.2.2.2.1
  obtain ⟨gs, hgs, -⟩ := dataOf_rel hmemb hI (hhs_of hD) hA hch₀
  refine
    { hπN := ?_
      hπP := ?_
      hπker := fun v _ hv => by
        obtain ⟨w, hw, e⟩ := hv
        have e' : w = v := e
        exact e' ▸ hw
      hρJ := fun _ _ _ => rfl
      hαJ := fun _ _ _ => rfl
      hN := gradeJ_hN hmemb hI hA LinearMap.id hconv
      hP := gradeJ_hP hmemb hI hA LinearMap.id hconv
      hJA := restrict_actionsOK hA hgs }
  · show spanVecs (decFp I.base.p) I.D (gBi memb I i) =
      Submodule.map (LinearMap.id : I.Vec →ₗ[ZMod I.base.p] I.Vec) (NBi I hQ ρ i)
    rw [Submodule.map_id]
    exact span_gBi hmemb hI hA i
  · show spanVecs (decFp I.base.p) I.D (gBi memb I (i - 1)) =
      Submodule.map (LinearMap.id : I.Vec →ₗ[ZMod I.base.p] I.Vec) (NBi I hQ ρ (i - 1))
    rw [Submodule.map_id]
    exact span_gBi hmemb hI hA (i - 1)

include hmemb hI hD in
/-- The translations and points of the grade instance in degree one. -/
theorem gradeOne_ch {hQ : IsGroupTable I.base.Q}
    {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
    {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
    {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β) {ch : I.base.Γ → I.Cochain hQ}
    (hch : I.CocycleOK hQ ρ α β ch) {a' : Equiv.Perm (Fin I.base.m)} (ha' : PermRep I.base.m a a')
    (ha'T : a' ∈ TransLevel I hQ ρ α β ch i)
    (hcos : ∀ h ∈ I.base.Γ, (h ∈ genGroup I.base.m hs ↔ a' * h ∈ TransLevel I hQ ρ α β ch i)) :
    GradeCh I hQ ρ α β (dataOf memb I hs) I.dims I.rhoQ
      ((dataOf memb I hs).map (·.2.2.1)) I.shape (gBi memb I (i - 1)) (gBi memb I i) (J).N (J).P
      (J).c (J).x (J).y i LinearMap.id (gradeOne_le hmemb hI hD) ch
      ⟨a', transLevel_subset i ha'T⟩ := by
  have hconv : ConvOK I hQ ρ i id (LinearMap.id : I.Vec →ₗ[ZMod I.base.p] (J).Vec) :=
    fun _ _ => rfl
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  refine
    { hc := gradeJ_hc hmemb hI hA LinearMap.id hconv hch (hhs_of hD)
        (g₀ := ⟨a', transLevel_subset i ha'T⟩) ha'T (fun h hh => (hcos h.1 h.2).1 hh)
      hx := ?_
      hy := gradeJ_hy hmemb hI hA LinearMap.id hconv hch ha' _ ha'T
      ha := ha'T
      hcos := fun g => (hcos _ (gradeOne_le hmemb hI hD g.2)).1
        ((gradeOne_Γ hmemb hI hD) ▸ g.2) }
  show I.decCochain hQ (cochZeroP I.base.p (gD I) (gL I)) = 0
  rw [gD_eq hI, gL_eq hI]
  exact decCochain_cochZeroP hI

include hmemb hI hi hD in
/-- **The grade instance in degree one** (`group:reduction-to-trivial-coefficients`): valid, of degree one, over the same
table group, with trivial coefficients; its complete answers describe
`{h ∈ ⟨hs⟩ : a h ∈ T_{i-1}}`. -/
theorem gradeOne_spec (hj : I.j = 1) :
    (J).Valid ∧ (J).j = I.j ∧ ((J).IsPGroup ↔ I.IsPGroup) ∧ (J).TrivialCoeff ∧
      ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
        I.CocycleOK hQ ρ α β ch → ∀ a', PermRep I.base.m a a' → ∀ out, (J).Spec out →
          TransOutSpec (genGroup I.base.m hs)
            {h | a' * h ∈ TransLevel I hQ ρ α β ch (i - 1)} out := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  have hsem : ∀ ρ α β, I.ActionsOK hI.base.table ρ α β → ∃ π ρJ αJ hle,
      GradeSem I hI hI.base.table ρ α β (dataOf memb I hs) I.dims I.rhoQ
        ((dataOf memb I hs).map (·.2.2.1)) I.shape (gBi memb I (i - 1)) (gBi memb I i) (J).N
        (J).P (J).c (J).x (J).y i π ρJ αJ hle :=
    fun ρ α β hA => ⟨_, _, _, _, gradeOne_sem hmemb hI hD hA⟩
  refine ⟨?_, rfl, Iff.rfl, mkJ_trivialCoeff hI hi hsem, ?_⟩
  · refine mkJ_valid hI hi (dataOf_ok hmemb hI (hhs_of hD)) (by simp) hI.factors hI.degree
      (fun h => absurd (hj.symm.trans h) (by norm_num)) ?_ ?_ hI.budget
      (fun ρ α β hA => ⟨_, _, _, _, gradeOne_sem hmemb hI hD hA, fun ch hch => ?_⟩)
    · intro v hv
      have h := wf_nbiList (p := I.base.p) I.base.Q.length (gD I) (lqAll memb I) I.NB I.PB
      rcases List.mem_append.1 hv with hv | hv
      · have := h (i - 1) v hv
        rwa [gD_eq hI] at this
      · have := h i v hv
        rwa [gD_eq hI] at this
    · have hconv : ∀ w, WellFormedVec I.base.p 1 (gD I) w →
          WellFormedVec I.base.p 1 I.D (id w) := fun w hw => by rwa [gD_eq hI] at hw
      have hz := wf_cochZeroP hI
      intro f hf
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with ((hfN | hfP) | hfc) | hfx | hfy
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hfN
        rw [← gL_eq hI]
        exact wf_convC hconv v
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hfP
        rw [← gL_eq hI]
        exact wf_convC hconv v
      · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hfc
        rw [← gL_eq hI]
        exact wf_convC hconv _
      · subst hfx
        show (cochZeroP I.base.p (gD I) (gL I)).length = _ ∧ _
        rw [gD_eq hI, gL_eq hI]
        exact hz
      · subst hfy
        rw [← gL_eq hI]
        exact wf_convC hconv _
    · obtain ⟨a', ha', haT, hcos⟩ := hD.2.2 hI.base.table ρ α β hA ch hch
      exact ⟨_, gradeOne_ch hmemb hI hD hA hch ha' haT hcos⟩
  · intro hQ ρ α β hA ch hch a' ha' out hout
    obtain ⟨a'', ha'', haT, hcos⟩ := hD.2.2 hQ ρ α β hA ch hch
    obtain rfl := ha'.unique ha''
    have h := mkJ_spec hI hi hA hch (gradeOne_sem hmemb hI hD hA)
      (gradeOne_ch hmemb hI hD hA hch ha' haT hcos) out hout
    rwa [gradeOne_Γ hmemb hI hD] at h

end Spec

end GroupIso.GroupIsoSec.CohomAlg3
