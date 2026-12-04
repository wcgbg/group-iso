import GroupIso.GroupIsoSec.CohomTransport.Grade.Assemble

/-!
# The grade instance from the listed data

`group:reduction-to-trivial-coefficients`. The grade instance `gradeJ` is `mkJ` with the numerator and denominator
spanned by `Z_i ∩ N` and `Z_i ∩ P` (`gZN`, `gZP`), the translations and target given by the
representatives `gTr`, and every coefficient vector converted by a list map `conv` (the identity
for `j = 1`, coordinates in `D_i` for `j = 2`). If `conv` computes a linear map `π` on `B_i`
(`ConvOK`), the listed data of `gradeJ` satisfy the hypotheses `hN`, `hP` of `GradeSem` and `hc`,
`hy` of `GradeCh` (`gradeJ_hN`, `gradeJ_hP`, `gradeJ_hc`, `gradeJ_hy`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable Matrix
open GroupIso.GroupIsoSec.CohomAlg2.Filt

/-- The listed cochain `v` (flattened), with every value converted by `conv`. -/
def convC (p D L : ℕ) (conv : FVec → FVec) (v : FVec) : List FVec :=
  (unflatC p D L v).map conv

/-- **The grade instance.** -/
abbrev gradeJ (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (i : ℕ) (a : List ℕ)
    (hs : List (List ℕ)) (dimsJ : List ℕ) (rhoQJ : List (List FMat)) (aJ : EData → List FMat)
    (PBJ NBJ : List FVec) (conv : FVec → FVec) (xJ : List FVec) : CohomTransInst :=
  mkJ I (dataOf memb I hs) dimsJ rhoQJ ((dataOf memb I hs).map aJ) I.shape PBJ NBJ
    ((gZN memb I i).map (convC I.base.p (gD I) (gL I) conv))
    ((gZP memb I i).map (convC I.base.p (gD I) (gL I) conv))
    ((dataOf memb I hs).map fun e => convC I.base.p (gD I) (gL I) conv (gTr memb I i e I.x))
    xJ
    (convC I.base.p (gD I) (gL I) conv (gTr memb I i (edInv (parOf I) (elemD memb I a)) I.y))

section Generic

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {I : CohomTransInst}
  (hI : I.Valid) {i : ℕ} {a : List ℕ} {hs : List (List ℕ)} {dimsJ : List ℕ}
  {rhoQJ : List (List FMat)} {aJ : EData → List FMat} {PBJ NBJ : List FVec}
  {conv : FVec → FVec} {xJ : List FVec} {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β)
  (π : I.Vec →ₗ[ZMod I.base.p] (gradeJ memb I i a hs dimsJ rhoQJ aJ PBJ NBJ conv xJ).Vec)

set_option quotPrecheck false in
local notation "J" => gradeJ memb I i a hs dimsJ rhoQJ aJ PBJ NBJ conv xJ

/-- `conv` computes `π` on the vectors of `B_i`. -/
def ConvOK (I : CohomTransInst) (hQ : IsGroupTable I.base.Q)
    (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)))
    (i : ℕ) {JD : ℕ} (conv : FVec → FVec) (π : I.Vec →ₗ[ZMod I.base.p] (Fin JD → ZMod I.base.p)) :
    Prop :=
  ∀ w : FVec, decVec (decFp I.base.p) I.D w ∈ NBi I hQ ρ i →
    decVec (decFp I.base.p) JD (conv w) = π (decVec (decFp I.base.p) I.D w)

include hI in
/-- Converted cochains decode to the images under `π`. -/
theorem decCochain_convC (hconv : ConvOK I hQ ρ i conv π) {v : FVec}
    (hv : cE hI hQ (decVec (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) v) ∈
      valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ i)) :
    (J).decCochain hQ (convC I.base.p (gD I) (gL I) conv v) =
      πC π (cE hI hQ (decVec (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) v)) := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [mem_valSub] at hv
  funext q
  have hidx := cochainIndex_lt' (j_le hI.pd) q
  have hu := decC_unflatC (T := I.base.Q) (p := I.base.p) (D := I.D) (j_le hI.pd) rfl v
  have hq := congrFun hu q
  simp only [CohomTransInst.decCochain, convC, gD_eq hI, gL_eq hI]
  rw [List.getD_eq_getElem _ _ (by simpa [unflatC] using hidx), List.getElem_map,
    ← List.getD_eq_getElem _ [] (by simpa [unflatC] using hidx)]
  have hmem : decVec (decFp I.base.p) I.D ((unflatC I.base.p I.D (I.base.Q.length ^ I.j) v).getD
      (cochainIndex I.base.Q.length q) []) ∈ NBi I hQ ρ i := by
    have := hv q
    rw [← hq] at this
    exact this
  rw [hconv _ hmem]
  exact congrArg π hq

include hI in
/-- Spans of converted cochains. -/
theorem span_convC (hconv : ConvOK I hQ ρ i conv π) (Z : List FVec)
    {S : Submodule (ZMod I.base.p) (I.Cochain hQ)}
    (hS : (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) Z).map
      (cE hI hQ).toLinearMap = S)
    (hSv : S ≤ valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ i)) :
    Submodule.span (ZMod I.base.p)
      {f | ∃ g ∈ Z.map (convC I.base.p (gD I) (gL I) conv), (J).decCochain hQ g = f} =
      S.map (πC π) := by
  rw [← hS, ← Submodule.map_comp, spanVecs, ← Submodule.span_image]
  congr 1
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hg
    have hmem : cE hI hQ (decVec (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) v) ∈ S := by
      rw [← hS]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨v, hv, rfl⟩)
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    rw [decCochain_convC hI π hconv (hSv hmem)]
    rfl
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hmem : cE hI hQ (decVec (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) v) ∈ S := by
      rw [← hS]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨v, hv, rfl⟩)
    refine ⟨_, List.mem_map_of_mem hv, ?_⟩
    rw [decCochain_convC hI π hconv (hSv hmem)]
    rfl

include hmemb hI hA in
theorem gradeJ_hN (hconv : ConvOK I hQ ρ i conv π) :
    Submodule.span (ZMod I.base.p) {f | ∃ g ∈ (J).N, (J).decCochain hQ g = f} =
      (Zi I hQ ρ i ⊓ I.Nsp hQ ρ).map (πC π) :=
  span_convC hI π hconv _ (span_gZN hmemb hI hA i) (inf_le_left.trans Zi_le_valSub)

include hmemb hI hA in
theorem gradeJ_hP (hconv : ConvOK I hQ ρ i conv π) :
    Submodule.span (ZMod I.base.p) {f | ∃ g ∈ (J).P, (J).decCochain hQ g = f} =
      (Zi I hQ ρ i ⊓ I.Psp hQ ρ).map (πC π) :=
  span_convC hI π hconv _ (span_gZP hmemb hI hA i) (inf_le_left.trans Zi_le_valSub)

include hmemb hI hA in
/-- **The listed translations of the grade instance.** -/
theorem gradeJ_hc (hconv : ConvOK I hQ ρ i conv π) {ch : I.base.Γ → I.Cochain hQ}
    (hch : I.CocycleOK hQ ρ α β ch) (hhs : ∀ l ∈ hs, ∃ σ, PermRep I.base.m l σ ∧ σ ∈ I.base.Γ)
    {g₀ : I.base.Γ} (ha : g₀.1 ∈ TransLevel I hQ ρ α β ch i)
    (hcos : ∀ h : I.base.Γ, h.1 ∈ genGroup I.base.m hs → (g₀ * h).1 ∈ TransLevel I hQ ρ α β ch i)
    (r : ℕ) (hr : r < (dataOf memb I hs).length) :
    ∃ z ∈ Zi I hQ ρ i ⊓ I.Nsp hQ ρ,
      (J).decCochain hQ ((J).c.getD r []) = πC π z ∧
        ∀ g : I.base.Γ, PermRep I.base.m (dataOf memb I hs)[r].1 g.1 →
          z - (I.act hQ α β g (I.decCochain hQ I.x) + ch g - I.decCochain hQ I.x) ∈ I.Psp hQ ρ := by
  obtain ⟨gs, h1, h2⟩ := dataOf_rel hmemb hI hhs hA hch
  have hr' : r < gs.length := h1.length_eq ▸ hr
  have hrel := forall₂_getElem h1 r hr
  have hgs : (gs[r]).1 ∈ genGroup I.base.m hs := by
    have h3 := forall₂_getElem h2 r hr'
    have hrh : r < hs.length := h2.length_eq ▸ hr'
    exact mem_genGroup_of_permRep (List.getElem_mem hrh) h3
  have hf := sub_x_mem hI hA hch ha (hcos _ hgs)
  obtain ⟨hz, hzr⟩ := gTr_spec hmemb hI hA hrel hf
  refine ⟨_, hz, ?_, fun g hg => ?_⟩
  · have hc : (J).c.getD r [] = convC I.base.p (gD I) (gL I) conv
        (gTr memb I i (dataOf memb I hs)[r] I.x) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map]
    rw [hc, decCochain_convC hI π hconv (Zi_le_valSub hz.1)]
  · have : g = gs[r] := Subtype.ext (hg.unique hrel.1)
    subst this
    exact hzr

include hmemb hI hA in
/-- **The listed target of the grade instance.** -/
theorem gradeJ_hy (hconv : ConvOK I hQ ρ i conv π) {ch : I.base.Γ → I.Cochain hQ}
    (hch : I.CocycleOK hQ ρ α β ch) {τ : Equiv.Perm (Fin I.base.m)}
    (ht : PermRep I.base.m a τ) (hτ : τ ∈ I.base.Γ)
    (ha : τ ∈ TransLevel I hQ ρ α β ch i) :
    ∃ z ∈ Zi I hQ ρ i ⊓ I.Nsp hQ ρ,
      (J).decCochain hQ (J).y = πC π z ∧
        z - (I.act hQ α β (⟨τ, hτ⟩ : I.base.Γ)⁻¹ (I.decCochain hQ I.y) +
          ch (⟨τ, hτ⟩ : I.base.Γ)⁻¹ - I.decCochain hQ I.x) ∈ I.Psp hQ ρ := by
  have hrel := eRel_inv hI hA hch (elemD_rel hmemb hI ht hτ hA hch)
  have hf := x_sub_mem hI hA hch (a := ⟨τ, hτ⟩) ha
  have hf' := neg_mem hf
  rw [neg_sub] at hf'
  obtain ⟨hz, hzr⟩ := gTr_spec hmemb hI hA hrel hf'
  exact ⟨_, hz, decCochain_convC hI π hconv (Zi_le_valSub hz.1), hzr⟩

end Generic

end GroupIso.GroupIsoSec.CohomAlg3
