import GroupIso.GroupIsoSec.CohomTransport.Grade.Levels
import GroupIso.GroupIsoSec.CohomTransport.Restrict.Target

/-!
# The grade instances: listed data

`group:reduction-to-trivial-coefficients`. For an instance `I` over a `p`-group, a level `i > 0`, and a description
`(a, hs)` of the transporter modulo `W_i` (`CohomAlg2.Desc`), the data of the instance of the grade
`W_i / W_{i-1}` are computed by elimination (Fact `transport:preimage-quotient`) on flattened
cochains:

* `gBi`: bases of the levels `B_t` of the coefficients (`nbiList`);
* `gNG`, `gPG`: spanning lists of `N` and `P` (`trivGens`), flattened;
* `gZN`, `gZP`: spanning lists of `Z_i ∩ N` and `Z_i ∩ P`, as intersections with the `B_i`-valued
  cochains;
* `gTr`: a representative in `Z_i ∩ N` of `ψ_e(f) - x` modulo `P`, for the action data `e` of an
  element (the translations `ψ_h(x) - x` and the moved target `ψ_{a⁻¹}(y) - x`,
  `transport:fiber`);
* `elemD`: the action data of one listed element, along a straight-line program.

The correctness of these lists is `span_gZN`, `span_gZP` and `gTr_spec`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable Matrix
open GroupIso.GroupIsoSec.CohomAlg2.Filt

/-! ### Definitions -/

/-- `u - v` for vectors of length `M`. -/
def subF (p M : ℕ) (u v : FVec) : FVec := vecAddP p M u (vecNegP p M v)

section Defs

variable (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst)

/-- The dimension `D` of `Z_B`, read from the point `x`. -/
abbrev gD : ℕ := H1Triv.dimZ I.x

/-- The number `L = |Q|^j` of values of a cochain, read from the point `x`. -/
abbrev gL : ℕ := I.x.length

/-- A basis of the level `B_t`. -/
def gBi (t : ℕ) : List FVec :=
  nbiList I.base.p I.base.Q.length (gD I) (lqAll memb I) I.NB I.PB t

/-- Spanning listed cochains of the trivial cochains. -/
def gTriv : List (List FVec) :=
  trivGens I.base.p I.base.Q.length (gD I) I.j (gL I) I.base.Q (lqAll memb I) I.NB I.PB

/-- Spanning vectors of `N`, flattened. -/
def gNG : List FVec := (I.N ++ gTriv memb I).map (flatC (gD I) (gL I))

/-- Spanning vectors of `P`, flattened. -/
def gPG : List FVec := (I.P ++ gTriv memb I).map (flatC (gD I) (gL I))

/-- Spanning vectors of the `B_i`-valued cochains, flattened. -/
def gVG (i : ℕ) : List FVec := (indGens (gL I) (gBi memb I i)).map (flatC (gD I) (gL I))

/-- Spanning vectors of `Z_i ∩ N`, flattened. -/
def gZN (i : ℕ) : List FVec :=
  interSpan I.base.p (gL I * gD I) (gNG memb I) (gVG memb I i)

/-- Spanning vectors of `Z_i ∩ P`, flattened. -/
def gZP (i : ℕ) : List FVec :=
  interSpan I.base.p (gL I * gD I) (gPG memb I) (gVG memb I i)

/-- A representative in `Z_i ∩ N`, modulo `P`, of `ψ_e(f) - x`, flattened. -/
def gTr (i : ℕ) (e : EData) (f : List FVec) : FVec :=
  repIn I.base.p (gL I * gD I) (gZN memb I i) (gPG memb I)
    (subF I.base.p (gL I * gD I) (flatC (gD I) (gL I) (psiC (parOf I) e f))
      (flatC (gD I) (gL I) I.x))

/-- The action data of one listed element of `Γ`. -/
def elemD (t : List ℕ) : EData := (dataOf memb I [t]).headD (edOne (parOf I))

end Defs

/-! ### Correctness -/

section Spec

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {I : CohomTransInst}
  (hI : I.Valid) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β)

theorem gD_eq (hI : I.Valid) : gD I = I.D := dimZ_eq' hI

theorem gL_eq (hI : I.Valid) : gL I = I.base.Q.length ^ I.j := xlen_eq hI

include hmemb hI hA in
theorem hlq_of : ∀ q : TableGroup I.base.Q, decMat (decFp I.base.p) I.D I.D
    ((lqAll memb I).getD q.1 []) = I.LQ hQ ρ q :=
  decMat_lqAll hmemb hI hA.1

include hmemb hI hA in
theorem span_gBi (t : ℕ) : spanVecs (decFp I.base.p) I.D (gBi memb I t) = NBi I hQ ρ t := by
  rw [gBi, gD_eq hI]
  exact spanVecs_nbiList hI (hlq_of hmemb hI hA) t

/-- The cochain isomorphism of the instance. -/
noncomputable abbrev cE (hI : I.Valid) (hQ : IsGroupTable I.base.Q) :
    (Fin (I.base.Q.length ^ I.j * I.D) → ZMod I.base.p) ≃ₗ[ZMod I.base.p] I.Cochain hQ :=
  cochEquiv (T := I.base.Q) (p := I.base.p) (D := I.D) (j_le hI.pd) rfl

include hmemb hI hA in
theorem span_gNG : (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) (gNG memb I)).map
    (cE hI hQ).toLinearMap = I.Nsp hQ ρ := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [gNG, gTriv, gD_eq hI, gL_eq hI, map_spanVecs_flatC]
  exact span_nGens hI.pd (hlq_of hmemb hI hA) I.N

include hmemb hI hA in
theorem span_gPG : (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) (gPG memb I)).map
    (cE hI hQ).toLinearMap = I.Psp hQ ρ := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [gPG, gTriv, gD_eq hI, gL_eq hI, map_spanVecs_flatC]
  exact span_nGens hI.pd (hlq_of hmemb hI hA) I.P

include hmemb hI hA in
theorem span_gVG (i : ℕ) :
    (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) (gVG memb I i)).map
      (cE hI hQ).toLinearMap = valSub (T := I.base.Q) (i := I.j) (NBi I hQ ρ i) := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  have h := span_gBi hmemb hI hA i
  rw [gVG, gD_eq hI, gL_eq hI, map_spanVecs_flatC, span_indGens (j_le hI.pd) rfl, h]

include hmemb hI hA in
/-- **`Z_i ∩ N`.** -/
theorem span_gZN (i : ℕ) :
    (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) (gZN memb I i)).map
      (cE hI hQ).toLinearMap = Zi I hQ ρ i ⊓ I.Nsp hQ ρ := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  have h1 := span_gNG hmemb hI hA
  have h2 := span_gVG hmemb hI hA i
  rw [gZN, gD_eq hI, gL_eq hI, spanVecs_interSpan,
    Submodule.map_inf _ (cE hI hQ).injective]
  rw [h1, h2, Zi_inf_Nsp hI hA, inf_comm]

include hmemb hI hA in
/-- **`Z_i ∩ P`.** -/
theorem span_gZP (i : ℕ) :
    (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) (gZP memb I i)).map
      (cE hI hQ).toLinearMap = Zi I hQ ρ i ⊓ I.Psp hQ ρ := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  have h1 := span_gPG hmemb hI hA
  have h2 := span_gVG hmemb hI hA i
  rw [gZP, gD_eq hI, gL_eq hI, spanVecs_interSpan,
    Submodule.map_inf _ (cE hI hQ).injective]
  rw [h1, h2]
  have hPN := (hI.subquotient ρ α β hA).2.1
  ext f
  simp only [Submodule.mem_inf, mem_valSub]
  constructor
  · rintro ⟨hp, hv⟩
    exact ⟨⟨hv, Nsp_le_cocyc hI hA (hPN hp)⟩, hp⟩
  · rintro ⟨hz, hp⟩
    exact ⟨hp, hz.1⟩

include hmemb hI hA in
/-- **Representatives of the translations** (`transport:fiber`): if `ψ_g(f) - x ∈ U_i`, then
`gTr` lists an element of `Z_i ∩ N` congruent to it modulo `P`. -/
theorem gTr_spec {ch : I.base.Γ → I.Cochain hQ} {i : ℕ} {e : EData} {g : I.base.Γ}
    (he : ERel I hQ ρ α β ch e g) {f : List FVec}
    (hf : I.act hQ α β g (I.decCochain hQ f) + ch g - I.decCochain hQ I.x ∈ Ui I hQ ρ i) :
    cE hI hQ (decVec (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) (gTr memb I i e f)) ∈
        Zi I hQ ρ i ⊓ I.Nsp hQ ρ ∧
      cE hI hQ (decVec (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) (gTr memb I i e f)) -
        (I.act hQ α β g (I.decCochain hQ f) + ch g - I.decCochain hQ I.x) ∈ I.Psp hQ ρ := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  set M := I.base.Q.length ^ I.j * I.D
  set w := subF I.base.p M (flatC I.D (I.base.Q.length ^ I.j) (psiC (parOf I) e f))
    (flatC I.D (I.base.Q.length ^ I.j) I.x)
  have hgTr : gTr memb I i e f = repIn I.base.p M (gZN memb I i) (gPG memb I) w := by
    rw [gTr, gD_eq hI, gL_eq hI]
  have hcw : cE hI hQ (decVec (decFp I.base.p) M w) =
      I.decCochain hQ (psiC (parOf I) e f) - I.decCochain hQ I.x := by
    simp only [w, subF]
    rw [decVec_vecAddP, decVec_vecNegP, ← sub_eq_add_neg, map_sub, cochEquiv_flatC,
      cochEquiv_flatC]
    rfl
  have hpsi := decCochain_psiC hI he f
  have hw : cE hI hQ (decVec (decFp I.base.p) M w) ∈
      (spanVecs (decFp I.base.p) M (gZN memb I i) ⊔
        spanVecs (decFp I.base.p) M (gPG memb I)).map (cE hI hQ).toLinearMap := by
    rw [Submodule.map_sup, span_gZN hmemb hI hA, span_gPG hmemb hI hA, hcw]
    have hU := hf
    rw [Ui_eq] at hU
    have : I.decCochain hQ (psiC (parOf I) e f) - I.decCochain hQ I.x =
        (I.decCochain hQ (psiC (parOf I) e f) -
          (I.act hQ α β g (I.decCochain hQ f) + ch g)) +
        (I.act hQ α β g (I.decCochain hQ f) + ch g - I.decCochain hQ I.x) := by abel
    rw [this]
    exact add_mem (Submodule.mem_sup_right hpsi) hU
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] at hw
  obtain ⟨h1, h2⟩ := repIn_spec M _ _ w hw
  rw [hgTr]
  refine ⟨?_, ?_⟩
  · rw [← span_gZN hmemb hI hA i]
    exact Submodule.mem_map_of_mem h1
  · have h3 : cE hI hQ (decVec (decFp I.base.p) M w -
        decVec (decFp I.base.p) M (repIn I.base.p M (gZN memb I i) (gPG memb I) w)) ∈
        I.Psp hQ ρ := by
      rw [← span_gPG hmemb hI hA]
      exact Submodule.mem_map_of_mem h2
    rw [map_sub, hcw] at h3
    have := sub_mem hpsi h3
    convert this using 1
    abel

include hmemb hI in
/-- The action data of one listed element of `Γ`. -/
theorem elemD_rel {t : List ℕ} {τ : Equiv.Perm (Fin I.base.m)} (ht : PermRep I.base.m t τ)
    (hτ : τ ∈ I.base.Γ) {ch : I.base.Γ → I.Cochain hQ} (hA : I.ActionsOK hQ ρ α β)
    (hch : I.CocycleOK hQ ρ α β ch) :
    ERel I hQ ρ α β ch (elemD memb I t) ⟨τ, hτ⟩ := by
  obtain ⟨gs, h1, h2⟩ := dataOf_rel hmemb hI (ls := [t]) (fun l hl => by
    rw [List.mem_singleton.1 hl]; exact ⟨τ, ht, hτ⟩) hA hch
  obtain ⟨g, rest, hg, hrest, rfl⟩ := List.forall₂_cons_right_iff.1 h2
  rw [List.forall₂_nil_right_iff] at hrest
  subst hrest
  have he := (List.forall₂_cons.1 h1).1
  have hgτ : g = ⟨τ, hτ⟩ := Subtype.ext (hg.unique ht)
  subst hgτ
  exact he

end Spec

end GroupIso.GroupIsoSec.CohomAlg3
