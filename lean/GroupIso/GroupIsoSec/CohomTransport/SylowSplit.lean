import GroupIso.GroupIsoSec.CohomTransport.Restrict.Target
import GroupIso.GroupIsoSec.CohomTransport.SylowDefs
import GroupIso.GroupIsoSec.CohomTransport.SylowAlg.OrbitSpec
import GroupIso.GroupIsoSec.CohomTransport.SylowRestrict.Main

/-!
# The split along a Sylow subgroup

`group:restriction-sylow-subgroup` ("Restriction to a Sylow subgroup", in the proof of `group:h1-transport` and
`group:h2-transport`). The split `CohomAlg.sylowSplit` is assembled here from two steps and
the restriction machinery of `CohomTransport/Restrict/`:

* `sylowCosets_exists`: a Sylow `p`-subgroup `S` of `Q`, generators of its stabilizer
  `K = {g ∈ Γ : β_g(S) = S}`, and representatives of the left cosets of `K` in `Γ` (`group:restriction-sylow-subgroup`); proved in `CohomTransport/SylowAlg/` (`CohomAlg3.cosetsAlg`).
* `sylowRestrict_exists`: for an instance whose group stabilizes `S`, the instance restricted from
  `Q` to `S`. Restriction is injective on `H^j` (`group:restriction-average`) and equivariant, so
  the complete answers of the restricted instance are complete answers of the original one
  (`group:restriction-sylow-subgroup`); proved in `CohomTransport/SylowRestrict/`
  (`CohomAlg5.sylowRestrict_exists'`).
* `CohomAlg.sylowSplit`: for each representative `t`, the instance restricted to `K`
  (`restrictTo`) with target `ψ_{t⁻¹}(y)` (`psiC`, `withY`), whose answers describe
  `{k ∈ K : t k ∈ Trans_Γ(x, y)}` (`restrict_withY_spec`), then restricted from `Q` to `S`.
* `CohomAlg.solvesCohom_of_pGroup`: moved here from `CohomTransport/Sylow.lean`, unchanged.
-/

namespace GroupIso.GroupIsoSec.CohomAlg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg GroupIso.CayleyTable

/-- **A Sylow subgroup, its stabilizer and the cosets** (`group:restriction-sylow-subgroup`). In
polynomial time: grow a `p`-subgroup `U` of `Q` from `1`, adjoining an element of order `p`
modulo `U` that normalizes `U` while `p ∣ [Q : U]`, to a Sylow subgroup `S`
(`CohomAlg3.sylowL_spec`); then list the orbit of `S` under `Γ` (acting through `β`) by
breadth-first search with representatives `t_i`, at most `|Q|` Sylow subgroups, and take the
Schreier generators `t_j⁻¹ g_r t_i` of the stabilizer `K = {g ∈ Γ : β_g(S) = S}`
(`CohomAlg3.cosetsAlg_spec`). CFSG-free. -/
theorem sylowCosets_exists : ∃ alg : CohomTransInst → List ℕ × List (List ℕ) × List (List ℕ),
    ComputableInPolyTime alg CohomTransInst.enc
      (encPair (encList encUnary) (encPair encPermLs encPermLs)) ∧
    ∀ I : CohomTransInst, I.Valid →
      (∀ hQ : IsGroupTable I.base.Q, IsSylowList I hQ (alg I).1) ∧
      PermsOK I.base.m (alg I).2.1 ∧ genGroup I.base.m (alg I).2.1 ≤ I.base.Γ ∧
      (∀ t ∈ (alg I).2.2, ∃ τ, PermRep I.base.m t τ ∧ τ ∈ I.base.Γ) ∧
      (∀ g ∈ I.base.Γ, ∃ t ∈ (alg I).2.2, ∃ τ, PermRep I.base.m t τ ∧
        τ⁻¹ * g ∈ genGroup I.base.m (alg I).2.1) ∧
      ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β →
        ∀ g : I.base.Γ, g.1 ∈ genGroup I.base.m (alg I).2.1 → StabList I hQ (alg I).1 (β g) :=
  CohomAlg3.sylowCosets_exists'

/-- **Restriction from `Q` to a Sylow subgroup** (`group:restriction-sylow-subgroup`). For a valid
instance `J` whose group `Γ` maps the Sylow `p`-subgroup `S` of `Q` onto itself, compute in
polynomial time the instance over the table of `S`: the multiplication table of `S`, the
restrictions of `ρ`, of `β_g` and of all listed cochains to `S`, and the same group `Γ` with the
same matrices `α`. Restriction `H^j(Q, B) → H^j(S, B)` is injective for `j = 1, 2` because
`p ∤ [Q : S]` (`group:restriction-average`, `GroupIso.group_restriction_average_one`, `_two`),
and it is `Γ`-equivariant, so it identifies `N/P` with `res(N)/res(P)` and the transporters
agree: every complete answer of the restricted instance is a complete answer of `J`.

Proved in `CohomTransport/SylowRestrict/` (`CohomAlg5.sylowRestrict_exists'`): the table of `S`
(`CohomAlg5.subTable`), the matrices `ρ_k(s)` along straight-line programs of
`Cited.sims71_membership` (`CohomAlg5.rhoL`), and the restricted cochains (`CohomAlg5.resC`). -/
theorem sylowRestrict_exists : ∃ res : CohomTransInst × List ℕ → CohomTransInst,
    ComputableInPolyTime res (encPair CohomTransInst.enc (encList encUnary)) CohomTransInst.enc ∧
    ∀ (J : CohomTransInst) (S : List ℕ), J.Valid →
      (∀ hQ : IsGroupTable J.base.Q, IsSylowList J hQ S) →
      (∀ (hQ : IsGroupTable J.base.Q) ρ α β, J.ActionsOK hQ ρ α β → ∀ g, StabList J hQ S (β g)) →
      (res (J, S)).Valid ∧ (res (J, S)).j = J.j ∧ (res (J, S)).IsPGroup ∧
      ∀ out, (res (J, S)).Spec out → J.Spec out :=
  CohomAlg5.sylowRestrict_exists'

/-! ### The assembly -/

/-- The action data of one listed element of `Γ`. -/
def elemOf (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (t : List ℕ) : EData :=
  (dataOf memb I [t]).headD (edOne (parOf I))

/-- The instance of the coset `t K`, over `Q`: the restriction to `K = ⟨Kgens⟩` with target
`ψ_{t⁻¹}(y)`. -/
def cosetInst (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst)
    (Kgens : List (List ℕ)) (t : List ℕ) : CohomTransInst :=
  withY (restrictTo memb I Kgens) (psiC (parOf I) (edInv (parOf I) (elemOf memb I t)) I.y)

/-- The split, from the two sub-steps. -/
def splitOf (memb : PermGrp × List ℕ → Option SLP)
    (alg : CohomTransInst → List ℕ × List (List ℕ) × List (List ℕ))
    (res : CohomTransInst × List ℕ → CohomTransInst) (I : CohomTransInst) : SplitOut :=
  ((alg I).2.1, (alg I).2.2.map fun t => (t, res (cosetInst memb I (alg I).2.1 t, (alg I).1)))

section Spec

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {I : CohomTransInst}
  (hI : I.Valid)
include hmemb hI

theorem elemOf_rel {t : List ℕ} {τ : Equiv.Perm (Fin I.base.m)} (ht : PermRep I.base.m t τ)
    (hτ : τ ∈ I.base.Γ) {hQ : IsGroupTable I.base.Q}
    {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
    {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
    {β : I.base.Γ →* TableAut hQ} {ch : I.base.Γ → I.Cochain hQ}
    (hA : I.ActionsOK hQ ρ α β) (hch : I.CocycleOK hQ ρ α β ch) :
    ERel I hQ ρ α β ch (elemOf memb I t) ⟨τ, hτ⟩ := by
  obtain ⟨gs, h1, h2⟩ := dataOf_rel hmemb hI (ls := [t]) (fun l hl => by
    rw [List.mem_singleton.1 hl]; exact ⟨τ, ht, hτ⟩) hA hch
  obtain ⟨g, rest, hg, hrest, rfl⟩ := List.forall₂_cons_right_iff.1 h2
  rw [List.forall₂_nil_right_iff] at hrest
  subst hrest
  have he := (List.forall₂_cons.1 h1).1
  have hgτ : g = ⟨τ, hτ⟩ := Subtype.ext (hg.unique ht)
  subst hgτ
  exact he

/-- **The coset instance** (`group:restriction-sylow-subgroup`): valid, of the same degree, and its complete
answers describe `{k ∈ K : τ k ∈ Trans_Γ(x, y)}`. -/
theorem cosetInst_spec {Kgens : List (List ℕ)}
    (hK : ∀ l ∈ Kgens, ∃ σ, PermRep I.base.m l σ ∧ σ ∈ I.base.Γ) {t : List ℕ}
    {τ : Equiv.Perm (Fin I.base.m)} (ht : PermRep I.base.m t τ) (hτ : τ ∈ I.base.Γ) :
    (cosetInst memb I Kgens t).Valid ∧ (cosetInst memb I Kgens t).j = I.j ∧
      ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
        I.CocycleOK hQ ρ α β ch → ∀ out, (cosetInst memb I Kgens t).Spec out →
          TransOutSpec (genGroup I.base.m Kgens)
            {k : Equiv.Perm (Fin I.base.m) | τ * k ∈ I.Trans hQ ρ α β ch} out := by
  have hes := dataOf_ok hmemb hI hK
  have hΓ := restrictTo_Γ hmemb hI hK
  have hspec := restrict_withY_spec hI hes hτ
    (y' := psiC (parOf I) (edInv (parOf I) (elemOf memb I t)) I.y) (psiC_wf hI _)
    (fun hQ ρ α β hA => by
      obtain ⟨ch, hch⟩ := (hI.subquotient ρ α β hA).2.2.2.2.1
      exact psiC_isCocycle hI hA (eRel_inv hI hA hch (elemOf_rel hmemb hI ht hτ hA hch))
        ((hI.subquotient ρ α β hA).1 _ (by simp)))
    (fun hQ ρ α β hA ch hch =>
      decCochain_psiC hI (eRel_inv hI hA hch (elemOf_rel hmemb hI ht hτ hA hch)) _)
  refine ⟨hspec.1, hspec.2.1, fun hQ ρ α β hA ch hch out hout => ?_⟩
  have := (hspec.2.2 hQ ρ α β hA ch hch).2 out hout
  rw [← hΓ]
  exact this

end Spec

end GroupIso.GroupIsoSec.CohomAlg2

/-! ### Polynomial time of the assembly -/

namespace GroupIso.GroupIsoSec.CohomAlg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg GroupIso.CayleyTable

theorem y_polyTime : ComputableInPolyTime (fun I : CohomTransInst => I.y) CohomTransInst.enc
    (encList encFVec) := by
  have h : ComputableInPolyTime (fun t : CohomTransInst.Tuple => t.2.2.2.2.2.2.2.2.2.2.2.2.1)
      encCohomT (encList encFVec) := by polytime
  exact h.comp cohomTuple_polyTime

section PolyTime

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
include hmembPT

theorem elemOf_polyTime : ComputableInPolyTime (fun x : CohomTransInst × List ℕ => elemOf memb x.1 x.2)
    (encPair CohomTransInst.enc encPermL) encEData := by
  have hd := (dataOf_polyTime hmembPT).comp
    (g := fun x : CohomTransInst × List ℕ => (x.1, [x.2])) ((fst _ _).prod (by polytime))
  have hone := edOne_polyTime.comp ((fst _ _).comp (parGen_polyTime.comp
    (fst CohomTransInst.enc encPermL)))
  have h := getOr_polyTime hd (const 0) hone
  convert h using 1
  funext x
  simp only [elemOf, headD_eq_getOr, Function.comp_def]

theorem cosetInst_polyTime : ComputableInPolyTime
    (fun x : CohomTransInst × List (List ℕ) × List ℕ => cosetInst memb x.1 x.2.1 x.2.2)
    (encPair CohomTransInst.enc (encPair encPermLs encPermL)) CohomTransInst.enc := by
  let E := encPair CohomTransInst.enc (encPair encPermLs encPermL)
  have hI : ComputableInPolyTime (fun x : CohomTransInst × List (List ℕ) × List ℕ => x.1) E
      CohomTransInst.enc := fst _ _
  have hpar : ComputableInPolyTime (fun x : CohomTransInst × List (List ℕ) × List ℕ => parOf x.1)
      E encEPar := (fst _ _).comp (parGen_polyTime.comp hI)
  have he := (elemOf_polyTime hmembPT).comp
    (g := fun x : CohomTransInst × List (List ℕ) × List ℕ => (x.1, x.2.2)) (hI.prod (snd _ _).snd')
  have hinv := edInv_polyTime.comp
    (g := fun x : CohomTransInst × List (List ℕ) × List ℕ => (parOf x.1, elemOf memb x.1 x.2.2))
    (hpar.prod he)
  have hpsi := psiC_polyTime.comp
    (g := fun x : CohomTransInst × List (List ℕ) × List ℕ =>
      (parOf x.1, edInv (parOf x.1) (elemOf memb x.1 x.2.2), x.1.y))
    (hpar.prod (hinv.prod (y_polyTime.comp hI)))
  have hres := (restrictTo_polyTime hmembPT).comp
    (g := fun x : CohomTransInst × List (List ℕ) × List ℕ => (x.1, x.2.1)) (hI.prod (snd _ _).fst')
  exact withY_polyTime.comp (g := fun x : CohomTransInst × List (List ℕ) × List ℕ =>
    (restrictTo memb x.1 x.2.1, psiC (parOf x.1) (edInv (parOf x.1) (elemOf memb x.1 x.2.2)) x.1.y))
    (hres.prod hpsi)

theorem splitOf_polyTime {alg : CohomTransInst → List ℕ × List (List ℕ) × List (List ℕ)}
    (halgPT : ComputableInPolyTime alg CohomTransInst.enc
      (encPair (encList encUnary) (encPair encPermLs encPermLs)))
    {res : CohomTransInst × List ℕ → CohomTransInst}
    (hresPT : ComputableInPolyTime res (encPair CohomTransInst.enc (encList encUnary))
      CohomTransInst.enc) :
    ComputableInPolyTime (splitOf memb alg res) CohomTransInst.enc encSplitOut := by
  let E2 := encPair CohomTransInst.enc encPermL
  have halg2 : ComputableInPolyTime (fun q : CohomTransInst × List ℕ => alg q.1) E2
      (encPair (encList encUnary) (encPair encPermLs encPermLs)) := halgPT.comp (fst _ _)
  have hc := (cosetInst_polyTime hmembPT).comp
    (g := fun q : CohomTransInst × List ℕ => (q.1, (alg q.1).2.1, q.2))
    ((fst _ _).prod ((halg2.snd'.fst').prod (snd _ _)))
  have hr := hresPT.comp (g := fun q : CohomTransInst × List ℕ =>
    (cosetInst memb q.1 (alg q.1).2.1 q.2, (alg q.1).1)) (hc.prod halg2.fst')
  have hbody : ComputableInPolyTime (fun q : CohomTransInst × List ℕ =>
      (q.2, res (cosetInst memb q.1 (alg q.1).2.1 q.2, (alg q.1).1))) E2
      (encPair encPermL CohomTransInst.enc) := (snd _ _).prod hr
  have hmap := mapWithInput (f := fun (I : CohomTransInst) (t : List ℕ) =>
    (t, res (cosetInst memb I (alg I).2.1 t, (alg I).1))) halgPT.snd'.snd' hbody
  exact (halgPT.snd'.fst').prod hmap

end PolyTime

end GroupIso.GroupIsoSec.CohomAlg2

/-! ### The split and the reduction to `p`-groups -/

namespace GroupIso.GroupIsoSec.CohomAlg

open Turing.MultiTapeTM GroupIso.CayleyTable GroupIso.GroupIsoSec.CohomAlg2

/-- **The split along a Sylow subgroup** (`group:restriction-sylow-subgroup`). In polynomial time:

1. grow a Sylow `p`-subgroup `S` of `Q`, compute the stabilizer `K = {g ∈ Γ : β_g(S) = S}` and
   representatives `t` of `Γ/K` (`CohomAlg2.sylowCosets_exists`, `group:restriction-sylow-subgroup`);
2. for each `t`, restrict the instance to `K` with the action data of the generators of `K`
   evaluated along straight-line programs (`CohomAlg2.restrictTo`, with `sims71_membership`), and
   move the target to `ψ_{t⁻¹}(y)` (`CohomAlg2.cosetInst`); its answers describe
   `{k ∈ K : t k ∈ Trans_Γ(x, y)}` (`CohomAlg2.cosetInst_spec`, `group:restriction-sylow-subgroup`);
3. restrict each coset instance from `Q` to `S` (`CohomAlg2.sylowRestrict_exists`, by
   `group:restriction-average`).

Proved from `CohomAlg2.sylowCosets_exists` and `CohomAlg2.sylowRestrict_exists`. -/
theorem sylowSplit : ∃ split : CohomTransInst → SplitOut,
    ComputableInPolyTime split CohomTransInst.enc encSplitOut ∧
      ∀ I : CohomTransInst, I.Valid → SplitSpec I (split I) := by
  obtain ⟨memb, hmembPT, hmemb'⟩ := Cited.sims71_membership
  have hmemb : MembOK memb := fun G σ hG hσ => hmemb' G σ hG hσ
  obtain ⟨alg, halgPT, halg⟩ := sylowCosets_exists
  obtain ⟨res, hresPT, hres⟩ := sylowRestrict_exists
  refine ⟨splitOf memb alg res, splitOf_polyTime hmembPT halgPT hresPT, fun I hI => ?_⟩
  obtain ⟨hS, hperms, hle, hreps, hcov, hstab⟩ := halg I hI
  have hK : ∀ l ∈ (alg I).2.1, ∃ σ, PermRep I.base.m l σ ∧ σ ∈ I.base.Γ := fun l hl => by
    obtain ⟨σ, hσ⟩ := hperms l hl
    exact ⟨σ, hσ, hle (mem_genGroup_of_permRep hl hσ)⟩
  -- the coset instances stabilize `S`
  have hstabJ : ∀ t, ∀ (hQ : IsGroupTable (cosetInst memb I (alg I).2.1 t).base.Q) ρ α β,
      (cosetInst memb I (alg I).2.1 t).ActionsOK hQ ρ α β → ∀ g,
        StabList (cosetInst memb I (alg I).2.1 t) hQ (alg I).1 (β g) := by
    intro t hQ ρ α β hA g
    have hes := dataOf_ok hmemb hI hK
    obtain ⟨ρ₀, α₀, β₀, hA₀⟩ := hI.actions
    obtain ⟨ch₀, hch₀⟩ := (hI.subquotient ρ₀ α₀ β₀ hA₀).2.2.2.2.1
    obtain ⟨gs, hgs⟩ := hes hI.base.table ρ₀ α₀ β₀ hA₀ ch₀ hch₀
    have hle' := restrictInst_le hgs
    have hA' := restrict_actionsOK hA₀ hgs
    obtain ⟨-, -, e3⟩ := actionsOK_unique (I := restrictInst I (dataOf memb I (alg I).2.1))
      hI.base.gens hA hA'
    rw [e3]
    have hg : (Subgroup.inclusion hle' g).1 ∈ genGroup I.base.m (alg I).2.1 := by
      have h1 : g.1 ∈ (restrictTo memb I (alg I).2.1).base.Γ := g.2
      exact (SetLike.ext_iff.1 (restrictTo_Γ hmemb hI hK) _).1 h1
    exact hstab hI.base.table ρ₀ α₀ β₀ hA₀ _ hg
  refine ⟨hperms, hle, ?_, fun hQ ρ α β hA ch hch => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨τ, hτ, hτΓ⟩ := hreps t ht
    obtain ⟨hJv, hJj, -⟩ := cosetInst_spec hmemb hI hK hτ hτΓ
    obtain ⟨hv, hj, hp, -⟩ := hres _ _ hJv (fun hQ => hS hQ) (hstabJ t)
    exact ⟨hv, hj.trans hJj, hp⟩
  · intro g hg
    obtain ⟨t, ht, τ, hτ, hg'⟩ := hcov g hg
    exact ⟨_, List.mem_map_of_mem ht, τ, hτ, hg'⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨τ, hτ, hτΓ⟩ := hreps t ht
    obtain ⟨hJv, -, hJs⟩ := cosetInst_spec hmemb hI hK hτ hτΓ
    obtain ⟨-, -, -, hRs⟩ := hres _ _ hJv (fun hQ => hS hQ) (hstabJ t)
    exact ⟨τ, hτ, hτΓ, fun o ho => hJs hQ ρ α β hA ch hch o (hRs o ho)⟩

/-- **Restriction to a Sylow subgroup** (`group:restriction-sylow-subgroup`, in the proof of
`group:h1-transport` and `group:h2-transport`). An algorithm for the instances whose table group
is a `p`-group gives an algorithm for all instances, of the same degree: split along the cosets
of the stabilizer of a Sylow subgroup (`sylowSplit`), solve each coset, and combine the answers
by `transport:union` (`combine`, `transOutSpec_combine`). -/
theorem solvesCohom_of_pGroup (j : ℕ) (h : SolvesCohom j CohomTransInst.IsPGroup) :
    SolvesCohom j fun _ => True := by
  obtain ⟨solver, hsolver, hsolve⟩ := h
  obtain ⟨split, hsplit, hspec⟩ := sylowSplit
  have hlist : ComputableInPolyTime
      (fun I : CohomTransInst => (split I).2.map fun x => (x.1, solver x.2))
      CohomTransInst.enc encCosetAnswers := by
    polytime
  have hall : ComputableInPolyTime
      (fun I : CohomTransInst => combine I.base.m ((split I).2.map fun x => (x.1, solver x.2)))
      CohomTransInst.enc QTMTInst.encOut :=
    combine_polyTime.comp (base_m_polyTime.prod hlist)
  refine ⟨_, hall, ?_⟩
  intro I hI hj _ hQ ρ α β hA ch hch
  obtain ⟨-, hK, hvalid, hsem⟩ := hspec I hI
  obtain ⟨hcov, hpiece⟩ := hsem hQ ρ α β hA ch hch
  refine transOutSpec_combine (trans_cosetClosed hI hQ hA hch) hK _ ?_ ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨t, ht, htΓ, hT⟩ := hpiece y hy
    obtain ⟨hyv, hyj, hyp⟩ := hvalid y hy
    exact ⟨t, ht, htΓ, hT _ (hsolve y.2 hyv (hyj.trans hj) hyp)⟩
  · intro g hg
    obtain ⟨y, hy, t, ht, htg⟩ := hcov g hg
    exact ⟨_, List.mem_map_of_mem hy, t, ht, htg⟩

end GroupIso.GroupIsoSec.CohomAlg
