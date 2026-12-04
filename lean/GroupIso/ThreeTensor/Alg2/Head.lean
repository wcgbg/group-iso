import GroupIso.ThreeTensor.Alg2.DimZero

/-!
# The head of the local step: removing the translations of the action kernel

`thm:deg3` ("Removing the translations of the action kernel"), the step `deg3_head` of
the local step of `thm:deg3`. On a local call `J` with current space `Q = N/P`:

* `E = c(R₀) ≤ Q` (`Esp`: its preimage `P + span ĉ(R₀)` in `Z`), the translations of the action
  kernel. Since `R₀` acts trivially, `ĉ` is additive on `R₀` modulo `P`, so `E` is spanned modulo
  `P` by the translations of the listed generators of `R₀` (`spanVecs_headE`), computed along
  straight-line programs (`headE`).
* If `Q̄ = Q/E = 0` (`HeadFull`, decided by `headFull`), `transport:translation-kernel` gives the
  complete transporter (`head_full_alg`, `HeadFull.lean`).
* Otherwise the radical `𝔯` of the enveloping algebra of `D` on `Q̄` gives `N_U`, the preimage of
  `𝔯Q̄` (`head_radical`, `HeadRadical.lean`).

`headAlg` combines them; `deg3_head_alg` (`HeadMain.lean`) is the statement of
`GroupIso.ThreeTensor.Alg.deg3_head`.
-/

namespace GroupIso.ThreeTensor.Alg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2 Matrix
open GroupIso.ThreeTensor.Alg (LocInst HeadOK HeadOut HeadSpec encHeadOut)

/-! ### The translations of the action kernel -/

/-- The preimage `P + span ĉ(R₀)` in `Z` of `E = c(R₀) ≤ Q`, for a translation lift `ĉ`. -/
def Esp (J : LocInst) (ch : J.base.H → Fin J.base.D → ZMod J.p) :
    Submodule (ZMod J.p) (Fin J.base.D → ZMod J.p) :=
  J.base.Psp (decFp J.p) ⊔
    Submodule.span (ZMod J.p) {v | ∃ r : J.base.H, r.1 ∈ J.R0 ∧ ch r = v}

/-- `Q̄ = Q/E = 0`: the numerator `N` lies in `P + c(R₀)`, for every translation lift. -/
def HeadFull (J : LocInst) : Prop :=
  ∀ ρ, J.base.RepOK (decFp J.p) ρ → ∀ ch, J.base.CocycleOK (decFp J.p) ρ ch →
    J.base.Nsp (decFp J.p) ≤ Esp J ch

/-- Spanning vectors of `P + c(R₀)`: those of `P` and the translations of the generators of
`R₀`. -/
def headE (memb : PermGrp × List ℕ → Option SLP) (J : LocInst) : List FVec :=
  J.base.P ++ J.kerGens.map fun r => (adataOf memb J.base r).2

/-- The test `Q/E = 0`: every listed vector of `N` lies in the span of `headE`. -/
def headFull (memb : PermGrp × List ℕ → Option SLP) (J : LocInst) : Bool :=
  J.base.N.all fun v => FpLA.memSpan J.p J.base.x.length (headE memb J) v

section Spec

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {J : LocInst}
  (hJ : J.Valid)
  {ρ : (i : ℕ) → J.base.H →* Matrix (Fin (J.base.d i)) (Fin (J.base.d i)) (ZMod J.p)}
  (hρ : J.base.RepOK (decFp J.p) ρ) {ch : J.base.H → Fin J.base.D → ZMod J.p}
  (hch : J.base.CocycleOK (decFp J.p) ρ ch)

include hJ hρ in
/-- The elements of `R₀` act trivially. -/
theorem L_R0 (r : J.base.H) (hr : r.1 ∈ J.R0) : J.base.L ρ r = 1 :=
  hJ.ker_trivial ρ hρ r hr

include hmemb hJ hρ hch in
/-- **`P + c(R₀)` is spanned by `P` and the translations of the generators of `R₀`.** -/
theorem spanVecs_headE :
    spanVecs (decFp J.p) J.base.D (headE memb J) = Esp J ch := by
  have hI := hJ.base
  have : Fact J.p.Prime := ⟨hI.1⟩
  set S := spanVecs (decFp J.p) J.base.D (headE memb J)
  have hPS : J.base.Psp (decFp J.p) ≤ S :=
    Submodule.span_mono fun v ⟨w, hw, hv⟩ => ⟨w, List.mem_append_left _ hw, hv⟩
  have hR0H : ∀ σ ∈ J.R0, σ ∈ J.base.H := fun σ hσ => hJ.hd_le (hJ.ker_le hσ)
  -- the translation of a listed generator of `R₀`
  have hgen : ∀ l ∈ J.kerGens, ∀ σ (hσ : PermRep J.base.m l σ) (hσH : σ ∈ J.base.H),
      ch ⟨σ, hσH⟩ - decVec (decFp J.p) J.base.D (adataOf memb J.base l).2 ∈
        J.base.Psp (decFp J.p) := by
    intro l hl σ hσ hσH
    have hA := adataOf_rel hI hρ hch hmemb hσ hσH
    have := neg_mem hA.2
    rwa [neg_sub] at this
  have hgenS : ∀ l ∈ J.kerGens, decVec (decFp J.p) J.base.D (adataOf memb J.base l).2 ∈ S :=
    fun l hl => Submodule.subset_span ⟨_, List.mem_append_right _ (List.mem_map_of_mem hl), rfl⟩
  apply le_antisymm
  · -- `⊆`
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    rcases List.mem_append.1 hw with hw | hw
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨w, hw, rfl⟩)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw
      obtain ⟨σ, hσ⟩ := hJ.perms.1 l hl
      have hσR : σ ∈ J.R0 := mem_genGroup_of_permRep hl hσ
      have e : decVec (decFp J.p) J.base.D (adataOf memb J.base l).2 =
          (decVec (decFp J.p) J.base.D (adataOf memb J.base l).2 - ch ⟨σ, hR0H σ hσR⟩) +
            ch ⟨σ, hR0H σ hσR⟩ := by abel
      rw [e]
      refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right
        (Submodule.subset_span ⟨⟨σ, hR0H σ hσR⟩, hσR, rfl⟩))
      have := neg_mem (hgen l hl σ hσ (hR0H σ hσR))
      rwa [neg_sub] at this
  · -- `⊇`
    refine sup_le hPS (Submodule.span_le.2 ?_)
    rintro _ ⟨r, hr, rfl⟩
    suffices key : ∀ σ (hσ : σ ∈ J.R0), ch ⟨σ, hR0H σ hσ⟩ ∈ S from key r.1 hr
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem σ hσ =>
      obtain ⟨l, hl, hσl⟩ := hσ
      have e : ch ⟨σ, hR0H σ (mem_genGroup_of_permRep hl hσl)⟩ =
          (ch ⟨σ, hR0H σ (mem_genGroup_of_permRep hl hσl)⟩ -
            decVec (decFp J.p) J.base.D (adataOf memb J.base l).2) +
            decVec (decFp J.p) J.base.D (adataOf memb J.base l).2 := by abel
      rw [e]
      exact add_mem (hPS (hgen l hl σ hσl _)) (hgenS l hl)
    | one => exact hPS (ch_one_mem hI hch)
    | mul σ τ hσ hτ ihσ ihτ =>
      have hc := hch.2.1 ⟨σ, hR0H σ hσ⟩ ⟨τ, hR0H τ hτ⟩
      rw [L_R0 hJ hρ ⟨σ, hR0H σ hσ⟩ hσ, one_mulVec] at hc
      have e : ch ⟨σ * τ, hR0H _ (Subgroup.mul_mem _ hσ hτ)⟩ =
          (ch (⟨σ, hR0H σ hσ⟩ * ⟨τ, hR0H τ hτ⟩) - (ch ⟨σ, hR0H σ hσ⟩ + ch ⟨τ, hR0H τ hτ⟩)) +
            ch ⟨σ, hR0H σ hσ⟩ + ch ⟨τ, hR0H τ hτ⟩ := by
        rw [show (⟨σ * τ, hR0H _ (Subgroup.mul_mem _ hσ hτ)⟩ : J.base.H) =
          ⟨σ, hR0H σ hσ⟩ * ⟨τ, hR0H τ hτ⟩ from rfl]
        abel
      rw [e]
      exact add_mem (add_mem (hPS hc) ihσ) ihτ
    | inv σ hσ ih =>
      have hc := ch_inv_mem hI hch ⟨σ, hR0H σ hσ⟩
      rw [L_R0 hJ hρ (⟨σ, hR0H σ hσ⟩ : J.base.H)⁻¹ (Subgroup.inv_mem J.R0 hσ), one_mulVec] at hc
      have e : ch ⟨σ⁻¹, hR0H _ (Subgroup.inv_mem _ hσ)⟩ =
          (ch (⟨σ, hR0H σ hσ⟩ : J.base.H)⁻¹ + ch ⟨σ, hR0H σ hσ⟩) - ch ⟨σ, hR0H σ hσ⟩ := by
        rw [add_sub_cancel_right]; rfl
      rw [e]
      exact sub_mem (hPS hc) ih

include hmemb hJ hρ hch in
/-- **The test `Q/E = 0` is correct.** -/
theorem headFull_iff : headFull memb J = true ↔ J.base.Nsp (decFp J.p) ≤ Esp J ch := by
  have : Fact J.p.Prime := ⟨hJ.base.1⟩
  rw [← spanVecs_headE hmemb hJ hρ hch, headFull, List.all_eq_true]
  constructor
  · intro h
    refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    have := (FpLA.memSpan_iff _ _ _).1 (h v hv)
    rwa [aparOf_D hJ.base] at this
  · intro h v hv
    rw [FpLA.memSpan_iff, aparOf_D hJ.base]
    exact h (Submodule.subset_span ⟨v, hv, rfl⟩)

end Spec

/-! ### Polynomial time of the test -/

theorem locKer_polyTime : ComputableInPolyTime (fun J : LocInst => J.kerGens) LocInst.enc
    encPermLs := Alg.locKerGens_polyTime

theorem headE_polyTime {memb : PermGrp × List ℕ → Option SLP}
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (headE memb) LocInst.enc (encList encFVec) := by
  have hb := Alg.locBase_polyTime
  have hP : ComputableInPolyTime (fun J : LocInst => J.base.P) LocInst.enc (encList encFVec) := by
    have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.1) encQT
        (encList encFVec) := by polytime
    exact (h.comp qtup_polyTime).comp hb
  have hd := adataOf_polyTime hmembPT
  have hmap : ComputableInPolyTime (fun J : LocInst =>
      J.kerGens.map fun r => (adataOf memb J.base r).2) LocInst.enc (encList encFVec) :=
    mapWithInput (f := fun (J : LocInst) (r : List ℕ) => (adataOf memb J.base r).2)
      locKer_polyTime ((snd _ _).comp (hd.comp (g := fun q : LocInst × List ℕ => (q.1.base, q.2))
        ((hb.comp (fst _ _)).prod (snd _ _))))
  unfold headE
  exact listAppend' hP hmap

theorem headFull_polyTime {memb : PermGrp × List ℕ → Option SLP}
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (headFull memb) LocInst.enc encBool := by
  have hb := Alg.locBase_polyTime
  have hE := headE_polyTime hmembPT
  have hp : ComputableInPolyTime (fun J : LocInst => J.p) LocInst.enc encUnary :=
    qp_polyTime.comp hb
  have hD : ComputableInPolyTime (fun J : LocInst => J.base.x.length) LocInst.enc encUnary := by
    have hx := qx_polyTime.comp hb
    polytime
  have hN : ComputableInPolyTime (fun J : LocInst => J.base.N) LocInst.enc (encList encFVec) := by
    have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.1) encQT
        (encList encFVec) := by polytime
    exact (h.comp qtup_polyTime).comp hb
  have hm := FpLA.memSpan_polyTime
  unfold headFull
  exact allWithInput hN (hm.comp (g := fun q : LocInst × FVec =>
    (q.1.p, q.1.base.x.length, headE memb q.1, q.2))
    ((hp.comp (fst _ _)).prod ((hD.comp (fst _ _)).prod ((hE.comp (fst _ _)).prod (snd _ _)))))

/-! ### The head -/

/-- The head computation, from the test and the two cases. -/
def headAlg (memb : PermGrp × List ℕ → Option SLP) (full : LocInst → TransOut)
    (rad : LocInst → List FVec) (J : LocInst) : HeadOut :=
  if headFull memb J then Sum.inl (full J) else Sum.inr (rad J)

end GroupIso.ThreeTensor.Alg2
