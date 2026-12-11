import GroupIso.GroupIsoSec.ModuleTransport.LiftOne
import GroupIso.GroupIsoSec.ModuleTransport.LiftCohInst

/-!
# The liftable triples on the coset of the diagonal-compatible triples

`group:lifting-the-triples`, in the proof of `group:module-transport`: "the liftable triples form exactly
`h₀ Trans_Δ([z], h₀⁻¹ [z'])`. Compute this transporter by Theorem `group:h1-transport` on
`X = U ⊗ V^*`".

`ModAlg2.liftableTriples_step` is reduced here to the transporter on the coset (the algorithmic
sub-step `liftTransport_step`, `group:h1-transport` on `Hom(V, U)`) and the composition with the
witness `h₀` (`liftOut_spec`), which uses that a liftable triple is compatible on both layers
(`liftable_subset_diag`).
-/

namespace GroupIso.GroupIsoSec.ModAlg3

open GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.ModAlg2 Matrix Turing.MultiTapeTM
  ComputableInPolyTime GroupIso.CayleyTable

/-! ### Liftable triples are compatible on both layers -/

/-- **A liftable triple is compatible on both layers** (`group:lifting-the-triples`): the diagonal blocks of
a compatible lift intertwine the actions on the socles and on the quotients. -/
theorem liftable_subset_diag {I : ModuleCompatInst} {d : SocleOut × SocleOut} (hL : LayerOK I d)
    {hQ : IsGroupTable I.base.Q}
    {θ θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)}
    {β : I.base.Γ →* TableAut hQ}
    (hθ : I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ)
    (hθ' : I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ')
    {x : Triple I d} (hx : x ∈ Liftable I d hQ θ θ' β) : x ∈ DiagCompat I d hQ θ θ' β := by
  have := Fact.mk hL.valid.base.prime
  let := hQ.group
  obtain ⟨S, S'⟩ := hL.socle hQ θ θ' hθ hθ'
  have hP : IsUnit (srcP I d) := S.2.1
  have hP' : IsUnit (tgtP I d) := S'.2.1
  have hs : d.1.s ≤ I.a := S.2.2.1
  have hcol : colSpan d.1.s (srcP I d) = socle θ := S.2.2.2.1
  have hcol' : colSpan d.1.s (tgtP I d) = socle θ' := by rw [hL.eq]; exact S'.2.2.2.1
  obtain ⟨hg, t, -, hc⟩ := hx
  refine ⟨hg, fun q => ?_⟩
  set B := blockMat d.1.s x.1.val t x.2.1.val
  have hB : B * ((srcP I d)⁻¹ * θ q * srcP I d) =
      ((tgtP I d)⁻¹ * θ' (β ⟨x.2.2, hg⟩ q) * tgtP I d) * B :=
    (conj_comm_iff hP hP').1 (hc q)
  have hX : LowerZero d.1.s ((srcP I d)⁻¹ * θ q * srcP I d) := fun i j hi hj =>
    lower_zero hP (hcol ▸ socle_invariant θ) q i j hi hj
  have hY : LowerZero d.1.s ((tgtP I d)⁻¹ * θ' (β ⟨x.2.2, hg⟩ q) * tgtP I d) := fun i j hi hj =>
    lower_zero hP' (hcol' ▸ socle_invariant θ') _ i j hi hj
  have hBz : LowerZero d.1.s B := blockMat_lowerZero _ _ _
  constructor
  · have h := congrArg (upperLeft d.1.s) hB
    rw [upperLeft_mul hs hX, upperLeft_mul hs hBz, blockMat_upperLeft hs] at h
    exact h
  · have h := congrArg (lowerRight d.1.s) hB
    rw [lowerRight_mul hBz, lowerRight_mul hY, blockMat_lowerRight] at h
    exact h

/-! ### Products of listed triples -/

/-- The product of listed triples. -/
def tripleMul (p a s m : ℕ) (e f : TripleL) : TripleL :=
  (matMulF p s e.1 f.1, matMulF p (a - s) e.2.1 f.2.1, CohomAlg.permMul m e.2.2 f.2.2)

theorem tripleRep_mul {I : ModuleCompatInst} {d : SocleOut × SocleOut} [Fact I.base.p.Prime]
    {e f : TripleL} {x y : Triple I d} (he : TripleRep I d e x) (hf : TripleRep I d f y) :
    TripleRep I d (tripleMul I.base.p I.a d.1.s I.base.m e f) (x * y) :=
  ⟨by rw [tripleMul, matMulF_dec, he.1, hf.1]; rfl,
    by rw [tripleMul, matMulF_dec, he.2.1, hf.2.1]; rfl,
    CohomAlg.permRep_permMul he.2.2 hf.2.2⟩

theorem tripleMul_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ) × TripleL × TripleL =>
      tripleMul x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair encTripleL encTripleL)) encTripleL := by
  unfold tripleMul CohomAlg.permMul
  polytime

/-! ### The transporter on the coset -/

/-- **The liftable triples on the coset** (`group:lifting-the-triples`). Let `h₀` be a triple compatible on
both layers and let `ks` generate `Δ = {h : h₀ h compatible on both layers}`. The coset
`{k ∈ Δ : h₀ k liftable} = Trans_Δ([z], h₀⁻¹ [z'])` is computable in time
`p^{O(a)} · poly(InSize)`.

Proof: `ModAlg4.liftTransport_exists` (`LiftCohInst.lean`). The `group:cohomology-problem`
instance `liftInst` with `j = 1` on `X = Hom(V, U) = U ⊗ V^*` (shape
`[[⟨0, false, 0⟩, ⟨1, true, 0⟩]]`, arguments `U` and `V`): the group `Δ` acting through `(u, v)`
on the arguments and through `β_g` on `Q`, as a permutation group on `F_p^s ⊔ F_p^{a - s} ⊔ Ω`
(`tripHom`); `N = Z^1(Q, X)` (a kernel basis), `P = 0`, translations `0`, points `[z]` and
`h₀⁻¹ [z']` (with `θ` on all of `Q` by `thetaAt`); `group:h1-transport` (`group_h1_transport`);
and the decoding of the answer into listed triples (`decTrip_spec`). The validity of the
instance (`ModAlg4.liftInst_valid`) and the identification of its transporter with the liftable
triples (`ModAlg4.liftInst_sem`, `liftable_triples_transport` in coordinates) are proved in
`LiftCohValid.lean` and `LiftCohSem.lean`. -/
theorem liftTransport_step : ∃ lt : (ModuleCompatInst × (SocleOut × SocleOut)) ×
      (TripleL × List TripleL) → TripleOut,
    ComputableInPolyTime lt (encPair (encPair ModuleCompatInst.enc SocleOut.encPair')
      (encPair encTripleL (encList encTripleL))) encTripleOut ∧
    ∀ I d w ks (wT : Triple I d) (kTs : List (Triple I d)), LayerOK I d → TripleRep I d w wT →
      List.Forall₂ (TripleRep I d) ks kTs →
      ∀ (hQ : IsGroupTable I.base.Q) θ θ' β,
        I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
        I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
        I.base.BetaOK hQ β → wT ∈ tripleGroup I d → wT ∈ DiagCompat I d hQ θ θ' β →
        (∀ k ∈ kTs, k ∈ tripleGroup I d) →
        (∀ h, h ∈ Subgroup.closure {k | k ∈ kTs} ↔
          h ∈ tripleGroup I d ∧ wT * h ∈ DiagCompat I d hQ θ θ' β) →
          CosetOutSpec (TripleRep I d) (Subgroup.closure {k | k ∈ kTs})
            {k | wT * k ∈ Liftable I d hQ θ θ' β} (lt ((I, d), (w, ks))) :=
  ModAlg4.liftTransport_exists

/-! ### The composition with the witness -/

section Compose

variable (lt : (ModuleCompatInst × (SocleOut × SocleOut)) × (TripleL × List TripleL) → TripleOut)

/-- The liftable triples: the transporter on the coset, composed with the witness `h₀`. -/
def liftOut (x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleOut) : TripleOut :=
  x.2.elim none fun ws => (lt (x.1, ws)).elim none fun r =>
    some (tripleMul x.1.1.base.p x.1.1.a x.1.2.1.s x.1.1.base.m ws.1 r.1, r.2)

variable {lt}

/-- **Correctness of the composition** (`group:lifting-the-triples`). -/
theorem liftOut_spec
    (hlt : ∀ I d w ks (wT : Triple I d) (kTs : List (Triple I d)), LayerOK I d →
      TripleRep I d w wT → List.Forall₂ (TripleRep I d) ks kTs →
      ∀ (hQ : IsGroupTable I.base.Q) θ θ' β,
        I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
        I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
        I.base.BetaOK hQ β → wT ∈ tripleGroup I d → wT ∈ DiagCompat I d hQ θ θ' β →
        (∀ k ∈ kTs, k ∈ tripleGroup I d) →
        (∀ h, h ∈ Subgroup.closure {k | k ∈ kTs} ↔
          h ∈ tripleGroup I d ∧ wT * h ∈ DiagCompat I d hQ θ θ' β) →
          CosetOutSpec (TripleRep I d) (Subgroup.closure {k | k ∈ kTs})
            {k | wT * k ∈ Liftable I d hQ θ θ' β} (lt ((I, d), (w, ks))))
    (I : ModuleCompatInst) (d : SocleOut × SocleOut) (o : TripleOut) (hL : LayerOK I d)
    (hQ : IsGroupTable I.base.Q) θ θ' β
    (hθ : I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ)
    (hθ' : I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ')
    (hβ : I.base.BetaOK hQ β)
    (ho : CosetOutSpec (TripleRep I d) (tripleGroup I d) (DiagCompat I d hQ θ θ' β) o) :
    CosetOutSpec (TripleRep I d) (tripleGroup I d) (Liftable I d hQ θ θ' β)
      (liftOut lt ((I, d), o)) := by
  have := Fact.mk hL.valid.base.prime
  have hsub := fun {x} (hx : x ∈ Liftable I d hQ θ θ' β) => liftable_subset_diag hL hθ hθ' hx
  cases o with
  | none => exact fun h hG hl => ho h hG (hsub hl)
  | some ws =>
    obtain ⟨w, ks⟩ := ws
    obtain ⟨wT, hw, hwG, hwD, kTs, hks, hkG, hcl⟩ := ho
    have hle : Subgroup.closure {k | k ∈ kTs} ≤ tripleGroup I d := (Subgroup.closure_le _).2 hkG
    have hspec := hlt I d w ks wT kTs hL hw hks hQ θ θ' β hθ hθ' hβ hwG hwD hkG hcl
    show CosetOutSpec _ _ _ ((lt ((I, d), (w, ks))).elim none fun r =>
      some (tripleMul I.base.p I.a d.1.s I.base.m w r.1, r.2))
    cases hr : lt ((I, d), (w, ks)) with
    | none =>
      rw [hr] at hspec
      intro h hG hl
      have hk : wT⁻¹ * h ∈ Subgroup.closure {k | k ∈ kTs} :=
        (hcl _).2 ⟨(tripleGroup I d).mul_mem ((tripleGroup I d).inv_mem hwG) hG,
          by rw [mul_inv_cancel_left]; exact hsub hl⟩
      exact hspec _ hk (by rw [Set.mem_ofPred_eq, mul_inv_cancel_left]; exact hl)
    | some r =>
      rw [hr] at hspec
      obtain ⟨w₁, gs⟩ := r
      obtain ⟨k₁, hk₁, hk₁G, hk₁L, gs', hgs, hgsG, hgcl⟩ := hspec
      refine ⟨wT * k₁, tripleRep_mul hw hk₁, (tripleGroup I d).mul_mem hwG (hle hk₁G), hk₁L,
        gs', hgs, fun g hg => hle (hgsG g hg), fun h => ?_⟩
      rw [hgcl h]
      constructor
      · rintro ⟨hh, hl⟩
        exact ⟨hle hh, by rw [mul_assoc]; exact hl⟩
      · rintro ⟨hG, hl⟩
        rw [mul_assoc] at hl
        have hkh : k₁ * h ∈ Subgroup.closure {k | k ∈ kTs} :=
          (hcl _).2 ⟨(tripleGroup I d).mul_mem (hle hk₁G) hG, hsub hl⟩
        have : h = k₁⁻¹ * (k₁ * h) := by rw [inv_mul_cancel_left]
        exact ⟨this ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ hk₁G) hkh, hl⟩

theorem liftOut_polyTime
    (hltP : ComputableInPolyTime lt (encPair (encPair ModuleCompatInst.enc SocleOut.encPair')
      (encPair encTripleL (encList encTripleL))) encTripleOut) :
    ComputableInPolyTime (liftOut lt) encTripleIn encTripleOut := by
  let E := encPair encTripleIn (encPair encTripleL (encList encTripleL))
  have hx1 : ComputableInPolyTime (fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) ×
      TripleOut) × (TripleL × List TripleL) => p.1.1) E
      (encPair ModuleCompatInst.enc SocleOut.encPair') :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hI : ComputableInPolyTime (fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) ×
      TripleOut) × (TripleL × List TripleL) => p.1.1.1) E ModuleCompatInst.enc :=
    (ComputableInPolyTime.fst _ _).comp hx1
  have hd1 : ComputableInPolyTime (fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) ×
      TripleOut) × (TripleL × List TripleL) => p.1.1.2.1) E SocleOut.enc :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hx1)
  have hpar : ComputableInPolyTime (fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) ×
      TripleOut) × (TripleL × List TripleL) =>
      (p.1.1.1.base.p, p.1.1.1.a, p.1.1.2.1.s, p.1.1.1.base.m)) E
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) :=
    (mc_p_polyTime.comp hI).prod ((mc_a_polyTime.comp hI).prod ((so_s_polyTime.comp hd1).prod
      (mc_m_polyTime.comp hI)))
  have hws : ComputableInPolyTime (fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) ×
      TripleOut) × (TripleL × List TripleL) => p.2) E (encPair encTripleL (encList encTripleL)) :=
    ComputableInPolyTime.snd _ _
  have hlt' : ComputableInPolyTime (fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) ×
      TripleOut) × (TripleL × List TripleL) => lt (p.1.1, p.2)) E encTripleOut :=
    hltP.comp (hx1.prod hws)
  have hbody2 : ComputableInPolyTime (fun q : (((ModuleCompatInst × (SocleOut × SocleOut)) ×
      TripleOut) × (TripleL × List TripleL)) × (TripleL × List TripleL) =>
      some (tripleMul q.1.1.1.1.base.p q.1.1.1.1.a q.1.1.1.2.1.s q.1.1.1.1.base.m q.1.2.1 q.2.1,
        q.2.2)) (encPair E (encPair encTripleL (encList encTripleL))) encTripleOut := by
    let E' := encPair E (encPair encTripleL (encList encTripleL))
    have hf : ComputableInPolyTime (fun q : (((ModuleCompatInst × (SocleOut × SocleOut)) ×
        TripleOut) × (TripleL × List TripleL)) × (TripleL × List TripleL) => q.1) E' E :=
      ComputableInPolyTime.fst _ _
    have hs : ComputableInPolyTime (fun q : (((ModuleCompatInst × (SocleOut × SocleOut)) ×
        TripleOut) × (TripleL × List TripleL)) × (TripleL × List TripleL) => q.2) E'
        (encPair encTripleL (encList encTripleL)) := ComputableInPolyTime.snd _ _
    have h1 := tripleMul_polyTime.comp (g := fun q : (((ModuleCompatInst × (SocleOut × SocleOut)) ×
      TripleOut) × (TripleL × List TripleL)) × (TripleL × List TripleL) =>
        ((q.1.1.1.1.base.p, q.1.1.1.1.a, q.1.1.1.2.1.s, q.1.1.1.1.base.m), q.1.2.1, q.2.1))
      ((hpar.comp hf).prod (((ComputableInPolyTime.fst _ _).comp (hws.comp hf)).prod
          ((ComputableInPolyTime.fst _ _).comp hs)))
    exact (ComputableInPolyTime.optionSome _).comp (h1.prod
      ((ComputableInPolyTime.snd _ _).comp hs))
  have hbody := optionElimWithInput (encB := encPair encTripleL (encList encTripleL))
    (encC := encTripleOut)
    (value := fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) × TripleOut) ×
      (TripleL × List TripleL) => lt (p.1.1, p.2))
    (fallback := fun _ => none)
    (body := fun p r => some (tripleMul p.1.1.1.base.p p.1.1.1.a p.1.1.2.1.s p.1.1.1.base.m p.2.1
      r.1, r.2)) hlt' (ComputableInPolyTime.const _) hbody2
  exact optionElimWithInput (encB := encPair encTripleL (encList encTripleL))
    (encC := encTripleOut)
    (value := fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleOut => x.2)
    (fallback := fun _ => none)
    (body := fun x ws => (lt (x.1, ws)).elim none fun r =>
      some (tripleMul x.1.1.base.p x.1.1.a x.1.2.1.s x.1.1.base.m ws.1 r.1, r.2))
    (by polytime) (ComputableInPolyTime.const _) hbody

end Compose

/-- **The liftable triples** (`group:lifting-the-triples`): the statement of
`ModAlg2.liftableTriples_step`, from the transporter on the coset (`liftTransport_step`) and the
composition with the witness (`liftOut_spec`). -/
theorem liftableTriples_exists : ∃ lift : (ModuleCompatInst × (SocleOut × SocleOut)) ×
      TripleOut → TripleOut,
    ComputableInPolyTime lift encTripleIn encTripleOut ∧
    ∀ I d o, LayerOK I d →
      ∀ (hQ : IsGroupTable I.base.Q) θ θ' β,
        I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
        I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
        I.base.BetaOK hQ β →
          CosetOutSpec (TripleRep I d) (tripleGroup I d) (DiagCompat I d hQ θ θ' β) o →
            CosetOutSpec (TripleRep I d) (tripleGroup I d) (Liftable I d hQ θ θ' β)
              (lift ((I, d), o)) := by
  obtain ⟨lt, hltP, hlt⟩ := liftTransport_step
  exact ⟨liftOut lt, liftOut_polyTime hltP, fun I d o hL hQ θ θ' β hθ hθ' hβ ho =>
    liftOut_spec hlt I d o hL hQ θ θ' β hθ hθ' hβ ho⟩

end GroupIso.GroupIsoSec.ModAlg3
