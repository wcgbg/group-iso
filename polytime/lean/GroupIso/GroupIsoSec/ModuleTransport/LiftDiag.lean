import GroupIso.GroupIsoSec.ModuleTransport.LiftTransport
import GroupIso.GroupIsoSec.ModuleTransport.SocleAllowed

/-!
# The triples compatible on both layers

`group:matching-socle-its-quotient`, in the proof of `group:module-transport`: "For a nonempty answer, match `U` to
`U'` by the direct-sum procedure with allowed group `K_V` acting on `Q` through its projection to
`Γ`, twisting the target by `g₀`. Composing with `(v₀, g₀)` gives the coset `h₀ Δ` of all triples
`(u, v, g)` compatible on both layers."

`ModAlg2.diagTriples_step` is reduced here to the matching of the socles with the allowed group
`K_V` (the algorithmic sub-step `socleAllowed_step`) and the composition with `(v₀, g₀)`
(`diagOut_spec`): a triple `(u, x)` is compatible on both layers exactly when
`(u, w₀⁻¹ x) ∈ GL(s) × K_V` matches the socles over `g₀` (`diag_iff`).

`socleAllowed_step` is proved in `SocleAllowed.lean` (`ModAlg4.socleAllowed_exists`), where the
sets `allowedGroup` and `SocleAllowed` of its statement are defined.
-/

namespace GroupIso.GroupIsoSec.ModAlg3

open GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.ModAlg2 Matrix Turing.MultiTapeTM
  ComputableInPolyTime GroupIso.CayleyTable

/-- **Matching the socles with an allowed group** (`group:matching-socle-its-quotient`). For a coset
`(v₀, g₀) K_V` of the quotient instance, given by listed pairs, the coset of the triples
`(u, k)`, `k ∈ K_V`, with `u θ_U(q) = θ'_U(β_{g₀ k₂} q) u` is computable in time
`p^{O(a)} · poly(InSize)`.

Proof: `ModAlg4.socleAllowed_exists` (`SocleAllowed.lean`). The actions on the socles in the
adapted bases are the upper left blocks of `P⁻¹ θ(q) P` (`subRep`), and they are sums of simple
modules (`socle_subRep`); the group `K_V` is a permutation group on `F_p^{a - s} ⊔ Ω`
(`pairPerm`, faithful by `pairHom_injective`), with `β` through the projection to `Γ`
(`betaK`); the semisimple comparison (`semisimple_step`) of `θ_U` with the twist
`q ↦ θ'_U(β_{g₀} q)` for this group (`allowedInst`); and the decoding of the permutations of
`F_p^{a - s} ⊔ Ω` into pairs `(v, g)` (`decPairP`: the columns of `v` are the images of the unit
vectors). -/
theorem socleAllowed_step : ∃ sa : (ModuleCompatInst × (SocleOut × SocleOut)) ×
      ((FMat × List ℕ) × List (FMat × List ℕ)) → TripleOut,
    ComputableInPolyTime sa (encPair (encPair ModuleCompatInst.enc SocleOut.encPair')
      (encPair (encPair encFMat encPermL) (encList (encPair encFMat encPermL)))) encTripleOut ∧
    ∀ I d w gs (w₀ : (quotInst I d).X) (ks : List (quotInst I d).X), LayerOK I d →
      (quotInst I d).Rep w w₀ → List.Forall₂ (quotInst I d).Rep gs ks → w₀.2 ∈ I.base.Γ →
      (∀ k ∈ ks, k.2 ∈ I.base.Γ) →
      ∀ (hQ : IsGroupTable I.base.Q) θ θ' β,
        I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
        I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
        I.base.BetaOK hQ β →
          CosetOutSpec (TripleRep I d) (allowedGroup I d ks) (SocleAllowed I d hQ θ θ' β w₀.2)
            (sa ((I, d), (w, gs))) :=
  ModAlg4.socleAllowed_exists

/-! ### The composition with `(v₀, g₀)` -/

section Compose

variable (sa : (ModuleCompatInst × (SocleOut × SocleOut)) ×
  ((FMat × List ℕ) × List (FMat × List ℕ)) → TripleOut)

/-- The triples compatible on both layers: the socle matching with the allowed group, composed
with `(1, v₀, g₀)`. -/
def diagOut (x : (ModuleCompatInst × (SocleOut × SocleOut)) × ModuleCompatInst.Out) : TripleOut :=
  x.2.elim none fun ws => (sa (x.1, ws)).elim none fun o =>
    some (tripleMul x.1.1.base.p x.1.1.a x.1.2.1.s x.1.1.base.m (idMatL x.1.2.1.s, ws.1.1, ws.1.2)
      o.1, o.2)

variable {sa}

theorem diagOut_polyTime
    (hsaP : ComputableInPolyTime sa (encPair (encPair ModuleCompatInst.enc SocleOut.encPair')
      (encPair (encPair encFMat encPermL) (encList (encPair encFMat encPermL)))) encTripleOut) :
    ComputableInPolyTime (diagOut sa) encLayerIn encTripleOut := by
  let W := encPair (encPair encFMat encPermL) (encList (encPair encFMat encPermL))
  let E := encPair encLayerIn W
  have hx1 : ComputableInPolyTime (fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) ×
      ModuleCompatInst.Out) × ((FMat × List ℕ) × List (FMat × List ℕ)) => p.1.1) E
      (encPair ModuleCompatInst.enc SocleOut.encPair') :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hI : ComputableInPolyTime (fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) ×
      ModuleCompatInst.Out) × ((FMat × List ℕ) × List (FMat × List ℕ)) => p.1.1.1) E
      ModuleCompatInst.enc := (ComputableInPolyTime.fst _ _).comp hx1
  have hd1 : ComputableInPolyTime (fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) ×
      ModuleCompatInst.Out) × ((FMat × List ℕ) × List (FMat × List ℕ)) => p.1.1.2.1) E
      SocleOut.enc := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hx1)
  have hpar : ComputableInPolyTime (fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) ×
      ModuleCompatInst.Out) × ((FMat × List ℕ) × List (FMat × List ℕ)) =>
      (p.1.1.1.base.p, p.1.1.1.a, p.1.1.2.1.s, p.1.1.1.base.m)) E
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) :=
    (mc_p_polyTime.comp hI).prod ((mc_a_polyTime.comp hI).prod ((so_s_polyTime.comp hd1).prod
      (mc_m_polyTime.comp hI)))
  have hws : ComputableInPolyTime (fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) ×
      ModuleCompatInst.Out) × ((FMat × List ℕ) × List (FMat × List ℕ)) => p.2) E W :=
    ComputableInPolyTime.snd _ _
  have hw0 : ComputableInPolyTime (fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) ×
      ModuleCompatInst.Out) × ((FMat × List ℕ) × List (FMat × List ℕ)) =>
      ((idMatL p.1.1.2.1.s, p.2.1.1, p.2.1.2) : TripleL)) E encTripleL := by
    have hs := so_s_polyTime.comp hd1
    have hw := (ComputableInPolyTime.fst _ _).comp hws
    exact (idMatL_polyTime.comp hs).prod (((ComputableInPolyTime.fst _ _).comp hw).prod
      ((ComputableInPolyTime.snd _ _).comp hw))
  have hsa' : ComputableInPolyTime (fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) ×
      ModuleCompatInst.Out) × ((FMat × List ℕ) × List (FMat × List ℕ)) => sa (p.1.1, p.2)) E
      encTripleOut := hsaP.comp (hx1.prod hws)
  have hbody2 : ComputableInPolyTime (fun q : (((ModuleCompatInst × (SocleOut × SocleOut)) ×
      ModuleCompatInst.Out) × ((FMat × List ℕ) × List (FMat × List ℕ))) ×
      (TripleL × List TripleL) =>
      some (tripleMul q.1.1.1.1.base.p q.1.1.1.1.a q.1.1.1.2.1.s q.1.1.1.1.base.m
        (idMatL q.1.1.1.2.1.s, q.1.2.1.1, q.1.2.1.2) q.2.1, q.2.2))
      (encPair E (encPair encTripleL (encList encTripleL))) encTripleOut := by
    let E' := encPair E (encPair encTripleL (encList encTripleL))
    have hf : ComputableInPolyTime (fun q : (((ModuleCompatInst × (SocleOut × SocleOut)) ×
        ModuleCompatInst.Out) × ((FMat × List ℕ) × List (FMat × List ℕ))) ×
        (TripleL × List TripleL) => q.1) E' E := ComputableInPolyTime.fst _ _
    have hs : ComputableInPolyTime (fun q : (((ModuleCompatInst × (SocleOut × SocleOut)) ×
        ModuleCompatInst.Out) × ((FMat × List ℕ) × List (FMat × List ℕ))) ×
        (TripleL × List TripleL) => q.2) E' (encPair encTripleL (encList encTripleL)) :=
      ComputableInPolyTime.snd _ _
    have h1 := tripleMul_polyTime.comp (g := fun q : (((ModuleCompatInst × (SocleOut × SocleOut)) ×
      ModuleCompatInst.Out) × ((FMat × List ℕ) × List (FMat × List ℕ))) ×
        (TripleL × List TripleL) =>
        ((q.1.1.1.1.base.p, q.1.1.1.1.a, q.1.1.1.2.1.s, q.1.1.1.1.base.m),
          (idMatL q.1.1.1.2.1.s, q.1.2.1.1, q.1.2.1.2), q.2.1))
      ((hpar.comp hf).prod ((hw0.comp hf).prod ((ComputableInPolyTime.fst _ _).comp hs)))
    exact (ComputableInPolyTime.optionSome _).comp (h1.prod
      ((ComputableInPolyTime.snd _ _).comp hs))
  have hbody := optionElimWithInput (encB := encPair encTripleL (encList encTripleL))
    (encC := encTripleOut)
    (value := fun p : ((ModuleCompatInst × (SocleOut × SocleOut)) × ModuleCompatInst.Out) ×
      ((FMat × List ℕ) × List (FMat × List ℕ)) => sa (p.1.1, p.2))
    (fallback := fun _ => none)
    (body := fun p o => some (tripleMul p.1.1.1.base.p p.1.1.1.a p.1.1.2.1.s p.1.1.1.base.m
      (idMatL p.1.1.2.1.s, p.2.1.1, p.2.1.2) o.1, o.2)) hsa' (ComputableInPolyTime.const _) hbody2
  exact optionElimWithInput (encB := W) (encC := encTripleOut)
    (value := fun x : (ModuleCompatInst × (SocleOut × SocleOut)) × ModuleCompatInst.Out => x.2)
    (fallback := fun _ => none)
    (body := fun x ws => (sa (x.1, ws)).elim none fun o =>
      some (tripleMul x.1.1.base.p x.1.1.a x.1.2.1.s x.1.1.base.m (idMatL x.1.2.1.s, ws.1.1, ws.1.2)
        o.1, o.2))
    (by polytime) (ComputableInPolyTime.const _) hbody

/-- **Correctness of the composition** (`group:matching-socle-its-quotient`). -/
theorem diagOut_spec
    (hsa : ∀ I d w gs (w₀ : (quotInst I d).X) (ks : List (quotInst I d).X), LayerOK I d →
      (quotInst I d).Rep w w₀ → List.Forall₂ (quotInst I d).Rep gs ks → w₀.2 ∈ I.base.Γ →
      (∀ k ∈ ks, k.2 ∈ I.base.Γ) →
      ∀ (hQ : IsGroupTable I.base.Q) θ θ' β,
        I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
        I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
        I.base.BetaOK hQ β →
          CosetOutSpec (TripleRep I d) (allowedGroup I d ks) (SocleAllowed I d hQ θ θ' β w₀.2)
            (sa ((I, d), (w, gs))))
    (I : ModuleCompatInst) (d : SocleOut × SocleOut) (r : ModuleCompatInst.Out) (hL : LayerOK I d)
    (hr : r.isSome) (hq : (quotInst I d).Spec r) (hQ : IsGroupTable I.base.Q) θ θ' β
    (hθ : I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ)
    (hθ' : I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ')
    (hβ : I.base.BetaOK hQ β) :
    CosetOutSpec (TripleRep I d) (tripleGroup I d) (DiagCompat I d hQ θ θ' β)
      (diagOut sa ((I, d), r)) := by
  have := Fact.mk hL.valid.base.prime
  let := hQ.group
  have hd := hL.socle
  have hs := hL.eq
  have hI := hL.valid
  obtain ⟨S, S'⟩ := hd hQ θ θ' hθ hθ'
  obtain ⟨-, hP, -, hcol, -, hgen⟩ := S
  obtain ⟨-, hP', -, hcol', -, hgen'⟩ := S'
  rw [← hs] at hcol' hgen'
  set P := decMat (decFp I.base.p) I.a I.a d.1.P
  set P' := decMat (decFp I.base.p) I.a I.a d.2.P
  -- the quotient representations, as in `layer_none`
  have hinvθ : Invariant θ (colSpan d.1.s P) := hcol ▸ socle_invariant θ
  have hinvθ' : Invariant θ' (colSpan d.1.s P') := hcol' ▸ socle_invariant θ'
  let θV := quotRep θ d.1.s P hP hinvθ
  let θ'V := quotRep θ' d.1.s P' hP' hinvθ'
  have hgens := hI.base.gens.1
  have hqθ : (quotInst I d).θ = d.1.θV := by
    obtain ⟨hwf, -⟩ := (hd hQ θ θ' hθ hθ').1.quot hI.base.prime hgens rfl
    exact cleanList_eq_of_wf (I := withData I (I.a - d.1.s) d.1.θV d.2.θV)
      (hd hQ θ θ' hθ hθ').1.2.2.2.2.1 hwf
  have hqθ' : (quotInst I d).θ' = d.2.θV := by
    obtain ⟨hwf, -⟩ := (hd hQ θ θ' hθ hθ').2.quot hI.base.prime hgens (k := I.a - d.1.s)
      (by rw [hs])
    exact cleanList_eq_of_wf (I := withData I (I.a - d.1.s) d.1.θV d.2.θV)
      (hd hQ θ θ' hθ hθ').2.2.2.2.2.1 hwf
  have hlen1 := (hd hQ θ θ' hθ hθ').1.2.2.2.2.1
  have hlen2 := (hd hQ θ θ' hθ hθ').2.2.2.2.2.1
  have hθV : (quotInst I d).base.QHomOK hQ ((quotInst I d).θ.map
      (decMat (decFp (quotInst I d).base.p) (quotInst I d).a (quotInst I d).a)) θV := by
    intro r hr h
    have hr' : r < I.base.qgens.length := hr
    have h' : I.base.qgens[r] < I.base.Q.length := h
    rw [hqθ]
    show θV ⟨I.base.qgens[r], h'⟩ =
      (d.1.θV.map (decMat (decFp I.base.p) (I.a - d.1.s) (I.a - d.1.s))).getD r 1
    rw [List.getD_eq_getElem _ _ (by simp [hlen1, hr']), List.getElem_map,
      ← List.getD_eq_getElem _ [] (by rw [hlen1]; exact hr'), (hgen r hr' h').2]
    rfl
  have hθ'V : (quotInst I d).base.QHomOK hQ ((quotInst I d).θ'.map
      (decMat (decFp (quotInst I d).base.p) (quotInst I d).a (quotInst I d).a)) θ'V := by
    intro r hr h
    have hr' : r < I.base.qgens.length := hr
    have h' : I.base.qgens[r] < I.base.Q.length := h
    rw [hqθ']
    show θ'V ⟨I.base.qgens[r], h'⟩ =
      (d.2.θV.map (decMat (decFp I.base.p) (I.a - d.1.s) (I.a - d.1.s))).getD r 1
    rw [List.getD_eq_getElem _ _ (by simp [hlen2, hr']), List.getElem_map,
      ← List.getD_eq_getElem _ [] (by rw [hlen2]; exact hr'), (hgen' r hr' h').2]
    rfl
  cases r with
  | none => simp at hr
  | some ws =>
    obtain ⟨w, gens⟩ := ws
    have hq' : CosetOutSpec (X := GL (Fin (I.a - d.1.s)) (ZMod I.base.p) × Equiv.Perm (Fin I.base.m))
        (quotInst I d).Rep (Subgroup.prod ⊤ I.base.Γ) ((quotInst I d).Compatible hQ θV θ'V β)
        (some (w, gens)) := hq hQ θV θ'V β hθV hθ'V hβ
    obtain ⟨w₀, hw₀, hw₀G, -, ks, hks, hksG, hcl⟩ := hq'
    have hw₀Γ : w₀.2 ∈ I.base.Γ := hw₀G.2
    have hspec := hsa I d w gens w₀ ks hL hw₀ hks hw₀Γ (fun k hk => (hksG k hk).2) hQ θ θ' β hθ
      hθ' hβ
    set h₀ : Triple I d := (1, w₀)
    have hh₀ : h₀ ∈ tripleGroup I d := ⟨Subgroup.mem_top _, Subgroup.mem_top _, hw₀Γ⟩
    have hKle : Subgroup.closure {k | k ∈ ks} ≤ Subgroup.prod ⊤ I.base.Γ :=
      (Subgroup.closure_le _).2 hksG
    have hAle : allowedGroup I d ks ≤ tripleGroup I d := Subgroup.prod_mono le_rfl hKle
    have key : ∀ x : Triple I d, x ∈ tripleGroup I d → (x ∈ DiagCompat I d hQ θ θ' β ↔
        h₀⁻¹ * x ∈ allowedGroup I d ks ∧ h₀⁻¹ * x ∈ SocleAllowed I d hQ θ θ' β w₀.2) := by
      intro x hx
      have e1 : (h₀⁻¹ * x).1 = x.1 := by simp [h₀]
      have e2 : w₀.2 * (h₀⁻¹ * x).2.2 = x.2.2 := by simp [h₀]
      have e3 : w₀ * (h₀⁻¹ * x).2 = x.2 := by simp [h₀]
      have hmem : (h₀⁻¹ * x).2 ∈ Subgroup.prod ⊤ I.base.Γ :=
        ⟨Subgroup.mem_top _, by
          have : (h₀⁻¹ * x).2.2 = w₀.2⁻¹ * x.2.2 := by simp [h₀]
          rw [this]; exact I.base.Γ.mul_mem (I.base.Γ.inv_mem hw₀Γ) hx.2.2⟩
      constructor
      · rintro ⟨hg, hc⟩
        have h' : w₀.2 * (h₀⁻¹ * x).2.2 ∈ I.base.Γ := e2 ▸ hg
        refine ⟨⟨Subgroup.mem_top _, (hcl _).2 ⟨hmem, ?_⟩⟩, h', fun q => ?_⟩
        · rw [e3]
          exact ⟨hg, fun q => (hc q).2⟩
        · have e : (⟨w₀.2 * (h₀⁻¹ * x).2.2, h'⟩ : I.base.Γ) = ⟨x.2.2, hg⟩ := Subtype.ext e2
          rw [e, e1]
          exact (hc q).1
      · rintro ⟨hA, h', hc'⟩
        obtain ⟨-, hC⟩ := (hcl _).1 hA.2
        rw [e3] at hC
        obtain ⟨hg, hcV⟩ := hC
        refine ⟨hg, fun q => ⟨?_, hcV q⟩⟩
        have e : (⟨w₀.2 * (h₀⁻¹ * x).2.2, h'⟩ : I.base.Γ) = ⟨x.2.2, hg⟩ := Subtype.ext e2
        have := hc' q
        rw [e, e1] at this
        exact this
    show CosetOutSpec _ _ _ ((sa ((I, d), (w, gens))).elim none fun o =>
      some (tripleMul I.base.p I.a d.1.s I.base.m (idMatL d.1.s, w.1, w.2) o.1, o.2))
    cases hres : sa ((I, d), (w, gens)) with
    | none =>
      rw [hres] at hspec
      intro h hG hD
      obtain ⟨hA, hS⟩ := (key h hG).1 hD
      exact hspec _ hA hS
    | some o =>
      rw [hres] at hspec
      obtain ⟨w₁, gs⟩ := o
      obtain ⟨y₁, hy₁, hy₁A, hy₁S, gs', hgs, hgsA, hgcl⟩ := hspec
      have hrep₀ : TripleRep I d (idMatL d.1.s, w.1, w.2) h₀ :=
        ⟨by rw [idMatL_dec]; rfl, hw₀.1, hw₀.2⟩
      have hG₁ : h₀ * y₁ ∈ tripleGroup I d := (tripleGroup I d).mul_mem hh₀ (hAle hy₁A)
      refine ⟨h₀ * y₁, tripleRep_mul hrep₀ hy₁, hG₁,
        (key _ hG₁).2 ⟨by rw [inv_mul_cancel_left]; exact hy₁A,
          by rw [inv_mul_cancel_left]; exact hy₁S⟩,
        gs', hgs, fun g hg => hAle (hgsA g hg), fun h => ?_⟩
      rw [hgcl h]
      constructor
      · rintro ⟨hA, hS⟩
        have hGh : h₀ * y₁ * h ∈ tripleGroup I d := (tripleGroup I d).mul_mem hG₁ (hAle hA)
        refine ⟨hAle hA, (key _ hGh).2 ⟨?_, ?_⟩⟩
        · rw [mul_assoc, inv_mul_cancel_left]
          exact (allowedGroup I d ks).mul_mem hy₁A hA
        · rw [mul_assoc, inv_mul_cancel_left]
          exact hS
      · rintro ⟨hG, hD⟩
        obtain ⟨hA', hS'⟩ := (key _ ((tripleGroup I d).mul_mem hG₁ hG)).1 hD
        rw [mul_assoc, inv_mul_cancel_left] at hA' hS'
        have : h = y₁⁻¹ * (y₁ * h) := by rw [inv_mul_cancel_left]
        exact ⟨this ▸ (allowedGroup I d ks).mul_mem ((allowedGroup I d ks).inv_mem hy₁A) hA', hS'⟩

end Compose

/-- **The triples compatible on both layers** (`group:matching-socle-its-quotient`): the statement of
`ModAlg2.diagTriples_step`, from the socle matching with the allowed group
(`socleAllowed_step`) and the composition with `(v₀, g₀)` (`diagOut_spec`). -/
theorem diagTriples_exists : ∃ diag : (ModuleCompatInst × (SocleOut × SocleOut)) ×
      ModuleCompatInst.Out → TripleOut,
    ComputableInPolyTime diag encLayerIn encTripleOut ∧
    ∀ I d r, LayerOK I d → r.isSome → (quotInst I d).Spec r →
      ∀ (hQ : IsGroupTable I.base.Q) θ θ' β,
        I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
        I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
        I.base.BetaOK hQ β →
          CosetOutSpec (TripleRep I d) (tripleGroup I d) (DiagCompat I d hQ θ θ' β)
            (diag ((I, d), r)) := by
  obtain ⟨sa, hsaP, hsa⟩ := socleAllowed_step
  exact ⟨diagOut sa, diagOut_polyTime hsaP, fun I d r hL hr hq hQ θ θ' β hθ hθ' hβ =>
    diagOut_spec hsa I d r hL hr hq hQ θ θ' β hθ hθ' hβ⟩

end GroupIso.GroupIsoSec.ModAlg3
