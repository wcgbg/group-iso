import GroupIso.Deg2.Alg3.ChildRep
import GroupIso.Deg2.Alg3.ChildCorr
import GroupIso.Deg2.Alg3.LblPre

/-!
# The children of step R3: the fibre hypotheses after the quotient child

`rewrite:step-split` (step R3(d)(2) of `rewrite:common-algorithm`) and `transport:r3-selected-summands-exact-fibers`: after a
complete answer `a K` of the quotient child on `pr_A(N)/pr_A(P)`, the element `a` sends `x` to `y`
modulo `(N ∩ ker pr_A) + P`, and `K` fixes `x` modulo that subspace (`fibHyp_of_post_lbl`), so
the fibre call on `(N ∩ ker pr_A) + P` applies. Also rank–nullity for images of subspaces
(`rn_map`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

/-- **Rank–nullity for the image of a subspace.** -/
theorem rn_map {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (U : Submodule K V) :
    Module.finrank K (U.map f) + Module.finrank K ↥(U ⊓ LinearMap.ker f) = Module.finrank K U := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  have h1 : LinearMap.range (f.domRestrict U) = U.map f := by
    rw [LinearMap.domRestrict, LinearMap.range_comp, Submodule.range_subtype]
  have h2 : LinearMap.ker (f.domRestrict U) = (U ⊓ LinearMap.ker f).comap U.subtype := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp, Submodule.comap_inf, Submodule.comap_subtype_self,
      top_inf_eq]
  rw [h1, h2, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h
  exact h

variable {R : RootPar} {g : CallSt} {i : ℕ} {S : List (ℕ × ℕ)}

/-- **The transporter of the label projection, read in the parent**: if `σ` is in it, then
`α_σ(x) - y` lies in every subspace `T ≤ Z` that contains all `n ∈ N` with `pr(n) ∈ pr(P)`. -/
theorem memF_of_tr_lbl (hL : LblHyp R g i S) (hpre : Pre (lblCall R.r g i S) R) {F : List FVec}
    (hNF : ∀ v ∈ g.1.Nsp (decFp R.p), prLbl R g i S v ∈ (g.1.Psp (decFp R.p)).map (prLbl R g i S) →
      v ∈ spanVecs (decFp R.p) g.1.D F)
    {σ : Equiv.Perm (Fin R.m)} (hσ : σ ∈ tr (lblCall R.r g i S) R.m)
    {ρ : (μ : ℕ) → (instM g R.m).H →* Matrix (Fin ((instM g R.m).d μ)) (Fin ((instM g R.m).d μ))
      (ZMod (pOf g))}
    (hρ : (instM g R.m).RepOK (decFp (pOf g)) ρ) {ch : (instM g R.m).H → Fin (instM g R.m).D → ZMod (pOf g)}
    (hch : (instM g R.m).CocycleOK (decFp (pOf g)) ρ ch) (k : (instM g R.m).H) (hk : k.1 = σ) :
    ((instM g R.m).L ρ k).mulVec (decVec (decFp (pOf g)) (instM g R.m).D g.1.x) + ch k -
      decVec (decFp (pOf g)) (instM g R.m).D g.1.y ∈
        spanVecs (decFp (pOf g)) (instM g R.m).D F := by
  have hf := hL.pre
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hbud : R.p ^ (newDims (lblData g) i S).sum ≤ g.1.budget := by
    have h1 := hpre.valid.budget
    have hfp : (lblCall R.r g i S).1.field = FieldPres.prime R.p := hpre.field
    rw [hfp] at h1
    have h2 : R.p ^ (lblCall R.r g i S).1.dims.sum ≤ (lblCall R.r g i S).1.budget := by
      simpa [FieldPres.prime, FieldPres.deg] using h1
    exact h2
  have hJ := lblInst_projHyp hf hL.stab hbud
  have hspans := lblInstB_spans (i := i) (S := S) hf
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := g
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  have hv := hf.valid
  obtain ⟨ρ', hρ', heq⟩ := hJ.rep ρ hρ
  have hch' := projInst_cocycle hJ hch heq
  have hch'' : (instM (lblCall R.r (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) i S) R.m).CocycleOK (decFp (pOf (lblCall R.r (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) i S))) ρ'
      (fun h => prLbl R (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) i S (ch h)) := by
    obtain ⟨h1, h2, h3⟩ := hch'
    refine ⟨fun g' => ?_, fun g' h' => ?_, fun j hj σ hσ => ?_⟩
    · show _ ∈ (lblInstB _ i S).Nsp (decFp R.p)
      rw [hspans.1]; exact h1 g'
    · show _ ∈ (lblInstB _ i S).Psp (decFp R.p)
      rw [hspans.2]; exact h2 g' h'
    · show _ ∈ (lblInstB _ i S).Psp (decFp R.p)
      rw [hspans.2]; exact h3 j hj σ hσ
  have htr' := tr_eq_trans hpre (ρ := ρ') hρ' hch''
  rw [htr'] at hσ
  obtain ⟨k', hk', hmem⟩ := hσ
  have hkk : k' = k := Subtype.ext (hk'.trans hk.symm)
  subst hkk
  have hmem' : ((lblInst (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) i S).L ρ' k').mulVec
      (decVec (decFp R.p) (lblInst (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) i S).D (lblInst (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) i S).x) +
        prLbl R (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) i S (ch k') -
      decVec (decFp R.p) (lblInst (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) i S).D (lblInst (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) i S).y ∈
        (lblInstB (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) i S).Psp (decFp R.p) := hmem
  rw [hspans.2] at hmem'
  unfold lblInst at hmem'
  rw [projInst_P hJ, projInst_x hJ, projInst_y hJ, ← heq k' _ hv.x_mem] at hmem'
  have hvpr : prLbl R (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) i S (((instM (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) R.m).L ρ k').mulVec (decVec (decFp (pOf (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk))) (instM (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) R.m).D x) + ch k' -
      decVec (decFp (pOf (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk))) (instM (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) R.m).D y) ∈
        ((⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩ : QTMTInst).Psp (decFp R.p)).map (prLbl R (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) i S) := by
    erw [map_sub, map_add]; exact hmem'
  have hvN : (((instM (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) R.m).L ρ k').mulVec (decVec (decFp (pOf (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk))) (instM (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) R.m).D x) + ch k' -
      decVec (decFp (pOf (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk))) (instM (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) R.m).D y) ∈ (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩ : QTMTInst).Nsp (decFp R.p) :=
    Submodule.sub_mem _ (Submodule.add_mem _ ((hv.invariant ρ hρ k').1 ⟨_, hv.x_mem, rfl⟩)
      (hch.1 k')) hv.y_mem
  exact hNF _ hvN hvpr

/-- **The hypotheses of the fibre call after the quotient child** (`rewrite:step-split`): after a
complete answer `a ⟨gs⟩` of the label projection, `a` sends `x` to `y` and `⟨gs⟩` fixes `x`
modulo every invariant `T ⊇ P` containing the `n ∈ N` with `pr(n) ∈ pr(P)`. -/
theorem fibHyp_of_post_lbl (hL : LblHyp R g i S) (hpre : Pre (lblCall R.r g i S) R)
    {F : List FVec} (hF : SubOK R g F)
    (hNF : ∀ v ∈ g.1.Nsp (decFp R.p), prLbl R g i S v ∈ (g.1.Psp (decFp R.p)).map (prLbl R g i S) →
      v ∈ spanVecs (decFp R.p) g.1.D F)
    {a : List ℕ} {gs : List (List ℕ)} (hpost : Post (lblCall R.r g i S) R (some (a, gs))) :
    FibHyp R g F a gs := by
  obtain ⟨⟨a', ha, ha_mem, ha_tr, gs', hgs, hgs_mem, hcl⟩, hlen⟩ := hpost
  have hPF := hF.P_le' hL.pre
  have hinv := hF.inv' hL.pre
  have : Fact (pOf g).Prime := fact_prime hL.pre
  refine ⟨hF, ⟨a', ha, ha_mem⟩, permsOK_of_forall₂ hgs,
    fun l hl σ hσ => hgs_mem σ (mem_of_forall₂ hgs hl hσ), hlen a gs rfl, ?_, ?_⟩
  · intro ρ ch hρ hch h hh
    exact memF_of_tr_lbl hL hpre hNF ha_tr hρ hch h (hh.unique ha)
  · intro ρ ch hρ hch h hh
    rw [← closure_eq_genGroup hgs] at hh
    obtain ⟨-, hah⟩ := (hcl h.1).1 hh
    have hu := memF_of_tr_lbl hL hpre hNF ha_tr hρ hch ⟨a', ha_mem⟩ rfl
    have huv := memF_of_tr_lbl hL hpre hNF hah hρ hch (⟨a', ha_mem⟩ * h) rfl
    exact fix_mod (I := instM g R.m) (p := pOf g) rfl hch hPF (fun g => hinv ρ hρ g) hu huv

end GroupIso.Deg2.Alg3
