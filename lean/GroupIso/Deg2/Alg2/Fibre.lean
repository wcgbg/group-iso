import GroupIso.Deg2.Alg2.FibPolyTime

/-!
# The fibre call (`transport:fiber`)

`transport:fiber`, `rewrite:step-flag` (step R1(e) of `rewrite:common-algorithm`) and
`rewrite:step-split` (step R3(d)(2)–(3)), with the restriction of the data to a subgroup by straight-line
programs (`deg2:quotient-affine-data`, "Affine data in quotient coordinates", and `prelim:permutation-model`).

* `FibOK f F a gs g`: the specification of the fibre call `g` on `⟨F⟩/P` after the answer
  `a ⟨gs⟩` of the quotient call: group `⟨gs⟩`, transporter `{k ∈ ⟨gs⟩ : a k ∈ Trans(f)}`,
  dimension `dim ⟨F⟩ - dim P`, and the same `b` and `v`.
* `fibre_call` (proved): the algorithmic sub-step, from the fibre instance `fibInst`
  (`Deg2/Alg2/FibCall.lean`, `Deg2/Alg2/FibPolyTime.lean`) with the bookkeeping unchanged.
-/

namespace GroupIso.Deg2.Alg2

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-- The encoding of the inputs of the fibre call: the parent call, the spanning list of `F` and
the answer `(a, gs)` of the quotient call. -/
noncomputable abbrev encFibIn : CallSt × List FVec × (List ℕ × List (List ℕ)) ↪ List Bool :=
  encPair encCallSt (encPair (encList QTMTInst.encFVec) (encPair encPermL encPermLs))

variable (R : RootPar)

/-- **The specification of the fibre call** `g` of the call `f` on `⟨F⟩/P` after the answer
`a ⟨gs⟩` of the quotient call (`rewrite:step-flag`): a valid call with group `K = ⟨gs⟩` whose
transporter is `{k ∈ K : a k ∈ Trans(f)}`, of dimension `dim ⟨F⟩ - dim P`, with the same stored
`b` and the same active dimension `v` (its factor lists are the parent's lists restricted to `K`). -/
structure FibOK (f : CallSt) (F : List FVec) (a : List ℕ) (gs : List (List ℕ)) (g : CallSt) :
    Prop where
  pre : Pre g R
  grp_eq : grp g R.m = genGroup R.m gs
  tr_eq : ∀ a', PermRep R.m a a' → tr g R.m = {k | k ∈ genGroup R.m gs ∧ a' * k ∈ tr f R.m}
  m_eq : mOf g = Module.finrank (ZMod R.p) (spanZ R f F) -
    Module.finrank (ZMod R.p) (f.1.Psp (decFp R.p))
  b_eq : bnum g = bnum f
  v_eq : vOf g = vOf f

/-- The fibre call: the fibre instance with the bookkeeping of the parent. -/
def fibCall (memb : PermGrp × List ℕ → Option SLP) (x : CallSt × List FVec × (List ℕ × List (List ℕ))) :
    CallSt :=
  (fibInst memb x.1.1 x.2.1 x.2.2.1 x.2.2.2, x.1.2)

theorem fibCall_polyTime {memb : PermGrp × List ℕ → Option SLP}
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (fibCall memb) encFibIn encCallSt := by
  have h := fibInst_polyTime hmembPT
  have h1 : ComputableInPolyTime (fun x : CallSt × List FVec × (List ℕ × List (List ℕ)) =>
      (x.1.1, x.2.1, x.2.2.1, x.2.2.2)) encFibIn encFibI := by polytime
  have h2 := h.comp h1
  have h3 : ComputableInPolyTime (fun x : CallSt × List FVec × (List ℕ × List (List ℕ)) => x.1.2)
      encFibIn encBook := by polytime
  exact h2.prod h3

/-- Simple sections of a subgroup of a group with bounded simple sections are bounded. -/
theorem simpleSectionBound_of_le {C : Type} [Group C] {K K' : Subgroup C} {T : ℕ}
    (h : GroupIso.Deg2.SimpleSectionBound K T) (hle : K' ≤ K) :
    GroupIso.Deg2.SimpleSectionBound K' T :=
  (h.subgroup (K'.subgroupOf K)).of_surjective (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom
    (Subgroup.subgroupOfEquivOfLe hle).surjective

variable {R}

/-- **The fibre call is correct**: from `FibHyp`, the fibre instance with the parent's
bookkeeping satisfies `FibOK`. -/
theorem fibCall_ok {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb) {f : CallSt}
    {F : List FVec} {a : List ℕ} {gs : List (List ℕ)} (hf : Pre f R) (hF : FibHyp R f F a gs) :
    FibOK R f F a gs (fibCall memb (f, F, (a, gs))) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  have : Fact R.p.Prime := ⟨hf.prime⟩
  set I : QTMTInst := ⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩ with hIdef
  have hv : I.ValidOver (decFp R.p) R.r := hf.valid
  have hIf : I.field = FieldPres.prime R.p := rfl
  have hFI : FibIn I R.p F a gs := ⟨hF.sub.wf, hF.sub.P_le, hF.sub.le_N, hF.sub.inv, hF.a_mem,
    hF.gs_perm, hF.gs_mem, hF.a_mod, hF.gs_mod⟩
  set J := fibInst memb I F a gs with hJdef
  have hle : J.H ≤ I.H := fibInst_H_le hFI
  have hvJ : J.ValidOver (decFp R.p) R.r := fibInst_valid hv hIf hmemb hFI
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  have hρJ := resRep_ok hv hIf hmemb hFI hρ
  have hrep : ∀ ρ', J.RepOK (decFp R.p) ρ' → ρ' = resRep hle ρ := fun ρ' hρ' => rep_unique hρ' hρJ
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hf.book
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hf.size
  have hpre : Pre (J, bk) R := by
    refine ⟨hf.prime, hf.field, hf.m_eq, hf.budget, hvJ, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, ?_,
      hf.dimBudget, ?_, ⟨hF.gs_len, by simpa [J, fibInst] using hF.gs_len, s3, s4, s5,
        hF.sub.len.trans (Nat.le_add_right _ _), s7, s8⟩, hf.bnum_eq, hf.d_eq⟩
    · intro i hi hk
      obtain ⟨h1, h2, h3⟩ := hf.aux i hi hk
      refine ⟨h1, h2, fun ρ' hρ' => ?_⟩
      rw [hrep ρ' hρ']
      obtain ⟨h4, h5⟩ := h3 ρ hρ
      refine ⟨fun h α hα => h4 (inclHom hle h) α hα, fun α hα => le_trans ?_ (h5 α hα)⟩
      refine Nat.card_mono (Set.toFinite _) ?_
      rintro M ⟨h, hh, rfl⟩
      exact ⟨inclHom hle h, hh, rfl⟩
    · intro ρ' hρ'
      rw [hrep ρ' hρ']
      refine GroupIso.Deg2.SecGood.of_le (hf.hered ρ hρ) ?_
      rintro _ ⟨h, rfl⟩
      refine ⟨inclHom hle h, ?_⟩
      funext i
      show (if kindOf (I, bk) i = 1 then (ρ i).toHomUnits else 1) (inclHom hle h) =
        (if kindOf (J, bk) i = 1 then (resRep hle ρ i).toHomUnits else 1) h
      have hk : kindOf (J, bk) i = kindOf (I, bk) i := rfl
      by_cases hki : kindOf (I, bk) i = 1
      · rw [ite_eq_left hki, ite_eq_left (hk ▸ hki)]; rfl
      · rw [ite_eq_right hki, ite_eq_right (hk ▸ hki)]; rfl
  have hchJ := resCh_ok hv hIf hmemb hFI hρ hch
  have : Fact (Nat.Prime (pOf (J, bk))) := ⟨hf.prime⟩
  refine ⟨hpre, rfl, fun a' ha' => ?_, rfl, rfl, rfl⟩
  have htrJ := tr_eq_trans hpre (ρ := resRep hle ρ) (ch := resCh hle ρ ch) hρJ hchJ
  have htrI := tr_eq_trans hf (ρ := ρ) (ch := ch) hρ hch
  ext σ
  show σ ∈ tr (J, bk) R.m ↔ σ ∈ {k | k ∈ genGroup R.m gs ∧ a' * k ∈ tr (I, bk) R.m}
  rw [htrJ, Set.mem_ofPred_eq, htrI]
  exact fibInst_trans hv hIf hmemb hFI hρJ hchJ hρ hch ha' σ

/-- **The fibre call** (algorithmic sub-step: `transport:fiber`, in step R1(e)
of `rewrite:common-algorithm`, `rewrite:step-flag`). Given a call `f`, an invariant intermediate
subspace `⟨F⟩` (`P ≤ ⟨F⟩ ≤ N`), a listed `a ∈ H` sending `x` to `y` modulo `⟨F⟩` and listed
`gs ⊆ H` fixing `x` modulo `⟨F⟩` (`FibHyp`), construct the call on `⟨F⟩/P` with group
`K = ⟨gs⟩`: the matrices of the generators of `K` under the factor representations and the
translations `β_k = α_k(x) - x` (by straight-line programs in the generators of `H`,
`GroupIso.Cited.sims71_membership`, evaluated on the representations and on the affine action),
`N := F`, source `0` and target `α_{a⁻¹}(y) - x`. The bookkeeping is unchanged. Then
`Trans(f) ∩ a K = a · Trans(g)` (`fibInst_trans`). -/
theorem fibre_call : ∃ fib : CallSt × List FVec × (List ℕ × List (List ℕ)) → CallSt,
    ComputableInPolyTime fib encFibIn encCallSt ∧
    ∀ R : RootPar, ∀ f F a gs, Pre f R → FibHyp R f F a gs →
      FibOK R f F a gs (fib (f, F, (a, gs))) := by
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  exact ⟨fibCall memb, fibCall_polyTime hmembPT,
    fun R f F a gs hf hF => fibCall_ok (fun G σ hG hσ => hmemb G σ hG hσ) hf hF⟩

end GroupIso.Deg2.Alg2
