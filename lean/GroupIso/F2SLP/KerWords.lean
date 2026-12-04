import GroupIso.F2SLP.Closure
import GroupIso.W4DMisc.LocalSizeMain

/-!
# Straight-line programs for the translations of a symbolic affine group

`transport:local-size` (i): "a basis of `S ∩ M` with words in the
generators of `S`"), with the computation of `S ∩ M` in `transport:local-size` and straight-line
programs as in `prelim:permutation-model`, `prelim:group-encoding`.

For a valid instance `S = ⟨(v_i, σ_i)⟩ ≤ M⁺ ⋊ G` of `transport:local-size`, the computation of
`S ∩ M` (`W4DMisc.kerBasis`) uses translations built from the generators of `S`: the relators
of a presentation of `π(S)` evaluated on lifts `e_j ∈ S` of its generators, and the corrections
`x_i w_i(e)⁻¹`. The lifts and these elements are computed by straight-line programs in the
generators of `S` (the program of the presentation, the relator words, the membership programs);
closing their span under conjugation by the generators adds at most `4n` instructions
(`closure_rep`), and every translation of `S` is then a product of at most `(|R| + |S| + n) · p`
represented values (`span_rep`).

* `kerVec_slp`: every translation `inl(v) ∈ S` is computed by a well-formed straight-line program in
  the generators of `S` of length at most `wordBound memb pres I`.
* `wordBound_poly`: `wordBound` is bounded by a polynomial in the encoded length of `I`.
* `affine_kernel_slp`: polynomial-size straight-line programs for all translations of `S`.
-/

namespace GroupIso.F2SLP

open GroupIso GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  GroupIso.W4DMisc Matrix Turing.MultiTapeTM

section Prog

variable (memb : PermGrp × List ℕ → Option SLP) (pres : QuotGrp → ElemsOut × List QuotGrp.Word)
  (I : AffGroupInst)

/-- The starting program: `1`, then the program of the presentation of `π(S)`, which computes the
lifts `e_j` of its generators. -/
def baseProg : List SLPInstr := .one :: (presOut pres I).1.2.instrs.map (shiftI 1)

/-- The positions of the lifts `e_j` in `baseProg`. -/
def liftPos : List ℕ := (presOut pres I).1.2.outs.map (· + 1)

/-- The program of a relator word over `t` letters. -/
def relProg (t : ℕ) (r : QuotGrp.Word) : List SLPInstr := .one :: wordAux t 0 1 r

/-- The membership program of `σ_i` in the representatives `g_j`. -/
def corrSLP (q : FVec × List ℕ) : SLP := slpOf memb ⟨I.m, (presOut pres I).1.1⟩ q.2

/-- **The length bound** of the programs: the starting program, the relator programs, the
correction programs, `4n` conjugation steps and products of `(|R| + |S| + n)` values with
exponents below `p`. -/
def wordBound : ℕ :=
  1 + (presOut pres I).1.2.instrs.length + ((presOut pres I).2.map fun r => 1 + 3 * r.length).sum +
    (I.sGens.map fun q => (corrSLP memb pres I q).instrs.length + 3).sum + 4 * I.n +
    ((presOut pres I).2.length + I.sGens.length + I.n) * I.p

end Prog

/-! ### Generic extension along a list -/

section Ext

variable {Γ : Type*} [Group Γ] {gens : List Γ} {base : List SLPInstr}

theorem ext_list {β : Type*} (f : β → Γ) (c : β → ℕ) :
    ∀ (bs : List β), (∀ l, Good gens base l → ∀ b ∈ bs, ∃ l', l <+: l' ∧ Good gens base l' ∧
      l'.length ≤ l.length + c b ∧ RepBy gens l' (f b)) →
    ∀ l, Good gens base l → ∃ l', l <+: l' ∧ Good gens base l' ∧
      l'.length ≤ l.length + (bs.map c).sum ∧ ∀ b ∈ bs, RepBy gens l' (f b)
  | [], _, l, hl => ⟨l, List.prefix_refl l, hl, by simp, by simp⟩
  | b :: bs, h, l, hl => by
    obtain ⟨l₁, h1, h2, h3, h4⟩ := h l hl b (List.mem_cons_self ..)
    obtain ⟨l', h1', h2', h3', h4'⟩ := ext_list f c bs
      (fun l hl b hb => h l hl b (List.mem_cons_of_mem _ hb)) l₁ h2
    refine ⟨l', h1.trans h1', h2', by simp; omega, fun b' hb' => ?_⟩
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact h4.mono h1'
    · exact h4' b' hb'

end Ext

/-! ### The programs of the translations -/

section Spec

variable {memb : PermGrp × List ℕ → Option SLP} {pres : QuotGrp → ElemsOut × List QuotGrp.Word}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))
  (hpres : ∀ Q : QuotGrp, Q.Valid → Q.PresSpec (pres Q))
  {I : AffGroupInst} (hv : I.Valid)
  {ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p)} (hρ : I.RepOK ρ)

theorem baseProg_head : (baseProg pres I).head? = some SLPInstr.one := rfl

theorem length_sElts : (sElts hv ρ).length = I.sGens.length := by
  simp [sElts]

include hpres in
theorem wf_presSLP : WF (sElts hv ρ).length 0 (presOut pres I).1.2.instrs := by
  obtain ⟨⟨hwf, -⟩, -⟩ := hpres _ (presQ_valid hv)
  change (presOut pres I).1.2.WellFormed (sPerms I).length at hwf
  intro i hi
  have := hwf.1 i hi
  rw [Nat.zero_add, length_sElts]
  simpa [sPerms] using this

include hpres in
theorem good_base : Good (sElts hv ρ) (baseProg pres I) (baseProg pres I) :=
  ⟨List.prefix_refl _, WF_cons trivial (WF_shift (wf_presSLP hpres hv))⟩

theorem vals_base :
    vals (sElts hv ρ) (baseProg pres I) = 1 :: SLP.values (sElts hv ρ) (presOut pres I).1.2 := by
  have h := run_shift (sElts hv ρ) [1] (presOut pres I).1.2.instrs []
  simp only [List.append_nil, List.length_singleton] at h
  simp only [vals, baseProg]
  rw [run_cons]
  show SLP.run (sElts hv ρ) [1] _ = _
  rw [h]
  rfl

include hpres hv in
theorem liftPos_lt : ∀ q ∈ liftPos pres I, q < (baseProg pres I).length := by
  obtain ⟨⟨hwf, -⟩, -⟩ := hpres _ (presQ_valid hv)
  change (presOut pres I).1.2.WellFormed (sPerms I).length at hwf
  intro q hq
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq
  have := hwf.2 o ho
  simp [baseProg]
  omega

include hpres in
/-- The values at the positions of the lifts are the lifts `e_j`. -/
theorem vals_liftPos {l : List SLPInstr} (hl : Good (sElts hv ρ) (baseProg pres I) l) :
    (liftPos pres I).map (fun q => (vals (sElts hv ρ) l).getD q 1) = liftElts hv ρ pres := by
  have hlt := liftPos_lt hpres hv
  rw [List.map_congr_left fun q hq => vals_getD_prefix _ hl.pre (hlt q hq), vals_base]
  simp only [liftPos, List.map_map, liftElts, SLP.eval, SLP.values]
  rfl

include hmemb hpres hρ in
/-- **The relator values** are represented after appending a relator program. -/
theorem rel_step {l : List SLPInstr} (hl : Good (sElts hv ρ) (baseProg pres I) l)
    {r : QuotGrp.Word} (hr : r ∈ (presOut pres I).2) :
    ∃ l', l <+: l' ∧ Good (sElts hv ρ) (baseProg pres I) l' ∧
      l'.length ≤ l.length + (1 + 3 * r.length) ∧
      RepBy (sElts hv ρ) l' (inlV (ρ := ρ) (decVec (decFp I.p) I.n
        (affWord (lsPar I) (lifts memb pres I) r).1)) := by
  have := Fact.mk hv.prime
  set t := (presOut pres I).1.1.length
  have hQ : WF t 0 (relProg t r) :=
    WF_cons trivial (by simpa using WF_wordAux le_rfl r 0 1 (by omega) (by omega))
  have hpos : ∀ q ∈ liftPos pres I, q < l.length := fun q hq =>
    lt_of_lt_of_le (liftPos_lt hpres hv q hq) hl.pre.length_le
  obtain ⟨h1, h2, h3⟩ := subst_rep (baseProg_head) hl hpos hQ
  refine ⟨_, List.prefix_append _ _, h1, by rw [h2]; simp [relProg, length_wordAux], ?_⟩
  have hi : wordPos 0 1 r < (relProg t r).length := by
    simp only [wordPos, relProg, List.length_cons, length_wordAux]
    split_ifs <;> omega
  have hrep := h3 _ hi
  rw [vals_liftPos hpres hv hl] at hrep
  -- the value is the relator evaluated on the lifts
  have hval : (SLP.run (liftElts hv ρ pres) [] (relProg t r)).getD (wordPos 0 1 r) 1 =
      FreeGroup.lift (liftFn hv ρ pres) (QuotGrp.wordToFree t r) := by
    have h := run_wordAux (liftElts hv ρ pres) t r [1] 0 (by simp) rfl (by simp)
    rw [relProg, run_cons]
    exact h.trans (one_mul _)
  rw [hval] at hrep
  have hrel := relator_rel hmemb hpres hv hρ r
  have hright := right_eq_one_of_permHom (permHom_relator hpres hv (ρ := ρ) hr)
  rw [eq_inl_of_right hright, ← hrel.1] at hrep
  exact hrep

include hmemb hpres hv in
/-- The membership programs of the corrections are well formed. -/
theorem wf_corrSLP {q : FVec × List ℕ} (hq : q ∈ I.sGens) :
    (corrSLP memb pres I q).WellFormed (presOut pres I).1.1.length := by
  have hG : PermGrp.Valid ⟨I.m, (presOut pres I).1.1⟩ := reps_ok hpres hv
  unfold corrSLP slpOf
  cases hm : memb (⟨I.m, (presOut pres I).1.1⟩, q.2) with
  | none => exact ⟨fun i hi => absurd hi (by simp), fun o ho => absurd ho (by simp)⟩
  | some P =>
    have h := hmemb _ q.2 hG ⟨_, (sGen_perm hv hq).1⟩
    rw [hm] at h
    exact h.1

include hmemb hpres hv hρ in
/-- **The correction of a generator** (as `W4DMisc.corrVec_spec`, with the element `y` computed by
the membership program on the lifts). -/
theorem corrVec_spec' {q : FVec × List ℕ} (hq : q ∈ I.sGens) :
    ∃ y, (corrSLP memb pres I q).eval (liftElts hv ρ pres) = [y] ∧
      (eltOf ρ q (sGen_perm hv hq).2 * y⁻¹).right = 1 ∧
      decVec (decFp I.p) I.n (corrVec memb pres I q) =
        Multiplicative.toAdd (eltOf ρ q (sGen_perm hv hq).2 * y⁻¹).left := by
  have := Fact.mk hv.prime
  have hG' : PermGrp.Valid ⟨I.m, (presOut pres I).1.1⟩ := reps_ok hpres hv
  have hys : (liftElts hv ρ pres).map (permHom ρ) =
      (presOut pres I).1.1.map (decPerm I.m) := by
    rw [liftElts_map, reps_map hpres hv]
  have hmem : decPerm I.m q.2 ∈ PermGrp.G ⟨I.m, (presOut pres I).1.1⟩ := by
    show _ ∈ genGroup I.m (presOut pres I).1.1
    rw [reps_group hpres hv]
    exact mem_genGroup_of_permRep (List.mem_map_of_mem hq) (sGen_perm hv hq).1
  obtain ⟨y, hy, hψ⟩ := eval_lift hmemb (G' := ⟨I.m, (presOut pres I).1.1⟩) hG' (permHom ρ) hys
    (sGen_perm hv hq).1 hmem
  have hE := affEval_spec (lifts_rel hmemb hv hρ (pres := pres))
    (slpOf memb ⟨I.m, (presOut pres I).1.1⟩ q.2)
  rw [hy] at hE
  obtain ⟨a, ha, har⟩ := forall₂_singleton_right hE
  have hright : (eltOf ρ q (sGen_perm hv hq).2).right = y.right := Subtype.ext hψ.symm
  refine ⟨y, hy, mul_inv_right hright, ?_⟩
  rw [toAdd_mul_inv_left hright, corrVec, decVec_vecAddP, decVec_vecNegP, ha]
  simp only [List.headD_cons]
  rw [har.1, sub_eq_add_neg]
  rfl

theorem sElts_getElem {i : ℕ} (hi : i < I.sGens.length) :
    (sElts hv ρ)[i]'(by rw [length_sElts]; exact hi) =
      eltOf ρ I.sGens[i] (sGen_perm hv (List.getElem_mem hi)).2 := by
  simp [sElts]

include hmemb hpres hρ in
/-- **The corrections** are represented after appending a membership program and three
instructions. -/
theorem corr_step {l : List SLPInstr} (hl : Good (sElts hv ρ) (baseProg pres I) l)
    {i : ℕ} (hi : i < I.sGens.length) :
    ∃ l', l <+: l' ∧ Good (sElts hv ρ) (baseProg pres I) l' ∧
      l'.length ≤ l.length + ((corrSLP memb pres I I.sGens[i]).instrs.length + 3) ∧
      RepBy (sElts hv ρ) l' (inlV (ρ := ρ) (decVec (decFp I.p) I.n
        (corrVec memb pres I I.sGens[i]))) := by
  have := Fact.mk hv.prime
  have hq : I.sGens[i] ∈ I.sGens := List.getElem_mem hi
  set Q := corrSLP memb pres I I.sGens[i]
  obtain ⟨y, hy, hr1, hd⟩ := corrVec_spec' hmemb hpres hv hρ hq
  have hwf := wf_corrSLP hmemb hpres hv hq
  have hQ : WF (presOut pres I).1.1.length 0 Q.instrs := fun j hj => by
    simpa using hwf.1 j hj
  have hpos : ∀ q ∈ liftPos pres I, q < l.length := fun q hq =>
    lt_of_lt_of_le (liftPos_lt hpres hv q hq) hl.pre.length_le
  obtain ⟨h1, h2, h3⟩ := subst_rep (baseProg_head) hl hpos hQ
  -- the output of the membership program
  obtain ⟨o, ho⟩ : ∃ o, Q.outs = [o] := by
    have hl1 : (Q.eval (liftElts hv ρ pres)).length = 1 := by rw [hy]; rfl
    simp only [SLP.eval, List.length_map] at hl1
    match h : Q.outs, hl1 with
    | [o], _ => exact ⟨o, rfl⟩
  have hoQ : o < Q.instrs.length := hwf.2 o (by rw [ho]; simp)
  have hrep := h3 o hoQ
  rw [vals_liftPos hpres hv hl] at hrep
  have hyv : (SLP.run (liftElts hv ρ pres) [] Q.instrs).getD o 1 = y := by
    have : Q.eval (liftElts hv ρ pres) = [(SLP.run (liftElts hv ρ pres) [] Q.instrs).getD o 1] := by
      simp [SLP.eval, SLP.values, ho]
    rw [hy] at this
    exact (List.singleton_inj.1 this).symm
  rw [hyv] at hrep
  have hgi : i < (sElts hv ρ).length := by rw [length_sElts]; exact hi
  obtain ⟨l', h1', h2', h3', h4'⟩ := mulInv_rep h1 hrep hgi
  refine ⟨l', (List.prefix_append _ _).trans h1', h2', by rw [h3', h2]; omega, ?_⟩
  rw [sElts_getElem hv hi] at h4'
  rw [hd]
  show RepBy _ _ (SemidirectProduct.inl (Multiplicative.ofAdd _))
  rw [← eq_inl_of_right hr1]
  exact h4'

/-- The vectors of the relator values and corrections. -/
noncomputable def vecsT (memb : PermGrp × List ℕ → Option SLP)
    (pres : QuotGrp → ElemsOut × List QuotGrp.Word) (I : AffGroupInst) :
    List (Fin I.n → ZMod I.p) :=
  (relVecs memb pres I ++ corrVecs memb pres I).map (decVec (decFp I.p) I.n)

include hmemb hpres hv hρ in
/-- **The starting program with the relator values and the corrections.** -/
theorem start_rep : ∃ l, Good (sElts hv ρ) (baseProg pres I) l ∧
    l.length ≤ (baseProg pres I).length + ((presOut pres I).2.map fun r => 1 + 3 * r.length).sum +
      (I.sGens.map fun q => (corrSLP memb pres I q).instrs.length + 3).sum ∧
    RepVecs (ρ := ρ) (sElts hv ρ) l (vecsT memb pres I) := by
  have hb := good_base hpres hv (ρ := ρ)
  -- the relators
  obtain ⟨l₁, h1, h2, h3, h4⟩ := ext_list (β := QuotGrp.Word)
    (fun r => inlV (ρ := ρ) (decVec (decFp I.p) I.n (affWord (lsPar I) (lifts memb pres I) r).1))
    (fun r => 1 + 3 * r.length) (presOut pres I).2
    (fun l hl r hr => rel_step hmemb hpres hv hρ hl hr) _ hb
  -- the corrections
  obtain ⟨l₂, h1', h2', h3', h4'⟩ := ext_list
    (fun i : Fin I.sGens.length => inlV (ρ := ρ) (decVec (decFp I.p) I.n
      (corrVec memb pres I I.sGens[i])))
    (fun i : Fin I.sGens.length => (corrSLP memb pres I I.sGens[i]).instrs.length + 3)
    (List.finRange I.sGens.length)
    (fun l hl i _ => corr_step hmemb hpres hv hρ hl i.2) _ h2
  have hsum : ((List.finRange I.sGens.length).map fun i : Fin I.sGens.length =>
      (corrSLP memb pres I I.sGens[i]).instrs.length + 3).sum =
      (I.sGens.map fun q => (corrSLP memb pres I q).instrs.length + 3).sum := by
    have h := List.map_getElem_finRange I.sGens
    conv_rhs => rw [← h, List.map_map]
    rfl
  refine ⟨l₂, h2', by rw [← hsum]; omega, fun v hv' => ?_⟩
  simp only [vecsT, relVecs, corrVecs, List.map_append, List.map_map, List.mem_append,
    List.mem_map, Function.comp_apply] at hv'
  rcases hv' with ⟨r, hr, rfl⟩ | ⟨q, hq, rfl⟩
  · exact (h4 r hr).mono h1'
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact h4' ⟨i, hi⟩ (List.mem_finRange _)

include hmemb hpres hv hρ in
/-- **Every translation of `S` is computed by a short straight-line program** in the generators of
`S` (`transport:local-size`, item (i), with `transport:local-size`): of length at most
`wordBound memb pres I`. -/
theorem kerVec_slp {v : Fin I.n → ZMod I.p}
    (hvS : SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ I.pairGroup ρ I.sGens) :
    ∃ P : SLP, P.WellFormed I.sGens.length ∧ P.instrs.length ≤ wordBound memb pres I ∧
      P.eval (sElts hv ρ) = [SemidirectProduct.inl (Multiplicative.ofAdd v)] := by
  have := Fact.mk hv.prime
  obtain ⟨l₀, h1, h2, h3⟩ := start_rep hmemb hpres hv hρ
  obtain ⟨l₁, ws, h1', h2', h3', h4', h5', h6'⟩ :=
    closure_rep I.n l₀ (vecsT memb pres I) h1 h3 (Nat.sub_le _ _)
  -- the span of the represented vectors contains `S ∩ M`
  have hspan : v ∈ spanL (vecsT memb pres I ++ ws) := by
    obtain ⟨-, -, -, -, hmin⟩ := spanClose_spec (p := I.p) (n := I.n) (kerMats memb I)
      (relVecs memb pres I ++ corrVecs memb pres I)
    refine hmin _ (fun u hu => Submodule.subset_span ?_) (fun A hA u hu => ?_)
      ((inl_mem_iff hmemb hpres hv hρ v).1 hvS)
    · show _ ∈ vecsT memb pres I ++ ws
      exact List.mem_append_left _ (List.mem_map_of_mem hu)
    · obtain ⟨x, hx, hAx | hAx⟩ := decMat_kerMats hmemb hv hρ hA
      · rw [hAx]; exact (h6' x hx u hu).1
      · rw [hAx]; exact (h6' x hx u hu).2
  obtain ⟨l₂, -, h2'', h3'', h4''⟩ := span_rep baseProg_head h2' h3' hspan
  obtain ⟨P, hP1, hP2, hP3⟩ := slp_of_rep h2''.wf h4''
  refine ⟨P, by rwa [length_sElts] at hP1, ?_, hP3⟩
  have hvl : (vecsT memb pres I).length = (presOut pres I).2.length + I.sGens.length := by
    simp [vecsT, relVecs, corrVecs]
  have hbl : (baseProg pres I).length = 1 + (presOut pres I).1.2.instrs.length := by
    simp [baseProg]; omega
  rw [hP2]
  unfold wordBound
  rw [List.length_append, hvl] at h3''
  have : ((presOut pres I).2.length + I.sGens.length + ws.length) * I.p ≤
      ((presOut pres I).2.length + I.sGens.length + I.n) * I.p :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end Spec

end GroupIso.F2SLP
