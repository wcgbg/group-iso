import GroupIso.GroupIsoSec.AddKer.Spec
import Mathlib.Data.Nat.Prime.Factorial
import GroupIso.GroupIsoSec.AddKer.Alg
import GroupIso.GroupIsoSec.CohomTransport.Restrict.SLPEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# `struct:additive-kernel` in full: `log p` time and straight-line programs

`struct:additive-kernel`. The existing `GroupIso.GroupIsoSec.struct_additive_kernel` writes `p` and the
entries of the values `η(s)` in unary, and returns no straight-line programs. This file proves
the two missing clauses:

1. **Time polynomial in `|X|, |S|, m` and `log p`.** `encAddKerBin` writes `p` and the entries of
   the vectors `η(s)` in binary; the degree `|X|`, the permutations and `m` stay in unary. The key
   fact is `prime_le_degree`: if some `η(s) ≠ 0`, then `η(H)` is a nontrivial elementary abelian
   `p`-group, a quotient of `H ≤ Sym(X)`, so `p ∣ |X|!` and `p ≤ |X|`. The algorithm
   `addKerFull` therefore first tests whether all values vanish (then the answer is trivial:
   no basis, no lifts, and `ker η = H`); otherwise it clamps `p` and the entries at `|X| + 1`
   (`clampInst`), which changes nothing on valid instances, and runs the algorithm of
   `struct:additive-kernel` in unary.
2. **Straight-line programs in `S`.** The output carries a program in `S` for the lifts (each
   lift is a generator, `genSLP`) and the program of the normal closure for the kernel
   generators (`GroupIso.Cited.sims71_normalClosure` returns it).

`SpecFull` is `AddKerInst.Spec` together with the two programs.
-/

namespace GroupIso.F1Prelim

open GroupIso.GroupIsoSec GroupIso.GroupIsoSec.AddKer GroupIso.GroupIsoSec.SmallSubsetAlg
  Turing.MultiTapeTM ComputableInPolyTime

/-! ### Definitions -/

/-- The tuple encoding with `p` and the vector entries in binary. -/
abbrev encTBin : ℕ × List (List ℕ) × ℕ × ℕ × List FVec ↪ List Bool :=
  encPair encUnary (encPair (encList (encList encUnary)) (encPair encNat
    (encPair encUnary (encList (encList (encList encNat))))))

/-- **The binary encoding of instances of `struct:additive-kernel`**: the degree `|X|`, the
generators (permutations in unary, entries at most `|X|`) and `m` in unary; `p` and the entries
of the vectors `η(s)` in binary. Its length is polynomial in `|X|, |S|, m` and `log p`. -/
noncomputable def encAddKerBin : AddKerInst ↪ List Bool :=
  encOfEquiv AddKerInst.equivTuple encTBin

/-- The full output: the answer of `struct:additive-kernel` with straight-line programs in `S`
for the lifts and for the kernel generators. -/
abbrev OutFull := AddKerInst.Out × SLP × SLP

/-- The encoding of full outputs. -/
noncomputable abbrev encOutFull : OutFull ↪ List Bool :=
  encPair AddKerInst.encOut (encPair SLP.enc SLP.enc)

/-- The specification of the full output: `AddKerInst.Spec`, and the two programs compute the
lifts and the kernel generators from `S`. -/
def SpecFull (I : AddKerInst) (out : OutFull) : Prop :=
  I.Spec out.1 ∧ PermSLP I.m I.gens out.2.1 out.1.2.1 ∧ PermSLP I.m I.gens out.2.2 out.1.2.2

/-- The program listing the generators with indices `outs` among `n` generators. -/
def genSLP (n : ℕ) (outs : List ℕ) : SLP := ⟨(List.range n).map SLPInstr.gen, outs⟩

/-- All listed entries vanish. -/
def etaZero (eta : List FVec) : Bool :=
  eta.all fun v => v.all fun e => e.all fun a => !decide (0 < a)

/-- `p` and the entries clamped at `|X| + 1`. -/
def clampInst (I : AddKerInst) : AddKerInst :=
  ⟨I.m, I.gens, min (I.m + 1) I.p, I.mB,
    I.eta.map fun v => v.map fun e => e.map fun a => min (I.m + 1) a⟩

/-- The full answer on the unary instance. -/
def addKerSLP (nc : PermGrp × List (List ℕ) → ElemsOut) (I : AddKerInst) : OutFull :=
  ((basisOf I, liftsOf I, (nc (⟨I.m, I.gens⟩, relators I)).1),
    genSLP I.gens.length (selIdx I.p I.mB I.eta), (nc (⟨I.m, I.gens⟩, relators I)).2)

/-- **The algorithm of `struct:additive-kernel` in `log p` time**, given a normal closure
algorithm `nc`. -/
def addKerFull (nc : PermGrp × List (List ℕ) → ElemsOut) (I : AddKerInst) : OutFull :=
  if etaZero I.eta then
    (([], [], I.gens), genSLP I.gens.length [], genSLP I.gens.length (List.range I.gens.length))
  else addKerSLP nc (clampInst I)

/-! ### The prime is at most the degree -/

/-- **If some value `η(s)` is nonzero, then `p ≤ |X|`**: the value has order `p`, which divides
the order of `s ∈ Sym(X)`, hence `|X|!`. -/
theorem prime_le_degree {I : AddKerInst} (hp : I.p.Prime) (hP : PermsOK I.m I.gens)
    (hlen : I.eta.length = I.gens.length)
    {η : genGroup I.m I.gens →* Multiplicative (Fin I.mB → ZMod I.p)} (hη : I.EtaOK η)
    {k : ℕ} (hk : k < I.gens.length) (hne : decVec (decFp I.p) I.mB (I.eta.getD k []) ≠ 0) :
    I.p ≤ I.m := by
  have := Fact.mk hp
  set x := η (gen hP k) with hx
  have hxv : x.toAdd = decVec (decFp I.p) I.mB (I.eta.getD k []) := eta_gen hP hlen hη hk
  have hord : orderOf x = I.p := by
    refine orderOf_eq_prime ?_ ?_
    · apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      funext i
      simp
    · intro h1
      apply hne
      rw [← hxv, h1, toAdd_one]
  have h1 : I.p ∣ orderOf (gen hP k) := hord ▸ orderOf_map_dvd η (gen hP k)
  have h2 : orderOf (gen hP k) ∣ Nat.factorial I.m := by
    rw [← Subgroup.orderOf_coe]
    have := orderOf_dvd_card (G := Equiv.Perm (Fin I.m)) (x := (gen hP k).1)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  exact (Nat.Prime.dvd_factorial hp).1 (h1.trans h2)

/-! ### Correctness -/

theorem etaZero_iff (eta : List FVec) :
    etaZero eta = true ↔ ∀ v ∈ eta, ∀ e ∈ v, ∀ a ∈ e, a = 0 := by
  simp [etaZero]

/-- `clampInst` is the identity on instances with `p ≤ |X|` and entries below `p`. -/
theorem clampInst_eq {I : AddKerInst} (hpm : I.p ≤ I.m)
    (hwf : ∀ v ∈ I.eta, WellFormedVec I.p 1 I.mB v) : clampInst I = I := by
  obtain ⟨m, gens, p, mB, eta⟩ := I
  simp only [clampInst, AddKerInst.mk.injEq, true_and]
  refine ⟨min_eq_right (by simp only at hpm; omega), ?_⟩
  conv_rhs => rw [← List.map_id eta]
  refine List.map_congr_left fun v hv => ?_
  conv_rhs => rw [← List.map_id v]
  refine List.map_congr_left fun e he => ?_
  conv_rhs => rw [← List.map_id e]
  refine List.map_congr_left fun a ha => ?_
  have := (hwf v hv).2 e he |>.2 a ha
  simp only at hpm this
  simp only [id]
  omega

section Run

variable {G : Type*} [Group G]

theorem run_append' (gens : List G) : ∀ (vals : List G) (l₁ l₂ : List SLPInstr),
    SLP.run gens vals (l₁ ++ l₂) = SLP.run gens (SLP.run gens vals l₁) l₂
  | vals, [], l₂ => rfl
  | vals, ins :: l₁, l₂ => by
    rw [List.cons_append, SLP.run, SLP.run, run_append' gens _ l₁ l₂]

/-- Running the generator instructions lists the generators. -/
theorem run_gens (gens : List G) : ∀ k ≤ gens.length,
    SLP.run gens [] ((List.range k).map SLPInstr.gen) = gens.take k
  | 0, _ => by simp [SLP.run]
  | k + 1, hk => by
    rw [List.range_succ, List.map_append, run_append', run_gens gens k (by omega)]
    simp only [List.map_cons, List.map_nil, SLP.run, SLPInstr.step]
    rw [List.getD_eq_getElem _ _ (by omega), List.take_succ_eq_append_getElem (by omega)]

theorem eval_genSLP (gens : List G) (outs : List ℕ) :
    (genSLP gens.length outs).eval gens = outs.map fun o => gens.getD o 1 := by
  simp only [SLP.eval, SLP.values, genSLP]
  rw [run_gens gens _ le_rfl, List.take_length]

end Run

theorem permSLP_genSLP {m : ℕ} {gens : List (List ℕ)} (hP : PermsOK m gens) {outs : List ℕ}
    (houts : ∀ o ∈ outs, o < gens.length) :
    PermSLP m gens (genSLP gens.length outs) (outs.map fun o => gens.getD o []) := by
  refine ⟨⟨fun i hi => ?_, fun o ho => ?_⟩, outs.map fun o => decPerm m (gens.getD o []), ?_, ?_⟩
  · simp only [genSLP, List.getElem_map, List.getElem_range, SLPInstr.WellFormed]
    simpa [genSLP] using hi
  · simpa [genSLP] using houts o ho
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun o ho => ?_
    have hl := houts o ho
    rw [List.getD_eq_getElem _ _ hl]
    obtain ⟨σ, hσ⟩ := hP _ (List.getElem_mem hl)
    rw [decPerm_eq hσ]
    exact hσ
  · have := eval_genSLP (gens.map (decPerm m)) outs
    rw [List.length_map] at this
    rw [this]
    refine List.map_congr_left fun o ho => ?_
    have hl := houts o ho
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getD_eq_getElem _ _ hl,
      List.getElem_map]

/-- The full answer on a valid unary instance. -/
theorem addKerSLP_spec {nc : PermGrp × List (List ℕ) → ElemsOut} (hnc : NCSpec nc)
    (I : AddKerInst) (hI : I.Valid) : SpecFull I (addKerSLP nc I) := by
  have hspec := addKerAlg_spec hnc I hI
  obtain ⟨hp, hP, hlen, -, η, hη⟩ := hI
  have := Fact.mk hp
  refine ⟨hspec, permSLP_genSLP hP (fun o ho => hlen ▸ mem_selIdx ho), ?_⟩
  have hrel := relators_spec hP hlen hη
  have hTperm : PermsOK I.m (relators I) := fun r hr => by
    obtain ⟨σ, hσ, -⟩ := hrel r hr
    exact ⟨σ.1, hσ⟩
  have hTmem : ∀ t ∈ relators I, decPerm I.m t ∈ (⟨I.m, I.gens⟩ : PermGrp).G := by
    intro r hr
    obtain ⟨σ, hσ, -⟩ := hrel r hr
    rw [decPerm_eq hσ]
    exact σ.2
  exact (hnc ⟨I.m, I.gens⟩ (relators I) hP hTperm hTmem).1


theorem map_getD_range (l : List (List ℕ)) :
    (List.range l.length).map (fun o => l.getD o []) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ h2]

/-- When all values vanish, the trivial answer is correct. -/
theorem zero_spec {I : AddKerInst} (hI : I.Valid) (hz : ∀ v ∈ I.eta, ∀ e ∈ v, ∀ a ∈ e, a = 0) :
    SpecFull I (([], [], I.gens), genSLP I.gens.length [],
      genSLP I.gens.length (List.range I.gens.length)) := by
  obtain ⟨hp, hP, hlen, -, -⟩ := hI
  have := Fact.mk hp
  refine ⟨fun η hη => ?_, ?_, ?_⟩
  · have hdec : ∀ k, decVec (decFp I.p) I.mB (I.eta.getD k []) = 0 := by
      intro k
      funext i
      simp only [decVec, decFp, Pi.zero_apply]
      by_cases hk : k < I.eta.length
      · rw [List.getD_eq_getElem _ _ hk]
        set v := I.eta[k]
        by_cases hi : (i : ℕ) < v.length
        · rw [List.getD_eq_getElem _ _ hi]
          have h := hz v (List.getElem_mem hk) _ (List.getElem_mem hi)
          cases he : v[(i : ℕ)] with
          | nil => simp
          | cons a e => rw [he] at h; simp [h a (by simp)]
        · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; simp
      · rw [List.getD_eq_default _ _ (not_lt.1 hk)]; simp
    have hη1 : η = 1 := by
      refine MonoidHom.eq_of_eqOn_dense (closure_gen hP) ?_
      rintro _ ⟨k, rfl⟩
      apply Multiplicative.toAdd.injective
      rw [eta_gen hP hlen hη k.isLt, hdec]
      rfl
    subst hη1
    have : IsEmpty (Fin ([] : List FVec).length) := Fin.isEmpty'
    refine ⟨linearIndependent_empty_type, ?_, ⟨[], List.Forall₂.nil, List.Forall₂.nil⟩, ?_⟩
    · have h1 : {v | ∃ w ∈ ([] : List FVec), decVec (decFp I.p) I.mB w = v} = ∅ := by simp
      rw [h1, Submodule.span_empty]
      symm
      rw [Submodule.span_eq_bot]
      rintro _ ⟨h, rfl⟩
      rfl
    · refine ⟨I.gens.map (decPerm I.m), ?_, fun g => ?_⟩
      · rw [List.forall₂_map_right_iff]
        refine List.forall₂_same.2 fun l hl => ?_
        obtain ⟨σ, hσ⟩ := hP l hl
        rw [decPerm_eq hσ]; exact hσ
      · rw [← genGroup_eq_closure_decPerm hP]
        exact ⟨fun hg => ⟨⟨g, hg⟩, rfl, rfl⟩, fun ⟨h, hh, _⟩ => hh ▸ h.2⟩
  · exact permSLP_genSLP hP (by simp)
  · have := permSLP_genSLP hP (outs := List.range I.gens.length) (fun o ho => List.mem_range.1 ho)
    rwa [map_getD_range] at this

/-- **Correctness of `addKerFull`.** -/
theorem addKerFull_spec {nc : PermGrp × List (List ℕ) → ElemsOut} (hnc : NCSpec nc)
    (I : AddKerInst) (hI : I.Valid) : SpecFull I (addKerFull nc I) := by
  unfold addKerFull
  split
  · next h => exact zero_spec hI ((etaZero_iff _).1 h)
  · next h =>
    have hI' := hI
    obtain ⟨hp, hP, hlen, hwf, η, hη⟩ := hI'
    have := Fact.mk hp
    have hpm : I.p ≤ I.m := by
      rw [etaZero_iff] at h
      push Not at h
      obtain ⟨v, hv, e, he, a, ha, ha0⟩ := h
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have hwf' := hwf _ hv
      have hlt := (hwf'.2 _ he).2 a ha
      have h1 := (hwf'.2 _ he).1
      have hea : I.eta[k][i] = [a] := by
        match hh : I.eta[k][i], h1, ha with
        | [b], _, hb => rw [List.mem_singleton.1 hb]
      refine prime_le_degree hp hP hlen hη (k := k) (hlen ▸ hk) fun h0 => ha0 ?_
      have := congrFun h0 ⟨i, hwf'.1 ▸ hi⟩
      simp only [decVec, decFp, Pi.zero_apply] at this
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hi, hea] at this
      simp only [List.headD_cons] at this
      rw [ZMod.natCast_eq_zero_iff] at this
      exact Nat.eq_zero_of_dvd_of_lt this hlt
    rw [clampInst_eq hpm hwf]
    exact addKerSLP_spec hnc I hI


/-! ### Polynomial time -/

/-- `min b a` with `b` in unary and `a` in binary, in unary. -/
theorem clamp_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => min x.1 x.2)
    (encPair encUnary encNat) encUnary := by
  have hbits := (of_eq (f := encNat) (encOut := encBits) fun _ => rfl).comp
    (snd encUnary encNat)
  have h := bitsBoundedBinaryValueWithInput (fst encUnary encNat) (bitsReverse.comp hbits)
  convert h using 1
  funext a
  simp only [Function.comp_apply, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits]

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem clamp_polyTime' {b a : γ → ℕ} (hb : ComputableInPolyTime b enc encUnary)
    (ha : ComputableInPolyTime a enc encNat) :
    ComputableInPolyTime (fun x => min (b x) (a x)) enc encUnary :=
  clamp_polyTime.comp (g := fun x => (b x, a x)) (hb.prod ha)

end Compositional

theorem gen_polyTime : ComputableInPolyTime SLPInstr.gen encUnary SLPInstr.enc := by
  have h : ComputableInPolyTime (fun i : ℕ => (some (Sum.inl i) : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)))
      encUnary GroupIso.GroupIsoSec.CohomAlg2.encInsS := by
    have := sumInl encUnary (encSum (encPair encUnary encUnary) encUnary)
    polytime
  exact h.of_enc_eq fun _ => rfl

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem gen_polyTime' {i : γ → ℕ} (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => SLPInstr.gen (i x)) enc SLPInstr.enc :=
  gen_polyTime.comp hi

end Compositional

theorem genSLP_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => genSLP x.1 x.2)
    (encPair encUnary (encList encUnary)) SLP.enc := by
  have hi : ComputableInPolyTime (fun x : ℕ × List ℕ => (List.range x.1).map SLPInstr.gen)
      (encPair encUnary (encList encUnary)) (encList SLPInstr.enc) := by
    polytime
  exact (hi.prod (snd _ _)).of_enc_eq fun _ => rfl

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem genSLP_polyTime' {n : γ → ℕ} {outs : γ → List ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (ho : ComputableInPolyTime outs enc (encList encUnary)) :
    ComputableInPolyTime (fun x => genSLP (n x) (outs x)) enc SLP.enc :=
  genSLP_polyTime.comp (g := fun x => (n x, outs x)) (hn.prod ho)

end Compositional

theorem tupleBin_polyTime : ComputableInPolyTime AddKerInst.equivTuple encAddKerBin encTBin :=
  ComputableInPolyTime.of_eq fun _ => by rw [encAddKerBin, encOfEquiv_apply]

theorem tuple_polyTime : ComputableInPolyTime AddKerInst.equivTuple AddKerInst.enc encT :=
  ComputableInPolyTime.of_eq fun _ => by rw [AddKerInst.enc, encOfEquiv_apply]

theorem ofTuple_polyTime : ComputableInPolyTime AddKerInst.equivTuple.symm encT AddKerInst.enc :=
  ComputableInPolyTime.of_eq fun _ => by
    rw [AddKerInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem clampInst_polyTime : ComputableInPolyTime clampInst encAddKerBin AddKerInst.enc := by
  have h : ComputableInPolyTime (fun t : ℕ × List (List ℕ) × ℕ × ℕ × List FVec =>
      ((t.1, t.2.1, min (t.1 + 1) t.2.2.1, t.2.2.2.1,
        t.2.2.2.2.map fun v => v.map fun e => e.map fun a => min (t.1 + 1) a) :
          ℕ × List (List ℕ) × ℕ × ℕ × List FVec)) encTBin encT := by
    polytime
  exact ofTuple_polyTime.comp (h.comp tupleBin_polyTime)

theorem addKerSLP_polyTime {nc : PermGrp × List (List ℕ) → ElemsOut}
    (hnc : ComputableInPolyTime nc (encPair PermGrp.enc encPermLs) encElemsOut) :
    ComputableInPolyTime (addKerSLP nc) AddKerInst.enc encOutFull := by
  have hA := addKerAlg_polyTime hnc
  have hparts := tupleParts_polyTime.comp tuple_polyTime
  have hg : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
      PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  let encP := encPair (encPair (encList encFVec) encPermLs)
    (encPair (encPair encUnary encPermLs) encPermLs)
  have hq1 : ComputableInPolyTime
      (fun q : (List FVec × List (List ℕ)) × ((ℕ × List (List ℕ)) × List (List ℕ)) =>
        (PermGrp.equivTuple.symm q.2.1, q.2.2)) encP (encPair PermGrp.enc encPermLs) :=
    (hg.comp (g := fun q : (List FVec × List (List ℕ)) × ((ℕ × List (List ℕ)) × List (List ℕ)) =>
      q.2.1) (snd _ _).fst').prod (snd _ _).snd'
  have hC : ComputableInPolyTime (fun I : AddKerInst => (nc (⟨I.m, I.gens⟩, relators I)).2)
      AddKerInst.enc SLP.enc :=
    (ComputableInPolyTime.snd _ _).comp ((hnc.comp hq1).comp hparts)
  have hgens : ComputableInPolyTime (fun I : AddKerInst => I.gens) AddKerInst.enc
      (encList (encList encUnary)) := (snd _ _).fst'.comp tuple_polyTime
  have hp : ComputableInPolyTime (fun I : AddKerInst => I.p) AddKerInst.enc encUnary :=
    (snd _ _).snd'.fst'.comp tuple_polyTime
  have hmB : ComputableInPolyTime (fun I : AddKerInst => I.mB) AddKerInst.enc encUnary :=
    (snd _ _).snd'.snd'.fst'.comp tuple_polyTime
  have heta : ComputableInPolyTime (fun I : AddKerInst => I.eta) AddKerInst.enc
      (encList encFVec) := (snd _ _).snd'.snd'.snd'.comp tuple_polyTime
  have hB : ComputableInPolyTime (fun I : AddKerInst =>
      genSLP I.gens.length (selIdx I.p I.mB I.eta)) AddKerInst.enc SLP.enc :=
    genSLP_polyTime' ((length_list _).comp' hgens) (selIdx_polyTime' hp hmB heta)
  exact hA.prod (hB.prod hC)

/-- **`addKerFull` is polynomial-time in the binary encoding.** -/
theorem addKerFull_polyTime {nc : PermGrp × List (List ℕ) → ElemsOut}
    (hnc : ComputableInPolyTime nc (encPair PermGrp.enc encPermLs) encElemsOut) :
    ComputableInPolyTime (addKerFull nc) encAddKerBin encOutFull := by
  have hgens : ComputableInPolyTime (fun I : AddKerInst => I.gens) encAddKerBin
      (encList (encList encUnary)) := (snd _ _).fst'.comp tupleBin_polyTime
  have heta : ComputableInPolyTime (fun I : AddKerInst => I.eta) encAddKerBin
      (encList (encList (encList encNat))) := (snd _ _).snd'.snd'.snd'.comp tupleBin_polyTime
  have hz : ComputableInPolyTime (fun I : AddKerInst => etaZero I.eta) encAddKerBin encBool := by
    unfold etaZero
    polytime
  have hlen : ComputableInPolyTime (fun I : AddKerInst => I.gens.length) encAddKerBin encUnary :=
    (length_list _).comp' hgens
  have h2 : ComputableInPolyTime (fun I : AddKerInst =>
      (([] : List FVec), ([] : List (List ℕ)), I.gens)) encAddKerBin AddKerInst.encOut :=
    (const _).prod ((const _).prod hgens)
  have ht : ComputableInPolyTime (fun I : AddKerInst =>
      ((([] : List FVec), ([] : List (List ℕ)), I.gens), genSLP I.gens.length [],
        genSLP I.gens.length (List.range I.gens.length))) encAddKerBin encOutFull :=
    h2.prod ((genSLP_polyTime' hlen (const _)).prod (genSLP_polyTime' hlen (range.comp' hlen)))
  have hn := (addKerSLP_polyTime hnc).comp clampInst_polyTime
  exact ComputableInPolyTime.ite' hz ht hn

end GroupIso.F1Prelim
