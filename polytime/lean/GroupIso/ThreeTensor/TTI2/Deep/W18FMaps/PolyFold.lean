import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.PolyCall

/-!
# Polynomial time of the construction of the field `𝕂` in `W18FMaps.fsAlg`

Compositional certificates for the reused list operations (`entL`, `degL`, `quotA`, `tensBasis`),
the certificate of one adjunction step `tensStep`, and of the fold `kField`: its states keep a
defining polynomial with at most `cap + 2` coefficients and one recorded root with at most `cap`
coefficients per consumed polynomial, all entries at most `p + 1` (`KStInv`), so the fold has
states of polynomial size although the transport of the recorded roots is not of bounded additive
growth.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W15T23 (quotA entL degL entL_polyTime degL_polyTime quotA_polyTime)

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem entL_polyTime' {q : α → AlgInst.QuotOut} {i j : α → ℕ}
    (hq : ComputableInPolyTime q encIn AlgInst.encQuotOut)
    (hi : ComputableInPolyTime i encIn encUnary) (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => entL (q x) (i x) (j x)) encIn (encList encUnary) :=
  entL_polyTime.comp (g := fun x => (q x, i x, j x)) (hq.prod (hi.prod hj))

@[fun_prop]
theorem degL_polyTime' {q : α → AlgInst.QuotOut} {j : α → ℕ}
    (hq : ComputableInPolyTime q encIn AlgInst.encQuotOut)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => degL (q x) (j x)) encIn encUnary :=
  degL_polyTime.comp (g := fun x => (q x, j x)) (hq.prod hj)

@[fun_prop]
theorem tensBasis_polyTime' {p : α → ℕ} {G g : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hG : ComputableInPolyTime G encIn (encList encUnary))
    (hg : ComputableInPolyTime g encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => tensBasis ⟨p x, G x⟩ ⟨p x, g x⟩) encIn
      (encList QTMTInst.encFMat) :=
  tensBasis_polyTime.comp (g := fun x => (p x, G x, g x)) (hp.prod (hG.prod hg))

theorem tensQ_polyTime' {p b : α → ℕ} {G g : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hG : ComputableInPolyTime G encIn (encList encUnary))
    (hg : ComputableInPolyTime g encIn (encList encUnary))
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => tensQ ⟨p x, G x⟩ ⟨p x, g x⟩ (b x)) encIn
      AlgInst.encQuotOut := by
  unfold tensQ
  refine quotA_polyTime.comp (algInst_polyTime' hp ?_ (tensBasis_polyTime' hp hG hg) hb)
  unfold FieldPres.deg
  polytime

end Compositional

/-! ### Transport of the recorded roots -/

/-- The encoding of `(p, G, g, q, z)`. -/
noncomputable abbrev encTr : ℕ × List ℕ × List ℕ × AlgInst.QuotOut × FElt ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary)
    (encPair AlgInst.encQuotOut encFElt)))

theorem transE_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List ℕ × AlgInst.QuotOut × FElt =>
      transE ⟨x.1, x.2.1⟩ ⟨x.1, x.2.2.1⟩ x.2.2.2.1 x.2.2.2.2) encTr encFElt := by
  unfold transE FieldPres.deg
  have hl : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ × AlgInst.QuotOut × FElt =>
      (List.range (x.2.1.length - 1)).map fun a => entL x.2.2.2.1 (a * (x.2.2.1.length - 1)) 0)
      encTr (encList encFElt) := by
    refine mapWithInput (f := fun (x : ℕ × List ℕ × List ℕ × AlgInst.QuotOut × FElt) a =>
      entL x.2.2.2.1 (a * (x.2.2.1.length - 1)) 0) (by polytime) ?_
    polytime
  have hz : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ × AlgInst.QuotOut × FElt =>
      x.2.2.2.2.map fun a => [a]) encTr QTMTInst.encFVec := by
    polytime
  polytime

theorem newRoot_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List ℕ × AlgInst.QuotOut =>
      newRoot ⟨x.1, x.2.1⟩ ⟨x.1, x.2.2.1⟩ x.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary)
      AlgInst.encQuotOut))) encFElt := by
  unfold newRoot FieldPres.deg
  have hl : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ × AlgInst.QuotOut =>
      (List.range (x.2.2.1.length - 1)).map fun b => entL x.2.2.2 b 0)
      (encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary)
        AlgInst.encQuotOut))) (encList encFElt) := by
    refine mapWithInput (f := fun (x : ℕ × List ℕ × List ℕ × AlgInst.QuotOut) b =>
      entL x.2.2.2 b 0) (by polytime) ?_
    polytime
  have hr : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ × AlgInst.QuotOut =>
      (FqLA.red ⟨x.1, x.2.2.1⟩ [0, 1]).map fun a => [a])
      (encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary)
        AlgInst.encQuotOut))) QTMTInst.encFVec := by
    have := FqLA.red_polyTime (encIn := encPair encUnary (encPair (encList encUnary)
      (encPair (encList encUnary) AlgInst.encQuotOut)))
      (p := fun x : ℕ × List ℕ × List ℕ × AlgInst.QuotOut => x.1)
      (poly := fun x => x.2.2.1) (e := fun _ => [0, 1]) (by polytime) (by polytime) (by polytime)
    clear hl
    polytime
  polytime

/-! ### One adjunction step -/

/-- The encoding of the states `(G, roots)` of `kField`. -/
abbrev encKSt : List ℕ × List FElt ↪ List Bool := encPair (encList encUnary) (encList encFElt)

/-- The encoding of the inputs `((p, cap, budget), state, g)` of a step. -/
abbrev encKStep : ((ℕ × ℕ × ℕ) × (List ℕ × List FElt)) × List ℕ ↪ List Bool :=
  encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encKSt) (encList encUnary)

theorem tensStep_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × ℕ × ℕ) × (List ℕ × List FElt)) × List ℕ =>
      tensStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) encKStep encKSt := by
  have hQ : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × (List ℕ × List FElt)) × List ℕ =>
      tensQ ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩ q.1.1.2.2) encKStep AlgInst.encQuotOut :=
    tensQ_polyTime' (by polytime) (by polytime) (by polytime) (by polytime)
  have hT : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × (List ℕ × List FElt)) × List ℕ =>
      q.1.2.2.map fun z => transE ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩
        (tensQ ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩ q.1.1.2.2) z) encKStep (encList encFElt) := by
    refine mapWithInput (f := fun (q : ((ℕ × ℕ × ℕ) × (List ℕ × List FElt)) × List ℕ) z =>
      transE ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩
        (tensQ ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩ q.1.1.2.2) z) (by polytime) ?_
    have hQ' := hQ.comp (fst encKStep encFElt)
    simp only [Function.comp_def] at hQ'
    exact transE_polyTime.comp (g := fun r : (((ℕ × ℕ × ℕ) × (List ℕ × List FElt)) × List ℕ) ×
      FElt => (r.1.1.1.1, r.1.1.2.1, r.1.2,
        tensQ ⟨r.1.1.1.1, r.1.1.2.1⟩ ⟨r.1.1.1.1, r.1.2⟩ r.1.1.1.2.2, r.2))
      (by clear hQ; polytime)
  have hN := newRoot_polyTime.comp (g := fun q : ((ℕ × ℕ × ℕ) × (List ℕ × List FElt)) ×
      List ℕ => (q.1.1.1, q.1.2.1, q.2, tensQ ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩ q.1.1.2.2))
    (by polytime)
  simp only [Function.comp_def] at hN
  have e : (fun q : ((ℕ × ℕ × ℕ) × (List ℕ × List FElt)) × List ℕ =>
      tensStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) =
      fun q => if (decide (0 < q.2.length - 1) &&
          ((tensQ ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩ q.1.1.2.2).1.getD 0 0 == 1) &&
          decide (degL (tensQ ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩ q.1.1.2.2) 0 ≤ q.1.1.2.1)) then
        ((((tensQ ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩ q.1.1.2.2).2.1.getD 0 []).map
            fun a => a % max q.1.1.1 1),
          (q.1.2.2.map fun z => transE ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩
            (tensQ ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩ q.1.1.2.2) z) ++
            [newRoot ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩
              (tensQ ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩ q.1.1.2.2)])
      else (q.1.2.1, q.1.2.2 ++ [[]]) := by
    funext q
    simp only [tensStep, FieldPres.deg, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]
    exact if_congr Iff.rfl rfl rfl
  rw [e]
  refine ite' (encC := encBool) ?_ ?_ ?_
  · clear hT hN
    polytime
  · have hG : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × (List ℕ × List FElt)) × List ℕ =>
        ((tensQ ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩ q.1.1.2.2).2.1.getD 0 []).map
          fun a => a % max q.1.1.1 1) encKStep (encList encUnary) := by
      clear hT hN e
      have hl : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × (List ℕ × List FElt)) × List ℕ =>
          (tensQ ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩ q.1.1.2.2).2.1.getD 0 []) encKStep
          (encList encUnary) := by
        have h2 : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × (List ℕ × List FElt)) × List ℕ =>
            (tensQ ⟨q.1.1.1, q.1.2.1⟩ ⟨q.1.1.1, q.2⟩ q.1.1.2.2).2.1) encKStep
            (encList (encList encUnary)) :=
          (fst (encList (encList encUnary)) (encList (encList QTMTInst.encFMat))).comp
            ((snd (encList encUnary) _).comp hQ)
        exact listGetDWithInput h2 (const 0) []
      exact mapWithInput (f := fun (q : ((ℕ × ℕ × ℕ) × (List ℕ × List FElt)) × List ℕ) a =>
        a % max q.1.1.1 1) hl (by clear hl hQ; polytime)
    have hR := (listAppend encFElt).comp (hT.prod ((cons encFElt).comp (hN.prod (const []))))
    simp only [Function.comp_def] at hR
    exact hG.prod hR
  · clear hT hN hQ
    polytime

/-! ### The fold -/

/-- The invariant of the states of `kField` after `n` steps: a defining polynomial with at most
`cap + 2` coefficients and `n` recorded roots with at most `cap` coefficients, all entries at most
`p + 1`. -/
def KStInv (p cap n : ℕ) (st : List ℕ × List FElt) : Prop :=
  (∀ a ∈ st.1, a ≤ p + 1) ∧ st.1.length ≤ cap + 2 ∧ st.2.length = n ∧
    ∀ z ∈ st.2, (∀ a ∈ z, a ≤ p + 1) ∧ z.length ≤ cap

theorem length_combE (p N : ℕ) (cs : FVec) (es : List FElt) : (combE p N cs es).length = N := by
  simp [combE]

theorem foldl_mod_le' (p : ℕ) (f : ℕ → ℕ → ℕ) :
    ∀ (l : List ℕ) (a : ℕ), a ≤ p + 1 → l.foldl (fun acc i => f acc i % max p 1) a ≤ p + 1 := by
  intro l
  induction l with
  | nil => intro a ha; exact ha
  | cons c l ih =>
    intro a _
    apply ih
    dsimp only
    have := Nat.mod_lt (f a c) (Nat.lt_of_lt_of_le Nat.one_pos (le_max_right p 1))
    have : max p 1 ≤ p + 1 := max_le (Nat.le_succ p) (Nat.le_add_left 1 p)
    omega

theorem le_of_mem_combE {p N : ℕ} {cs : FVec} {es : List FElt} {a : ℕ} (ha : a ∈ combE p N cs es) :
    a ≤ p + 1 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
  exact foldl_mod_le' p _ _ 0 (Nat.zero_le _)

theorem tensStep_inv {p cap b n : ℕ} {st : List ℕ × List FElt} (g : List ℕ)
    (h : KStInv p cap n st) : KStInv p cap (n + 1) (tensStep p cap b st g) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold tensStep
  split_ifs with hc
  · obtain ⟨-, -, hd⟩ := hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
      have := Nat.mod_lt c (Nat.lt_of_lt_of_le Nat.one_pos (le_max_right p 1))
      have : max p 1 ≤ p + 1 := max_le (Nat.le_succ p) (Nat.le_add_left 1 p)
      omega
    · rw [List.length_map]
      unfold degL at hd
      omega
    · simp [h3]
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
        exact ⟨fun a ha => le_of_mem_combE ha, by rw [transE, length_combE]; exact hd⟩
      · rw [List.mem_singleton] at hz
        subst hz
        exact ⟨fun a ha => le_of_mem_combE ha, by rw [newRoot, length_combE]; exact hd⟩
  · refine ⟨h1, h2, by simp [h3], ?_⟩
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact h4 z hz
    · rw [List.mem_singleton] at hz
      subst hz
      simp

theorem length_encList_le_mul {F : Type} {encF : F ↪ List Bool} {l : List F} {c : ℕ}
    (h : ∀ k ∈ l, (encF k).length ≤ c) : (encList encF l).length ≤ l.length * (2 * c + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

/-- The size bound of the states of `kField`. -/
def kSize (p cap L : ℕ) : ℕ := 2 * ((cap + 2) * (2 * (p + 1) + 1)) + 1 +
  L * (2 * (cap * (2 * (p + 1) + 1)) + 1)

theorem length_encKSt_le {p cap n L : ℕ} {st : List ℕ × List FElt} (h : KStInv p cap n st)
    (hn : n ≤ L) : (encKSt st).length ≤ kSize p cap L := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hG := FqLA.length_encList_unary_le (l := st.1) h1
  have hz : ∀ z ∈ st.2, (encFElt z).length ≤ cap * (2 * (p + 1) + 1) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := h4 z hz
    exact (FqLA.length_encList_unary_le hz1).trans (Nat.mul_le_mul_right _ hz2)
  have hR := length_encList_le_mul (encF := encFElt) hz
  rw [length_encPair, kSize]
  have e1 : st.1.length * (2 * (p + 1) + 1) ≤ (cap + 2) * (2 * (p + 1) + 1) :=
    Nat.mul_le_mul_right _ h2
  have e2 : st.2.length * (2 * (cap * (2 * (p + 1) + 1)) + 1) ≤
      L * (2 * (cap * (2 * (p + 1) + 1)) + 1) := Nat.mul_le_mul_right _ (h3 ▸ hn)
  omega

theorem kField_polyTime {γ : Type} {encIn : γ ↪ List Bool} {p cap b : γ → ℕ}
    {gs : γ → List (List ℕ)} (hp : ComputableInPolyTime p encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary)
    (hgs : ComputableInPolyTime gs encIn (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => kField (p x) (cap x) (b x) (gs x)) encIn encKSt := by
  have hsize : ComputableInPolyTime (fun x => kSize (p x) (cap x) (gs x).length) encIn
      encUnary := by
    unfold kSize
    polytime
  have hinit : ComputableInPolyTime (fun _ : γ => (([0, 1] : List ℕ), ([] : List FElt))) encIn
      encKSt := by
    clear hsize
    polytime
  unfold kField
  exact (foldlWith_spec (par := fun x => (p x, cap x, b x)) (list := gs)
    (init := fun _ => ([0, 1], [])) (step := fun par st g => tensStep par.1 par.2.1 par.2.2 st g)
    (hp.prod (hcap.prod hb)) hgs hinit tensStep_polyTime
    (fun x consumed st => KStInv (p x) (cap x) consumed.length st)
    (fun x => ⟨by simp, by simp, rfl, by simp⟩)
    (fun x consumed st g _ h => by
      simpa only [List.length_append, List.length_singleton] using tensStep_inv g h)
    hsize.polyBounded
    (fun x consumed st hpre h => length_encKSt_le h hpre.length_le)).1

end GroupIso.W18FMaps
