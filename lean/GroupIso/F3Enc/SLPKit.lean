import GroupIso.Deg2.Cl2.LiftSLP
import GroupIso.F2SLP.SLPCompose

/-!
# Building straight-line programs

Supporting definitions for the output convention of `prelim:group-encoding` ("All subgroup generators,
witnesses, and kernel elements are returned in the original group encoding, with straight-line
programs in `𝒮`"), with straight-line programs as defined at `prelim:permutation-model`. Programs are
built from pieces, in polynomial time:

* `oneP`, `genP n j`: the identity, and the generator `j` among `n` (the identity when `j ≥ n`);
* `invP P`: the inverse of the (first) output of `P`;
* `prodP Ps`: the product of all outputs of the programs `Ps`, in order (`W3Cl.catN` followed by
  a chain of products);
* `headP P`: the first output of `P` (the identity when there is none);
* `composeP P Q`: `Q` run on the outputs of `P` (`prelim:permutation-model`: the same instructions
  evaluate any other listed elements);
* `sanitize n P`: a well-formed program over `n` generators with the same outputs as `P` on any `n`
  generators (references out of range read the identity, as in `SLP.eval`).

`Cmp gs P xs`: `P` is well formed for the generators `gs` and computes `xs` from them. Each
construction comes with its `Cmp` rule and a polynomial-time certificate.
-/

namespace GroupIso.F3Enc

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Definitions -/

/-- `P` is a well-formed program in the generators `gs`, with outputs `xs`. -/
def Cmp {G : Type*} [Group G] (gs : List G) (P : SLP) (xs : List G) : Prop :=
  P.WellFormed gs.length ∧ P.eval gs = xs

/-- The identity. -/
def oneP : SLP := ⟨[.one], [0]⟩

/-- The generator `j` among `n` generators (the identity if `j ≥ n`). -/
def genP (n j : ℕ) : SLP := ⟨[if j < n then .gen j else .one], [0]⟩

/-- The inverse of the first output. -/
def invP (P : SLP) : SLP := ⟨P.instrs ++ [.inv (P.outs.headD 0)], [P.instrs.length]⟩

/-- The products onto the value at position `a` of the values at positions `qs`, placed from
position `L` on (`F2SLP.mulChain`, written as a map). -/
def chainM (a L : ℕ) (qs : List ℕ) : List SLPInstr :=
  (List.range qs.length).map fun k => .mul (if 0 < k then L + k - 1 else a) (qs.getD k 0)

/-- The product of all outputs of `R`. -/
def prodOf (R : SLP) : SLP :=
  ⟨R.instrs ++ (.one :: chainM R.instrs.length (R.instrs.length + 1) R.outs),
    [R.instrs.length + R.outs.length]⟩

/-- **The product of all outputs of the programs `Ps`**, in order. -/
def prodP (Ps : List SLP) : SLP := prodOf (Deg2.W3Cl.catN Ps)

/-- The first output of `P` (the identity if there is none). -/
def headP (P : SLP) : SLP := prodP [⟨P.instrs, P.outs.take 1⟩]

/-- Substitution of the positions `pos` for the generators, after `o` values. -/
def substJ (pos : List ℕ) (o : ℕ) : SLPInstr → SLPInstr
  | .gen j => if j < pos.length then .mul (pos.getD j 0) 0 else .one
  | .one => .one
  | .mul j k => .mul (j + o) (k + o)
  | .inv j => .inv (j + o)

/-- **`Q` run on the outputs of `P`.** -/
def composeP (P Q : SLP) : SLP :=
  ⟨(.one :: P.instrs.map (Deg2.W3Cl.shiftI 1)) ++
      Q.instrs.map (substJ (P.outs.map (· + 1)) (P.instrs.length + 1)),
    Q.outs.map (· + (P.instrs.length + 1))⟩

/-- A reference below `pos`, or `0`. -/
def fixRef (pos j : ℕ) : ℕ := if j < pos then j else 0

/-- An instruction at position `pos` made well formed for `n` generators. -/
def fixI (n pos : ℕ) : SLPInstr → SLPInstr
  | .gen j => if j < n then .gen j else .one
  | .one => .one
  | .mul j k => .mul (fixRef pos j) (fixRef pos k)
  | .inv j => .inv (fixRef pos j)

/-- **A well-formed program over `n` generators with the same outputs** (a `one` at position `0`
replaces every reference out of range). -/
def sanitize (n : ℕ) (P : SLP) : SLP :=
  ⟨.one :: (List.range P.instrs.length).map
      (fun i => fixI n (i + 1) (Deg2.W3Cl.shiftI 1 (P.instrs.getD i .one))),
    P.outs.map fun o => if o < P.instrs.length then o + 1 else 0⟩

/-! ### Semantics -/

section Sem

variable {G : Type*} [Group G]

theorem values_length (gs : List G) (P : SLP) : (P.values gs).length = P.instrs.length := by
  simp [SLP.values, F2SLP.run_length]

theorem cmp_oneP (gs : List G) : Cmp gs oneP [1] :=
  ⟨⟨fun i hi => by simp [oneP] at hi; subst hi; trivial, fun o ho => by simp [oneP] at ho; simp [ho, oneP]⟩,
    by simp [oneP, SLP.eval, SLP.values, SLP.run, SLPInstr.step]⟩

theorem cmp_genP (gs : List G) (j : ℕ) : Cmp gs (genP gs.length j) [gs.getD j 1] := by
  refine ⟨⟨fun i hi => ?_, fun o ho => ?_⟩, ?_⟩
  · simp [genP] at hi; subst hi
    by_cases h : j < gs.length <;> simp [genP, h, SLPInstr.WellFormed]
  · simp [genP] at ho; simp [ho, genP]
  · by_cases h : j < gs.length
    · simp [genP, h, SLP.eval, SLP.values, SLP.run, SLPInstr.step]
    · simp [genP, h, SLP.eval, SLP.values, SLP.run, SLPInstr.step]

theorem cmp_invP {gs : List G} {P : SLP} {x : G} (h : Cmp gs P [x]) : Cmp gs (invP P) [x⁻¹] := by
  obtain ⟨⟨hw, ho⟩, he⟩ := h
  have hout : P.outs.length = 1 := by
    have := congrArg List.length he; simpa [SLP.eval] using this
  obtain ⟨o, ho1⟩ : ∃ o, P.outs = [o] := by
    rcases hP : P.outs with _ | ⟨o, _ | ⟨o', t⟩⟩ <;> rw [hP] at hout <;> simp at hout
    exact ⟨o, rfl⟩
  have hoL : o < P.instrs.length := ho o (by rw [ho1]; simp)
  have hx : (P.values gs).getD o 1 = x := by
    have := he; simp [SLP.eval, ho1] at this; exact this
  refine ⟨⟨fun i hi => ?_, fun o' ho' => ?_⟩, ?_⟩
  · simp only [invP, List.length_append, List.length_singleton] at hi
    simp only [invP]
    by_cases hiL : i < P.instrs.length
    · rw [List.getElem_append_left hiL]; exact hw i hiL
    · have : i = P.instrs.length := by omega
      subst this
      simp [ho1, SLPInstr.WellFormed, hoL]
  · simp [invP] at ho'; simp [ho', invP]
  · simp only [invP, SLP.eval, SLP.values, List.map_cons, List.map_nil]
    rw [F2SLP.run_append]
    simp only [SLP.run, ho1, List.headD_cons, SLPInstr.step]
    have hl : (SLP.run gs [] P.instrs).length = P.instrs.length := values_length gs P
    rw [← hl, F2SLP.getD_concat_last]
    exact congrArg (fun y => [y⁻¹]) hx

theorem chainM_eq (qs : List ℕ) : ∀ a L, chainM a L qs = F2SLP.mulChain a L qs := by
  induction qs with
  | nil => intro a L; rfl
  | cons q qs ih =>
    intro a L
    rw [F2SLP.mulChain, ← ih]
    simp only [chainM, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    simp

theorem cmp_prodOf {gs : List G} {R : SLP} {xs : List G} (h : Cmp gs R xs) :
    Cmp gs (prodOf R) [xs.prod] := by
  obtain ⟨⟨hw, ho⟩, he⟩ := h
  set L := R.instrs.length
  have hwf : F2SLP.WF gs.length 0 R.instrs := fun i hi => by simpa using hw i hi
  refine ⟨F2SLP.wellFormed_of_WF ?_ ?_, ?_⟩
  · refine F2SLP.WF_append hwf (F2SLP.WF_cons (by trivial) ?_)
    rw [chainM_eq]
    simpa using F2SLP.WF_mulChain (k := gs.length) R.outs L (L + 1) (by omega)
      fun q hq => by have := ho q hq; omega
  · intro o h'
    simp only [prodOf, List.mem_singleton] at h'
    subst h'
    simp [prodOf, chainM]
  · simp only [prodOf, SLP.eval, SLP.values, List.map_cons, List.map_nil, List.cons.injEq,
      and_true]
    rw [F2SLP.run_append, F2SLP.run_cons, chainM_eq]
    set V := SLP.run gs [] R.instrs
    have hV : V.length = L := values_length gs R
    have hrun := F2SLP.run_mulChain gs R.outs (V ++ [SLPInstr.one.step gs V]) L
      (by simp [hV]) (fun q hq => by
        have := ho q hq; simp only [List.length_append, List.length_singleton, hV]; omega)
    have hlen : (V ++ [SLPInstr.one.step gs V]).length = L + 1 := by simp [hV]
    rw [hlen] at hrun
    have hpos : F2SLP.chainPos L (L + 1) R.outs = L + R.outs.length := by
      unfold F2SLP.chainPos
      split_ifs with h0
      · simp [h0]
      · have : 0 < R.outs.length := List.length_pos_iff.2 h0
        omega
    rw [hpos] at hrun
    rw [hrun]
    have h1 : (V ++ [SLPInstr.one.step gs V]).getD L 1 = 1 := by
      rw [← hV, F2SLP.getD_concat_last]; rfl
    rw [h1, one_mul, ← he]
    simp only [SLP.eval, SLP.values]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    exact List.getD_append _ _ _ _ (by rw [hV]; exact ho q hq)

theorem cmp_catN {gs : List G} : ∀ {Ps : List SLP} {xss : List (List G)},
    List.Forall₂ (Cmp gs) Ps xss → Cmp gs (Deg2.W3Cl.catN Ps) xss.flatten
  | [], [], _ => ⟨⟨fun i hi => absurd hi (by simp [Deg2.W3Cl.catN]),
      fun o ho => by simp [Deg2.W3Cl.catN] at ho⟩, by simp [Deg2.W3Cl.catN, SLP.eval]⟩
  | P :: Ps, xs :: xss, List.Forall₂.cons h hs => by
    obtain ⟨hw, he⟩ := cmp_catN hs
    rw [Deg2.W3Cl.catN_cons, List.flatten_cons]
    exact ⟨Deg2.W3Cl.wf_cat2 h.1 hw, by rw [Deg2.W3Cl.eval_cat2 _ h.1.2, h.2, he]⟩

/-- **The product of the outputs.** -/
theorem cmp_prodP {gs : List G} {Ps : List SLP} {xss : List (List G)}
    (h : List.Forall₂ (Cmp gs) Ps xss) : Cmp gs (prodP Ps) [(xss.map List.prod).prod] := by
  have := cmp_prodOf (cmp_catN h)
  rwa [List.prod_flatten] at this

/-- The product of single outputs. -/
theorem cmp_prodP' {gs : List G} {Ps : List SLP} {xs : List G}
    (h : List.Forall₂ (fun P x => Cmp gs P [x]) Ps xs) : Cmp gs (prodP Ps) [xs.prod] := by
  have h' : List.Forall₂ (Cmp gs) Ps (xs.map fun x => [x]) := by
    rw [List.forall₂_map_right_iff]; exact h
  have := cmp_prodP h'
  simpa [List.map_map, Function.comp_def] using this

theorem cmp_headP {gs : List G} {P : SLP} {xs : List G} (h : Cmp gs P xs) :
    Cmp gs (headP P) [xs.headD 1] := by
  obtain ⟨⟨hw, ho⟩, he⟩ := h
  have h1 : Cmp gs ⟨P.instrs, P.outs.take 1⟩ (xs.take 1) :=
    ⟨⟨hw, fun o h' => ho o (List.mem_of_mem_take h')⟩, by
      rw [← he]
      show (P.outs.take 1).map (fun o => (SLP.run gs [] P.instrs).getD o 1) =
        (P.outs.map (fun o => (SLP.run gs [] P.instrs).getD o 1)).take 1
      rw [List.map_take]⟩
  have := cmp_prodP (xss := [xs.take 1]) (List.Forall₂.cons h1 List.Forall₂.nil)
  have e : ([xs.take 1].map List.prod).prod = xs.headD 1 := by
    rcases xs with _ | ⟨x, t⟩ <;> simp
  rwa [e] at this

theorem substJ_eq (pos : List ℕ) (o : ℕ) (ins : SLPInstr) :
    substJ pos o ins = F2SLP.substI pos o ins := by
  cases ins with
  | gen j =>
    simp only [substJ, F2SLP.substI]
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ h]
    · rfl
  | _ => rfl

theorem shiftI_eq (s : ℕ) (ins : SLPInstr) : Deg2.W3Cl.shiftI s ins = F2SLP.shiftI s ins := by
  cases ins <;> rfl

/-- **Composition**: `Q` run on the outputs of `P`. -/
theorem cmp_composeP {gs ys zs : List G} {P Q : SLP} (hP : Cmp gs P ys) (hQ : Cmp ys Q zs) :
    Cmp gs (composeP P Q) zs := by
  obtain ⟨⟨hw, ho⟩, he⟩ := hP
  obtain ⟨⟨hwQ, hoQ⟩, heQ⟩ := hQ
  set L := P.instrs.length
  have hpos : ∀ q ∈ P.outs.map (· + 1), q < L + 1 := by
    intro q hq
    obtain ⟨o, hoP, rfl⟩ := List.mem_map.1 hq
    have := ho o hoP; omega
  have hshift : (P.instrs.map (Deg2.W3Cl.shiftI 1)) = P.instrs.map (F2SLP.shiftI 1) :=
    List.map_congr_left fun ins _ => shiftI_eq 1 ins
  have hsubst : Q.instrs.map (substJ (P.outs.map (· + 1)) (L + 1)) =
      Q.instrs.map (F2SLP.substI (P.outs.map (· + 1)) (L + 1)) :=
    List.map_congr_left fun ins _ => substJ_eq _ _ ins
  have hwfP : F2SLP.WF gs.length 0 P.instrs := fun i hi => by simpa using hw i hi
  have hwfQ : F2SLP.WF ys.length 0 Q.instrs := fun i hi => by simpa using hwQ i hi
  -- the values of the first part
  set V : List G := 1 :: P.values gs
  have hV : V.length = L + 1 := by simp [V, values_length, L]
  have hrun1 : SLP.run gs [] (SLPInstr.one :: P.instrs.map (F2SLP.shiftI 1)) = V := by
    rw [F2SLP.run_cons]
    have := F2SLP.run_shift gs [SLPInstr.one.step gs []] P.instrs []
    simpa [SLPInstr.step, V, SLP.values] using this
  have hys : (P.outs.map (· + 1)).map (fun q => V.getD q 1) = ys := by
    rw [← he, List.map_map]
    simp [SLP.eval, V, Function.comp_def]
  refine ⟨F2SLP.wellFormed_of_WF ?_ ?_, ?_⟩
  · refine F2SLP.WF_append (F2SLP.WF_cons (by trivial) ?_) ?_
    · rw [← hshift] at *
      have := F2SLP.WF_shift (o := 1) hwfP
      rw [hshift]; exact this
    · simp only [List.length_cons, List.length_map, zero_add]
      rw [hsubst]
      exact F2SLP.WF_subst hpos (by omega) hwfQ
  · intro o h'
    simp only [composeP, List.mem_map] at h'
    obtain ⟨o', ho', rfl⟩ := h'
    have := hoQ o' ho'
    simp [composeP]; omega
  · simp only [composeP, SLP.eval, SLP.values]
    rw [F2SLP.run_append, hshift, hrun1, hsubst, ← hV]
    have := F2SLP.run_subst gs V (P.outs.map (· + 1)) (by simp [V])
      (fun q hq => by rw [hV]; exact hpos q hq) Q.instrs []
    rw [List.append_nil] at this
    rw [this, hys, ← heQ, List.map_map]
    simp only [SLP.eval, SLP.values]
    refine List.map_congr_left fun o _ => ?_
    simp only [Function.comp_apply]
    rw [hV, show o + (L + 1) = V.length + o by rw [hV]; omega, F2SLP.getD_append_right']

/-- The sanitized instructions, recursively. -/
def sanRec (n : ℕ) : ℕ → List SLPInstr → List SLPInstr
  | _, [] => []
  | s, ins :: l => fixI n (s + 1) (Deg2.W3Cl.shiftI 1 ins) :: sanRec n (s + 1) l

theorem sanRec_eq (n : ℕ) (l : List SLPInstr) : ∀ s,
    (List.range l.length).map (fun i => fixI n (s + i + 1) (Deg2.W3Cl.shiftI 1 (l.getD i .one))) =
      sanRec n s l := by
  induction l with
  | nil => intro s; rfl
  | cons ins l ih =>
    intro s
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, sanRec, ← ih]
    simp only [Nat.add_zero, List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    congr 2; omega

theorem run_sanRec (gs : List G) (l : List SLPInstr) : ∀ vals : List G,
    SLP.run gs (1 :: vals) (sanRec gs.length vals.length l) = 1 :: SLP.run gs vals l := by
  induction l with
  | nil => intro vals; rfl
  | cons ins l ih =>
    intro vals
    rw [sanRec, F2SLP.run_cons, F2SLP.run_cons]
    have hstep : (fixI gs.length (vals.length + 1) (Deg2.W3Cl.shiftI 1 ins)).step gs (1 :: vals) =
        ins.step gs vals := by
      have hget : ∀ j, (1 :: vals).getD (fixRef (vals.length + 1) (j + 1)) 1 = vals.getD j 1 := by
        intro j
        unfold fixRef
        split_ifs with h
        · simp
        · rw [List.getD_eq_default vals 1 (by omega : vals.length ≤ j)]; rfl
      cases ins with
      | gen j =>
        simp only [Deg2.W3Cl.shiftI, fixI]
        split_ifs with h
        · rfl
        · show (1 : G) = gs.getD j 1
          rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
      | one => rfl
      | mul j k => simp only [Deg2.W3Cl.shiftI, fixI, SLPInstr.step, hget]
      | inv j => simp only [Deg2.W3Cl.shiftI, fixI, SLPInstr.step, hget]
    rw [hstep]
    have := ih (vals ++ [ins.step gs vals])
    simpa using this

theorem wf_sanRec (n : ℕ) (l : List SLPInstr) : ∀ s, F2SLP.WF n (s + 1) (sanRec n s l) := by
  induction l with
  | nil => intro s; exact F2SLP.WF_nil _ _
  | cons ins l ih =>
    intro s
    refine F2SLP.WF_cons ?_ (ih (s + 1))
    cases ins with
    | gen j =>
      simp only [Deg2.W3Cl.shiftI, fixI]
      split_ifs with h
      · exact h
      · trivial
    | one => trivial
    | mul j k =>
      simp only [Deg2.W3Cl.shiftI, fixI, SLPInstr.WellFormed, fixRef]
      constructor <;> split_ifs <;> omega
    | inv j =>
      simp only [Deg2.W3Cl.shiftI, fixI, SLPInstr.WellFormed, fixRef]
      split_ifs <;> omega

/-- **Sanitizing keeps the outputs and makes the program well formed.** -/
theorem cmp_sanitize (gs : List G) (P : SLP) : Cmp gs (sanitize gs.length P) (P.eval gs) := by
  have hins : (sanitize gs.length P).instrs = .one :: sanRec gs.length 0 P.instrs := by
    simp only [sanitize, ← sanRec_eq, zero_add]
  have hrun : (sanitize gs.length P).values gs = 1 :: P.values gs := by
    simp only [SLP.values, hins]
    rw [F2SLP.run_cons]
    have := run_sanRec gs P.instrs []
    simpa [SLPInstr.step] using this
  refine ⟨F2SLP.wellFormed_of_WF ?_ ?_, ?_⟩
  · rw [hins]
    exact F2SLP.WF_cons (by trivial) (by simpa using wf_sanRec gs.length P.instrs 0)
  · intro o h'
    simp only [sanitize, List.mem_map] at h'
    obtain ⟨o', -, rfl⟩ := h'
    have hl : (sanitize gs.length P).instrs.length = P.instrs.length + 1 := by
      rw [hins]; simp [← sanRec_eq]
    rw [hl]
    split_ifs <;> omega
  · simp only [SLP.eval]
    rw [hrun]
    simp only [sanitize, List.map_map]
    refine List.map_congr_left fun o _ => ?_
    simp only [Function.comp_apply]
    split_ifs with h
    · simp
    · show (1 : G) = (P.values gs).getD o 1
      rw [List.getD_eq_default _ _ (show (P.values gs).length ≤ o by
        rw [values_length]; omega)]

end Sem

end GroupIso.F3Enc
