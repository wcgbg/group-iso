import GroupIso.Repr.SLP
import GroupIso.Cited.Algorithmic.KantorLuks90

/-!
# Composing straight-line programs

Supporting lemmas for the straight-line programs of `transport:local-size` (i) (`transport:local-size`,
"a basis of `S ∩ M` with words in the generators of `S`"), with the definition of straight-line
programs at `prelim:permutation-model`.

A program is built as one list of instructions whose position `0` holds `1` (the instruction
`one`). Pieces are appended to it:

* `substI pos o`: a program over `t` generators, placed after `o` existing values, with its
  generator `j` replaced by the value at position `pos[j]` (`run_subst`);
* `wordAux t a L w`: the word `w` over `t` letters, multiplied onto the value at position `a`
  (`run_wordAux`);
* `mulChain a L qs`: the product of the values at positions `qs`, multiplied onto the value at
  position `a` (`run_mulChain`).

`WF k s l` says that the instructions `l`, placed at position `s`, refer only to earlier positions
and to generators below `k` (`SLP.WellFormed`).
-/

namespace GroupIso.F2SLP

open GroupIso

variable {G : Type*} [Group G]

/-! ### Running programs -/

theorem run_append (gens vals : List G) (l₁ l₂ : List SLPInstr) :
    SLP.run gens vals (l₁ ++ l₂) = SLP.run gens (SLP.run gens vals l₁) l₂ := by
  induction l₁ generalizing vals with
  | nil => rfl
  | cons a l ih => exact ih _

theorem run_cons (gens vals : List G) (a : SLPInstr) (l : List SLPInstr) :
    SLP.run gens vals (a :: l) = SLP.run gens (vals ++ [a.step gens vals]) l := rfl

theorem run_prefix (gens : List G) (l : List SLPInstr) :
    ∀ vals : List G, ∃ t, SLP.run gens vals l = vals ++ t ∧ t.length = l.length := by
  induction l with
  | nil => intro vals; exact ⟨[], by simp [SLP.run]⟩
  | cons a l ih =>
    intro vals
    obtain ⟨t, ht, hl⟩ := ih (vals ++ [a.step gens vals])
    exact ⟨[a.step gens vals] ++ t, by rw [run_cons, ht, List.append_assoc], by simp [hl]⟩


theorem run_length (gens vals : List G) (l : List SLPInstr) :
    (SLP.run gens vals l).length = vals.length + l.length := by
  obtain ⟨t, ht, hl⟩ := run_prefix gens l vals
  rw [ht, List.length_append, hl]

theorem run_getD_lt (gens vals : List G) (l : List SLPInstr) {i : ℕ} (hi : i < vals.length) :
    (SLP.run gens vals l).getD i 1 = vals.getD i 1 := by
  obtain ⟨t, ht, -⟩ := run_prefix gens l vals
  rw [ht, List.getD_append _ _ _ _ hi]

theorem getD_append_right' (l t : List G) (i : ℕ) :
    (l ++ t).getD (l.length + i) 1 = t.getD i 1 := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem getD_concat_last (l : List G) (x : G) : (l ++ [x]).getD l.length 1 = x := by
  simp

/-! ### Well-formed instruction lists -/

/-- The instructions `l`, placed from position `s` on, refer only to earlier positions and to
generators with index below `k`. -/
def WF (k s : ℕ) (l : List SLPInstr) : Prop :=
  ∀ (i : ℕ) (h : i < l.length), l[i].WellFormed k (s + i)

theorem WF_nil (k s : ℕ) : WF k s [] := fun _ h => absurd h (Nat.not_lt_zero _)

theorem WF_append {k s : ℕ} {l₁ l₂ : List SLPInstr} (h₁ : WF k s l₁)
    (h₂ : WF k (s + l₁.length) l₂) : WF k s (l₁ ++ l₂) := by
  intro i hi
  by_cases hil : i < l₁.length
  · rw [List.getElem_append_left hil]; exact h₁ i hil
  · rw [List.getElem_append_right (Nat.le_of_not_lt hil)]
    have := h₂ (i - l₁.length) (by simp at hi; omega)
    rwa [show s + l₁.length + (i - l₁.length) = s + i by omega] at this

theorem WF_cons {k s : ℕ} {a : SLPInstr} {l : List SLPInstr} (ha : a.WellFormed k s)
    (hl : WF k (s + 1) l) : WF k s (a :: l) := by
  have := WF_append (l₁ := [a]) (l₂ := l) (k := k) (s := s)
    (fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; simpa using ha) (by simpa using hl)
  simpa using this

/-- A program is well formed when its instructions are, from position `0`, and its outputs are
positions of the program. -/
theorem wellFormed_of_WF {k : ℕ} {P : SLP} (h : WF k 0 P.instrs)
    (ho : ∀ o ∈ P.outs, o < P.instrs.length) : P.WellFormed k :=
  ⟨fun i hi => by simpa using h i hi, ho⟩

/-! ### Substitution -/

/-- An instruction of a program over `t` generators, placed after `o` existing values: the
generator `j` is replaced by the value at position `pos[j]` (multiplied by the `1` at position
`0`), and positions are shifted by `o`. -/
def substI (pos : List ℕ) (o : ℕ) : SLPInstr → SLPInstr
  | .gen j => if h : j < pos.length then .mul pos[j] 0 else .one
  | .one => .one
  | .mul j k => .mul (j + o) (k + o)
  | .inv j => .inv (j + o)

/-- **Running a substituted program** appends the values of the program on the generators read
at the positions `pos`. -/
theorem run_subst (gens vals : List G) (pos : List ℕ) (h0 : vals.getD 0 1 = 1)
    (hpos : ∀ q ∈ pos, q < vals.length) (l : List SLPInstr) :
    ∀ acc : List G, SLP.run gens (vals ++ acc) (l.map (substI pos vals.length)) =
      vals ++ SLP.run (pos.map fun q => vals.getD q 1) acc l := by
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    rw [List.map_cons, run_cons, run_cons]
    have hstep : (substI pos vals.length a).step gens (vals ++ acc) =
        a.step (pos.map fun q => vals.getD q 1) acc := by
      cases a with
      | gen j =>
        simp only [substI]
        split_ifs with hj
        · have hq := hpos _ (List.getElem_mem hj)
          have hv0 : 0 < vals.length := lt_of_le_of_lt (Nat.zero_le _) hq
          have hg : (pos.map fun q => vals.getD q 1).getD j 1 = vals.getD pos[j] 1 := by
            rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
          simp only [SLPInstr.step, List.getD_append _ _ _ _ hq, List.getD_append _ _ _ _ hv0, h0,
            mul_one, hg]
        · simp only [SLPInstr.step]
          rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hj)]
      | one => rfl
      | mul j k =>
        simp only [substI, SLPInstr.step]
        rw [Nat.add_comm j, Nat.add_comm k, getD_append_right', getD_append_right']
      | inv j =>
        simp only [substI, SLPInstr.step]
        rw [Nat.add_comm j, getD_append_right']
    rw [hstep, List.append_assoc]
    exact ih _

theorem WF_subst {t k o : ℕ} {pos : List ℕ} (hpos : ∀ q ∈ pos, q < o) (ho : 0 < o)
    {l : List SLPInstr} (hl : WF t 0 l) : WF k o (l.map (substI pos o)) := by
  intro i hi
  have hi' : i < l.length := by simpa using hi
  rw [List.getElem_map]
  have := hl i hi'
  cases hli : l[i]'hi' with
  | gen j =>
    simp only [substI]
    split_ifs with hj
    · exact ⟨lt_of_lt_of_le (hpos _ (List.getElem_mem hj)) (Nat.le_add_right _ _),
        lt_of_lt_of_le ho (Nat.le_add_right _ _)⟩
    · trivial
  | one => trivial
  | mul j j' =>
    rw [hli] at this
    simp only [substI, SLPInstr.WellFormed] at this ⊢
    omega
  | inv j =>
    rw [hli] at this
    simp only [substI, SLPInstr.WellFormed] at this ⊢
    omega

/-! ### Words -/

/-- The word `w` over `t` letters, multiplied onto the value at position `a`, placed after `L`
values (three instructions per letter: the generator, the letter, the product). -/
def wordAux (t : ℕ) : ℕ → ℕ → QuotGrp.Word → List SLPInstr
  | _, _, [] => []
  | a, L, (j, b) :: w =>
    [if j < t then .gen j else .one, if b then .mul L 0 else .inv L, .mul a (L + 1)] ++
      wordAux t (L + 2) (L + 3) w

/-- The position of the result of `wordAux t a L w`. -/
def wordPos (a L : ℕ) (w : QuotGrp.Word) : ℕ := if w = [] then a else L + 3 * w.length - 1

theorem length_wordAux (t a L : ℕ) (w : QuotGrp.Word) :
    (wordAux t a L w).length = 3 * w.length := by
  induction w generalizing a L with
  | nil => rfl
  | cons x w ih => obtain ⟨j, b⟩ := x; simp [wordAux, ih]; omega

theorem run_wordAux (gens : List G) (t : ℕ) (w : QuotGrp.Word) :
    ∀ (vals : List G) (a : ℕ), a < vals.length → vals.getD 0 1 = 1 → 0 < vals.length →
      (SLP.run gens vals (wordAux t a vals.length w)).getD (wordPos a vals.length w) 1 =
        vals.getD a 1 *
          FreeGroup.lift (fun j : Fin t => gens.getD j 1) (QuotGrp.wordToFree t w) := by
  induction w with
  | nil => intro vals a ha _ _; simp [wordAux, wordPos, SLP.run, QuotGrp.wordToFree]
  | cons x w ih =>
    obtain ⟨j, b⟩ := x
    intro vals a ha h0 hpos
    set L := vals.length with hL
    set x₁ : G := if j < t then gens.getD j 1 else 1 with hx₁
    set x₂ : G := if b then x₁ else x₁⁻¹ with hx₂
    set x₃ : G := vals.getD a 1 * x₂ with hx₃
    have e1 : (if j < t then SLPInstr.gen j else SLPInstr.one).step gens vals = x₁ := by
      by_cases h : j < t
      · simp only [hx₁, h, ↓reduceIte]; rfl
      · simp only [hx₁, h, ↓reduceIte]; rfl
    have e2 : (if b then SLPInstr.mul L 0 else SLPInstr.inv L).step gens (vals ++ [x₁]) = x₂ := by
      have g1 : (vals ++ [x₁]).getD L 1 = x₁ := getD_concat_last vals x₁
      have g2 : (vals ++ [x₁]).getD 0 1 = 1 := by rw [List.getD_append _ _ _ _ hpos, h0]
      cases b
      · show ((vals ++ [x₁]).getD L 1)⁻¹ = x₂
        rw [g1, hx₂]; rfl
      · show (vals ++ [x₁]).getD L 1 * (vals ++ [x₁]).getD 0 1 = x₂
        rw [g1, g2, mul_one, hx₂]; rfl
    have e3 : (SLPInstr.mul a (L + 1)).step gens (vals ++ [x₁] ++ [x₂]) = x₃ := by
      have g1 : (vals ++ [x₁] ++ [x₂]).getD (L + 1) 1 = x₂ := by
        have := getD_concat_last (vals ++ [x₁]) x₂
        rwa [List.length_append, List.length_singleton] at this
      have g2 : (vals ++ [x₁] ++ [x₂]).getD a 1 = vals.getD a 1 := by
        rw [List.append_assoc, List.getD_append _ _ _ _ ha]
      show (vals ++ [x₁] ++ [x₂]).getD a 1 * (vals ++ [x₁] ++ [x₂]).getD (L + 1) 1 = x₃
      rw [g1, g2]
    set v₃ := vals ++ [x₁, x₂, x₃] with hv₃
    have hrun : SLP.run gens vals (wordAux t a L ((j, b) :: w)) =
        SLP.run gens v₃ (wordAux t (L + 2) (L + 3) w) := by
      have hw : wordAux t a L ((j, b) :: w) =
          [if j < t then .gen j else .one, if b then .mul L 0 else .inv L, .mul a (L + 1)] ++
            wordAux t (L + 2) (L + 3) w := rfl
      rw [hw, run_append, run_cons, e1, run_cons, e2, run_cons, e3]
      congr 1
      simp [SLP.run, hv₃]
    have hv₃l : v₃.length = L + 3 := by simp [hv₃, hL]
    have h03 : v₃.getD 0 1 = 1 := by rw [hv₃, List.getD_append _ _ _ _ hpos, h0]
    have hval : v₃.getD (L + 2) 1 = x₃ := by
      rw [hv₃, show L + 2 = vals.length + 2 from rfl, getD_append_right']; rfl
    have hfree : QuotGrp.wordToFree t ((j, b) :: w) =
        (if h : j < t then (if b then FreeGroup.of ⟨j, h⟩ else (FreeGroup.of ⟨j, h⟩)⁻¹) else 1) *
          QuotGrp.wordToFree t w := by
      simp [QuotGrp.wordToFree]
    have hlet : FreeGroup.lift (fun j : Fin t => gens.getD j 1)
        (if h : j < t then (if b then FreeGroup.of ⟨j, h⟩ else (FreeGroup.of ⟨j, h⟩)⁻¹) else 1) =
        x₂ := by
      by_cases hj : j < t
      · simp only [hx₂, hx₁, hj, ↓reduceDIte, ↓reduceIte]
        cases b <;> simp
      · simp only [hx₂, hx₁, hj, ↓reduceDIte, ↓reduceIte, map_one]
        cases b <;> simp
    rw [hrun, hfree, map_mul, hlet, ← mul_assoc, ← hx₃]
    by_cases hw : w = []
    · subst hw
      have hp : wordPos a L [(j, b)] = L + 2 := by simp [wordPos]
      rw [hp]
      simp only [wordAux, SLP.run, hval, QuotGrp.wordToFree, List.map_nil, List.prod_nil, map_one,
        mul_one]
    · have := ih v₃ (L + 2) (by omega) h03 (by omega)
      rw [hv₃l, hval] at this
      have hp : wordPos a L ((j, b) :: w) = wordPos (L + 2) (L + 3) w := by
        simp only [wordPos, hw, ite_false, reduceCtorEq, List.length_cons]
        omega
      rw [hp, this]

theorem WF_wordAux {t k : ℕ} (htk : t ≤ k) (w : QuotGrp.Word) :
    ∀ a L, a < L → 0 < L → WF k L (wordAux t a L w) := by
  induction w with
  | nil => intro a L _ _; exact WF_nil _ _
  | cons x w ih =>
    obtain ⟨j, b⟩ := x
    intro a L ha hL
    simp only [wordAux, List.cons_append, List.nil_append]
    refine WF_cons ?_ (WF_cons ?_ (WF_cons ?_ ?_))
    · split_ifs with hj
      · exact lt_of_lt_of_le hj htk
      · trivial
    · split_ifs
      · exact ⟨by omega, by omega⟩
      · show L < L + 1; omega
    · exact ⟨by omega, by omega⟩
    · have := ih (L + 2) (L + 3) (by omega) (by omega)
      simpa [Nat.add_assoc] using this

/-! ### Products of values -/

/-- The product of the values at the positions `qs`, multiplied onto the value at position `a`,
placed after `L` values. -/
def mulChain : ℕ → ℕ → List ℕ → List SLPInstr
  | _, _, [] => []
  | a, L, q :: qs => .mul a q :: mulChain L (L + 1) qs

/-- The position of the result of `mulChain a L qs`. -/
def chainPos (a L : ℕ) (qs : List ℕ) : ℕ := if qs = [] then a else L + qs.length - 1

theorem length_mulChain (a L : ℕ) (qs : List ℕ) : (mulChain a L qs).length = qs.length := by
  induction qs generalizing a L with
  | nil => rfl
  | cons q qs ih => simp [mulChain, ih]

theorem run_mulChain (gens : List G) (qs : List ℕ) :
    ∀ (vals : List G) (a : ℕ), a < vals.length → (∀ q ∈ qs, q < vals.length) →
      (SLP.run gens vals (mulChain a vals.length qs)).getD (chainPos a vals.length qs) 1 =
        vals.getD a 1 * (qs.map fun q => vals.getD q 1).prod := by
  induction qs with
  | nil => intro vals a _ _; simp [mulChain, chainPos, SLP.run]
  | cons q qs ih =>
    intro vals a ha hq
    set x : G := vals.getD a 1 * vals.getD q 1
    have hrun : SLP.run gens vals (mulChain a vals.length (q :: qs)) =
        SLP.run gens (vals ++ [x]) (mulChain vals.length (vals.length + 1) qs) := rfl
    have hl : (vals ++ [x]).length = vals.length + 1 := by simp
    have hx : (vals ++ [x]).getD vals.length 1 = x := getD_concat_last vals x
    have hmap : (qs.map fun q => (vals ++ [x]).getD q 1) = qs.map fun q => vals.getD q 1 :=
      List.map_congr_left fun q' hq' =>
        List.getD_append _ _ _ _ (hq q' (List.mem_cons_of_mem _ hq'))
    rw [hrun]
    by_cases hqs : qs = []
    · subst hqs
      simp [mulChain, chainPos, SLP.run, x]
    · have := ih (vals ++ [x]) vals.length (by simp) fun q' hq' => by
        rw [hl]; exact Nat.lt_succ_of_lt (hq q' (List.mem_cons_of_mem _ hq'))
      rw [hl, hx, hmap] at this
      have hp : chainPos a vals.length (q :: qs) = chainPos vals.length (vals.length + 1) qs := by
        simp only [chainPos, hqs, ite_false, reduceCtorEq, List.length_cons]
        omega
      rw [hp, this, List.map_cons, List.prod_cons, mul_assoc]

theorem WF_mulChain {k : ℕ} (qs : List ℕ) :
    ∀ a L, a < L → (∀ q ∈ qs, q < L) → WF k L (mulChain a L qs) := by
  induction qs with
  | nil => intro a L _ _; exact WF_nil _ _
  | cons q qs ih =>
    intro a L ha hq
    refine WF_cons ⟨ha, hq q (List.mem_cons_self ..)⟩ ?_
    exact ih L (L + 1) (by omega) fun q' hq' => by
      have := hq q' (List.mem_cons_of_mem _ hq'); omega

/-! ### Shifting -/

/-- An instruction of a program, placed after `o` existing values: positions are shifted by `o`,
generators are kept. -/
def shiftI (o : ℕ) : SLPInstr → SLPInstr
  | .gen j => .gen j
  | .one => .one
  | .mul j k => .mul (j + o) (k + o)
  | .inv j => .inv (j + o)

/-- **Running a shifted program** appends its values. -/
theorem run_shift (gens vals : List G) (l : List SLPInstr) :
    ∀ acc : List G, SLP.run gens (vals ++ acc) (l.map (shiftI vals.length)) =
      vals ++ SLP.run gens acc l := by
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    rw [List.map_cons, run_cons, run_cons]
    have hstep : (shiftI vals.length a).step gens (vals ++ acc) = a.step gens acc := by
      cases a with
      | gen j => rfl
      | one => rfl
      | mul j k =>
        simp only [shiftI, SLPInstr.step]
        rw [Nat.add_comm j, Nat.add_comm k, getD_append_right', getD_append_right']
      | inv j =>
        simp only [shiftI, SLPInstr.step]
        rw [Nat.add_comm j, getD_append_right']
    rw [hstep, List.append_assoc]
    exact ih _

theorem WF_shift {k o : ℕ} {l : List SLPInstr} (hl : WF k 0 l) : WF k o (l.map (shiftI o)) := by
  intro i hi
  have hi' : i < l.length := by simpa using hi
  rw [List.getElem_map]
  have := hl i hi'
  cases hli : l[i]'hi' with
  | gen j => rw [hli] at this; exact this
  | one => trivial
  | mul j j' =>
    rw [hli] at this
    simp only [shiftI, SLPInstr.WellFormed] at this ⊢
    omega
  | inv j =>
    rw [hli] at this
    simp only [shiftI, SLPInstr.WellFormed] at this ⊢
    omega

end GroupIso.F2SLP
