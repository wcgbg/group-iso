import GroupIso.F2SLP.SLPCompose

/-!
# Elements represented by a growing straight-line program

Supporting lemmas for the straight-line programs of `transport:local-size` (i) (`transport:local-size`), with straight-line programs as in `prelim:permutation-model`.

Fix generators `gens` of a group and a starting program `base` whose first instruction is
`one`. A program `l` is `Good` when it extends `base` and is well formed; an element is
represented by `l` (`RepBy`) when it is one of the values of `l`. Appending instructions keeps the
represented elements (`RepBy.mono`), and the following extensions represent new elements:

* `subst_rep`: a program over the values at given positions;
* `conj_rep`, `conjInv_rep`: `g x g⁻¹` and `g⁻¹ x g` for a generator `g` and a represented `x`;
* `mulInv_rep`: `g y⁻¹` for a generator `g` and a represented `y`;
* `prod_rep`: the product of values at given positions.

`slp_of_rep`: a represented element is computed by a well-formed straight-line program of the
length of `l`.
-/

namespace GroupIso.F2SLP

open GroupIso

variable {Γ : Type*} [Group Γ] (gens : List Γ)

/-- The values of the program `l` on the generators. -/
def vals (l : List SLPInstr) : List Γ := SLP.run gens [] l

theorem length_vals (l : List SLPInstr) : (vals gens l).length = l.length := by
  simp [vals, run_length]

theorem vals_append (l l' : List SLPInstr) :
    vals gens (l ++ l') = SLP.run gens (vals gens l) l' := run_append _ _ _ _

theorem vals_getD_prefix {l l' : List SLPInstr} (h : l <+: l') {q : ℕ} (hq : q < l.length) :
    (vals gens l').getD q 1 = (vals gens l).getD q 1 := by
  obtain ⟨t, rfl⟩ := h
  rw [vals_append, run_getD_lt _ _ _ (by rwa [length_vals])]

/-- The element `x` is one of the values of `l`. -/
def RepBy (l : List SLPInstr) (x : Γ) : Prop := ∃ q < l.length, (vals gens l).getD q 1 = x

variable {gens}

theorem RepBy.mono {l l' : List SLPInstr} {x : Γ} (h : l <+: l') (hx : RepBy gens l x) :
    RepBy gens l' x := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨q, lt_of_lt_of_le hq h.length_le, vals_getD_prefix gens h hq⟩

variable (gens)

/-- A program extending `base` and well formed over the generators. -/
structure Good (base l : List SLPInstr) : Prop where
  pre : base <+: l
  wf : WF gens.length 0 l

variable {gens} {base : List SLPInstr} (hbase : base.head? = some SLPInstr.one)

omit [Group Γ] in
include hbase in
theorem Good.pos {l : List SLPInstr} (hl : Good gens base l) : 0 < l.length := by
  have := hl.pre.length_le
  cases base with
  | nil => simp at hbase
  | cons a b => simp at this; omega

include hbase in
theorem Good.zero {l : List SLPInstr} (hl : Good gens base l) : (vals gens l).getD 0 1 = 1 := by
  cases base with
  | nil => simp at hbase
  | cons a b =>
    simp only [List.head?_cons, Option.some.injEq] at hbase
    subst hbase
    rw [vals_getD_prefix gens hl.pre (by simp)]
    show (SLP.run gens [] (SLPInstr.one :: b)).getD 0 1 = 1
    rw [run_cons, run_getD_lt _ _ _ (by simp)]
    rfl

omit [Group Γ] in
theorem Good.append {l t : List SLPInstr} (hl : Good gens base l)
    (ht : WF gens.length l.length t) : Good gens base (l ++ t) :=
  ⟨hl.pre.trans (List.prefix_append _ _), WF_append hl.wf (by simpa using ht)⟩

/-! ### Extensions -/

include hbase in
/-- **A substituted program**: the values of a program `Q` over the values of `l` at the
positions `pos` are represented after appending it. -/
theorem subst_rep {l : List SLPInstr} (hl : Good gens base l) {pos : List ℕ}
    (hpos : ∀ q ∈ pos, q < l.length) {t : ℕ} {Q : List SLPInstr} (hQ : WF t 0 Q) :
    Good gens base (l ++ Q.map (substI pos l.length)) ∧
      (l ++ Q.map (substI pos l.length)).length = l.length + Q.length ∧
      ∀ i < Q.length, RepBy gens (l ++ Q.map (substI pos l.length))
        ((SLP.run (pos.map fun q => (vals gens l).getD q 1) [] Q).getD i 1) := by
  have h0 := hl.zero hbase
  have hlen := length_vals gens l
  refine ⟨hl.append (WF_subst hpos (hl.pos hbase) hQ), by simp, fun i hi => ?_⟩
  refine ⟨l.length + i, by simp; omega, ?_⟩
  have hrun := run_subst gens (vals gens l) pos h0 (fun q hq => by rw [hlen]; exact hpos q hq) Q []
  rw [vals_append, ← hlen]
  simp only [List.append_nil] at hrun
  rw [hrun, getD_append_right']

/-- Running instructions whose steps produce the listed values. -/
theorem run_eq_append : ∀ (t : List SLPInstr) (v ws : List Γ), t.length = ws.length →
    (∀ i < t.length, (t.getD i .one).step gens (v ++ ws.take i) = ws.getD i 1) →
    SLP.run gens v t = v ++ ws
  | [], v, [], _, _ => by simp [SLP.run]
  | [], _, _ :: _, h, _ => by simp at h
  | _ :: _, _, [], h, _ => by simp at h
  | a :: t, v, w :: ws, hl, hs => by
    have h0 := hs 0 (by simp)
    simp only [List.getD_cons_zero, List.take_zero, List.append_nil] at h0
    rw [run_cons, h0, run_eq_append t (v ++ [w]) ws (by simpa using hl) fun i hi => by
      have := hs (i + 1) (by simp; omega)
      simpa [List.take_succ_cons, List.append_assoc] using this]
    simp

theorem getD_len_add (v w : List Γ) (k : ℕ) : (v ++ w).getD (v.length + k) 1 = w.getD k 1 :=
  getD_append_right' v w k

theorem getD_lt_append {v : List Γ} (w : List Γ) {q : ℕ} (hq : q < v.length) :
    (v ++ w).getD q 1 = v.getD q 1 := List.getD_append _ _ _ _ hq

/-- **Conjugation by a generator**: `g x g⁻¹` for the generator `g = gens[i]`. -/
theorem conj_rep {l : List SLPInstr} (hl : Good gens base l) {x : Γ} (hx : RepBy gens l x)
    {i : ℕ} (hi : i < gens.length) :
    ∃ l', l <+: l' ∧ Good gens base l' ∧ l'.length = l.length + 4 ∧
      RepBy gens l' (gens[i] * x * gens[i]⁻¹) := by
  obtain ⟨q, hq, hqx⟩ := hx
  have hlen : (vals gens l).length = l.length := length_vals gens l
  let a := l.length
  let t : List SLPInstr := [.gen i, .inv a, .mul a q, .mul (a + 2) (a + 1)]
  refine ⟨l ++ t, List.prefix_append _ _, hl.append ?_, by simp [t], a + 3,
    by simp [t, a], ?_⟩
  · refine WF_cons hi (WF_cons ?_ (WF_cons ?_ (WF_cons ?_ (WF_nil _ _))))
    · show a < a + 1; omega
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · set g := gens[i]
    set v := vals gens l
    have ha : a = v.length + 0 := by simp [a, hlen, v]
    have hq' : q < v.length := by rw [hlen]; exact hq
    have hv : SLP.run gens v t = v ++ [g, g⁻¹, g * x, g * x * g⁻¹] := by
      refine run_eq_append t v _ rfl fun j hj => ?_
      simp only [t, List.length_cons, List.length_nil] at hj
      interval_cases j
      · show gens.getD i 1 = g
        rw [List.getD_eq_getElem _ _ hi]
      · show ((v ++ [g]).getD a 1)⁻¹ = g⁻¹
        rw [ha, getD_len_add]; rfl
      · show (v ++ [g, g⁻¹]).getD a 1 * (v ++ [g, g⁻¹]).getD q 1 = g * x
        rw [ha, getD_len_add, getD_lt_append _ hq', hqx]; rfl
      · show (v ++ [g, g⁻¹, g * x]).getD (a + 2) 1 * (v ++ [g, g⁻¹, g * x]).getD (a + 1) 1 =
          g * x * g⁻¹
        rw [ha, Nat.add_assoc, Nat.add_assoc, getD_len_add, getD_len_add]; rfl
    rw [vals_append, hv, show a + 3 = v.length + 3 by simp [a, hlen, v], getD_len_add]
    rfl

/-- **Conjugation by the inverse of a generator**: `g⁻¹ x g` for `g = gens[i]`. -/
theorem conjInv_rep {l : List SLPInstr} (hl : Good gens base l) {x : Γ} (hx : RepBy gens l x)
    {i : ℕ} (hi : i < gens.length) :
    ∃ l', l <+: l' ∧ Good gens base l' ∧ l'.length = l.length + 4 ∧
      RepBy gens l' (gens[i]⁻¹ * x * gens[i]) := by
  obtain ⟨q, hq, hqx⟩ := hx
  have hlen : (vals gens l).length = l.length := length_vals gens l
  let a := l.length
  let t : List SLPInstr := [.gen i, .inv a, .mul (a + 1) q, .mul (a + 2) a]
  refine ⟨l ++ t, List.prefix_append _ _, hl.append ?_, by simp [t], a + 3,
    by simp [t, a], ?_⟩
  · refine WF_cons hi (WF_cons ?_ (WF_cons ?_ (WF_cons ?_ (WF_nil _ _))))
    · show a < a + 1; omega
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · set g := gens[i]
    set v := vals gens l
    have ha : a = v.length + 0 := by simp [a, hlen, v]
    have hq' : q < v.length := by rw [hlen]; exact hq
    have hv : SLP.run gens v t = v ++ [g, g⁻¹, g⁻¹ * x, g⁻¹ * x * g] := by
      refine run_eq_append t v _ rfl fun j hj => ?_
      simp only [t, List.length_cons, List.length_nil] at hj
      interval_cases j
      · show gens.getD i 1 = g
        rw [List.getD_eq_getElem _ _ hi]
      · show ((v ++ [g]).getD a 1)⁻¹ = g⁻¹
        rw [ha, getD_len_add]; rfl
      · show (v ++ [g, g⁻¹]).getD (a + 1) 1 * (v ++ [g, g⁻¹]).getD q 1 = g⁻¹ * x
        rw [ha, Nat.add_assoc, getD_len_add, getD_lt_append _ hq', hqx]; rfl
      · show (v ++ [g, g⁻¹, g⁻¹ * x]).getD (a + 2) 1 * (v ++ [g, g⁻¹, g⁻¹ * x]).getD a 1 =
          g⁻¹ * x * g
        rw [ha, Nat.add_assoc, getD_len_add, getD_len_add]; rfl
    rw [vals_append, hv, show a + 3 = v.length + 3 by simp [a, hlen, v], getD_len_add]
    rfl

/-- **A generator times an inverse**: `g y⁻¹` for `g = gens[i]` and a represented `y`. -/
theorem mulInv_rep {l : List SLPInstr} (hl : Good gens base l) {y : Γ} (hy : RepBy gens l y)
    {i : ℕ} (hi : i < gens.length) :
    ∃ l', l <+: l' ∧ Good gens base l' ∧ l'.length = l.length + 3 ∧
      RepBy gens l' (gens[i] * y⁻¹) := by
  obtain ⟨q, hq, hqy⟩ := hy
  have hlen : (vals gens l).length = l.length := length_vals gens l
  let a := l.length
  let t : List SLPInstr := [.gen i, .inv q, .mul a (a + 1)]
  refine ⟨l ++ t, List.prefix_append _ _, hl.append ?_, by simp [t], a + 2,
    by simp [t, a], ?_⟩
  · refine WF_cons hi (WF_cons ?_ (WF_cons ?_ (WF_nil _ _)))
    · show q < a + 1; omega
    · exact ⟨by omega, by omega⟩
  · set g := gens[i]
    set v := vals gens l
    have ha : a = v.length + 0 := by simp [a, hlen, v]
    have hq' : q < v.length := by rw [hlen]; exact hq
    have hv : SLP.run gens v t = v ++ [g, y⁻¹, g * y⁻¹] := by
      refine run_eq_append t v _ rfl fun j hj => ?_
      simp only [t, List.length_cons, List.length_nil] at hj
      interval_cases j
      · show gens.getD i 1 = g
        rw [List.getD_eq_getElem _ _ hi]
      · show ((v ++ [g]).getD q 1)⁻¹ = y⁻¹
        rw [getD_lt_append _ hq', hqy]
      · show (v ++ [g, y⁻¹]).getD a 1 * (v ++ [g, y⁻¹]).getD (a + 1) 1 = g * y⁻¹
        rw [ha, Nat.add_assoc, getD_len_add, getD_len_add]; rfl
    rw [vals_append, hv, show a + 2 = v.length + 2 by simp [a, hlen, v], getD_len_add]
    rfl

include hbase in
/-- **A product of values**: the product of the values of `l` at the positions `qs`. -/
theorem prod_rep {l : List SLPInstr} (hl : Good gens base l) {qs : List ℕ}
    (hqs : ∀ q ∈ qs, q < l.length) :
    ∃ l', l <+: l' ∧ Good gens base l' ∧ l'.length = l.length + qs.length ∧
      RepBy gens l' (qs.map fun q => (vals gens l).getD q 1).prod := by
  have hpos := hl.pos hbase
  have hlen : (vals gens l).length = l.length := length_vals gens l
  refine ⟨l ++ mulChain 0 l.length qs, List.prefix_append _ _,
    hl.append (WF_mulChain qs 0 l.length hpos hqs), by simp [length_mulChain],
    chainPos 0 l.length qs, ?_, ?_⟩
  · simp only [chainPos, List.length_append, length_mulChain]
    split_ifs with h
    · omega
    · have : 0 < qs.length := List.length_pos_iff.2 h
      omega
  · have := run_mulChain gens qs (vals gens l) 0 (by omega) fun q hq => by
      rw [hlen]; exact hqs q hq
    rw [hlen, hl.zero hbase, one_mul] at this
    rw [vals_append, this]

/-- **A represented element is computed by a straight-line program** whose instructions are those
of `l`. -/
theorem slp_of_rep {l : List SLPInstr} (hl : WF gens.length 0 l) {x : Γ} (hx : RepBy gens l x) :
    ∃ P : SLP, P.WellFormed gens.length ∧ P.instrs.length = l.length ∧ P.eval gens = [x] := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨⟨l, [q]⟩, wellFormed_of_WF hl (by simpa using hq), rfl, rfl⟩

end GroupIso.F2SLP
