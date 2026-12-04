import GroupIso.Repr.PermSLP
import GroupIso.GroupIsoSec.CohomTransport.Restrict.SLPEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Concatenating straight-line programs

A tool for the lift of the projected transporter to `H` (`family:derived-filter-construction`: the witness and
the stabilizer generators are expressed by one straight-line program in the generators of `H`):
the concatenation of straight-line programs, whose outputs are the outputs of the pieces in order.

* `shiftI s`: an instruction with its references to earlier positions shifted by `s`;
* `cat2 P Q`: run `P`, then `Q` shifted by the length of `P`; `permSLP_cat2`;
* `catL Ps`: the concatenation of a list of programs; `permSLP_catL`;
* `catN`: the same concatenation written with offsets (`catN_eq`), and its polynomial-time
  certificate `catN_polyTime`.
-/

namespace GroupIso.Deg2.W3Cl

open Turing.MultiTapeTM ComputableInPolyTime

/-- An instruction with its references to earlier positions shifted by `s`. -/
def shiftI (s : ℕ) : SLPInstr → SLPInstr
  | .gen i => .gen i
  | .one => .one
  | .mul j k => .mul (j + s) (k + s)
  | .inv j => .inv (j + s)

theorem shiftI_zero (ins : SLPInstr) : shiftI 0 ins = ins := by
  cases ins <;> rfl

theorem shiftI_add (a b : ℕ) (ins : SLPInstr) : shiftI (a + b) ins = shiftI a (shiftI b ins) := by
  cases ins <;> simp [shiftI] <;> omega

/-- **Concatenation**: run `P`, then `Q` with its references shifted past `P`; the outputs are
those of `P` followed by those of `Q`. -/
def cat2 (P Q : SLP) : SLP :=
  ⟨P.instrs ++ Q.instrs.map (shiftI P.instrs.length), P.outs ++ Q.outs.map (· + P.instrs.length)⟩

section Run

variable {G : Type*} [Group G]

theorem length_run (gens : List G) : ∀ (vals : List G) (l : List SLPInstr),
    (SLP.run gens vals l).length = vals.length + l.length
  | vals, [] => by simp [SLP.run]
  | vals, ins :: l => by
    rw [SLP.run, length_run gens _ l]
    simp
    omega

theorem run_append (gens : List G) : ∀ (vals : List G) (l₁ l₂ : List SLPInstr),
    SLP.run gens vals (l₁ ++ l₂) = SLP.run gens (SLP.run gens vals l₁) l₂
  | vals, [], l₂ => rfl
  | vals, ins :: l₁, l₂ => by
    rw [List.cons_append, SLP.run, SLP.run, run_append gens _ l₁ l₂]

theorem step_shift (gens pre acc : List G) (ins : SLPInstr) :
    (shiftI pre.length ins).step gens (pre ++ acc) = ins.step gens acc := by
  cases ins with
  | gen i => rfl
  | one => rfl
  | mul j k =>
    simp only [shiftI, SLPInstr.step]
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    simp
  | inv j =>
    simp only [shiftI, SLPInstr.step]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp

theorem run_shift (gens pre : List G) : ∀ (acc : List G) (l : List SLPInstr),
    SLP.run gens (pre ++ acc) (l.map (shiftI pre.length)) = pre ++ SLP.run gens acc l
  | acc, [] => rfl
  | acc, ins :: l => by
    rw [List.map_cons, SLP.run, SLP.run, step_shift, List.append_assoc, run_shift gens pre _ l]

theorem values_cat2 (gens : List G) (P Q : SLP) :
    (cat2 P Q).values gens = P.values gens ++ Q.values gens := by
  have hlen : (P.values gens).length = P.instrs.length := by
    simp [SLP.values, length_run]
  have h := run_shift gens (P.values gens) [] Q.instrs
  rw [List.append_nil, hlen] at h
  change SLP.run gens [] (P.instrs ++ Q.instrs.map (shiftI P.instrs.length)) = _
  rw [run_append]
  exact h

theorem eval_cat2 (gens : List G) {P : SLP} (hP : ∀ o ∈ P.outs, o < P.instrs.length) (Q : SLP) :
    (cat2 P Q).eval gens = P.eval gens ++ Q.eval gens := by
  have hlen : (P.values gens).length = P.instrs.length := by
    simp [SLP.values, length_run]
  simp only [SLP.eval, values_cat2]
  change (P.outs ++ Q.outs.map (· + P.instrs.length)).map _ = _
  rw [List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun o ho => ?_
    rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hP o ho)]
  · refine List.map_congr_left fun o _ => ?_
    simp only [Function.comp_apply]
    rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel]

end Run

theorem wf_shiftI {n pos s : ℕ} {ins : SLPInstr} (h : ins.WellFormed n pos) :
    (shiftI s ins).WellFormed n (pos + s) := by
  cases ins <;> simp_all [shiftI, SLPInstr.WellFormed]

theorem wf_cat2 {n : ℕ} {P Q : SLP} (hP : P.WellFormed n) (hQ : Q.WellFormed n) :
    (cat2 P Q).WellFormed n := by
  refine ⟨fun i hi => ?_, fun o ho => ?_⟩
  · simp only [cat2, List.length_append, List.length_map] at hi
    by_cases h : i < P.instrs.length
    · simp only [cat2]
      rw [List.getElem_append_left h]
      exact hP.1 i h
    · simp only [cat2]
      rw [List.getElem_append_right (by omega), List.getElem_map]
      have := wf_shiftI (s := P.instrs.length) (hQ.1 (i - P.instrs.length) (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at this
  · simp only [cat2, List.mem_append, List.mem_map, List.length_append, List.length_map] at ho ⊢
    rcases ho with ho | ⟨o', ho', rfl⟩
    · have := hP.2 o ho
      omega
    · have := hQ.2 o' ho'
      omega

theorem permSLP_cat2 {m : ℕ} {gens : List (List ℕ)} {P Q : SLP} {ls ls' : List (List ℕ)}
    (hP : PermSLP m gens P ls) (hQ : PermSLP m gens Q ls') :
    PermSLP m gens (cat2 P Q) (ls ++ ls') := by
  obtain ⟨wP, hs, h1, h2⟩ := hP
  obtain ⟨wQ, hs', h1', h2'⟩ := hQ
  refine ⟨wf_cat2 wP wQ, hs ++ hs', List.rel_append h1 h1', ?_⟩
  rw [eval_cat2 _ wP.2, h2, h2']

/-- The concatenation of a list of programs. -/
def catL : List SLP → SLP
  | [] => ⟨[], []⟩
  | P :: Ps => cat2 P (catL Ps)

theorem permSLP_catL {m : ℕ} {gens : List (List ℕ)} :
    ∀ {Ps : List SLP} {ls : List (List ℕ)},
      List.Forall₂ (fun P l => PermSLP m gens P [l]) Ps ls → PermSLP m gens (catL Ps) ls
  | [], [], _ => ⟨⟨fun i hi => absurd hi (by simp [catL]), fun o ho => by simp [catL] at ho⟩,
      [], List.Forall₂.nil, rfl⟩
  | P :: Ps, l :: ls, List.Forall₂.cons h hs => by
    exact permSLP_cat2 h (permSLP_catL hs)

/-! ### Concatenation with offsets, in polynomial time -/

/-- The position of the instructions of the program `k` in the concatenation: the number of
instructions of the earlier programs. -/
def offs (Ps : List SLP) (k : ℕ) : ℕ := ((Ps.take k).flatMap fun P => P.instrs).length

/-- The concatenation, written with offsets. -/
def catN (Ps : List SLP) : SLP :=
  ⟨(List.range Ps.length).flatMap fun k => (Ps.getD k ⟨[], []⟩).instrs.map (shiftI (offs Ps k)),
    (List.range Ps.length).flatMap fun k => (Ps.getD k ⟨[], []⟩).outs.map (· + offs Ps k)⟩

theorem offs_cons_succ (P : SLP) (Ps : List SLP) (k : ℕ) :
    offs (P :: Ps) (k + 1) = P.instrs.length + offs Ps k := by
  simp only [offs, List.take_succ_cons, List.flatMap_cons, List.length_append]

theorem catN_cons (P : SLP) (Ps : List SLP) : catN (P :: Ps) = cat2 P (catN Ps) := by
  have h0 : offs (P :: Ps) 0 = 0 := rfl
  have hi : ((List.range (Ps.length + 1)).flatMap fun k =>
      ((P :: Ps).getD k ⟨[], []⟩).instrs.map (shiftI (offs (P :: Ps) k))) =
      P.instrs ++ ((List.range Ps.length).flatMap fun k =>
        (Ps.getD k ⟨[], []⟩).instrs.map (shiftI (offs Ps k))).map (shiftI P.instrs.length) := by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.map_flatMap]
    simp only [List.getD_cons_zero, h0, List.getD_cons_succ, offs_cons_succ, List.map_map]
    congr 1
    · conv_lhs => rw [show shiftI 0 = id from funext shiftI_zero]
      exact List.map_id _
    · refine List.flatMap_congr fun k _ => List.map_congr_left fun ins _ => ?_
      rw [shiftI_add]
      rfl
  have ho : ((List.range (Ps.length + 1)).flatMap fun k =>
      ((P :: Ps).getD k ⟨[], []⟩).outs.map (· + offs (P :: Ps) k)) =
      P.outs ++ ((List.range Ps.length).flatMap fun k =>
        (Ps.getD k ⟨[], []⟩).outs.map (· + offs Ps k)).map (· + P.instrs.length) := by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.map_flatMap]
    simp only [List.getD_cons_zero, h0, List.getD_cons_succ, offs_cons_succ, List.map_map,
      Nat.add_zero, List.map_id']
    congr 1
    refine List.flatMap_congr fun k _ => List.map_congr_left fun o _ => ?_
    simp only [Function.comp_apply]
    omega
  simp only [catN, List.length_cons, cat2]
  rw [hi, ho]

theorem catN_eq : ∀ Ps : List SLP, catN Ps = catL Ps
  | [] => rfl
  | P :: Ps => by rw [catN_cons, catN_eq Ps]; rfl

/-- `shiftI` on the inner sum form `(j, k) ⊕ j` of the product and inverse instructions. -/
def shiftZ (s : ℕ) (z : (ℕ × ℕ) ⊕ ℕ) : (ℕ × ℕ) ⊕ ℕ :=
  (z.getLeft?.map fun jk => Sum.inl (jk.1 + s, jk.2 + s)).getD (Sum.inr (z.getRight?.getD 0 + s))

/-- `shiftI` on the sum form `i ⊕ (j, k) ⊕ j` of the instructions other than `one`. -/
def shiftY (s : ℕ) (y : ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) : ℕ ⊕ (ℕ × ℕ) ⊕ ℕ :=
  (y.getLeft?.map Sum.inl).getD (Sum.inr (shiftZ s (y.getRight?.getD (Sum.inr 0))))

/-- `shiftI` on the sum form of instructions. -/
def shiftS (s : ℕ) (x : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ)) : Option (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) :=
  x.map (shiftY s)

theorem equivSum_shiftI (s : ℕ) (ins : SLPInstr) :
    SLPInstr.equivSum (shiftI s ins) = shiftS s (SLPInstr.equivSum ins) := by
  cases ins <;> rfl

abbrev encZ : (ℕ × ℕ) ⊕ ℕ ↪ List Bool := encSum (encPair encUnary encUnary) encUnary
abbrev encY : ℕ ⊕ (ℕ × ℕ) ⊕ ℕ ↪ List Bool := encSum encUnary encZ

section SumRules

variable {γ α β : Type} {enc : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}

@[fun_prop]
theorem sumInl' {g : γ → α} (hg : ComputableInPolyTime g enc encA) :
    ComputableInPolyTime (fun x => (Sum.inl (g x) : α ⊕ β)) enc (encSum encA encB) :=
  (sumInl encA encB).comp hg

@[fun_prop]
theorem sumInr' {g : γ → β} (hg : ComputableInPolyTime g enc encB) :
    ComputableInPolyTime (fun x => (Sum.inr (g x) : α ⊕ β)) enc (encSum encA encB) :=
  (sumInr encA encB).comp hg

@[fun_prop]
theorem getLeft?' {g : γ → α ⊕ β} (hg : ComputableInPolyTime g enc (encSum encA encB)) :
    ComputableInPolyTime (fun x => (g x).getLeft?) enc (encOption encA) :=
  GroupIsoSec.CohomAlg2.getLeft?_polyTime'' hg

@[fun_prop]
theorem getRight?' {g : γ → α ⊕ β} (hg : ComputableInPolyTime g enc (encSum encA encB)) :
    ComputableInPolyTime (fun x => (g x).getRight?) enc (encOption encB) :=
  GroupIsoSec.CohomAlg2.getRight?_polyTime'' hg

end SumRules

theorem shiftZ_polyTime : ComputableInPolyTime (fun x : ℕ × ((ℕ × ℕ) ⊕ ℕ) => shiftZ x.1 x.2)
    (encPair encUnary encZ) encZ := by
  unfold shiftZ
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem shiftZ_polyTime' {s : γ → ℕ} {z : γ → (ℕ × ℕ) ⊕ ℕ} (hs : ComputableInPolyTime s enc encUnary)
    (hz : ComputableInPolyTime z enc encZ) :
    ComputableInPolyTime (fun x => shiftZ (s x) (z x)) enc encZ :=
  shiftZ_polyTime.comp (g := fun x => (s x, z x)) (hs.prod hz)

end Compositional

theorem shiftY_polyTime : ComputableInPolyTime (fun x : ℕ × (ℕ ⊕ (ℕ × ℕ) ⊕ ℕ) => shiftY x.1 x.2)
    (encPair encUnary encY) encY := by
  unfold shiftY
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem shiftY_polyTime' {s : γ → ℕ} {y : γ → ℕ ⊕ (ℕ × ℕ) ⊕ ℕ}
    (hs : ComputableInPolyTime s enc encUnary) (hy : ComputableInPolyTime y enc encY) :
    ComputableInPolyTime (fun x => shiftY (s x) (y x)) enc encY :=
  shiftY_polyTime.comp (g := fun x => (s x, y x)) (hs.prod hy)

end Compositional

theorem shiftI_polyTime : ComputableInPolyTime (fun x : ℕ × SLPInstr => shiftI x.1 x.2)
    (encPair encUnary SLPInstr.enc) SLPInstr.enc := by
  have h : ComputableInPolyTime (fun x : ℕ × SLPInstr => shiftS x.1 (SLPInstr.equivSum x.2))
      (encPair encUnary SLPInstr.enc) GroupIsoSec.CohomAlg2.encInsS := by
    have h1 : ComputableInPolyTime (fun x : ℕ × SLPInstr => SLPInstr.equivSum x.2)
        (encPair encUnary SLPInstr.enc) GroupIsoSec.CohomAlg2.encInsS :=
      GroupIsoSec.CohomAlg2.equivSum_polyTime.comp (snd _ _)
    unfold shiftS
    polytime
  refine h.of_enc_eq fun x => ?_
  change GroupIsoSec.CohomAlg2.encInsS (SLPInstr.equivSum (shiftI x.1 x.2)) = _
  rw [equivSum_shiftI]

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem shiftI_polyTime' {s : γ → ℕ} {ins : γ → SLPInstr} (hs : ComputableInPolyTime s enc encUnary)
    (hi : ComputableInPolyTime ins enc SLPInstr.enc) :
    ComputableInPolyTime (fun x => shiftI (s x) (ins x)) enc SLPInstr.enc :=
  shiftI_polyTime.comp (g := fun x => (s x, ins x)) (hs.prod hi)

@[fun_prop]
theorem instrs_polyTime' {P : γ → SLP} (hP : ComputableInPolyTime P enc SLP.enc) :
    ComputableInPolyTime (fun x => (P x).instrs) enc (encList SLPInstr.enc) :=
  GroupIsoSec.CohomAlg2.slp_instrs_polyTime.comp hP

@[fun_prop]
theorem outs_polyTime' {P : γ → SLP} (hP : ComputableInPolyTime P enc SLP.enc) :
    ComputableInPolyTime (fun x => (P x).outs) enc (encList encUnary) :=
  GroupIsoSec.CohomAlg2.slp_outs_polyTime.comp hP

end Compositional

theorem offs_polyTime : ComputableInPolyTime (fun x : List SLP × ℕ => offs x.1 x.2)
    (encPair (encList SLP.enc) encUnary) encUnary := by
  unfold offs
  have h1 : ComputableInPolyTime (fun x : List SLP × ℕ => (x.1.take x.2).flatMap fun P => P.instrs)
      (encPair (encList SLP.enc) encUnary) (encList SLPInstr.enc) := by
    polytime
  exact (by polytime : ComputableInPolyTime (fun l : List SLPInstr => l.length)
    (encList SLPInstr.enc) encUnary).comp h1

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem offs_polyTime' {Ps : γ → List SLP} {k : γ → ℕ}
    (hP : ComputableInPolyTime Ps enc (encList SLP.enc)) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => offs (Ps x) (k x)) enc encUnary :=
  offs_polyTime.comp (g := fun x => (Ps x, k x)) (hP.prod hk)

end Compositional

/-- **The concatenation runs in polynomial time.** -/
theorem catN_polyTime : ComputableInPolyTime catN (encList SLP.enc) SLP.enc := by
  have hi : ComputableInPolyTime (fun Ps : List SLP => (List.range Ps.length).flatMap fun k =>
      (Ps.getD k ⟨[], []⟩).instrs.map (shiftI (offs Ps k))) (encList SLP.enc)
      (encList SLPInstr.enc) := by
    polytime
  have ho : ComputableInPolyTime (fun Ps : List SLP => (List.range Ps.length).flatMap fun k =>
      (Ps.getD k ⟨[], []⟩).outs.map (· + offs Ps k)) (encList SLP.enc) (encList encUnary) := by
    polytime
  exact (hi.prod ho).of_enc_eq fun _ => rfl

end GroupIso.Deg2.W3Cl
