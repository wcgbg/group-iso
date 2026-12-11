import GroupIso.F2Enc.CarPT
import GroupIso.W4DMisc.SpanClose

/-!
# The additive kernel as a linear span

`transport:local-size` (proof of `transport:local-size`, "An additive kernel in the input group":
"their closure under conjugation by `H` generates `H ∩ B`. Since `B` is elementary abelian,
compute this closure by enlarging a linear span inside `B`; at most `dim_{F_p} B` strict
enlargements occur. Keep word lifts for a basis."), for carried elements whose additive
coordinates are read by the scheme.

* `sel par a L`: a greedy selection from `L` of elements whose additive coordinates are linearly
  independent (at most `a` of them);
* `round par a gs B`: one enlargement, by the conjugates `g b g⁻¹` of `b ∈ B` by `g ∈ gs`;
* `kerB par a gs K0`: `a + 1` enlargements from the selection of `K0`.

Polynomial time: every state has at most `a` elements, each from `K0` or a conjugate.
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.CohomAlg2
  Turing.MultiTapeTM ComputableInPolyTime

variable {S : GrpEncScheme}

/-! ### Definitions -/

/-- One step of the greedy selection: append `x` if fewer than `a` elements are selected and its
coordinates are not in the span of those of the selected ones. -/
def selStep (par : CPar S) (a : ℕ) (B : List (Car S)) (x : Car S) : List (Car S) :=
  if B.length < a then
    (if FpLA.memSpan par.2.1 a (B.map (cEta par)) (cEta par x) then B else B ++ [x]) else B

/-- The greedy selection. -/
def sel (par : CPar S) (a : ℕ) (L : List (Car S)) : List (Car S) := L.foldl (selStep par a) []

/-- The conjugates `g b g⁻¹`, `g ∈ gs`, `b ∈ B`. -/
def conjs (par : CPar S) (gs B : List (Car S)) : List (Car S) :=
  (gs.map fun g => B.map fun b => cConj par g b).flatten

/-- One enlargement. -/
def round (par : CPar S) (a : ℕ) (gs B : List (Car S)) : List (Car S) :=
  sel par a (B ++ conjs par gs B)

/-- **The span closure**: `a + 1` enlargements. -/
def kerB (par : CPar S) (a : ℕ) (gs K0 : List (Car S)) : List (Car S) :=
  (List.range (a + 1)).foldl (fun B _ => round par a gs B) (sel par a K0)

/-! ### Shapes of the states -/

theorem selStep_cases (par : CPar S) (a : ℕ) (B : List (Car S)) (x : Car S) :
    selStep par a B x = B ∨ (selStep par a B x = B ++ [x] ∧ B.length < a) := by
  unfold selStep
  split_ifs with h h'
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

/-- The states of the selection: elements of `L`, at most `a` of them. -/
theorem foldl_selStep_mem (par : CPar S) (a : ℕ) (L : List (Car S)) :
    ∀ B : List (Car S), B.length ≤ a →
      (L.foldl (selStep par a) B).length ≤ a ∧
        ∀ x ∈ L.foldl (selStep par a) B, x ∈ B ∨ x ∈ L := by
  induction L with
  | nil => intro B hB; exact ⟨hB, fun x hx => Or.inl hx⟩
  | cons y L ih =>
    intro B hB
    rw [List.foldl_cons]
    rcases selStep_cases par a B y with h | ⟨h, hlt⟩
    · rw [h]
      obtain ⟨h1, h2⟩ := ih B hB
      exact ⟨h1, fun x hx => (h2 x hx).imp id (List.mem_cons_of_mem _)⟩
    · rw [h]
      obtain ⟨h1, h2⟩ := ih (B ++ [y]) (by simp; omega)
      refine ⟨h1, fun x hx => ?_⟩
      rcases h2 x hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (by simp at hx; simp [hx])
      · exact Or.inr (List.mem_cons_of_mem _ hx)

theorem sel_spec_shape (par : CPar S) (a : ℕ) (L : List (Car S)) :
    (sel par a L).length ≤ a ∧ ∀ x ∈ sel par a L, x ∈ L := by
  obtain ⟨h1, h2⟩ := foldl_selStep_mem par a L [] (Nat.zero_le _)
  exact ⟨h1, fun x hx => (h2 x hx).resolve_left (by simp)⟩

theorem mem_conjs {par : CPar S} {gs B : List (Car S)} {x : Car S} (hx : x ∈ conjs par gs B) :
    ∃ g ∈ gs, ∃ b ∈ B, x = cConj par g b := by
  unfold conjs at hx
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hxl
  exact ⟨g, hg, b, hb, rfl⟩

/-- The states of the closure: at most `a` elements, each in `K0` or a conjugate. -/
theorem kerB_state (par : CPar S) (a : ℕ) (gs K0 : List (Car S)) (l : List ℕ) :
    let B := l.foldl (fun B _ => round par a gs B) (sel par a K0)
    B.length ≤ a ∧ ∀ x ∈ B, x ∈ K0 ∨ ∃ g b, x = cConj par g b := by
  induction l using List.reverseRecOn with
  | nil =>
    obtain ⟨h1, h2⟩ := sel_spec_shape par a K0
    exact ⟨h1, fun x hx => Or.inl (h2 x hx)⟩
  | append_singleton l i ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨-, h2⟩ := ih
    obtain ⟨h3, h4⟩ := sel_spec_shape par a (l.foldl (fun B _ => round par a gs B) (sel par a K0)
      ++ conjs par gs (l.foldl (fun B _ => round par a gs B) (sel par a K0)))
    refine ⟨h3, fun x hx => ?_⟩
    rcases List.mem_append.1 (h4 x hx) with hx | hx
    · exact h2 x hx
    · obtain ⟨g, -, b, -, rfl⟩ := mem_conjs hx
      exact Or.inr ⟨g, b, rfl⟩

/-! ### Polynomial time -/

theorem encList_le_of {α : Type} (enc : α ↪ List Bool) (B : List α) (M : ℕ)
    (h : ∀ x ∈ B, (enc x).length ≤ M) : (encList enc B).length ≤ B.length * (2 * M + 1) := by
  rw [length_encList]
  have := List.sum_le_length_nsmul (B.map fun a => 2 * (enc a).length + 1) (2 * M + 1)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := h y hy
      omega)
  simpa using this

theorem selStep_polyTime : ComputableInPolyTime
    (fun q : ((CPar S × ℕ) × List (Car S)) × Car S => selStep q.1.1.1 q.1.1.2 q.1.2 q.2)
    (encPair (encPair (encPair (encCPar S) encUnary) (encList (encCar S))) (encCar S))
    (encList (encCar S)) := by
  unfold selStep
  have he := cEta_polyTime (S := S)
  have hpar : ComputableInPolyTime (fun q : ((CPar S × ℕ) × List (Car S)) × Car S => q.1.1.1)
      (encPair (encPair (encPair (encCPar S) encUnary) (encList (encCar S))) (encCar S))
      (encCPar S) := (fst _ _).fst'.fst'
  have hB : ComputableInPolyTime (fun q : ((CPar S × ℕ) × List (Car S)) × Car S => q.1.2)
      (encPair (encPair (encPair (encCPar S) encUnary) (encList (encCar S))) (encCar S))
      (encList (encCar S)) := (fst _ _).snd'
  have hvs : ComputableInPolyTime (fun q : ((CPar S × ℕ) × List (Car S)) × Car S =>
      q.1.2.map (cEta q.1.1.1))
      (encPair (encPair (encPair (encCPar S) encUnary) (encList (encCar S))) (encCar S))
      (encList QTMTInst.encFVec) :=
    mapWithInput (f := fun (q : ((CPar S × ℕ) × List (Car S)) × Car S) (b : Car S) =>
      cEta q.1.1.1 b) hB (he.comp (g := fun z : (((CPar S × ℕ) × List (Car S)) × Car S) × Car S =>
        (z.1.1.1.1, z.2)) (hpar.comp (fst _ _) |>.prod (snd _ _)))
  have hw : ComputableInPolyTime (fun q : ((CPar S × ℕ) × List (Car S)) × Car S =>
      cEta q.1.1.1 q.2)
      (encPair (encPair (encPair (encCPar S) encUnary) (encList (encCar S))) (encCar S))
      QTMTInst.encFVec := he.comp (g := fun q : ((CPar S × ℕ) × List (Car S)) × Car S =>
        (q.1.1.1, q.2)) (hpar.prod (snd _ _))
  have hm := GroupIso.W4DMisc.memSpanW_polyTime ((fst _ _).fst'.fst'.snd'.fst' : ComputableInPolyTime
    (fun q : ((CPar S × ℕ) × List (Car S)) × Car S => q.1.1.1.2.1) _ encUnary)
    ((fst _ _).fst'.snd' : ComputableInPolyTime
    (fun q : ((CPar S × ℕ) × List (Car S)) × Car S => q.1.1.2) _ encUnary) hvs hw
  polytime

theorem foldl_selStep_length (par : CPar S) (a : ℕ) (L : List (Car S)) :
    ∀ B : List (Car S), (L.foldl (selStep par a) B).length ≤ B.length + L.length := by
  induction L with
  | nil => intro B; simp
  | cons y L ih =>
    intro B
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    rcases selStep_cases par a B y with h | ⟨h, -⟩
    · rw [h]; simp
    · rw [h]; simp; omega

theorem sel_polyTime {γ : Type} {encIn : γ ↪ List Bool} {par : γ → CPar S} {a : γ → ℕ}
    {L : γ → List (Car S)} (hpar : ComputableInPolyTime par encIn (encCPar S))
    (ha : ComputableInPolyTime a encIn encUnary)
    (hL : ComputableInPolyTime L encIn (encList (encCar S))) :
    ComputableInPolyTime (fun x => sel (par x) (a x) (L x)) encIn (encList (encCar S)) := by
  unfold sel
  have hu := hL.polyBounded_length
  refine foldlWith (par := fun x => (par x, a x)) (list := L) (init := fun _ => [])
    (step := fun q B y => selStep q.1 q.2 B y)
    (B := fun x => (encList (encCar S) (L x)).length * (2 * (encList (encCar S) (L x)).length + 1))
    (hpar.prod ha) hL (const []) selStep_polyTime
    (hu.mul (((PolyBounded.const 2).mul hu).add (PolyBounded.const 1))) fun x i hi => ?_
  have hl1 := foldl_selStep_length (par x) (a x) ((L x).take i) []
  obtain ⟨-, hl2⟩ := foldl_selStep_mem (par x) (a x) ((L x).take i) [] (Nat.zero_le _)
  have hlen : (L x).length ≤ (encList (encCar S) (L x)).length :=
    SizedListEncoding.length_le (encA := encCar S) (encL := encList (encCar S)) (L x)
  refine (encList_le_of _ _ (encList (encCar S) (L x)).length fun y hy => ?_).trans ?_
  · have hy' : y ∈ L x := List.mem_of_mem_take ((hl2 y hy).resolve_left (by simp))
    exact SizedListEncoding.length_elem_le (encA := encCar S) (encL := encList (encCar S)) _ _ hy'
  · have : ((L x).take i).length ≤ (L x).length := List.length_take_le' _ _
    simp only [List.length_nil, zero_add] at hl1
    exact Nat.mul_le_mul_right _ (le_trans (by exact hl1) (by omega))

/-- The input of `round` and `kerB`: `((par, a), gs)` and a list. -/
abbrev encRIn (S : GrpEncScheme) : ((CPar S × ℕ) × List (Car S)) × List (Car S) ↪ List Bool :=
  encPair (encPair (encPair (encCPar S) encUnary) (encList (encCar S))) (encList (encCar S))

theorem conjs_polyTime : ComputableInPolyTime
    (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => conjs q.1.1.1 q.1.2 q.2)
    (encRIn S) (encList (encCar S)) := by
  unfold conjs
  have hc := cConj_polyTime (S := S)
  have hin : ComputableInPolyTime
      (fun z : (((CPar S × ℕ) × List (Car S)) × List (Car S)) × Car S =>
        z.1.2.map fun b => cConj z.1.1.1.1 z.2 b)
      (encPair (encRIn S) (encCar S)) (encList (encCar S)) :=
    mapWithInput (f := fun (z : (((CPar S × ℕ) × List (Car S)) × List (Car S)) × Car S)
      (b : Car S) => cConj z.1.1.1.1 z.2 b) (fst _ _).snd'
      (hc.comp (g := fun w : ((((CPar S × ℕ) × List (Car S)) × List (Car S)) × Car S) × Car S =>
        (w.1.1.1.1.1, w.1.2, w.2)) ((fst _ _).fst'.fst'.fst'.fst'.prod
          ((fst _ _).snd'.prod (snd _ _))))
  have hout : ComputableInPolyTime
      (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) =>
        q.1.2.map fun g => q.2.map fun b => cConj q.1.1.1 g b)
      (encRIn S) (encList (encList (encCar S))) :=
    mapWithInput (f := fun (q : ((CPar S × ℕ) × List (Car S)) × List (Car S)) (g : Car S) =>
      q.2.map fun b => cConj q.1.1.1 g b) (fst _ _).snd' hin
  polytime

theorem round_polyTime : ComputableInPolyTime
    (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => round q.1.1.1 q.1.1.2 q.1.2 q.2)
    (encRIn S) (encList (encCar S)) := by
  unfold round
  have hc := conjs_polyTime (S := S)
  exact sel_polyTime (fst _ _).fst'.fst' (fst _ _).fst'.snd'
    (by polytime)

/-- **The span closure is polynomial-time.** -/
theorem kerB_polyTime : ComputableInPolyTime
    (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => kerB q.1.1.1 q.1.1.2 q.1.2 q.2)
    (encRIn S) (encList (encCar S)) := by
  obtain ⟨C, k, hS⟩ := S.size
  unfold kerB
  have hr := round_polyTime (S := S)
  have hstep : ComputableInPolyTime
      (fun z : (((CPar S × ℕ) × List (Car S)) × List (Car S)) × ℕ =>
        round z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2)
      (encPair (encPair (encPair (encPair (encCPar S) encUnary) (encList (encCar S)))
        (encList (encCar S))) encUnary) (encList (encCar S)) :=
    hr.comp (fst _ _)
  have hlist : ComputableInPolyTime
      (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => List.range (q.1.1.2 + 1))
      (encRIn S) (encList encUnary) := by
    have := ((fst _ _).fst'.snd' : ComputableInPolyTime
      (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => q.1.1.2) (encRIn S) encUnary)
    polytime
  have hu := (snd (encPair (encPair (encCPar S) encUnary) (encList (encCar S)))
    (encList (encCar S))).polyBounded_length
  have ha := ((fst _ _).fst'.snd' : ComputableInPolyTime
      (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => q.1.1.2) (encRIn S)
        encUnary).polyBounded_length
  have hb := cBound_poly_of_le (encA := encRIn S) C k
    (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => q.1.1.1)
    fun x => by simp only [length_encPair]; omega
  refine foldlWith (par := fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => q.1)
    (list := fun q => List.range (q.1.1.2 + 1)) (init := fun q => sel q.1.1.1 q.1.1.2 q.2)
    (step := fun q B _ => round q.1.1 q.1.2 q.2 B)
    (B := fun q => (encUnary q.1.1.2).length * (2 * ((encList (encCar S) q.2).length +
      cBound C k q.1.1.1) + 1))
    (fst _ _) hlist (sel_polyTime (fst _ _).fst'.fst' (fst _ _).fst'.snd' (snd _ _)) hstep
    (ha.mul (((PolyBounded.const 2).mul (hu.add hb)).add (PolyBounded.const 1)))
    fun q i _ => ?_
  obtain ⟨h1, h2⟩ := kerB_state q.1.1.1 q.1.1.2 q.1.2 q.2 ((List.range (q.1.1.2 + 1)).take i)
  refine (encList_le_of _ _ ((encList (encCar S) q.2).length + cBound C k q.1.1.1)
    fun y hy => ?_).trans ?_
  · rcases h2 y hy with hy | ⟨g, b, rfl⟩
    · have := SizedListEncoding.length_elem_le (encA := encCar S) (encL := encList (encCar S))
        _ _ hy
      omega
    · have := size_cConj hS q.1.1.1 g b
      omega
  · simp only [encUnary_apply, List.length_replicate]
    exact Nat.mul_le_mul_right _ h1

end GroupIso.F2Enc
