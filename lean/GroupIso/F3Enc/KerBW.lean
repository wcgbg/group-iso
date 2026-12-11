import GroupIso.F2Enc.Span

/-!
# The additive kernel span closure with words

`transport:local-size` (proof of `transport:local-size`: "compute this closure by enlarging a
linear span inside `B` ... Keep word lifts for a basis"), for the output convention of `prelim:group-encoding` (kernel elements are returned with straight-line programs). The span closure
`F2Enc.kerB par a gs K0` keeps a basis of carried kernel elements; each of them is a conjugate
`u k u⁻¹` of an element `k ∈ K0` by a product `u` of at most `a + 1` elements of `gs`.

`kerBW` runs the same closure on elements *tagged* with the index of `k` in `K0` and the list of
indices of the factors of `u`:

* `kerBW_fst`: forgetting the tags gives `kerB` exactly;
* `kerBW_conj`: every element of the result is `conjW par gs u (K0[k])` for its tag `(k, u)`;
* `kerBW_polyTime`: polynomial time (the tags have at most `a + 1` entries).
-/

namespace GroupIso.F3Enc

open GroupIso.F2Enc GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.CohomAlg2
  Turing.MultiTapeTM ComputableInPolyTime

variable {S : GrpEncScheme}

/-- Tags: the index of an element of `K0` and the indices of the conjugating generators. -/
abbrev Tag : Type := ℕ × List ℕ

/-- The encoding of tags. -/
abbrev encTag : Tag ↪ List Bool := encPair encUnary (encList encUnary)

variable (S) in
/-- Tagged carried elements. -/
abbrev TC : Type := Car S × Tag

variable (S) in
/-- The encoding of tagged carried elements. -/
abbrev encTC : TC S ↪ List Bool := encPair (encCar S) encTag

/-! ### Definitions -/

/-- `u k u⁻¹` for the generators of `gs` with indices `u` (outermost first). -/
def conjW (par : CPar S) (gs : List (Car S)) (u : List ℕ) (c : Car S) : Car S :=
  u.foldr (fun j acc => cConj par (gs.getD j (cOne par)) acc) c

/-- One step of the greedy selection, on tagged elements. -/
def selStepW (par : CPar S) (a : ℕ) (B : List (TC S)) (x : TC S) : List (TC S) :=
  if B.length < a then
    (if FpLA.memSpan par.2.1 a (B.map fun b => cEta par b.1) (cEta par x.1) then B else B ++ [x])
  else B

/-- The greedy selection, on tagged elements. -/
def selW (par : CPar S) (a : ℕ) (L : List (TC S)) : List (TC S) := L.foldl (selStepW par a) []

/-- The tagged conjugates. -/
def conjsW (par : CPar S) (gs : List (Car S)) (B : List (TC S)) : List (TC S) :=
  (List.range gs.length).flatMap fun j =>
    B.map fun b => (cConj par (gs.getD j (cOne par)) b.1, (b.2.1, j :: b.2.2))

/-- One enlargement, on tagged elements. -/
def roundW (par : CPar S) (a : ℕ) (gs : List (Car S)) (B : List (TC S)) : List (TC S) :=
  selW par a (B ++ conjsW par gs B)

/-- The elements of `K0`, tagged. -/
def tag0 (par : CPar S) (K0 : List (Car S)) : List (TC S) :=
  (List.range K0.length).map fun k => (K0.getD k (cOne par), (k, []))

/-- **The span closure with tags.** -/
def kerBW (par : CPar S) (a : ℕ) (gs K0 : List (Car S)) : List (TC S) :=
  (List.range (a + 1)).foldl (fun B _ => roundW par a gs B) (selW par a (tag0 par K0))

/-! ### Forgetting the tags -/

theorem map_getD_range {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun j => l.getD j d) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem]

theorem selStepW_fst (par : CPar S) (a : ℕ) (B : List (TC S)) (x : TC S) :
    (selStepW par a B x).map Prod.fst = selStep par a (B.map Prod.fst) x.1 := by
  unfold selStepW selStep
  simp only [List.length_map, List.map_map, Function.comp_def]
  split_ifs <;> simp

theorem foldl_selStepW_fst (par : CPar S) (a : ℕ) (L : List (TC S)) :
    ∀ B : List (TC S), (L.foldl (selStepW par a) B).map Prod.fst =
      (L.map Prod.fst).foldl (selStep par a) (B.map Prod.fst) := by
  induction L with
  | nil => intro B; rfl
  | cons x L ih =>
    intro B
    rw [List.foldl_cons, ih, selStepW_fst]
    rfl

theorem selW_fst (par : CPar S) (a : ℕ) (L : List (TC S)) :
    (selW par a L).map Prod.fst = sel par a (L.map Prod.fst) :=
  foldl_selStepW_fst par a L []

theorem conjsW_fst (par : CPar S) (gs : List (Car S)) (B : List (TC S)) :
    (conjsW par gs B).map Prod.fst = conjs par gs (B.map Prod.fst) := by
  unfold conjsW conjs
  conv_rhs => rw [← map_getD_range gs (cOne par)]
  simp [Function.comp_def, List.flatMap_def]

theorem roundW_fst (par : CPar S) (a : ℕ) (gs : List (Car S)) (B : List (TC S)) :
    (roundW par a gs B).map Prod.fst = F2Enc.round par a gs (B.map Prod.fst) := by
  unfold roundW F2Enc.round
  rw [selW_fst, List.map_append, conjsW_fst]

theorem tag0_fst (par : CPar S) (K0 : List (Car S)) : (tag0 par K0).map Prod.fst = K0 := by
  unfold tag0
  rw [List.map_map]
  exact map_getD_range K0 (cOne par)

theorem foldl_roundW_fst (par : CPar S) (a : ℕ) (gs : List (Car S)) (l : List ℕ) :
    ∀ B : List (TC S), (l.foldl (fun B _ => roundW par a gs B) B).map Prod.fst =
      l.foldl (fun B _ => F2Enc.round par a gs B) (B.map Prod.fst) := by
  induction l with
  | nil => intro B; rfl
  | cons i l ih =>
    intro B
    rw [List.foldl_cons, ih, roundW_fst]
    rfl

/-- **Forgetting the tags gives the span closure.** -/
theorem kerBW_fst (par : CPar S) (a : ℕ) (gs K0 : List (Car S)) :
    (kerBW par a gs K0).map Prod.fst = kerB par a gs K0 := by
  unfold kerBW kerB
  rw [foldl_roundW_fst, selW_fst, tag0_fst]

/-! ### The tags -/

/-- A tagged element whose tag `(k, u)` has `k` in range, at most `r` factors in range, and which
is `u K0[k] u⁻¹`. -/
def Good (par : CPar S) (gs K0 : List (Car S)) (r : ℕ) (x : TC S) : Prop :=
  x.2.1 < K0.length ∧ x.2.2.length ≤ r ∧ (∀ j ∈ x.2.2, j < gs.length) ∧
    x.1 = conjW par gs x.2.2 (K0.getD x.2.1 (cOne par))

theorem Good.mono {par : CPar S} {gs K0 : List (Car S)} {r r' : ℕ} {x : TC S}
    (h : Good par gs K0 r x) (hr : r ≤ r') : Good par gs K0 r' x :=
  ⟨h.1, h.2.1.trans hr, h.2.2⟩

theorem selStepW_cases (par : CPar S) (a : ℕ) (B : List (TC S)) (x : TC S) :
    selStepW par a B x = B ∨ (selStepW par a B x = B ++ [x] ∧ B.length < a) := by
  unfold selStepW
  split_ifs with h h'
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

theorem foldl_selStepW_mem (par : CPar S) (a : ℕ) (L : List (TC S)) :
    ∀ B : List (TC S), B.length ≤ a →
      (L.foldl (selStepW par a) B).length ≤ a ∧
        ∀ x ∈ L.foldl (selStepW par a) B, x ∈ B ∨ x ∈ L := by
  induction L with
  | nil => intro B hB; exact ⟨hB, fun x hx => Or.inl hx⟩
  | cons y L ih =>
    intro B hB
    rw [List.foldl_cons]
    rcases selStepW_cases par a B y with h | ⟨h, hlt⟩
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

theorem foldl_selStepW_length (par : CPar S) (a : ℕ) (L : List (TC S)) :
    ∀ B : List (TC S), (L.foldl (selStepW par a) B).length ≤ B.length + L.length := by
  induction L with
  | nil => intro B; simp
  | cons y L ih =>
    intro B
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    rcases selStepW_cases par a B y with h | ⟨h, -⟩
    · rw [h]; simp
    · rw [h]; simp; omega

theorem selW_shape (par : CPar S) (a : ℕ) (L : List (TC S)) :
    (selW par a L).length ≤ a ∧ ∀ x ∈ selW par a L, x ∈ L := by
  obtain ⟨h1, h2⟩ := foldl_selStepW_mem par a L [] (Nat.zero_le _)
  exact ⟨h1, fun x hx => (h2 x hx).resolve_left (by simp)⟩

theorem mem_conjsW {par : CPar S} {gs : List (Car S)} {B : List (TC S)} {x : TC S}
    (hx : x ∈ conjsW par gs B) : ∃ j < gs.length, ∃ b ∈ B,
      x = (cConj par (gs.getD j (cOne par)) b.1, (b.2.1, j :: b.2.2)) := by
  unfold conjsW at hx
  obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.1 hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hxj
  exact ⟨j, List.mem_range.1 hj, b, hb, rfl⟩

theorem good_conj {par : CPar S} {gs K0 : List (Car S)} {r j : ℕ} (hj : j < gs.length)
    {b : TC S} (hb : Good par gs K0 r b) :
    Good par gs K0 (r + 1) (cConj par (gs.getD j (cOne par)) b.1, (b.2.1, j :: b.2.2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hb
  refine ⟨h1, by simp; omega, fun j' hj' => ?_, ?_⟩
  · rcases List.mem_cons.1 hj' with rfl | hj'
    · exact hj
    · exact h3 j' hj'
  · simp only [conjW, List.foldr_cons]
    rw [h4]
    rfl

/-- The states of the closure: at most `a` elements, all good. -/
theorem kerBW_state (par : CPar S) (a : ℕ) (gs K0 : List (Car S)) (l : List ℕ) :
    let B := l.foldl (fun B _ => roundW par a gs B) (selW par a (tag0 par K0))
    B.length ≤ a ∧ ∀ x ∈ B, Good par gs K0 l.length x := by
  induction l using List.reverseRecOn with
  | nil =>
    obtain ⟨h1, h2⟩ := selW_shape par a (tag0 par K0)
    refine ⟨h1, fun x hx => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (h2 x hx)
    exact ⟨List.mem_range.1 hk, by simp, by simp, rfl⟩
  | append_singleton l i ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    obtain ⟨-, h2⟩ := ih
    set B := l.foldl (fun B _ => roundW par a gs B) (selW par a (tag0 par K0))
    obtain ⟨h3, h4⟩ := selW_shape par a (B ++ conjsW par gs B)
    refine ⟨h3, fun x hx => ?_⟩
    rcases List.mem_append.1 (h4 x hx) with hx | hx
    · exact (h2 x hx).mono (Nat.le_succ _)
    · obtain ⟨j, hj, b, hb, rfl⟩ := mem_conjsW hx
      exact good_conj hj (h2 b hb)

/-- **Every element of the result is `u K0[k] u⁻¹` for its tag `(k, u)`.** -/
theorem kerBW_conj (par : CPar S) (a : ℕ) (gs K0 : List (Car S)) {x : TC S}
    (hx : x ∈ kerBW par a gs K0) : x.1 = conjW par gs x.2.2 (K0.getD x.2.1 (cOne par)) :=
  ((kerBW_state par a gs K0 (List.range (a + 1))).2 x hx).2.2.2

/-! ### Polynomial time -/

/-- The input of `roundW` and `kerBW`'s step. -/
abbrev encRW (S : GrpEncScheme) : ((CPar S × ℕ) × List (Car S)) × List (TC S) ↪ List Bool :=
  encPair (encPair (encPair (encCPar S) encUnary) (encList (encCar S))) (encList (encTC S))

theorem selStepW_polyTime : ComputableInPolyTime
    (fun q : ((CPar S × ℕ) × List (TC S)) × TC S => selStepW q.1.1.1 q.1.1.2 q.1.2 q.2)
    (encPair (encPair (encPair (encCPar S) encUnary) (encList (encTC S))) (encTC S))
    (encList (encTC S)) := by
  unfold selStepW
  have he := cEta_polyTime (S := S)
  have hpar : ComputableInPolyTime (fun q : ((CPar S × ℕ) × List (TC S)) × TC S => q.1.1.1)
      (encPair (encPair (encPair (encCPar S) encUnary) (encList (encTC S))) (encTC S))
      (encCPar S) := (fst _ _).fst'.fst'
  have hB : ComputableInPolyTime (fun q : ((CPar S × ℕ) × List (TC S)) × TC S => q.1.2)
      (encPair (encPair (encPair (encCPar S) encUnary) (encList (encTC S))) (encTC S))
      (encList (encTC S)) := (fst _ _).snd'
  have hvs : ComputableInPolyTime (fun q : ((CPar S × ℕ) × List (TC S)) × TC S =>
      q.1.2.map (fun b => cEta q.1.1.1 b.1))
      (encPair (encPair (encPair (encCPar S) encUnary) (encList (encTC S))) (encTC S))
      (encList QTMTInst.encFVec) :=
    mapWithInput (f := fun (q : ((CPar S × ℕ) × List (TC S)) × TC S) (b : TC S) =>
      cEta q.1.1.1 b.1) hB (he.comp (g := fun z : (((CPar S × ℕ) × List (TC S)) × TC S) × TC S =>
        (z.1.1.1.1, z.2.1)) (hpar.comp (fst _ _) |>.prod (snd _ _).fst'))
  have hw : ComputableInPolyTime (fun q : ((CPar S × ℕ) × List (TC S)) × TC S =>
      cEta q.1.1.1 q.2.1)
      (encPair (encPair (encPair (encCPar S) encUnary) (encList (encTC S))) (encTC S))
      QTMTInst.encFVec := he.comp (g := fun q : ((CPar S × ℕ) × List (TC S)) × TC S =>
        (q.1.1.1, q.2.1)) (hpar.prod (snd _ _).fst')
  have hm := GroupIso.W4DMisc.memSpanW_polyTime ((fst _ _).fst'.fst'.snd'.fst' : ComputableInPolyTime
    (fun q : ((CPar S × ℕ) × List (TC S)) × TC S => q.1.1.1.2.1) _ encUnary)
    ((fst _ _).fst'.snd' : ComputableInPolyTime
    (fun q : ((CPar S × ℕ) × List (TC S)) × TC S => q.1.1.2) _ encUnary) hvs hw
  polytime

theorem selW_polyTime {γ : Type} {encIn : γ ↪ List Bool} {par : γ → CPar S} {a : γ → ℕ}
    {L : γ → List (TC S)} (hpar : ComputableInPolyTime par encIn (encCPar S))
    (ha : ComputableInPolyTime a encIn encUnary)
    (hL : ComputableInPolyTime L encIn (encList (encTC S))) :
    ComputableInPolyTime (fun x => selW (par x) (a x) (L x)) encIn (encList (encTC S)) := by
  unfold selW
  have hu := hL.polyBounded_length
  refine foldlWith (par := fun x => (par x, a x)) (list := L) (init := fun _ => [])
    (step := fun q B y => selStepW q.1 q.2 B y)
    (B := fun x => (encList (encTC S) (L x)).length * (2 * (encList (encTC S) (L x)).length + 1))
    (hpar.prod ha) hL (const []) selStepW_polyTime
    (hu.mul (((PolyBounded.const 2).mul hu).add (PolyBounded.const 1))) fun x i hi => ?_
  have hl1 := foldl_selStepW_length (par x) (a x) ((L x).take i) []
  obtain ⟨-, hl2⟩ := foldl_selStepW_mem (par x) (a x) ((L x).take i) [] (Nat.zero_le _)
  have hlen : (L x).length ≤ (encList (encTC S) (L x)).length :=
    SizedListEncoding.length_le (encA := encTC S) (encL := encList (encTC S)) (L x)
  refine (encList_le_of _ _ (encList (encTC S) (L x)).length fun y hy => ?_).trans ?_
  · have hy' : y ∈ L x := List.mem_of_mem_take ((hl2 y hy).resolve_left (by simp))
    exact SizedListEncoding.length_elem_le (encA := encTC S) (encL := encList (encTC S)) _ _ hy'
  · have : ((L x).take i).length ≤ (L x).length := List.length_take_le' _ _
    simp only [List.length_nil, zero_add] at hl1
    exact Nat.mul_le_mul_right _ (le_trans (by exact hl1) (by omega))

theorem conjsW_polyTime : ComputableInPolyTime
    (fun q : ((CPar S × ℕ) × List (Car S)) × List (TC S) => conjsW q.1.1.1 q.1.2 q.2)
    (encRW S) (encList (encTC S)) := by
  unfold conjsW
  have hc := cConj_polyTime (S := S)
  have hcO := cOne_polyTime (S := S)
  have hg : ComputableInPolyTime
      (fun z : (((CPar S × ℕ) × List (Car S)) × List (TC S)) × ℕ =>
        z.1.1.2.getD z.2 (cOne z.1.1.1.1))
      (encPair (encRW S) encUnary) (encCar S) := by
    have h1 : ComputableInPolyTime
        (fun z : (((CPar S × ℕ) × List (Car S)) × List (TC S)) × ℕ => cOne z.1.1.1.1)
        (encPair (encRW S) encUnary) (encCar S) := hcO.comp (fst _ _).fst'.fst'.fst'
    have h2 : ComputableInPolyTime
        (fun z : (((CPar S × ℕ) × List (Car S)) × List (TC S)) × ℕ =>
          getOr z.1.1.2 z.2 (cOne z.1.1.1.1))
        (encPair (encRW S) encUnary) (encCar S) := by unfold getOr; polytime
    convert h2 using 1
    funext z
    exact (getOr_eq _ _ _).symm
  have hin : ComputableInPolyTime
      (fun z : (((CPar S × ℕ) × List (Car S)) × List (TC S)) × ℕ =>
        z.1.2.map fun b => (cConj z.1.1.1.1 (z.1.1.2.getD z.2 (cOne z.1.1.1.1)) b.1,
          (b.2.1, z.2 :: b.2.2)))
      (encPair (encRW S) encUnary) (encList (encTC S)) := by
    have hcc : ComputableInPolyTime
        (fun w : ((((CPar S × ℕ) × List (Car S)) × List (TC S)) × ℕ) × TC S =>
          cConj w.1.1.1.1.1 (w.1.1.1.2.getD w.1.2 (cOne w.1.1.1.1.1)) w.2.1)
        (encPair (encPair (encRW S) encUnary) (encTC S)) (encCar S) :=
      hc.comp (g := fun w : ((((CPar S × ℕ) × List (Car S)) × List (TC S)) × ℕ) × TC S =>
        (w.1.1.1.1.1, w.1.1.1.2.getD w.1.2 (cOne w.1.1.1.1.1), w.2.1))
        ((fst _ _).fst'.fst'.fst'.fst'.prod ((hg.comp (fst _ _)).prod (snd _ _).fst'))
    have hj : ComputableInPolyTime
        (fun w : ((((CPar S × ℕ) × List (Car S)) × List (TC S)) × ℕ) × TC S => w.1.2)
        (encPair (encPair (encRW S) encUnary) (encTC S)) encUnary := (fst _ _).snd'
    have ht : ComputableInPolyTime
        (fun w : ((((CPar S × ℕ) × List (Car S)) × List (TC S)) × ℕ) × TC S => w.2.2)
        (encPair (encPair (encRW S) encUnary) (encTC S)) encTag := (snd _ _).snd'
    exact mapWithInput (f := fun (z : (((CPar S × ℕ) × List (Car S)) × List (TC S)) × ℕ)
      (b : TC S) => (cConj z.1.1.1.1 (z.1.1.2.getD z.2 (cOne z.1.1.1.1)) b.1,
        (b.2.1, z.2 :: b.2.2))) (fst _ _).snd' (by polytime)
  have hl : ComputableInPolyTime
      (fun q : ((CPar S × ℕ) × List (Car S)) × List (TC S) => List.range q.1.2.length)
      (encRW S) (encList encUnary) := by
    have := ((fst _ _).snd' : ComputableInPolyTime
      (fun q : ((CPar S × ℕ) × List (Car S)) × List (TC S) => q.1.2) (encRW S)
        (encList (encCar S)))
    polytime
  have hout : ComputableInPolyTime
      (fun q : ((CPar S × ℕ) × List (Car S)) × List (TC S) =>
        (List.range q.1.2.length).map fun j => q.2.map fun b =>
          (cConj q.1.1.1 (q.1.2.getD j (cOne q.1.1.1)) b.1, (b.2.1, j :: b.2.2)))
      (encRW S) (encList (encList (encTC S))) :=
    mapWithInput (f := fun (q : ((CPar S × ℕ) × List (Car S)) × List (TC S)) (j : ℕ) =>
      q.2.map fun b => (cConj q.1.1.1 (q.1.2.getD j (cOne q.1.1.1)) b.1, (b.2.1, j :: b.2.2)))
      hl hin
  have := (ComputableInPolyTime.flatten (encTC S)).comp hout
  convert this using 1
  funext q
  exact List.flatMap_def

theorem roundW_polyTime : ComputableInPolyTime
    (fun q : ((CPar S × ℕ) × List (Car S)) × List (TC S) => roundW q.1.1.1 q.1.1.2 q.1.2 q.2)
    (encRW S) (encList (encTC S)) := by
  unfold roundW
  have hc := conjsW_polyTime (S := S)
  exact selW_polyTime (fst _ _).fst'.fst' (fst _ _).fst'.snd' (by polytime)

/-- The bound on a good tagged element. -/
def tcBound (C k : ℕ) (q : ((CPar S × ℕ) × List (Car S)) × List (Car S)) : ℕ :=
  2 * ((encList (encCar S) q.2).length + cBound C k q.1.1.1) + 2 +
    2 * (encList (encCar S) q.2).length + (q.1.1.2 + 1) * (2 * (encList (encCar S) q.1.2).length + 1)

theorem size_good {C k : ℕ}
    (hS : ∀ d x y, (S.encEl (S.one d)).length ≤ C * ((S.encDsc d).length + 1) ^ k ∧
      (S.encEl (S.mul d x y)).length ≤ C * ((S.encDsc d).length + 1) ^ k ∧
      (S.encEl (S.inv d x)).length ≤ C * ((S.encDsc d).length + 1) ^ k)
    (q : ((CPar S × ℕ) × List (Car S)) × List (Car S)) {x : TC S}
    (hx : Good q.1.1.1 q.1.2 q.2 (q.1.1.2 + 1) x) : (encTC S x).length ≤ tcBound C k q := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hcar : (encCar S x.1).length ≤ (encList (encCar S) q.2).length + cBound C k q.1.1.1 := by
    rw [h4]
    rcases hu : x.2.2 with _ | ⟨j, u⟩
    · simp only [conjW, List.foldr_nil]
      rw [List.getD_eq_getElem _ _ h1]
      have := SizedListEncoding.length_elem_le (encA := encCar S) (encL := encList (encCar S))
        _ _ (List.getElem_mem h1)
      omega
    · simp only [conjW, List.foldr_cons]
      have := size_cConj hS q.1.1.1 (q.1.2.getD j (cOne q.1.1.1))
        (u.foldr (fun j acc => cConj q.1.1.1 (q.1.2.getD j (cOne q.1.1.1)) acc)
          (q.2.getD x.2.1 (cOne q.1.1.1)))
      omega
  have hK : q.2.length ≤ (encList (encCar S) q.2).length :=
    SizedListEncoding.length_le (encA := encCar S) (encL := encList (encCar S)) q.2
  have hg : q.1.2.length ≤ (encList (encCar S) q.1.2).length :=
    SizedListEncoding.length_le (encA := encCar S) (encL := encList (encCar S)) q.1.2
  have hu : (encList encUnary x.2.2).length ≤ x.2.2.length * (2 * q.1.2.length + 1) := by
    refine (encList_le_of encUnary x.2.2 q.1.2.length fun j hj => ?_).trans le_rfl
    simp only [encUnary_apply, List.length_replicate]
    exact (h3 j hj).le
  have hu' : x.2.2.length * (2 * q.1.2.length + 1) ≤
      (q.1.1.2 + 1) * (2 * (encList (encCar S) q.1.2).length + 1) :=
    Nat.mul_le_mul h2 (by omega)
  have : (encTC S x).length = 2 * (encCar S x.1).length + 1 +
      (2 * x.2.1 + 1 + (encList encUnary x.2.2).length) := by
    simp only [encTC, encTag, length_encPair, encUnary_apply, List.length_replicate]
  rw [this]
  unfold tcBound
  omega

/-- **The tagged span closure is polynomial-time.** -/
theorem kerBW_polyTime : ComputableInPolyTime
    (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => kerBW q.1.1.1 q.1.1.2 q.1.2 q.2)
    (encRIn S) (encList (encTC S)) := by
  obtain ⟨C, k, hS⟩ := S.size
  unfold kerBW
  have hr := roundW_polyTime (S := S)
  have hstep : ComputableInPolyTime
      (fun z : (((CPar S × ℕ) × List (Car S)) × List (TC S)) × ℕ =>
        roundW z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2)
      (encPair (encRW S) encUnary) (encList (encTC S)) :=
    hr.comp (fst _ _)
  have hlist : ComputableInPolyTime
      (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => List.range (q.1.1.2 + 1))
      (encRIn S) (encList encUnary) := by
    have := ((fst _ _).fst'.snd' : ComputableInPolyTime
      (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => q.1.1.2) (encRIn S) encUnary)
    polytime
  have htag : ComputableInPolyTime
      (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => tag0 q.1.1.1 q.2)
      (encRIn S) (encList (encTC S)) := by
    unfold tag0
    have hcO := cOne_polyTime (S := S)
    have h2 : ComputableInPolyTime
        (fun z : (((CPar S × ℕ) × List (Car S)) × List (Car S)) × ℕ =>
          getOr z.1.2 z.2 (cOne z.1.1.1.1))
        (encPair (encRIn S) encUnary) (encCar S) := by
      have h1 : ComputableInPolyTime
          (fun z : (((CPar S × ℕ) × List (Car S)) × List (Car S)) × ℕ => cOne z.1.1.1.1)
          (encPair (encRIn S) encUnary) (encCar S) := hcO.comp (fst _ _).fst'.fst'.fst'
      unfold getOr; polytime
    have h4 : ComputableInPolyTime
        (fun z : (((CPar S × ℕ) × List (Car S)) × List (Car S)) × ℕ =>
          z.1.2.getD z.2 (cOne z.1.1.1.1)) (encPair (encRIn S) encUnary) (encCar S) := by
      convert h2 using 1
      funext z
      exact (getOr_eq _ _ _).symm
    have h3 : ComputableInPolyTime
        (fun z : (((CPar S × ℕ) × List (Car S)) × List (Car S)) × ℕ =>
          ((z.1.2.getD z.2 (cOne z.1.1.1.1), (z.2, [])) : TC S))
        (encPair (encRIn S) encUnary) (encTC S) :=
      h4.prod ((snd _ _).prod (const _))
    have hl : ComputableInPolyTime
        (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => List.range q.2.length)
        (encRIn S) (encList encUnary) := by
      have := ((snd _ _) : ComputableInPolyTime
        (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => q.2) (encRIn S)
          (encList (encCar S)))
      polytime
    exact mapWithInput (f := fun (q : ((CPar S × ℕ) × List (Car S)) × List (Car S)) (k : ℕ) =>
      ((q.2.getD k (cOne q.1.1.1), (k, [])) : TC S)) hl h3
  have hu := (snd (encPair (encPair (encCPar S) encUnary) (encList (encCar S)))
    (encList (encCar S))).polyBounded_length
  have hg := ((fst _ _).snd' : ComputableInPolyTime
      (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => q.1.2) (encRIn S)
        (encList (encCar S))).polyBounded_length
  have ha := ((fst _ _).fst'.snd' : ComputableInPolyTime
      (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => q.1.1.2) (encRIn S)
        encUnary).polyBounded_length
  have hb := cBound_poly_of_le (encA := encRIn S) C k
    (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => q.1.1.1)
    fun x => by simp only [length_encPair]; omega
  have ha' : PolyBounded (fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) =>
      (encRIn S q).length) (fun q => q.1.1.2) := by
    simpa only [encUnary_apply, List.length_replicate] using ha
  have hbound : PolyBounded (fun q => (encRIn S q).length) (fun q => tcBound C k q) :=
    ((((PolyBounded.const 2).mul (hu.add hb)).add (PolyBounded.const 2)).add
      ((PolyBounded.const 2).mul hu)).add
      ((ha'.add (PolyBounded.const 1)).mul (((PolyBounded.const 2).mul hg).add
        (PolyBounded.const 1)))
  have hB : PolyBounded (fun q => (encRIn S q).length)
      (fun q => q.1.1.2 * (2 * tcBound C k q + 1)) :=
    ha'.mul (((PolyBounded.const 2).mul hbound).add (PolyBounded.const 1))
  refine foldlWith (par := fun q : ((CPar S × ℕ) × List (Car S)) × List (Car S) => q.1)
    (list := fun q => List.range (q.1.1.2 + 1))
    (init := fun q => selW q.1.1.1 q.1.1.2 (tag0 q.1.1.1 q.2))
    (step := fun q B _ => roundW q.1.1 q.1.2 q.2 B)
    (B := fun q => q.1.1.2 * (2 * tcBound C k q + 1))
    (fst _ _) hlist (selW_polyTime (fst _ _).fst'.fst' (fst _ _).fst'.snd' htag) hstep hB
    fun q i hi => ?_
  obtain ⟨h1, h2⟩ := kerBW_state q.1.1.1 q.1.1.2 q.1.2 q.2 ((List.range (q.1.1.2 + 1)).take i)
  have hlen : ((List.range (q.1.1.2 + 1)).take i).length ≤ q.1.1.2 + 1 := by simp
  refine (encList_le_of _ _ (tcBound C k q) fun y hy => ?_).trans ?_
  · exact size_good hS q ((h2 y hy).mono hlen)
  · exact Nat.mul_le_mul_right _ h1

end GroupIso.F3Enc
