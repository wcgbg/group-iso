import GroupIso.Deg2.W6Cl.ShiftSpan
import GroupIso.Deg2.W6Cl.ShiftPolyTime

/-!
# The scalar-shift tuples in odd characteristic: the factor search

The invariant of the factor search of `W6Cl/ShiftAlg.lean` (`family:projected-equation-construction`, with
`family:scalar-shifts`). Each state of the search corresponds to a *path*: the list of
the processed summands of the factor with a candidate shift (a coefficient list) for each. The
shift vector of the state is the sum of the shift vectors of the path (`cOf`), and its basis spans
the elements `N` of the double commutant satisfying the equation `EqOK` of every summand of the
path. The paths of a list of states are distinct.

`factorSearch_mem`: if at most `d²` paths with common summands can have a nonzero solution (the
count of `family:scalar-shifts`, proved on valid inputs in `W6Cl/ShiftCount.lean`), and some
assignment of candidate shifts has a nonzero solution `N` for all summands of the factor, then the
shift vector of that assignment is listed by `factorSearch`.
-/

namespace GroupIso.W6Cl

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg

noncomputable section

/-! ### The candidates -/

section Cands

variable {p : ℕ}

theorem extendVecs_nodup (p budget : ℕ) {acc : List FVec} (h : acc.Nodup) :
    (extendVecs p budget acc).Nodup := by
  unfold extendVecs
  refine (List.Nodup.sublist (List.take_sublist _ _)) ?_
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => (List.nodup_range).map fun c c' hc => by simpa using hc, ?_⟩
  refine h.imp fun {v v'} hne => ?_
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro w hw hw'
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hw
  obtain ⟨c', -, hc⟩ := List.mem_map.1 hw'
  exact hne (List.cons.inj hc).2.symm

theorem allVecs_nodup (p a budget : ℕ) : (allVecs p a budget).Nodup := by
  unfold allVecs
  suffices h : ∀ (l : List ℕ) (acc : List FVec), acc.Nodup →
      (l.foldl (fun acc _ => extendVecs p budget acc) acc).Nodup from h _ _ (List.nodup_singleton _)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons x l ih => intro acc h; exact ih _ (extendVecs_nodup p budget h)

theorem mem_allVecs_digit {p a budget : ℕ} {v : FVec} (hv : v ∈ allVecs p a budget) :
    v.length = a ∧ ∀ e ∈ v, ∃ c < p, e = [c] := by
  have := (allVecs_state p budget (List.range a)).2 v hv
  simpa using this

theorem mem_candL {f budget : ℕ} {l : FElt} (hl : l ∈ candL p f budget) :
    l.length = f ∧ ∀ c ∈ l, c < p := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl
  obtain ⟨h1, h2⟩ := mem_allVecs_digit hv
  refine ⟨by simp [h1], fun c hc => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  obtain ⟨c', hc', rfl⟩ := h2 e he
  exact hc'

theorem candL_nodup (p f budget : ℕ) : (candL p f budget).Nodup := by
  refine (allVecs_nodup p f budget).map_on fun v hv w hw h => ?_
  obtain ⟨hv1, hv2⟩ := mem_allVecs_digit hv
  obtain ⟨hw1, hw2⟩ := mem_allVecs_digit hw
  refine List.ext_getElem (by rw [hv1, hw1]) fun k hk hk' => ?_
  have := congrArg (fun l => l.getD k 0) h
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk'),
    List.getElem_map, List.getElem_map] at this
  obtain ⟨c, -, hc⟩ := hv2 _ (List.getElem_mem hk)
  obtain ⟨c', -, hc'⟩ := hw2 _ (List.getElem_mem hk')
  rw [hc, hc'] at this ⊢
  simp at this
  rw [this]

theorem candL_complete [Fact p.Prime] {f budget : ℕ} (hb : p ^ f ≤ budget) {l : FElt}
    (hl : l.length = f) (hlt : ∀ c ∈ l, c < p) : l ∈ candL p f budget := by
  have hmem : l.map (fun c => [c]) ∈ allVecs p f budget :=
    ((allVecs_iter budget (Fact.out : p.Prime).one_lt.le f hb).2 _).2 ⟨by simp [hl], fun e he => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      exact ⟨c, hlt c hc, rfl⟩⟩
  exact List.mem_map.2 ⟨_, hmem, by simp [Function.comp_def]⟩

end Cands

/-! ### Paths -/

section Search

variable (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec) (i : ℕ)

/-- Whether summand `j`'s first basic module is the dual of its input module. -/
def dlt (j : ℕ) : Bool := ((summ.getD j defS).src₁.getD (0, false)).2

/-- The shift vector `l I` of summand `j`. -/
def embJ (j : ℕ) (l : FElt) : FVec :=
  embedVec J.field.p (mdimS summ) (offM summ j) (summ.getD j defS).a (summ.getD j defS).b
    (degL (summ.getD j defS)) l

/-- The shift vector of a path. -/
def cOf (π : List (ℕ × FElt)) : FVec :=
  π.foldl (fun c e => vecAddP J.field.p (mdimS summ) c (embJ J summ e.1 e.2)) (zeroV (mdimS summ))

/-- The equation matrix `U'` of summand `j` (from `x`). -/
def Umat (j : ℕ) : FMat :=
  trIf J.field.p (dN J.dims i) (dlt summ j) (uMat J.field.p (dN J.dims i) (summ.getD j defS)
    (xMat x (offM summ j) (summ.getD j defS).a (summ.getD j defS).b (degL (summ.getD j defS))))

/-- The equation matrix `M'` of the shift `l` of summand `j`. -/
def Mmat (j : ℕ) (l : FElt) : FMat :=
  trIf J.field.p (dN J.dims i) (dlt summ j) (uMat J.field.p (dN J.dims i) (summ.getD j defS)
    (scalMat (summ.getD j defS).a l))

/-- The initial basis of the factor search: the double commutant. -/
def initB : List FVec :=
  (dcommVecs J.field.p (dN J.dims i) (J.reps.map fun gk => gk.getD i [])).map
    (normVecP J.field.p (dN J.dims i * dN J.dims i))

/-- **The equation of a step of a path**: `N U' = (W' + M') N` (decoded). -/
def EqOK (e : ℕ × FElt) (N : Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i)) (ZMod J.field.p)) :
    Prop :=
  N * decMat (decFp J.field.p) (dN J.dims i) (dN J.dims i) (Umat J summ x i e.1) =
    (decMat (decFp J.field.p) (dN J.dims i) (dN J.dims i) (Umat J summ y i e.1) +
      decMat (decFp J.field.p) (dN J.dims i) (dN J.dims i) (Mmat J summ i e.1 e.2)) * N

/-- **A state and its path**: the shift vector is that of the path, the basis spans the solutions
of all equations of the path in the double commutant, and (after a step) some basis vector is
nonzero. -/
def StRel (s : FVec × List FVec) (π : List (ℕ × FElt)) : Prop :=
  s.1 = cOf J summ π ∧
    (∀ N, N ∈ spanM J.field.p (dN J.dims i) s.2 ↔
      N ∈ spanM J.field.p (dN J.dims i) (initB J i) ∧ ∀ e ∈ π, EqOK J summ x y i e N) ∧
    (π ≠ [] → ∃ w ∈ s.2, isNZv J.field.p (dN J.dims i * dN J.dims i) w = true)

/-- The summands of the factor among the first ones. -/
def jobsOf (l : List ℕ) : List ℕ := l.filter (isJob J.field.p rel summ i)

theorem cOf_append (π : List (ℕ × FElt)) (j : ℕ) (l : FElt) :
    cOf J summ (π ++ [(j, l)]) = vecAddP J.field.p (mdimS summ) (cOf J summ π) (embJ J summ j l) := by
  simp [cOf, List.foldl_append]

/-- **The count hypothesis** (the count of `family:scalar-shifts`): distinct
paths through common summands of the factor with nonzero solutions number at most `d²`. -/
def CountOK : Prop :=
  ∀ (paths : List (List (ℕ × FElt))) (jobs : List ℕ), paths.Nodup →
    (∀ π ∈ paths, π.map Prod.fst = jobs) → (∀ j ∈ jobs, isJob J.field.p rel summ i j = true) →
    (∀ π ∈ paths, ∀ q ∈ π, q.2 ∈ candL J.field.p (degL (summ.getD q.1 defS)) J.budget) →
    (∀ π ∈ paths, ∃ N ≠ 0, N ∈ spanM J.field.p (dN J.dims i) (initB J i) ∧
      ∀ q ∈ π, EqOK J summ x y i q N) →
    paths.length ≤ dN J.dims i * dN J.dims i

/-- The extensions of a state and its path by the candidates of summand `j`. -/
def extG (j : ℕ) (e : (FVec × List FVec) × List (ℕ × FElt)) :
    List ((FVec × List FVec) × List (ℕ × FElt)) :=
  (candL J.field.p (degL (summ.getD j defS)) J.budget).flatMap fun l =>
    if (newB J.field.p (dN J.dims i) (Umat J summ x i j)
        (matAddP J.field.p (dN J.dims i) (Umat J summ y i j) (Mmat J summ i j l)) e.1.2).any
          (isNZv J.field.p (dN J.dims i * dN J.dims i)) then
      [((vecAddP J.field.p (mdimS summ) e.1.1 (embJ J summ j l),
        newB J.field.p (dN J.dims i) (Umat J summ x i j)
          (matAddP J.field.p (dN J.dims i) (Umat J summ y i j) (Mmat J summ i j l)) e.1.2),
        e.2 ++ [(j, l)])]
    else []

theorem map_fst_extG (j : ℕ) (G : List ((FVec × List FVec) × List (ℕ × FElt))) :
    ((G.flatMap (extG J summ x y i j)).take (dN J.dims i * dN J.dims i)).map Prod.fst =
      stepS J.field.p (dN J.dims i) (mdimS summ) (dN J.dims i * dN J.dims i) (Umat J summ x i j)
        (Umat J summ y i j) (candsS J.field.p (dN J.dims i) (mdimS summ) J.budget summ j)
        (G.map Prod.fst) := by
  rw [stepS, List.map_take, List.map_flatMap, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun e _ => ?_
  rw [extG, List.map_flatMap, candsS, List.flatMap_map]
  refine List.flatMap_congr fun l _ => ?_
  unfold pickS
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

variable {J summ rel x y i}

theorem stRel_extG [Fact J.field.p.Prime] {j : ℕ} {e : (FVec × List FVec) × List (ℕ × FElt)}
    (he : StRel J summ x y i e.1 e.2) {e' : (FVec × List FVec) × List (ℕ × FElt)}
    (he' : e' ∈ extG J summ x y i j e) : StRel J summ x y i e'.1 e'.2 := by
  obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 he'
  split_ifs at hl with ht
  · rcases List.mem_singleton.1 hl with rfl
    refine ⟨by rw [cOf_append, he.1], fun N => ?_, fun _ => ?_⟩
    · rw [newB_span, decMat_matAddP, he.2.1 N, List.forall_mem_append, List.forall_mem_singleton]
      simp only [EqOK, and_assoc]
    · obtain ⟨w, hw, hnz⟩ := List.any_eq_true.1 ht
      exact ⟨w, hw, hnz⟩
  · simp at hl

theorem nodup_extG {j : ℕ} {G : List ((FVec × List FVec) × List (ℕ × FElt))}
    (hG : (G.map Prod.snd).Nodup) : ((G.flatMap (extG J summ x y i j)).map Prod.snd).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  constructor
  · intro e _
    rw [extG, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun l _ => by split_ifs <;> simp, ?_⟩
    refine (candL_nodup _ _ _).imp fun {l l'} hne => ?_
    simp only [Function.onFun]
    split_ifs
    · rw [List.disjoint_left]
      intro a ha hb
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha hb
      rw [ha] at hb
      have := List.append_cancel_left hb
      simp at this
      exact hne this
    all_goals simp
  · have hpw : G.Pairwise fun a b => a.2 ≠ b.2 := List.pairwise_map.1 hG
    refine hpw.imp fun {a b} hab => ?_
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro π ha hb
    obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 (by rw [extG, List.map_flatMap] at ha; exact ha)
    obtain ⟨l', -, hl'⟩ := List.mem_flatMap.1 (by rw [extG, List.map_flatMap] at hb; exact hb)
    dsimp only at hl hl'
    split_ifs at hl hl' <;> simp only [List.map_cons, List.map_nil, List.mem_singleton,
      List.not_mem_nil] at hl hl'
    rw [hl] at hl'
    exact hab (List.append_inj' hl' rfl).1

theorem exists_isNZv_of_mem [Fact J.field.p.Prime] {B : List FVec}
    {N : Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i)) (ZMod J.field.p)}
    (hN : N ∈ spanM J.field.p (dN J.dims i) B) (hN0 : N ≠ 0) :
    B.any (isNZv J.field.p (dN J.dims i * dN J.dims i)) = true := by
  by_contra hf
  apply hN0
  have hz : ∀ w ∈ B, vm J.field.p (dN J.dims i) w = 0 := by
    intro w hw
    by_contra h
    exact hf (List.any_eq_true.2 ⟨w, hw, isNZv_of_ne_zero _ h⟩)
  have : spanM J.field.p (dN J.dims i) B ≤ ⊥ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [hz w hw]
    exact Submodule.zero_mem _
  exact (Submodule.mem_bot _).1 (this hN)

/-- **The invariant of the factor search**, with the realized assignment `lam` of shifts. -/
theorem searchInv [Fact J.field.p.Prime] (hc : CountOK J summ rel x y i) (lam : ℕ → FElt)
    (N0 : Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i)) (ZMod J.field.p))
    (hlam : ∀ j, isJob J.field.p rel summ i j = true →
      N0 ≠ 0 ∧ N0 ∈ spanM J.field.p (dN J.dims i) (initB J i) ∧
        EqOK J summ x y i (j, lam j) N0 ∧ lam j ∈ candL J.field.p (degL (summ.getD j defS)) J.budget)
    (l : List ℕ) :
    ∃ G : List ((FVec × List FVec) × List (ℕ × FElt)),
      G.map Prod.fst = l.foldl (searchStep J summ rel x y i) [(zeroV (mdimS summ), initB J i)] ∧
      (∀ e ∈ G, StRel J summ x y i e.1 e.2) ∧ (G.map Prod.snd).Nodup ∧
      (∀ e ∈ G, e.2.map Prod.fst = jobsOf J summ rel i l) ∧
      (∀ e ∈ G, ∀ q ∈ e.2, q.2 ∈ candL J.field.p (degL (summ.getD q.1 defS)) J.budget) ∧
      (jobsOf J summ rel i l).map (fun j => (j, lam j)) ∈ G.map Prod.snd := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨[((zeroV (mdimS summ), initB J i), [])], rfl, fun e he => ?_, by simp, ?_, by simp,
      by simp [jobsOf]⟩
    · rcases List.mem_singleton.1 he with rfl
      exact ⟨rfl, fun N => by simp, fun h => absurd rfl h⟩
    · intro e he
      rcases List.mem_singleton.1 he with rfl
      simp [jobsOf]
  | append_singleton l j ih =>
    obtain ⟨G, hG1, hG2, hG3, hG4, hG5, hG6⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hG1]
    by_cases hj : isJob J.field.p rel summ i j = true
    · have hjobs : jobsOf J summ rel i (l ++ [j]) = jobsOf J summ rel i l ++ [j] := by
        simp [jobsOf, List.filter_append, hj]
      set Gp := G.flatMap (extG J summ x y i j) with hGp
      -- the properties of the extensions
      have hP2 : ∀ e ∈ Gp, StRel J summ x y i e.1 e.2 := by
        intro e he
        obtain ⟨e₀, he₀, he⟩ := List.mem_flatMap.1 he
        exact stRel_extG (hG2 e₀ he₀) he
      have hP4 : ∀ e ∈ Gp, e.2.map Prod.fst = jobsOf J summ rel i (l ++ [j]) := by
        intro e he
        obtain ⟨e₀, he₀, he⟩ := List.mem_flatMap.1 he
        obtain ⟨l', -, hl'⟩ := List.mem_flatMap.1 he
        split_ifs at hl'
        · rcases List.mem_singleton.1 hl' with rfl
          simp [hG4 e₀ he₀, hjobs]
        · simp at hl'
      have hP5 : ∀ e ∈ Gp, ∀ q ∈ e.2, q.2 ∈ candL J.field.p (degL (summ.getD q.1 defS)) J.budget := by
        intro e he q hq
        obtain ⟨e₀, he₀, he⟩ := List.mem_flatMap.1 he
        obtain ⟨l', hl'm, hl'⟩ := List.mem_flatMap.1 he
        split_ifs at hl'
        · rcases List.mem_singleton.1 hl' with rfl
          rcases List.mem_append.1 hq with hq | hq
          · exact hG5 e₀ he₀ q hq
          · rcases List.mem_singleton.1 hq with rfl
            exact hl'm
        · simp at hl'
      have hP3 := nodup_extG (J := J) (summ := summ) (x := x) (y := y) (i := i) (j := j) hG3
      -- the count: the extensions number at most `d²`
      have hlen : Gp.length ≤ dN J.dims i * dN J.dims i := by
        have := hc (Gp.map Prod.snd) (jobsOf J summ rel i (l ++ [j])) hP3
          (fun π hπ => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hπ; exact hP4 e he)
          (fun j' hj' => (List.mem_filter.1 hj').2)
          (fun π hπ => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hπ; exact hP5 e he)
          (fun π hπ => by
            obtain ⟨e, he, rfl⟩ := List.mem_map.1 hπ
            have hne : e.2 ≠ [] := by
              intro h
              have := hP4 e he
              rw [h, hjobs] at this
              simp at this
            obtain ⟨w, hw, hnz⟩ := (hP2 e he).2.2 hne
            refine ⟨vm J.field.p (dN J.dims i) w, isNZv_ne_zero _ hnz, ?_⟩
            exact ((hP2 e he).2.1 _).1 (Submodule.subset_span ⟨w, hw, rfl⟩))
        rwa [List.length_map] at this
      have htake : Gp.take (dN J.dims i * dN J.dims i) = Gp := List.take_of_length_le hlen
      refine ⟨Gp, ?_, hP2, hP3, hP4, hP5, ?_⟩
      · rw [← htake, map_fst_extG]
        unfold searchStep
        rw [ite_eq_left hj]
        rfl
      · -- the realized path survives
        obtain ⟨e, he, he2⟩ := List.mem_map.1 hG6
        have hmem : N0 ∈ spanM J.field.p (dN J.dims i) e.1.2 := by
          refine ((hG2 e he).2.1 N0).2 ⟨(hlam j hj).2.1, fun q hq => ?_⟩
          rw [he2] at hq
          obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hq
          exact (hlam j' (List.mem_filter.1 hj').2).2.2.1
        have hmem' : N0 ∈ spanM J.field.p (dN J.dims i) (newB J.field.p (dN J.dims i)
            (Umat J summ x i j) (matAddP J.field.p (dN J.dims i) (Umat J summ y i j)
              (Mmat J summ i j (lam j))) e.1.2) := by
          rw [newB_span, decMat_matAddP]
          exact ⟨hmem, (hlam j hj).2.2.1⟩
        have hin : ((vecAddP J.field.p (mdimS summ) e.1.1 (embJ J summ j (lam j)),
            newB J.field.p (dN J.dims i) (Umat J summ x i j) (matAddP J.field.p (dN J.dims i)
              (Umat J summ y i j) (Mmat J summ i j (lam j))) e.1.2), e.2 ++ [(j, lam j)]) ∈ Gp := by
          refine List.mem_flatMap.2 ⟨e, he, List.mem_flatMap.2 ⟨lam j, (hlam j hj).2.2.2, ?_⟩⟩
          rw [ite_eq_left (exists_isNZv_of_mem hmem' (hlam j hj).1)]
          exact List.mem_singleton_self _
        refine List.mem_map.2 ⟨_, hin, ?_⟩
        simp only
        rw [he2, hjobs, List.map_append]
        rfl
    · have hjobs : jobsOf J summ rel i (l ++ [j]) = jobsOf J summ rel i l := by
        simp [jobsOf, List.filter_append, hj]
      refine ⟨G, ?_, hG2, hG3, fun e he => by rw [hjobs]; exact hG4 e he, hG5, by rw [hjobs]; exact hG6⟩
      unfold searchStep
      rw [ite_eq_right hj]

/-- **The realized shift vector is listed by the factor search.** -/
theorem factorSearch_mem [Fact J.field.p.Prime] (hc : CountOK J summ rel x y i) (lam : ℕ → FElt)
    (N0 : Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i)) (ZMod J.field.p))
    (hlam : ∀ j, isJob J.field.p rel summ i j = true →
      N0 ≠ 0 ∧ N0 ∈ spanM J.field.p (dN J.dims i) (initB J i) ∧
        EqOK J summ x y i (j, lam j) N0 ∧ lam j ∈ candL J.field.p (degL (summ.getD j defS)) J.budget) :
    cOf J summ ((jobsOf J summ rel i (List.range summ.length)).map fun j => (j, lam j)) ∈
      factorSearch J summ rel x y i := by
  obtain ⟨G, hG1, hG2, -, -, -, hG6⟩ := searchInv hc lam N0 hlam (List.range summ.length)
  obtain ⟨e, he, he2⟩ := List.mem_map.1 hG6
  unfold factorSearch
  rw [show (dcommVecs J.field.p (dN J.dims i) (J.reps.map fun gk => gk.getD i [])).map
    (normVecP J.field.p (dN J.dims i * dN J.dims i)) = initB J i from rfl, ← hG1, List.map_map]
  refine List.mem_map.2 ⟨e, he, ?_⟩
  rw [Function.comp_apply, (hG2 e he).1, he2]

end Search

end

end GroupIso.W6Cl
