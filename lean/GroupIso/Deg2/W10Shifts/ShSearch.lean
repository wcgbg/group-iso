import GroupIso.Deg2.W10Shifts.ShAlg
import GroupIso.Deg2.W6Cl.ShiftSearch

/-!
# The scalar-shift tuples in characteristic two: the factor search

The invariant of the factor search `factorSearch2` of `W10Shifts/ShAlg.lean` (`family:projected-equation-construction`, with `family:scalar-shifts`), adapted from `W6Cl/ShiftSearch.lean`. A
state corresponds to a *path*: the list of the processed jobs of the factor with a coefficient
vector `co` of a candidate for each. The shift vector of the state is the sum of the shift vectors
of the path (`cOf2`), and its basis spans the elements `N` of the double commutant satisfying the
equation `EqOK2` of every job of the path.

`factorSearch2_mem`: if at most `d²` distinct paths with common jobs can have a nonzero solution
(`CountOK2`, the count of `family:scalar-shifts`), and some assignment of candidates has a nonzero
solution `N` for all jobs of the factor, then the shift vector of that assignment is listed.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W6Cl Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg

noncomputable section

section Search

variable (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec) (i : ℕ)

/-- The candidate of the job `j` with coefficients `co`. -/
abbrev qJ (j : ℕ) (co : FVec) : FVec × FMat :=
  qOf J.field.p (dN J.dims i) (mdimS summ) summ rel j co

/-- The shift vector of a path. -/
def cOf2 (π : List (ℕ × FVec)) : FVec :=
  π.foldl (fun c e => vecAddP J.field.p (mdimS summ) c (qJ J summ rel i e.1 e.2).1) (zeroV (mdimS summ))

/-- **The equation of a step of a path**: `N U = (W + M_c) N` (decoded). -/
def EqOK2 (e : ℕ × FVec) (N : Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i)) (ZMod J.field.p)) :
    Prop :=
  N * decMat (decFp J.field.p) (dN J.dims i) (dN J.dims i)
      (eqM J.field.p (dN J.dims i) summ rel x e.1) =
    (decMat (decFp J.field.p) (dN J.dims i) (dN J.dims i)
        (eqM J.field.p (dN J.dims i) summ rel y e.1) +
      decMat (decFp J.field.p) (dN J.dims i) (dN J.dims i) (qJ J summ rel i e.1 e.2).2) * N

/-- **A state and its path**. -/
def StRel2 (s : FVec × List FVec) (π : List (ℕ × FVec)) : Prop :=
  s.1 = cOf2 J summ rel i π ∧
    (∀ N, N ∈ spanM J.field.p (dN J.dims i) s.2 ↔
      N ∈ spanM J.field.p (dN J.dims i) (initB J i) ∧ ∀ e ∈ π, EqOK2 J summ rel x y i e N) ∧
    (π ≠ [] → ∃ w ∈ s.2, isNZv J.field.p (dN J.dims i * dN J.dims i) w = true)

/-- The jobs of the factor among the first summands. -/
def jobsOf2 (l : List ℕ) : List ℕ := l.filter (isJob2 J.field.p summ rel i)

/-- The coefficient vectors of the candidates of the summand `j`. -/
abbrev coL (j : ℕ) : List FVec := allVecs J.field.p (basisS J.field.p summ rel j).length J.budget

theorem cOf2_append (π : List (ℕ × FVec)) (j : ℕ) (co : FVec) :
    cOf2 J summ rel i (π ++ [(j, co)]) =
      vecAddP J.field.p (mdimS summ) (cOf2 J summ rel i π) (qJ J summ rel i j co).1 := by
  simp [cOf2, List.foldl_append]

/-- **The count hypothesis** (the count of `family:scalar-shifts`): distinct
paths through common jobs of the factor with nonzero solutions number at most `d²`. -/
def CountOK2 : Prop :=
  ∀ (paths : List (List (ℕ × FVec))) (jobs : List ℕ), paths.Nodup →
    (∀ π ∈ paths, π.map Prod.fst = jobs) → (∀ j ∈ jobs, isJob2 J.field.p summ rel i j = true) →
    (∀ π ∈ paths, ∀ q ∈ π, q.2 ∈ coL J summ rel q.1) →
    (∀ π ∈ paths, ∃ N ≠ 0, N ∈ spanM J.field.p (dN J.dims i) (initB J i) ∧
      ∀ q ∈ π, EqOK2 J summ rel x y i q N) →
    paths.length ≤ dN J.dims i * dN J.dims i

/-- The extensions of a state and its path by the candidates of the job `j`. -/
def extG2 (j : ℕ) (e : (FVec × List FVec) × List (ℕ × FVec)) :
    List ((FVec × List FVec) × List (ℕ × FVec)) :=
  (coL J summ rel j).flatMap fun co =>
    if (newB J.field.p (dN J.dims i) (eqM J.field.p (dN J.dims i) summ rel x j)
        (matAddP J.field.p (dN J.dims i) (eqM J.field.p (dN J.dims i) summ rel y j)
          (qJ J summ rel i j co).2) e.1.2).any (isNZv J.field.p (dN J.dims i * dN J.dims i)) then
      [((vecAddP J.field.p (mdimS summ) e.1.1 (qJ J summ rel i j co).1,
        newB J.field.p (dN J.dims i) (eqM J.field.p (dN J.dims i) summ rel x j)
          (matAddP J.field.p (dN J.dims i) (eqM J.field.p (dN J.dims i) summ rel y j)
            (qJ J summ rel i j co).2) e.1.2),
        e.2 ++ [(j, co)])]
    else []

theorem map_fst_extG2 (j : ℕ) (G : List ((FVec × List FVec) × List (ℕ × FVec))) :
    ((G.flatMap (extG2 J summ rel x y i j)).take (dN J.dims i * dN J.dims i)).map Prod.fst =
      stepS J.field.p (dN J.dims i) (mdimS summ) (dN J.dims i * dN J.dims i)
        (eqM J.field.p (dN J.dims i) summ rel x j) (eqM J.field.p (dN J.dims i) summ rel y j)
        (cands2 J.field.p (dN J.dims i) (mdimS summ) J.budget summ rel j)
        (G.map Prod.fst) := by
  rw [stepS, List.map_take, List.map_flatMap, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun e _ => ?_
  rw [extG2, List.map_flatMap, cands2_eq, List.flatMap_map]
  refine List.flatMap_congr fun l _ => ?_
  unfold pickS
  split_ifs <;> rfl

variable {J summ rel x y i}

theorem stRel_extG2 [Fact J.field.p.Prime] {j : ℕ} {e : (FVec × List FVec) × List (ℕ × FVec)}
    (he : StRel2 J summ rel x y i e.1 e.2) {e' : (FVec × List FVec) × List (ℕ × FVec)}
    (he' : e' ∈ extG2 J summ rel x y i j e) : StRel2 J summ rel x y i e'.1 e'.2 := by
  obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 he'
  split_ifs at hl with ht
  · rcases List.mem_singleton.1 hl with rfl
    refine ⟨by rw [cOf2_append, he.1], fun N => ?_, fun _ => ?_⟩
    · rw [newB_span, decMat_matAddP, he.2.1 N, List.forall_mem_append, List.forall_mem_singleton]
      simp only [EqOK2, and_assoc]
    · obtain ⟨w, hw, hnz⟩ := List.any_eq_true.1 ht
      exact ⟨w, hw, hnz⟩
  · simp at hl

theorem nodup_extG2 {j : ℕ} {G : List ((FVec × List FVec) × List (ℕ × FVec))}
    (hG : (G.map Prod.snd).Nodup) : ((G.flatMap (extG2 J summ rel x y i j)).map Prod.snd).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  constructor
  · intro e _
    rw [extG2, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun l _ => by split_ifs <;> simp, ?_⟩
    refine (allVecs_nodup _ _ _).imp fun {l l'} hne => ?_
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
    obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 (by rw [extG2, List.map_flatMap] at ha; exact ha)
    obtain ⟨l', -, hl'⟩ := List.mem_flatMap.1 (by rw [extG2, List.map_flatMap] at hb; exact hb)
    dsimp only at hl hl'
    split_ifs at hl hl' <;> simp only [List.map_cons, List.map_nil, List.mem_singleton,
      List.not_mem_nil] at hl hl'
    rw [hl] at hl'
    exact hab (List.append_inj' hl' rfl).1

/-- **The invariant of the factor search**, with the realized assignment `pick` of candidates. -/
theorem searchInv2 [Fact J.field.p.Prime] (hc : CountOK2 J summ rel x y i) (pick : ℕ → FVec)
    (N0 : Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i)) (ZMod J.field.p))
    (hpick : ∀ j, isJob2 J.field.p summ rel i j = true →
      N0 ≠ 0 ∧ N0 ∈ spanM J.field.p (dN J.dims i) (initB J i) ∧
        EqOK2 J summ rel x y i (j, pick j) N0 ∧ pick j ∈ coL J summ rel j)
    (l : List ℕ) :
    ∃ G : List ((FVec × List FVec) × List (ℕ × FVec)),
      G.map Prod.fst = l.foldl (searchStep2 J summ rel x y i) [(zeroV (mdimS summ), initB J i)] ∧
      (∀ e ∈ G, StRel2 J summ rel x y i e.1 e.2) ∧ (G.map Prod.snd).Nodup ∧
      (∀ e ∈ G, e.2.map Prod.fst = jobsOf2 J summ rel i l) ∧
      (∀ e ∈ G, ∀ q ∈ e.2, q.2 ∈ coL J summ rel q.1) ∧
      (jobsOf2 J summ rel i l).map (fun j => (j, pick j)) ∈ G.map Prod.snd := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨[((zeroV (mdimS summ), initB J i), [])], rfl, fun e he => ?_, by simp, ?_, by simp,
      by simp [jobsOf2]⟩
    · rcases List.mem_singleton.1 he with rfl
      exact ⟨rfl, fun N => by simp, fun h => absurd rfl h⟩
    · intro e he
      rcases List.mem_singleton.1 he with rfl
      simp [jobsOf2]
  | append_singleton l j ih =>
    obtain ⟨G, hG1, hG2, hG3, hG4, hG5, hG6⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hG1]
    by_cases hj : isJob2 J.field.p summ rel i j = true
    · have hjobs : jobsOf2 J summ rel i (l ++ [j]) = jobsOf2 J summ rel i l ++ [j] := by
        simp [jobsOf2, List.filter_append, hj]
      set Gp := G.flatMap (extG2 J summ rel x y i j) with hGp
      have hP2 : ∀ e ∈ Gp, StRel2 J summ rel x y i e.1 e.2 := by
        intro e he
        obtain ⟨e₀, he₀, he⟩ := List.mem_flatMap.1 he
        exact stRel_extG2 (hG2 e₀ he₀) he
      have hP4 : ∀ e ∈ Gp, e.2.map Prod.fst = jobsOf2 J summ rel i (l ++ [j]) := by
        intro e he
        obtain ⟨e₀, he₀, he⟩ := List.mem_flatMap.1 he
        obtain ⟨l', -, hl'⟩ := List.mem_flatMap.1 he
        split_ifs at hl'
        · rcases List.mem_singleton.1 hl' with rfl
          simp [hG4 e₀ he₀, hjobs]
        · simp at hl'
      have hP5 : ∀ e ∈ Gp, ∀ q ∈ e.2, q.2 ∈ coL J summ rel q.1 := by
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
      have hP3 := nodup_extG2 (J := J) (summ := summ) (rel := rel) (x := x) (y := y) (i := i)
        (j := j) hG3
      have hlen : Gp.length ≤ dN J.dims i * dN J.dims i := by
        have := hc (Gp.map Prod.snd) (jobsOf2 J summ rel i (l ++ [j])) hP3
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
      · rw [← htake, map_fst_extG2]
        unfold searchStep2
        rw [ite_eq_left hj]
      · obtain ⟨e, he, he2⟩ := List.mem_map.1 hG6
        have hmem : N0 ∈ spanM J.field.p (dN J.dims i) e.1.2 := by
          refine ((hG2 e he).2.1 N0).2 ⟨(hpick j hj).2.1, fun q hq => ?_⟩
          rw [he2] at hq
          obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hq
          exact (hpick j' (List.mem_filter.1 hj').2).2.2.1
        have hmem' : N0 ∈ spanM J.field.p (dN J.dims i) (newB J.field.p (dN J.dims i)
            (eqM J.field.p (dN J.dims i) summ rel x j) (matAddP J.field.p (dN J.dims i)
              (eqM J.field.p (dN J.dims i) summ rel y j) (qJ J summ rel i j (pick j)).2) e.1.2) := by
          rw [newB_span, decMat_matAddP]
          exact ⟨hmem, (hpick j hj).2.2.1⟩
        have hin : ((vecAddP J.field.p (mdimS summ) e.1.1 (qJ J summ rel i j (pick j)).1,
            newB J.field.p (dN J.dims i) (eqM J.field.p (dN J.dims i) summ rel x j)
              (matAddP J.field.p (dN J.dims i) (eqM J.field.p (dN J.dims i) summ rel y j)
                (qJ J summ rel i j (pick j)).2) e.1.2), e.2 ++ [(j, pick j)]) ∈ Gp := by
          refine List.mem_flatMap.2 ⟨e, he, List.mem_flatMap.2 ⟨pick j, (hpick j hj).2.2.2, ?_⟩⟩
          rw [ite_eq_left (exists_isNZv_of_mem hmem' (hpick j hj).1)]
          exact List.mem_singleton_self _
        refine List.mem_map.2 ⟨_, hin, ?_⟩
        simp only
        rw [he2, hjobs, List.map_append]
        rfl
    · have hjobs : jobsOf2 J summ rel i (l ++ [j]) = jobsOf2 J summ rel i l := by
        simp [jobsOf2, List.filter_append, hj]
      refine ⟨G, ?_, hG2, hG3, fun e he => by rw [hjobs]; exact hG4 e he, hG5,
        by rw [hjobs]; exact hG6⟩
      unfold searchStep2
      rw [ite_eq_right hj]

/-- **The realized shift vector is listed by the factor search.** -/
theorem factorSearch2_mem [Fact J.field.p.Prime] (hc : CountOK2 J summ rel x y i) (pick : ℕ → FVec)
    (N0 : Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i)) (ZMod J.field.p))
    (hpick : ∀ j, isJob2 J.field.p summ rel i j = true →
      N0 ≠ 0 ∧ N0 ∈ spanM J.field.p (dN J.dims i) (initB J i) ∧
        EqOK2 J summ rel x y i (j, pick j) N0 ∧ pick j ∈ coL J summ rel j) :
    cOf2 J summ rel i ((jobsOf2 J summ rel i (List.range summ.length)).map fun j => (j, pick j)) ∈
      factorSearch2 J summ rel x y i := by
  obtain ⟨G, hG1, hG2, -, -, -, hG6⟩ := searchInv2 hc pick N0 hpick (List.range summ.length)
  obtain ⟨e, he, he2⟩ := List.mem_map.1 hG6
  unfold factorSearch2
  rw [show (dcommVecs J.field.p (dN J.dims i) (J.reps.map fun gk => gk.getD i [])).map
    (normVecP J.field.p (dN J.dims i * dN J.dims i)) = initB J i from rfl, ← hG1, List.map_map]
  refine List.mem_map.2 ⟨e, he, ?_⟩
  rw [Function.comp_apply, (hG2 e he).1, he2]

end Search

end

end GroupIso.W10Shifts
