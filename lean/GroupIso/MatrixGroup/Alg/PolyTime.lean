import GroupIso.MatrixGroup.Alg.Defs
import GroupIso.Algo.FpLinAlg.PolyTime

/-!
# Invariant flags and primitive blocks: polynomial time

`thm:group-1` (proof of `thm:group-1`): certificates for the algorithm of
`Defs.lean`, in time polynomial in the encoded instance, whose unary budget is at least `p^d`. Every loop keeps a state of bounded size, whatever
the input: the flag terms and the candidates for the next term are cleaned bases
(`length_cleanVecs_le`); an orbit is a sublist of `allVecs`; the greedy basis is a sublist of the
orbit; a component is a sublist of a range; the chosen seed is a member of the list of seeds.
-/

namespace GroupIso.MatrixGroup.Alg

open Turing.MultiTapeTM GroupIso.GroupIsoSec.ModAlg ComputableInPolyTime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem memSpan_polyTime' {p n : γ → ℕ} {vs : γ → List FVec} {w : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encFVec)) (hw : ComputableInPolyTime w enc encFVec) :
    ComputableInPolyTime (fun x => FpLA.memSpan (p x) (n x) (vs x) (w x)) enc encBool :=
  FpLA.memSpan_polyTime.comp (g := fun x => (p x, n x, vs x, w x)) (hp.prod (hn.prod (hvs.prod hw)))

@[fun_prop]
theorem solve_polyTime' {p n m : γ → ℕ} {A : γ → FMat} {b : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hb : ComputableInPolyTime b enc encFVec) :
    ComputableInPolyTime (fun x => FpLA.solve (p x) (n x) (m x) (A x) (b x)) enc
      (encOption encFVec) :=
  FpLA.solve_polyTime.comp (g := fun x => ((p x, n x, m x, A x), b x))
    ((hp.prod (hn.prod (hm.prod hA))).prod hb)

theorem colsMatR_polyTime : ComputableInPolyTime (fun x : ℕ × List FVec => colsMatR x.1 x.2)
    (encPair encUnary (encList encFVec)) encFMat := by
  unfold colsMatR
  polytime

@[fun_prop]
theorem colsMatR_polyTime' {N : γ → ℕ} {vs : γ → List FVec}
    (hN : ComputableInPolyTime N enc encUnary) (hvs : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun x => colsMatR (N x) (vs x)) enc encFMat :=
  colsMatR_polyTime.comp (g := fun x => (N x, vs x)) (hN.prod hvs)

end Compositional

/-- The parameters `(p, d, gens, L)`. -/
abbrev encPar : ℕ × ℕ × List FMat × List FVec ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList encFMat) (encList encFVec)))

theorem extSub_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat × List FVec) × FVec => extSub x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair encPar encFVec) (encList encFVec) := by
  unfold extSub
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem extSub_polyTime' {p d : γ → ℕ} {gens : γ → List FMat} {L : γ → List FVec} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hg : ComputableInPolyTime gens enc (encList encFMat))
    (hL : ComputableInPolyTime L enc (encList encFVec)) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => extSub (p x) (d x) (gens x) (L x) (v x)) enc (encList encFVec) :=
  extSub_polyTime.comp (g := fun x => ((p x, d x, gens x, L x), v x))
    ((hp.prod (hd.prod (hg.prod hL))).prod hv)

end Compositional

theorem nextStep_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ × List FMat × List FVec) × List FVec) × FVec =>
      nextStep x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2 x.1.2 x.2)
    (encPair (encPair encPar (encList encFVec)) encFVec) (encList encFVec) := by
  unfold nextStep
  polytime

/-- The size bound of a cleaned basis of `F_p^d`. -/
def cleanBound (p d : ℕ) : ℕ := d * (2 * (d * (2 * (2 * p + 3) + 1)) + 1)

theorem polyBounded_cleanBound {α : Type} {enc : α ↪ List Bool} {p d : α → ℕ}
    (hp : ∀ x, p x ≤ (enc x).length) (hd : ∀ x, d x ≤ (enc x).length) :
    PolyBounded (fun x => (enc x).length) fun x => cleanBound (p x) (d x) := by
  have P2 : PolyBounded (fun x => (enc x).length) d := PolyBounded.mono PolyBounded.self hd
  have P3 : PolyBounded (fun x => (enc x).length) p := PolyBounded.mono PolyBounded.self hp
  exact P2.mul (((PolyBounded.const 2).mul (P2.mul (((PolyBounded.const 2).mul
    (((PolyBounded.const 2).mul P3).add (PolyBounded.const 3))).add (PolyBounded.const 1)))).add
      (PolyBounded.const 1))

theorem nextStep_clean (p d : ℕ) (gens : List FMat) (L best : List FVec) (v : FVec)
    (h : ∃ vs, best = cleanVecs p d d vs) : ∃ vs, nextStep p d gens L best v = cleanVecs p d d vs := by
  unfold nextStep extSub
  split_ifs
  · exact h
  · exact ⟨_, rfl⟩
  · exact h

/-- The input `((p, d, gens, L), budget)` of `nextSub`. -/
abbrev encNextIn : (ℕ × ℕ × List FMat × List FVec) × ℕ ↪ List Bool := encPair encPar encUnary

theorem nextSub_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat × List FVec) × ℕ =>
      nextSub x.1.1 x.1.2.1 x.2 x.1.2.2.1 x.1.2.2.2) encNextIn (encList encFVec) := by
  have h := FpLA.spanBasis_polyTime
  have hu := units_polyTime
  unfold nextSub
  refine (ComputableInPolyTime.foldlWith_spec (encA := encFVec) (encL := encList encFVec)
    (par := fun x : (ℕ × ℕ × List FMat × List FVec) × ℕ => x.1)
    (list := fun x => allVecs x.1.1 x.1.2.1 x.2)
    (init := fun x => cleanVecs x.1.1 x.1.2.1 x.1.2.1 (FpLA.spanBasis x.1.1 x.1.2.1 (units x.1.2.1)))
    (step := fun q best v => nextStep q.1 q.2.1 q.2.2.1 q.2.2.2 best v)
    (by polytime) (by polytime) (by polytime) nextStep_polyTime
    (fun x _ st => ∃ vs, st = cleanVecs x.1.1 x.1.2.1 x.1.2.1 vs)
    (fun x => ⟨_, rfl⟩) (fun x _ st v _ hst => nextStep_clean _ _ _ _ _ _ hst)
    (size := fun x => cleanBound x.1.1 x.1.2.1) ?_ ?_).1
  · refine polyBounded_cleanBound (fun x => ?_) (fun x => ?_) <;>
      simp only [encNextIn, encPar, length_encPair, encUnary_apply, List.length_replicate] <;> omega
  · rintro x _ st _ ⟨vs, rfl⟩
    exact length_cleanVecs_le _ _ _ _

theorem nextSub_clean (p d budget : ℕ) (gens : List FMat) (L : List FVec) :
    ∃ vs, nextSub p d budget gens L = cleanVecs p d d vs := by
  unfold nextSub
  suffices h : ∀ (l : List FVec) (best : List FVec), (∃ vs, best = cleanVecs p d d vs) →
      ∃ vs, l.foldl (nextStep p d gens L) best = cleanVecs p d d vs from h _ _ ⟨_, rfl⟩
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons v l ih => exact fun best h => ih _ (nextStep_clean _ _ _ _ _ _ h)

theorem length_nextSub_le (p d budget : ℕ) (gens : List FMat) (L : List FVec) :
    (encList encFVec (nextSub p d budget gens L)).length ≤ cleanBound p d := by
  obtain ⟨vs, h⟩ := nextSub_clean p d budget gens L
  rw [h]
  exact length_cleanVecs_le _ _ _ _

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem nextSub_polyTime' {p d budget : γ → ℕ} {gens : γ → List FMat} {L : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime budget enc encUnary)
    (hg : ComputableInPolyTime gens enc (encList encFMat))
    (hL : ComputableInPolyTime L enc (encList encFVec)) :
    ComputableInPolyTime (fun x => nextSub (p x) (d x) (budget x) (gens x) (L x)) enc
      (encList encFVec) :=
  nextSub_polyTime.comp (g := fun x => ((p x, d x, gens x, L x), budget x))
    ((hp.prod (hd.prod (hg.prod hL))).prod hb)

end Compositional

/-- The parameters `(p, d, budget, gens)`. -/
abbrev encPar4 : ℕ × ℕ × ℕ × List FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))

/-- The flag loop state. -/
abbrev encFlagSt : List FVec × List (List FVec) ↪ List Bool :=
  encPair (encList encFVec) (encList (encList encFVec))

theorem flagStep_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat) × (List FVec × List (List FVec)) =>
      flagStep x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) (encPair encPar4 encFlagSt) encFlagSt := by
  unfold flagStep
  polytime

theorem flagL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat => flagL x.1 x.2.1 x.2.2.1 x.2.2.2) encPar4
      (encList (encList encFVec)) := by
  unfold flagL
  have h := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encFlagSt) (encP := encPar4) (par := fun x : ℕ × ℕ × ℕ × List FMat => x)
    (list := fun x => List.range x.2.1) (init := fun _ => (([] : List FVec), ([] : List (List FVec))))
    (step := fun q st _ => flagStep q.1 q.2.1 q.2.2.1 q.2.2.2 st)
    ComputableInPolyTime.id' (by polytime) (by polytime)
    (flagStep_polyTime.comp (g := fun q : ((ℕ × ℕ × ℕ × List FMat) ×
      (List FVec × List (List FVec))) × ℕ => q.1) (ComputableInPolyTime.fst _ _))
    (growth := fun x => 4 * cleanBound x.1 x.2.1 + 1) ?_ ?_
  · exact (ComputableInPolyTime.snd _ _).comp h
  · refine ((PolyBounded.const 4).mul (polyBounded_cleanBound (fun x => ?_) (fun x => ?_))).add
      (PolyBounded.const 1) <;>
      simp only [encPar4, length_encPair, encUnary_apply, List.length_replicate] <;> omega
  · intro x st _ _
    unfold flagStep
    split_ifs
    · have := length_nextSub_le x.1 x.2.1 x.2.2.1 x.2.2.2 st.1
      simp only [encFlagSt, length_encPair, length_encList, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢
      omega
    · omega

/-! ### Orbits -/

theorem length_encList_sublist {α : Type} (e : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : (encList e l₁).length ≤ (encList e l₂).length := by
  rw [length_encList, length_encList]
  exact (h.map _).sum_le_sum fun _ _ => Nat.zero_le _

theorem orbStep_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat) × List FVec => orbStep x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair encPar4 (encList encFVec)) (encList encFVec) := by
  unfold orbStep
  polytime

theorem orbStep_sublist (p d budget : ℕ) (gens : List FMat) (Ω : List FVec) :
    (orbStep p d budget gens Ω).Sublist (allVecs p d budget) := List.filter_sublist

theorem orbit_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat) × FVec => orbit x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair encPar4 encFVec) (encList encFVec) := by
  unfold orbit
  have hall : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × List FMat) × FVec =>
      allVecs x.1.1 x.1.2.1 x.1.2.2.1) (encPair encPar4 encFVec) (encList encFVec) := by
    polytime
  refine (ComputableInPolyTime.foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (par := fun x : (ℕ × ℕ × ℕ × List FMat) × FVec => x.1)
    (list := fun x => List.range x.1.2.2.1)
    (init := fun x => (allVecs x.1.1 x.1.2.1 x.1.2.2.1).filter fun v => decide (v = x.2))
    (step := fun q Ω _ => orbStep q.1 q.2.1 q.2.2.1 q.2.2.2 Ω)
    (by polytime) (by polytime) (by polytime)
    (orbStep_polyTime.comp (g := fun q : ((ℕ × ℕ × ℕ × List FMat) × List FVec) × ℕ => q.1)
      (ComputableInPolyTime.fst _ _))
    (fun x _ Ω => Ω.Sublist (allVecs x.1.1 x.1.2.1 x.1.2.2.1))
    (fun x => List.filter_sublist) (fun x _ _ _ _ _ => orbStep_sublist _ _ _ _ _)
    (size := fun x => (encList encFVec (allVecs x.1.1 x.1.2.1 x.1.2.2.1)).length)
    hall.polyBounded_length ?_).1
  intro x _ Ω _ hΩ
  exact length_encList_sublist _ hΩ

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem orbit_polyTime' {p d budget : γ → ℕ} {gens : γ → List FMat} {u : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime budget enc encUnary)
    (hg : ComputableInPolyTime gens enc (encList encFMat)) (hu : ComputableInPolyTime u enc encFVec) :
    ComputableInPolyTime (fun x => orbit (p x) (d x) (budget x) (gens x) (u x)) enc
      (encList encFVec) :=
  orbit_polyTime.comp (g := fun x => ((p x, d x, budget x, gens x), u x))
    ((hp.prod (hd.prod (hb.prod hg))).prod hu)

end Compositional

/-! ### The block system of a seed -/

/-- The parameters `(p, d, L)`. -/
abbrev encPar3 : ℕ × ℕ × List FVec ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList encFVec))

theorem selStep_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ × List FVec) × List FVec) × FVec => selStep x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2)
    (encPair (encPair encPar3 (encList encFVec)) encFVec) (encList encFVec) := by
  unfold selStep
  polytime

theorem selStep_sublist (p d : ℕ) (L B : List FVec) (x : FVec) (pre : List FVec)
    (h : B.Sublist pre) : (selStep p d L B x).Sublist (pre ++ [x]) := by
  unfold selStep
  split_ifs
  · exact h.trans (List.sublist_append_left _ _)
  · exact h.append (List.Sublist.refl _)

theorem selB_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec) × List FVec => selB x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair encPar3 (encList encFVec)) (encList encFVec) := by
  unfold selB
  refine (ComputableInPolyTime.foldlWith_spec (encA := encFVec) (encL := encList encFVec)
    (par := fun x : (ℕ × ℕ × List FVec) × List FVec => x.1) (list := fun x => x.2)
    (init := fun _ => ([] : List FVec)) (step := fun q B v => selStep q.1 q.2.1 q.2.2 B v)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _) (by polytime) selStep_polyTime
    (fun _ pre B => B.Sublist pre) (fun _ => List.Sublist.slnil)
    (fun _ pre B v _ h => selStep_sublist _ _ _ _ _ _ h)
    (size := fun x => (encList encFVec x.2).length) (ComputableInPolyTime.snd _ _).polyBounded_length
    ?_).1
  intro x pre B hpre hB
  exact length_encList_sublist _ (hB.trans hpre.sublist)

theorem coefs_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ × List FVec) × List FVec) × FVec => coefs x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2)
    (encPair (encPair encPar3 (encList encFVec)) encFVec) encFVec := by
  unfold coefs
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem selB_polyTime' {p d : γ → ℕ} {L Ω : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hL : ComputableInPolyTime L enc (encList encFVec))
    (hΩ : ComputableInPolyTime Ω enc (encList encFVec)) :
    ComputableInPolyTime (fun x => selB (p x) (d x) (L x) (Ω x)) enc (encList encFVec) :=
  selB_polyTime.comp (g := fun x => ((p x, d x, L x), Ω x)) ((hp.prod (hd.prod hL)).prod hΩ)

@[fun_prop]
theorem coefs_polyTime' {p d : γ → ℕ} {L B : γ → List FVec} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hL : ComputableInPolyTime L enc (encList encFVec))
    (hB : ComputableInPolyTime B enc (encList encFVec)) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => coefs (p x) (d x) (L x) (B x) (v x)) enc encFVec :=
  coefs_polyTime.comp (g := fun x => (((p x, d x, L x), B x), v x))
    (((hp.prod (hd.prod hL)).prod hB).prod hv)

end Compositional

theorem supp_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ × List FVec) × List FVec) × FVec => supp x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2)
    (encPair (encPair encPar3 (encList encFVec)) encFVec) (encList encUnary) := by
  unfold supp
  polytime

/-- The supports and the number of indices. -/
abbrev encSn : List (List ℕ) × ℕ ↪ List Bool := encPair (encList (encList encUnary)) encUnary

theorem compStep_polyTime : ComputableInPolyTime
    (fun x : (List (List ℕ) × ℕ) × List ℕ => compStep x.1.1 x.1.2 x.2)
    (encPair encSn (encList encUnary)) (encList encUnary) := by
  unfold compStep
  polytime

theorem comp_polyTime : ComputableInPolyTime
    (fun x : (List (List ℕ) × ℕ) × ℕ => comp x.1.1 x.1.2 x.2)
    (encPair encSn encUnary) (encList encUnary) := by
  unfold comp
  have hr : ComputableInPolyTime (fun x : (List (List ℕ) × ℕ) × ℕ => List.range x.1.2)
      (encPair encSn encUnary) (encList encUnary) := by polytime
  refine (ComputableInPolyTime.foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (par := fun x : (List (List ℕ) × ℕ) × ℕ => x.1)
    (list := fun x => List.range x.1.2)
    (init := fun x => (List.range x.1.2).filter fun j => decide (j = x.2))
    (step := fun q C _ => compStep q.1 q.2 C)
    (by polytime) hr (by polytime)
    (compStep_polyTime.comp (g := fun q : ((List (List ℕ) × ℕ) × List ℕ) × ℕ => q.1)
      (ComputableInPolyTime.fst _ _))
    (fun x _ C => C.Sublist (List.range x.1.2))
    (fun x => List.filter_sublist) (fun x _ _ _ _ _ => List.filter_sublist)
    (size := fun x => (encList encUnary (List.range x.1.2)).length) hr.polyBounded_length ?_).1
  intro x _ C _ hC
  exact length_encList_sublist _ hC

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem supp_polyTime' {p d : γ → ℕ} {L B : γ → List FVec} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hL : ComputableInPolyTime L enc (encList encFVec))
    (hB : ComputableInPolyTime B enc (encList encFVec)) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => supp (p x) (d x) (L x) (B x) (v x)) enc (encList encUnary) :=
  supp_polyTime.comp (g := fun x => (((p x, d x, L x), B x), v x))
    (((hp.prod (hd.prod hL)).prod hB).prod hv)

@[fun_prop]
theorem comp_polyTime' {S : γ → List (List ℕ)} {n k : γ → ℕ}
    (hS : ComputableInPolyTime S enc (encList (encList encUnary)))
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => comp (S x) (n x) (k x)) enc (encList encUnary) :=
  comp_polyTime.comp (g := fun x => ((S x, n x), k x)) ((hS.prod hn).prod hk)

end Compositional

theorem reps_polyTime : ComputableInPolyTime (fun x : List (List ℕ) × ℕ => reps x.1 x.2) encSn
    (encList encUnary) := by
  unfold reps
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem reps_polyTime' {S : γ → List (List ℕ)} {n : γ → ℕ}
    (hS : ComputableInPolyTime S enc (encList (encList encUnary)))
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => reps (S x) (n x)) enc (encList encUnary) :=
  reps_polyTime.comp (g := fun x => (S x, n x)) (hS.prod hn)

end Compositional

/-- The parameters `(p, d, budget, gens, L)`. -/
abbrev encPar5 : ℕ × ℕ × ℕ × List FMat × List FVec ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat) (encList encFVec))))

/-- The blocks from the supports `S` and the basis `B`. -/
def blocksOf (S : List (List ℕ)) (B : List FVec) : List (List FVec) :=
  (reps S B.length).map fun k => (comp S B.length k).map fun j => B.getD j []

theorem blockOf_polyTime : ComputableInPolyTime
    (fun x : (List (List ℕ) × List FVec) × ℕ => (comp x.1.1 x.1.2.length x.2).map fun j =>
      x.1.2.getD j []) (encPair (encPair (encList (encList encUnary)) (encList encFVec)) encUnary)
    (encList encFVec) := by
  polytime

theorem blocksOf_polyTime : ComputableInPolyTime (fun x : List (List ℕ) × List FVec => blocksOf x.1 x.2)
    (encPair (encList (encList encUnary)) (encList encFVec)) (encList (encList encFVec)) := by
  unfold blocksOf
  exact ComputableInPolyTime.mapWith (encA := encUnary) (encB := encList encFVec)
    (f := fun q : (List (List ℕ) × List FVec) × ℕ => (comp q.1.1 q.1.2.length q.2).map fun j =>
      q.1.2.getD j []) blockOf_polyTime ComputableInPolyTime.id' (by polytime)

theorem sysOf_eq_blocksOf (p d budget : ℕ) (gens : List FMat) (L : List FVec) (u : FVec) :
    sysOf p d budget gens L u = blocksOf ((orbit p d budget gens u).map
      (supp p d L (selB p d L (orbit p d budget gens u)))) (selB p d L (orbit p d budget gens u)) :=
  rfl

theorem sysOf_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat × List FVec) × FVec =>
      sysOf x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encPar5 encFVec) (encList (encList encFVec)) := by
  simp only [sysOf_eq_blocksOf]
  have hS : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × List FMat × List FVec) × FVec =>
      (orbit x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.2).map (supp x.1.1 x.1.2.1 x.1.2.2.2.2
        (selB x.1.1 x.1.2.1 x.1.2.2.2.2 (orbit x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.2))))
      (encPair encPar5 encFVec) (encList (encList encUnary)) := by
    polytime
  have hB : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × List FMat × List FVec) × FVec =>
      selB x.1.1 x.1.2.1 x.1.2.2.2.2 (orbit x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.2))
      (encPair encPar5 encFVec) (encList encFVec) := by
    polytime
  exact blocksOf_polyTime.comp (hS.prod hB)

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem sysOf_polyTime' {p d budget : γ → ℕ} {gens : γ → List FMat} {L : γ → List FVec}
    {u : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime budget enc encUnary)
    (hg : ComputableInPolyTime gens enc (encList encFMat))
    (hL : ComputableInPolyTime L enc (encList encFVec)) (hu : ComputableInPolyTime u enc encFVec) :
    ComputableInPolyTime (fun x => sysOf (p x) (d x) (budget x) (gens x) (L x) (u x)) enc
      (encList (encList encFVec)) :=
  sysOf_polyTime.comp (g := fun x => ((p x, d x, budget x, gens x, L x), u x))
    ((hp.prod (hd.prod (hb.prod (hg.prod hL)))).prod hu)

end Compositional

/-! ### The choice of seed -/

theorem crit_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat × List FVec) × FVec =>
      crit x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encPar5 encFVec) encUnary := by
  unfold crit
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem crit_polyTime' {p d budget : γ → ℕ} {gens : γ → List FMat} {L : γ → List FVec}
    {u : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime budget enc encUnary)
    (hg : ComputableInPolyTime gens enc (encList encFMat))
    (hL : ComputableInPolyTime L enc (encList encFVec)) (hu : ComputableInPolyTime u enc encFVec) :
    ComputableInPolyTime (fun x => crit (p x) (d x) (budget x) (gens x) (L x) (u x)) enc encUnary :=
  crit_polyTime.comp (g := fun x => ((p x, d x, budget x, gens x, L x), u x))
    ((hp.prod (hd.prod (hb.prod (hg.prod hL)))).prod hu)

end Compositional

theorem seedStep_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ × ℕ × List FMat × List FVec) × (ℕ × FVec)) × FVec =>
      seedStep x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2.1 x.1.1.2.2.2.2 x.1.2 x.2)
    (encPair (encPair encPar5 (encPair encUnary encFVec)) encFVec) (encPair encUnary encFVec) := by
  unfold seedStep
  polytime

theorem length_enc_le_of_mem {α : Type} (e : α ↪ List Bool) {l : List α} {v : α} (hv : v ∈ l) :
    (e v).length ≤ (encList e l).length :=
  (List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => (e a).length) hv)).trans
    (sum_length_le_length_encList e l)

theorem bestSeed_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat × List FVec) × List FVec =>
      bestSeed x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encPar5 (encList encFVec)) encFVec := by
  have hlist : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × List FMat × List FVec) × List FVec =>
      cands x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.2 x.2) (encPair encPar5 (encList encFVec))
      (encList encFVec) := by
    unfold cands
    polytime
  unfold bestSeed
  have h := ComputableInPolyTime.foldlWith_spec (encA := encFVec) (encL := encList encFVec)
    (encB := encPair encUnary encFVec)
    (par := fun x : (ℕ × ℕ × ℕ × List FMat × List FVec) × List FVec => x.1)
    (list := fun x => cands x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.2 x.2)
    (init := fun x => (x.1.2.1 + 1, ([] : FVec)))
    (step := fun q st u => seedStep q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 st u)
    (ComputableInPolyTime.fst _ _) hlist (by polytime) seedStep_polyTime
    (fun x _ st => st.1 ≤ x.1.2.1 + 1 ∧
      (st.2 = [] ∨ st.2 ∈ cands x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.2 x.2))
    (fun x => ⟨le_rfl, Or.inl rfl⟩) (fun x pre st u hpre hst => by
      unfold seedStep
      split_ifs with hlt
      · exact ⟨by omega, Or.inr (hpre.subset (by simp))⟩
      · exact hst)
    (size := fun x => 2 * (x.1.2.1 + 1) + 2 +
      (encList encFVec (cands x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.2 x.2)).length)
    (by
      refine ((PolyBounded.const 2).mul ((PolyBounded.mono PolyBounded.self fun x => ?_).add
        (PolyBounded.const 1))).add (PolyBounded.const 2) |>.add hlist.polyBounded_length
      simp only [encPar5, length_encPair, encUnary_apply, List.length_replicate]
      omega)
    (fun x pre st _ ⟨h1, h2⟩ => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      rcases h2 with h2 | h2
      · rw [h2]; simp; omega
      · have := length_enc_le_of_mem encFVec h2
        omega)
  exact (ComputableInPolyTime.snd _ _).comp h.1

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem bestSeed_polyTime' {p d budget : γ → ℕ} {gens : γ → List FMat} {L U : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime budget enc encUnary)
    (hg : ComputableInPolyTime gens enc (encList encFMat))
    (hL : ComputableInPolyTime L enc (encList encFVec))
    (hU : ComputableInPolyTime U enc (encList encFVec)) :
    ComputableInPolyTime (fun x => bestSeed (p x) (d x) (budget x) (gens x) (L x) (U x)) enc
      encFVec :=
  bestSeed_polyTime.comp (g := fun x => ((p x, d x, budget x, gens x, L x), U x))
    ((hp.prod (hd.prod (hb.prod (hg.prod hL)))).prod hU)

end Compositional

theorem layerBlocks_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat × List FVec) × List FVec =>
      layerBlocks x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encPar5 (encList encFVec)) (encList (encList encFVec)) := by
  unfold layerBlocks
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem layerBlocks_polyTime' {p d budget : γ → ℕ} {gens : γ → List FMat} {L U : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime budget enc encUnary)
    (hg : ComputableInPolyTime gens enc (encList encFMat))
    (hL : ComputableInPolyTime L enc (encList encFVec))
    (hU : ComputableInPolyTime U enc (encList encFVec)) :
    ComputableInPolyTime (fun x => layerBlocks (p x) (d x) (budget x) (gens x) (L x) (U x)) enc
      (encList (encList encFVec)) :=
  layerBlocks_polyTime.comp (g := fun x => ((p x, d x, budget x, gens x, L x), U x))
    ((hp.prod (hd.prod (hb.prod (hg.prod hL)))).prod hU)

end Compositional

/-! ### The output -/

theorem flagOutOf_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat) × List (List FVec) =>
      flagOutOf x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair encPar4 (encList (encList encFVec)))
    (encPair (encList (encList encFVec)) (encList (encList (encList encFVec)))) := by
  unfold flagOutOf
  have hf : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ × List FMat) × List (List FVec)) × ℕ =>
        layerBlocks q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 (([] :: q.1.2).getD q.2 [])
          (q.1.2.getD q.2 []))
      (encPair (encPair encPar4 (encList (encList encFVec))) encUnary)
      (encList (encList encFVec)) := by
    have h1 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × ℕ × List FMat) × List (List FVec)) × ℕ => ([] :: q.1.2).getD q.2 [])
        (encPair (encPair encPar4 (encList (encList encFVec))) encUnary) (encList encFVec) :=
      ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) []
    have h2 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ × ℕ × List FMat) × List (List FVec)) × ℕ => q.1.2.getD q.2 [])
        (encPair (encPair encPar4 (encList (encList encFVec))) encUnary) (encList encFVec) :=
      ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) []
    exact layerBlocks_polyTime' (by polytime) (by polytime) (by polytime) (by polytime) h1 h2
  have hmap := ComputableInPolyTime.mapWith (encA := encUnary) (encB := encList (encList encFVec))
    (par := fun x : (ℕ × ℕ × ℕ × List FMat) × List (List FVec) => x)
    (list := fun x => List.range x.2.length) hf ComputableInPolyTime.id' (by polytime)
  exact (ComputableInPolyTime.snd _ _).prod hmap

/-- **Polynomial time of the algorithm of `thm:group-1`.** -/
theorem flagAlg_polyTime : ComputableInPolyTime flagAlg MatGrpInst.enc encFlagOut := by
  have htup : ComputableInPolyTime MatGrpInst.equivTuple MatGrpInst.enc MatGrpInst.encTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hpar : ComputableInPolyTime (fun t : MatGrpInst.Tuple => (t.1, t.2.1, t.2.2.2, t.2.2.1))
      MatGrpInst.encTuple encPar4 := by
    polytime
  have hF : ComputableInPolyTime (fun t : MatGrpInst.Tuple => ((t.1, t.2.1, t.2.2.2, t.2.2.1),
      flagL t.1 t.2.1 t.2.2.2 t.2.2.1)) MatGrpInst.encTuple
      (encPair encPar4 (encList (encList encFVec))) :=
    hpar.prod (flagL_polyTime.comp hpar)
  exact (flagOutOf_polyTime.comp hF).comp htup

end GroupIso.MatrixGroup.Alg
