import GroupIso.Deg2.Alg2.FibSize

/-!
# The submodule generated under a list of matrices

Supporting algorithm for `transport:local-size` ("compute
this closure by enlarging a linear span inside `B`; at most `dim_{F_p} B` strict enlargements
occur").

* `closeStep p n mats B`: a basis of `span B + Σ_A A · span B`, cut to `n` vectors in normal form.
* `spanClose p n mats T`: `n + 1` steps from `T`.
* `spanClose_spec`: for a prime `p`, the output is a linearly independent list of well-formed
  vectors spanning the smallest subspace of `F_p^n` that contains `T` and is invariant under the
  listed matrices.
* `spanClose_polyTime`.
* `spanBasisW_polyTime`, `memSpanW_polyTime`, `solveW_polyTime`: compositional forms of the
  certificates of `Algo/FpLinAlg/PolyTime.lean`.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA Turing.MultiTapeTM ComputableInPolyTime Matrix

/-- One step: a basis of `span B + Σ_A A · span B`, at most `n` vectors, in normal form. -/
def closeStep (p n : ℕ) (mats : List FMat) (B : List FVec) : List FVec :=
  ((FpLA.spanBasis p n (B ++ (mats.map fun A => B.map (matVecP p n A)).flatten)).take n).map
    (normVecP p n)

/-- `n + 1` steps from `T`. -/
def spanClose (p n : ℕ) (mats : List FMat) (T : List FVec) : List FVec :=
  (List.range (n + 1)).foldl (fun B _ => closeStep p n mats B) T

/-! ### Correctness -/

section Spec

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v

theorem spanVecs_append (u v : List FVec) :
    spanVecs (decFp p) n (u ++ v) = spanVecs (decFp p) n u ⊔ spanVecs (decFp p) n v := by
  unfold spanVecs
  rw [← Submodule.span_union]
  congr 1
  ext w
  simp only [List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

theorem spanVecs_map_normVecP (l : List FVec) :
    spanVecs (decFp p) n (l.map (normVecP p n)) = spanVecs (decFp p) n l := by
  unfold spanVecs
  congr 1
  ext w
  simp only [List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (decVec_normVecP n x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, decVec_normVecP n x⟩

theorem spanVecs_map_matVecP (A : FMat) (l : List FVec) :
    spanVecs (decFp p) n (l.map (matVecP p n A)) =
      (spanVecs (decFp p) n l).map (Matrix.toLin' (decMat (decFp p) n n A)) := by
  unfold spanVecs
  rw [Submodule.map_span]
  congr 1
  ext w
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [decVec_matVecP, Matrix.toLin'_apply]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [decVec_matVecP, Matrix.toLin'_apply]⟩

theorem spanVecs_flatten (L : List (List FVec)) :
    spanVecs (decFp p) n L.flatten = ⨆ l ∈ L, spanVecs (decFp p) n l := by
  induction L with
  | nil =>
    simp only [List.flatten_nil, List.not_mem_nil, iSup_of_empty, iSup_bot]
    unfold spanVecs
    simp
  | cons l L ih =>
    rw [List.flatten_cons, spanVecs_append, ih]
    simp only [List.mem_cons, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]

/-- The submodule operator of one step. -/
def stepSub (Ms : List (Matrix (Fin n) (Fin n) (ZMod p)))
    (W : Submodule (ZMod p) (Fin n → ZMod p)) : Submodule (ZMod p) (Fin n → ZMod p) :=
  W ⊔ ⨆ A ∈ Ms, W.map (Matrix.toLin' A)

theorem length_spanBasis_le (L : List FVec) : (FpLA.spanBasis p n L).length ≤ n := by
  have h := (FpLA.spanBasis_linearIndependent (p := p) n L).fintype_card_le_finrank
  simpa using h

theorem li_of_eq {l l' : List FVec} (h : l = l')
    (hl : LinearIndependent (ZMod p) (fun k : Fin l'.length => V[n] l'[k])) :
    LinearIndependent (ZMod p) (fun k : Fin l.length => V[n] l[k]) := by
  subst h; exact hl

/-- A list in the form produced by a step: linearly independent, well formed, and spanning. -/
theorem cut_spec (L : List FVec) :
    let X := ((FpLA.spanBasis p n L).take n).map (normVecP p n)
    LinearIndependent (ZMod p) (fun k : Fin X.length => V[n] X[k]) ∧
      (∀ v ∈ X, WellFormedVec p 1 n v) ∧ spanVecs (decFp p) n X = spanVecs (decFp p) n L := by
  intro X
  have htake : (FpLA.spanBasis p n L).take n = FpLA.spanBasis p n L :=
    List.take_of_length_le (length_spanBasis_le L)
  have hX : X = (FpLA.spanBasis p n L).map (normVecP p n) := by
    simp only [X, htake]
  refine ⟨?_, ?_, ?_⟩
  · have hli := FpLA.spanBasis_linearIndependent (p := p) n L
    have hlen : ((FpLA.spanBasis p n L).map (normVecP p n)).length =
        (FpLA.spanBasis p n L).length := List.length_map _
    have h2 := hli.comp (Fin.cast hlen) (Fin.cast_injective hlen)
    refine li_of_eq hX ?_
    convert h2 using 1
    funext k
    simp [decVec_normVecP]
  · intro v hv
    rw [hX] at hv
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    exact wellFormed_normVecP n x
  · rw [hX, spanVecs_map_normVecP, FpLA.spanBasis_span]

theorem spanVecs_closeStep (mats : List FMat) (B : List FVec) :
    spanVecs (decFp p) n (closeStep p n mats B) =
      stepSub (mats.map (decMat (decFp p) n n)) (spanVecs (decFp p) n B) := by
  rw [closeStep, (cut_spec _).2.2, spanVecs_append, spanVecs_flatten, stepSub]
  congr 1
  apply le_antisymm
  · refine iSup₂_le fun l hl => ?_
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hl
    rw [spanVecs_map_matVecP]
    exact le_iSup₂_of_le (decMat (decFp p) n n A) (List.mem_map_of_mem hA) le_rfl
  · refine iSup₂_le fun M hM => ?_
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hM
    rw [← spanVecs_map_matVecP]
    exact le_iSup₂_of_le _ (List.mem_map_of_mem hA) le_rfl

theorem le_stepSub (Ms : List (Matrix (Fin n) (Fin n) (ZMod p))) (W) : W ≤ stepSub Ms W :=
  le_sup_left

theorem le_iterate (Ms : List (Matrix (Fin n) (Fin n) (ZMod p))) (W) (k : ℕ) :
    W ≤ (stepSub Ms)^[k] W := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_stepSub _ _)

/-- A fixed point is reached after `n` steps. -/
theorem stepSub_iterate_fixed (Ms : List (Matrix (Fin n) (Fin n) (ZMod p))) (W) :
    stepSub Ms ((stepSub Ms)^[n] W) = (stepSub Ms)^[n] W := by
  by_contra hne
  have hstrict : ∀ k ≤ n, (stepSub Ms)^[k] W < (stepSub Ms)^[k + 1] W := by
    intro k hk
    refine lt_of_le_of_ne ?_ fun heq => hne ?_
    · rw [Function.iterate_succ_apply']; exact le_stepSub _ _
    · have hfix : ∀ j, (stepSub Ms)^[k + j] W = (stepSub Ms)^[k] W := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [← add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' (f :=
            stepSub Ms), heq]
      have h1 := hfix (n - k)
      have h2 := hfix (n - k + 1)
      rw [show k + (n - k) = n by omega] at h1
      rw [show k + (n - k + 1) = n + 1 by omega, Function.iterate_succ_apply'] at h2
      rw [h2, h1]
  have hdim : ∀ k ≤ n + 1, k ≤ Module.finrank (ZMod p) ((stepSub Ms)^[k] W) := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
      have := ih (by omega)
      omega
  have h1 := hdim (n + 1) le_rfl
  have h2 := Submodule.finrank_le ((stepSub Ms)^[n + 1] W)
  simp only [Module.finrank_fin_fun] at h2
  omega

theorem iterate_le_of_closed (Ms : List (Matrix (Fin n) (Fin n) (ZMod p)))
    {W U : Submodule (ZMod p) (Fin n → ZMod p)} (hW : W ≤ U)
    (hU : ∀ A ∈ Ms, ∀ u ∈ U, A.mulVec u ∈ U) (k : ℕ) : (stepSub Ms)^[k] W ≤ U := by
  induction k with
  | zero => exact hW
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine sup_le ih (iSup₂_le fun A hA => ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact hU A hA u (ih hu)

theorem spanVecs_foldl (mats : List FMat) (T : List FVec) (k : ℕ) :
    spanVecs (decFp p) n ((List.range k).foldl (fun B _ => closeStep p n mats B) T) =
      (stepSub (mats.map (decMat (decFp p) n n)))^[k] (spanVecs (decFp p) n T) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      spanVecs_closeStep, ih, Function.iterate_succ_apply']

/-- **The closure is correct.** -/
theorem spanClose_spec (mats : List FMat) (T : List FVec) :
    let X := spanClose p n mats T
    let W := spanVecs (decFp p) n X
    LinearIndependent (ZMod p) (fun k : Fin X.length => V[n] X[k]) ∧
      (∀ v ∈ X, WellFormedVec p 1 n v) ∧
      (∀ v ∈ T, (V[n] v) ∈ W) ∧
      (∀ A ∈ mats, ∀ w ∈ W, (decMat (decFp p) n n A).mulVec w ∈ W) ∧
      ∀ U : Submodule (ZMod p) (Fin n → ZMod p), (∀ v ∈ T, (V[n] v) ∈ U) →
        (∀ A ∈ mats, ∀ u ∈ U, (decMat (decFp p) n n A).mulVec u ∈ U) → W ≤ U := by
  intro X W
  set Ms := mats.map (decMat (decFp p) n n)
  have hW : W = (stepSub Ms)^[n] (stepSub Ms (spanVecs (decFp p) n T)) := by
    simp only [W, X, spanClose, spanVecs_foldl, ← Function.iterate_succ_apply]
    rfl
  have hX : X = closeStep p n mats ((List.range n).foldl (fun B _ => closeStep p n mats B) T) := by
    simp only [X, spanClose, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfix := stepSub_iterate_fixed Ms (stepSub Ms (spanVecs (decFp p) n T))
  rw [← hW] at hfix
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact li_of_eq hX (cut_spec _).1
  · rw [hX]; exact (cut_spec _).2.1
  · intro v hv
    have h1 : spanVecs (decFp p) n T ≤ W := by
      rw [hW]
      exact le_trans (le_stepSub _ _) (le_iterate _ _ _)
    exact h1 (Submodule.subset_span ⟨v, hv, rfl⟩)
  · intro A hA w hw
    have : W.map (Matrix.toLin' (decMat (decFp p) n n A)) ≤ W :=
      (le_trans (le_iSup₂_of_le (decMat (decFp p) n n A) (List.mem_map_of_mem hA) le_rfl)
        le_sup_right).trans hfix.le
    exact this ⟨w, hw, by rw [Matrix.toLin'_apply]⟩
  · intro U hT hU
    have hU' : ∀ A ∈ Ms, ∀ u ∈ U, A.mulVec u ∈ U := by
      intro A hA u hu
      obtain ⟨A', hA', rfl⟩ := List.mem_map.1 hA
      exact hU A' hA' u hu
    rw [hW, ← Function.iterate_succ_apply]
    refine iterate_le_of_closed Ms ?_ hU' _
    rw [spanVecs, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact hT v hv

end Spec

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem spanBasisW_polyTime {p n : γ → ℕ} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun x => FpLA.spanBasis (p x) (n x) (vs x)) enc (encList encFVec) :=
  FpLA.spanBasis_polyTime.comp (g := fun x => (p x, n x, vs x)) (hp.prod (hn.prod hvs))

@[fun_prop]
theorem memSpanW_polyTime {p n : γ → ℕ} {vs : γ → List FVec} {w : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encFVec)) (hw : ComputableInPolyTime w enc encFVec) :
    ComputableInPolyTime (fun x => FpLA.memSpan (p x) (n x) (vs x) (w x)) enc encBool :=
  FpLA.memSpan_polyTime.comp (g := fun x => (p x, n x, vs x, w x)) (hp.prod (hn.prod (hvs.prod hw)))

@[fun_prop]
theorem solveW_polyTime {p n m : γ → ℕ} {A : γ → FMat} {b : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hb : ComputableInPolyTime b enc encFVec) :
    ComputableInPolyTime (fun x => FpLA.solve (p x) (n x) (m x) (A x) (b x)) enc
      (encOption encFVec) :=
  FpLA.solve_polyTime.comp (g := fun x => ((p x, n x, m x, A x), b x))
    ((hp.prod (hn.prod (hm.prod hA))).prod hb)

/-- The encoding of the parameters `(p, n, mats)`. -/
abbrev encCPar : ℕ × ℕ × List FMat ↪ List Bool := encPair encUnary (encPair encUnary (encList encFMat))

theorem closeStep_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat) × List FVec => closeStep x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair encCPar (encList encFVec)) (encList encFVec) := by
  unfold closeStep
  polytime

theorem BM_closeStep (p n : ℕ) (mats : List FMat) (B : List FVec) {N : ℕ} (hN : 1 ≤ N)
    (hp : p ≤ N) (hn : n ≤ N) : BM N (closeStep p n mats B) := by
  refine ⟨?_, fun r hr => ?_⟩
  · simp only [closeStep, List.length_map, List.length_take]; omega
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr
    exact BV_md hN hp hn _

/-- **The closure is polynomial-time**: after the first step the state is a list of at most `n`
vectors in normal form. -/
theorem spanClose_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat) × List FVec => spanClose x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair encCPar (encList encFVec)) (encList encFVec) := by
  unfold spanClose
  have hlist : ComputableInPolyTime (fun x : (ℕ × ℕ × List FMat) × List FVec =>
      List.range (x.1.2.1 + 1)) (encPair encCPar (encList encFVec)) (encList encUnary) := by
    polytime
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × List FMat) × List FVec) × ℕ => closeStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2)
      (encPair (encPair encCPar (encList encFVec)) encUnary) (encList encFVec) :=
    closeStep_polyTime.comp (fst _ _)
  refine foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : (ℕ × ℕ × List FMat) × List FVec => x.1)
    (list := fun x => List.range (x.1.2.1 + 1)) (init := fun x => x.2)
    (step := fun par B _ => closeStep par.1 par.2.1 par.2.2 B)
    (B := fun x => (encPair encCPar (encList encFVec) x).length +
      15 * ((encPair encCPar (encList encFVec) x).length + 1) ^ 4)
    (fst _ _) hlist (snd _ _) (closeStep_polyTime.comp (g := fun q :
      ((ℕ × ℕ × List FMat) × List FVec) × ℕ => (q.1.1, q.1.2)) (fst _ _))
    (PolyBounded.of_forall_le 16 4 fun x => by
      have : (encPair encCPar (encList encFVec) x).length + 1 ≤
          ((encPair encCPar (encList encFVec) x).length + 1) ^ 4 :=
        Nat.le_self_pow (by omega) _
      omega) fun x i _ => ?_
  set L := (encPair encCPar (encList encFVec) x).length
  have hp : x.1.1 ≤ L := by simp [L]; omega
  have hn : x.1.2.1 ≤ L := by simp [L]; omega
  have hN : 1 ≤ L := by simp [L]; omega
  cases hl : (List.range (x.1.2.1 + 1)).take i with
  | nil =>
    simp only [List.foldl_nil]
    have : (encList encFVec x.2).length ≤ L := by simp [L]
    omega
  | cons a l =>
    obtain ⟨l', b, hlb⟩ : ∃ l' b, a :: l = l' ++ [b] :=
      ⟨(a :: l).dropLast, (a :: l).getLast (List.cons_ne_nil _ _),
        (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm⟩
    rw [hlb, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 : (encList encFVec (closeStep x.1.1 x.1.2.1 x.1.2.2
        (List.foldl (fun B _ => closeStep x.1.1 x.1.2.1 x.1.2.2 B) x.2 l'))).length ≤
        15 * (L + 1) ^ 4 := size_BM (BM_closeStep x.1.1 x.1.2.1 x.1.2.2
      (List.foldl (fun B _ => closeStep x.1.1 x.1.2.1 x.1.2.2 B) x.2 l') hN hp hn)
    omega

end PolyTime

end GroupIso.W4DMisc
