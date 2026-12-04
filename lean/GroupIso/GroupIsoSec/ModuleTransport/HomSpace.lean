import GroupIso.GroupIsoSec.ModuleTransport.Projections

/-!
# Maps of modules between summands, by linear equations

`group:matching-sums-simple-modules` ("compute `D_S = End_Q(S)` by linear equations"), in the proof of
`group:module-transport`. For projections `E`, `F` onto summands, the space
`{Y : Y T = T Y for the generator matrices T, Y = E Y F}` is the kernel of a linear system in the
`a²` entries of `Y` (`homRows`, `homBasis`). Since a map out of a simple summand is determined by
the image of one nonzero vector, the space has dimension at most `a`, so all its at most `p^a`
elements can be listed (`homElems`).
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Module Turing.MultiTapeTM GroupIso.CayleyTable

/-- The coefficient row of `(Y T - T Y)_{kl}` in the unknowns `Y_{uw}`, `t = u a + w`. -/
def commRow (p a : ℕ) (T : FMat) (k l : ℕ) : FVec :=
  (List.range (a * a)).map fun t =>
    [((if t / a == k then FpLA.entry p T (t % a) l else 0) +
      (p - (if t % a == l then FpLA.entry p T k (t / a) else 0) % p)) % max p 1]

/-- The coefficient row of `(Y - E Y F)_{kl}`. -/
def projRow (p a : ℕ) (E F : FMat) (k l : ℕ) : FVec :=
  (List.range (a * a)).map fun t =>
    [((if t / a == k && t % a == l then 1 else 0) +
      (p - (FpLA.entry p E k (t / a) * FpLA.entry p F (t % a) l) % p)) % max p 1]

/-- The linear system of the maps commuting with the generators with `Y = E Y F`. -/
def homRows (p a : ℕ) (gens : List FMat) (E F : FMat) : List FVec :=
  gens.flatMap (fun T => (List.range a).flatMap fun k => (List.range a).map fun l =>
    commRow p a T k l) ++
  (List.range a).flatMap fun k => (List.range a).map fun l => projRow p a E F k l

/-- A basis of the solutions, as `a²`-vectors. -/
def homBasis (p a : ℕ) (gens : List FMat) (E F : FMat) : List FVec :=
  FpLA.kernel p (homRows p a gens E F).length (a * a) (homRows p a gens E F)

/-- All solutions, as matrices. -/
def homElems (p a budget : ℕ) (gens : List FMat) (E F : FMat) : List FMat :=
  (allVecs p (homBasis p a gens E F).length budget).map fun c =>
    vecToMat a (combo p (a * a) c (homBasis p a gens E F))

/-! ### Polynomial time -/

section PolyTime

theorem commRow_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × FMat) × ℕ × ℕ => commRow x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary encFMat)) (encPair encUnary encUnary)) encFVec := by
  unfold commRow
  polytime

theorem projRow_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × FMat × FMat) × ℕ × ℕ => projRow x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encFMat encFMat)))
      (encPair encUnary encUnary)) encFVec := by
  unfold projRow
  polytime

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem commRow_polyTime' {p a k l : γ → ℕ} {T : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hT : ComputableInPolyTime T enc encFMat) (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun x => commRow (p x) (a x) (T x) (k x) (l x)) enc encFVec :=
  commRow_polyTime.comp (g := fun x => ((p x, a x, T x), k x, l x))
    ((hp.prod (ha.prod hT)).prod (hk.prod hl))

@[fun_prop]
theorem projRow_polyTime' {p a k l : γ → ℕ} {E F : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat) (hF : ComputableInPolyTime F enc encFMat)
    (hk : ComputableInPolyTime k enc encUnary) (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun x => projRow (p x) (a x) (E x) (F x) (k x) (l x)) enc encFVec :=
  projRow_polyTime.comp (g := fun x => ((p x, a x, E x, F x), k x, l x))
    ((hp.prod (ha.prod (hE.prod hF))).prod (hk.prod hl))

/-- The encoding of the parameters `(p, a, gens, E, F)`. -/
abbrev encHP : ℕ × ℕ × List FMat × FMat × FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList encFMat) (encPair encFMat encFMat)))

theorem homRows_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × FMat × FMat => homRows x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    encHP (encList encFVec) := by
  unfold homRows
  polytime

theorem homBasis_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × FMat × FMat => homBasis x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    encHP (encList encFVec) := by
  have := homRows_polyTime
  have := FpLA.kernel_polyTime
  unfold homBasis
  polytime

theorem homElems_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × FMat × FMat × ℕ =>
      homElems x.1 x.2.1 x.2.2.2.2.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)
    (encPair encUnary (encPair encUnary (encPair (encList encFMat) (encPair encFMat
      (encPair encFMat encUnary))))) (encList encFMat) := by
  have hg : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × FMat × FMat × ℕ =>
      (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1))
      (encPair encUnary (encPair encUnary (encPair (encList encFMat) (encPair encFMat
        (encPair encFMat encUnary))))) encHP := by
    polytime
  have hb : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × FMat × FMat × ℕ =>
      homBasis x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)
      (encPair encUnary (encPair encUnary (encPair (encList encFMat) (encPair encFMat
        (encPair encFMat encUnary))))) (encList encFVec) :=
    homBasis_polyTime.comp (g := fun x : ℕ × ℕ × List FMat × FMat × FMat × ℕ =>
      (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1)) hg
  unfold homElems
  let E := encPair encUnary (encPair encUnary (encPair (encList encFMat) (encPair encFMat
    (encPair encFMat encUnary))))
  have hf : ComputableInPolyTime (fun q : (ℕ × ℕ × List FVec) × FVec =>
      vecToMat q.1.2.1 (combo q.1.1 (q.1.2.1 * q.1.2.1) q.2 q.1.2.2))
      (encPair (encPair encUnary (encPair encUnary (encList encFVec))) encFVec) encFMat := by
    polytime
  have hpar : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × FMat × FMat × ℕ =>
      (x.1, x.2.1, homBasis x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)) E
      (encPair encUnary (encPair encUnary (encList encFVec))) := by
    polytime
  have hlist : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × FMat × FMat × ℕ =>
      allVecs x.1 (homBasis x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1).length x.2.2.2.2.2) E
      (encList encFVec) := by
    polytime
  have h := ComputableInPolyTime.mapWith (encA := encFVec) (encB := encFMat)
    (f := fun q : (ℕ × ℕ × List FVec) × FVec =>
      vecToMat q.1.2.1 (combo q.1.1 (q.1.2.1 * q.1.2.1) q.2 q.1.2.2))
    (par := fun x : ℕ × ℕ × List FMat × FMat × FMat × ℕ =>
      (x.1, x.2.1, homBasis x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1))
    (list := fun x : ℕ × ℕ × List FMat × FMat × FMat × ℕ =>
      allVecs x.1 (homBasis x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1).length x.2.2.2.2.2)
    hf hpar hlist
  exact h

end PolyTime

/-! ### The kernel is the space of maps -/

section Semantics

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

/-- An `a²`-vector as a matrix, in the order of `finProdFinEquiv`. -/
def unvecM {K : Type*} {a : ℕ} (y : Fin (a * a) → K) : Matrix (Fin a) (Fin a) K :=
  fun u w => y (finProdFinEquiv (u, w))

/-- A matrix as an `a²`-vector. -/
def vecM {K : Type*} {a : ℕ} (Y : Matrix (Fin a) (Fin a) K) : Fin (a * a) → K :=
  fun t => Y (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

omit [Fact p.Prime] in
theorem unvecM_vecM {K : Type*} {a : ℕ} (Y : Matrix (Fin a) (Fin a) K) : unvecM (vecM Y) = Y := by
  ext u w; simp [unvecM, vecM]

omit [Fact p.Prime] in
theorem vecToMat_dec' (a : ℕ) (v : FVec) : (M[a] (vecToMat a v)) = unvecM (V[a * a] v) := by
  ext u w; exact vecToMat_dec a v u w

omit [Fact p.Prime] in
theorem fpe_div {a : ℕ} (u w : Fin a) : ((finProdFinEquiv (u, w) : Fin (a * a)) : ℕ) / a = u := by
  rw [finProdFinEquiv_apply_val]
  have hw := w.2
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hw, zero_add]

omit [Fact p.Prime] in
theorem fpe_mod {a : ℕ} (u w : Fin a) : ((finProdFinEquiv (u, w) : Fin (a * a)) : ℕ) % a = w := by
  rw [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.2]

omit [Fact p.Prime] in
theorem sum_fpe {M : Type*} [AddCommMonoid M] {a : ℕ} (g : Fin (a * a) → M) :
    ∑ t, g t = ∑ u : Fin a, ∑ w : Fin a, g (finProdFinEquiv (u, w)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv g).symm

theorem cast_subMod (x y : ℕ) : (((x + (p - y % p)) % max p 1 : ℕ) : ZMod p) = x - y := by
  have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  have hy : y % p ≤ p := (Nat.mod_lt _ (Fact.out : p.Prime).pos).le
  rw [hp, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_self, ZMod.natCast_mod]
  ring

theorem commRow_dot (a : ℕ) (T : FMat) (k l : Fin a) (y : Fin (a * a) → ZMod p) :
    ∑ t : Fin (a * a), decFp p ((commRow p a T k l).getD t []) * y t =
      (unvecM y * (M[a] T) - (M[a] T) * unvecM y) k l := by
  rw [sum_fpe]
  have h1 : ∀ u w : Fin a, decFp p ((commRow p a T k l).getD (finProdFinEquiv (u, w)) []) =
      (if u = k then (M[a] T) w l else 0) - (if w = l then (M[a] T) k u else 0) := by
    intro u w
    rw [commRow, getD_map_range _ _ _ (finProdFinEquiv (u, w)).2]
    simp only [decFp, List.headD_cons, fpe_div, fpe_mod, cast_subMod]
    congr 1
    · by_cases h : u = k
      · simp [h, entry_cast, decMat_apply]
      · have : ((u : ℕ) == k) = false := by simp; exact fun h' => h (Fin.ext h')
        simp [h, this]
    · by_cases h : w = l
      · simp [h, entry_cast, decMat_apply]
      · have : ((w : ℕ) == l) = false := by simp; exact fun h' => h (Fin.ext h')
        simp [h, this]
  have hA : ∑ u : Fin a, ∑ w : Fin a, (if u = k then (M[a] T) w l else 0) *
      y (finProdFinEquiv (u, w)) = ∑ w, y (finProdFinEquiv (k, w)) * (M[a] T) w l := by
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro u _ hu; simp [hu]
    · simp
  have hB : ∑ u : Fin a, ∑ w : Fin a, (if w = l then (M[a] T) k u else 0) *
      y (finProdFinEquiv (u, w)) = ∑ u, (M[a] T) k u * y (finProdFinEquiv (u, l)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single l]
    · simp
    · intro w _ hw; simp [hw]
    · simp
  calc ∑ u : Fin a, ∑ w : Fin a, decFp p ((commRow p a T k l).getD (finProdFinEquiv (u, w)) []) *
        y (finProdFinEquiv (u, w))
      = ∑ u : Fin a, ∑ w : Fin a, ((if u = k then (M[a] T) w l else 0) *
          y (finProdFinEquiv (u, w)) - (if w = l then (M[a] T) k u else 0) *
            y (finProdFinEquiv (u, w))) := by simp only [h1, sub_mul]
    _ = _ := by simp only [Finset.sum_sub_distrib]; rw [hA, hB]
    _ = _ := by simp [Matrix.sub_apply, Matrix.mul_apply, unvecM]

theorem projRow_dot (a : ℕ) (E F : FMat) (k l : Fin a) (y : Fin (a * a) → ZMod p) :
    ∑ t : Fin (a * a), decFp p ((projRow p a E F k l).getD t []) * y t =
      (unvecM y - (M[a] E) * unvecM y * (M[a] F)) k l := by
  rw [sum_fpe]
  have h1 : ∀ u w : Fin a, decFp p ((projRow p a E F k l).getD (finProdFinEquiv (u, w)) []) =
      (if u = k ∧ w = l then 1 else 0) - (M[a] E) k u * (M[a] F) w l := by
    intro u w
    rw [projRow, getD_map_range _ _ _ (finProdFinEquiv (u, w)).2]
    simp only [decFp, List.headD_cons, fpe_div, fpe_mod, cast_subMod, Nat.cast_mul, entry_cast]
    congr 1
    by_cases h : u = k ∧ w = l
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have : ((u : ℕ) == k && (w : ℕ) == l) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        by_contra hc
        push Not at hc
        exact h ⟨Fin.ext hc.1, Fin.ext hc.2⟩
      simp [h, this]
  have hA : ∑ u : Fin a, ∑ w : Fin a, (if u = k ∧ w = l then (1 : ZMod p) else 0) *
      y (finProdFinEquiv (u, w)) = y (finProdFinEquiv (k, l)) := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro w _ hw; simp [hw]
      · simp
    · intro u _ hu
      exact Finset.sum_eq_zero fun w _ => by simp [hu]
    · simp
  have hB : ∑ u : Fin a, ∑ w : Fin a, (M[a] E) k u * (M[a] F) w l * y (finProdFinEquiv (u, w)) =
      ((M[a] E) * unvecM y * (M[a] F)) k l := by
    simp only [Matrix.mul_apply, unvecM, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
    ring
  calc ∑ u : Fin a, ∑ w : Fin a, decFp p ((projRow p a E F k l).getD (finProdFinEquiv (u, w)) []) *
        y (finProdFinEquiv (u, w))
      = ∑ u : Fin a, ∑ w : Fin a, ((if u = k ∧ w = l then (1 : ZMod p) else 0) *
          y (finProdFinEquiv (u, w)) - (M[a] E) k u * (M[a] F) w l * y (finProdFinEquiv (u, w))) := by
        simp only [h1, sub_mul]
    _ = _ := by simp only [Finset.sum_sub_distrib]; rw [hA, hB]
    _ = _ := by simp [Matrix.sub_apply, unvecM]

omit [Fact p.Prime] in
theorem mem_homRows_iff (a : ℕ) (gens : List FMat) (E F : FMat) (R : FVec) :
    R ∈ homRows p a gens E F ↔ (∃ T ∈ gens, ∃ k < a, ∃ l < a, R = commRow p a T k l) ∨
      ∃ k < a, ∃ l < a, R = projRow p a E F k l := by
  simp only [homRows, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨T, hT, k, hk, l, hl, rfl⟩ | ⟨k, hk, l, hl, rfl⟩)
    · exact Or.inl ⟨T, hT, k, hk, l, hl, rfl⟩
    · exact Or.inr ⟨k, hk, l, hl, rfl⟩
  · rintro (⟨T, hT, k, hk, l, hl, rfl⟩ | ⟨k, hk, l, hl, rfl⟩)
    · exact Or.inl ⟨T, hT, k, hk, l, hl, rfl⟩
    · exact Or.inr ⟨k, hk, l, hl, rfl⟩

/-- **The kernel is the space of maps** commuting with the generator matrices with
`Y = E Y F`. -/
theorem mem_homBasis_span (a : ℕ) (gens : List FMat) (E F : FMat) (y : Fin (a * a) → ZMod p) :
    y ∈ spanVecs (decFp p) (a * a) (homBasis p a gens E F) ↔
      (∀ T ∈ gens, unvecM y * (M[a] T) = (M[a] T) * unvecM y) ∧
        (M[a] E) * unvecM y * (M[a] F) = unvecM y := by
  rw [homBasis, FpLA.kernel_span, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hrow : (decMat (decFp p) (homRows p a gens E F).length (a * a) (homRows p a gens E F) *ᵥ y = 0)
      ↔ ∀ R ∈ homRows p a gens E F, ∑ t : Fin (a * a), decFp p (R.getD t []) * y t = 0 := by
    constructor
    · intro h R hR
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
      have := congrFun h ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, decMat, Pi.zero_apply] at this
      rwa [List.getD_eq_getElem _ _ hi] at this
    · intro h
      funext i
      have := h _ (List.getElem_mem i.2)
      simpa [Matrix.mulVec, dotProduct, decMat, List.getD_eq_getElem _ _ i.2] using this
  rw [hrow]
  constructor
  · intro h
    refine ⟨fun T hT => ?_, ?_⟩
    · ext k l
      have := h _ ((mem_homRows_iff a gens E F _).2 (Or.inl ⟨T, hT, k, k.2, l, l.2, rfl⟩))
      rw [commRow_dot] at this
      exact sub_eq_zero.1 (by simpa using this)
    · ext k l
      have := h _ ((mem_homRows_iff a gens E F _).2 (Or.inr ⟨k, k.2, l, l.2, rfl⟩))
      rw [projRow_dot] at this
      exact (sub_eq_zero.1 (by simpa using this)).symm
  · rintro ⟨h1, h2⟩ R hR
    rcases (mem_homRows_iff a gens E F R).1 hR with ⟨T, hT, k, hk, l, hl, rfl⟩ |
      ⟨k, hk, l, hl, rfl⟩
    · have := commRow_dot a T ⟨k, hk⟩ ⟨l, hl⟩ y
      rw [h1 T hT, sub_self] at this
      exact this
    · have := projRow_dot a E F ⟨k, hk⟩ ⟨l, hl⟩ y
      rw [h2, sub_self] at this
      exact this

omit [Fact p.Prime] in
/-- Commuting with the generator matrices is commuting with `θ(Q)`. -/
theorem comm_gens_iff {A : ActedTable} {hQ : IsGroupTable A.Q} (hgens : A.QGensOK hQ)
    {a : ℕ} {gens : List FMat} (hlen : gens.length = A.qgens.length)
    {θ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)}
    (hθ : A.QHomOK hQ (gens.map (decMat (decFp A.p) a a)) θ)
    (Y : Matrix (Fin a) (Fin a) (ZMod A.p)) :
    (∀ T ∈ gens, Y * decMat (decFp A.p) a a T = decMat (decFp A.p) a a T * Y) ↔
      (letI := hQ.group; ∀ q, Y * θ q = θ q * Y) := by
  let := hQ.group
  constructor
  · intro hY
    have hpow : ∀ q : TableGroup A.Q, Y * θ q = θ q * Y → ∀ n : ℕ,
        Y * θ (q ^ n) = θ (q ^ n) * Y := by
      intro q hq n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, map_mul, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hq, ← Matrix.mul_assoc]
    let S : Subgroup (TableGroup A.Q) :=
      { carrier := {q | Y * θ q = θ q * Y}
        one_mem' := by simp
        mul_mem' := fun {q r} hq hr => by
          show Y * θ (q * r) = θ (q * r) * Y
          rw [map_mul, ← Matrix.mul_assoc, hq, Matrix.mul_assoc, hr, ← Matrix.mul_assoc]
        inv_mem' := fun {q} hq => by
          have hord : 0 < orderOf q := (isOfFinOrder_of_finite q).orderOf_pos
          have hinv : q⁻¹ = q ^ (orderOf q - 1) := by
            refine inv_eq_of_mul_eq_one_right ?_
            rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
          show Y * θ q⁻¹ = θ q⁻¹ * Y
          rw [hinv]
          exact hpow q hq _ }
    have hle : Subgroup.closure {x : TableGroup A.Q | x.1 ∈ A.qgens} ≤ S := by
      rw [Subgroup.closure_le]
      intro x hx
      obtain ⟨r, hr, hrx⟩ := List.getElem_of_mem (show x.1 ∈ A.qgens from hx)
      have hxr : x = ⟨A.qgens[r], hgens.1 _ (List.getElem_mem hr)⟩ := Fin.ext hrx.symm
      show Y * θ x = θ x * Y
      rw [hxr, hθ r hr, List.getD_eq_getElem _ _ (by simp [hlen, hr]), List.getElem_map]
      exact hY _ (List.getElem_mem _)
    intro q
    rw [hgens.2] at hle
    exact hle (Subgroup.mem_top q)
  · intro hY B hB
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hB
    have hr' : r < A.qgens.length := hlen ▸ hr
    have h := hθ r hr' (hgens.1 _ (List.getElem_mem hr'))
    rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map] at h
    rw [← h]
    exact hY _

section Hom

variable {G : Type*} [Monoid G] {a n : ℕ} {θ : G →* Matrix (Fin a) (Fin a) (ZMod p)}
  {e : Fin n → Matrix (Fin a) (Fin a) (ZMod p)} {gens : List FMat}
  (hcomm : ∀ Y : Matrix (Fin a) (Fin a) (ZMod p),
    (∀ T ∈ gens, Y * decMat (decFp p) a a T = decMat (decFp p) a a T * Y) ↔
      ∀ q, Y * θ q = θ q * Y)
  {i j : Fin n} {E F : FMat} (hE : decMat (decFp p) a a E = e i)
  (hF : decMat (decFp p) a a F = e j)
include hcomm hE hF

theorem mem_hom_iff (y : Fin (a * a) → ZMod p) :
    y ∈ spanVecs (decFp p) (a * a) (homBasis p a gens E F) ↔ unvecM y ∈ Hom θ e i j := by
  rw [mem_homBasis_span, hcomm, hE, hF]
  exact and_comm

omit [Fact p.Prime] hcomm hE hF in
theorem unvecM_injective : Function.Injective (unvecM (K := ZMod p) (a := a)) := by
  intro y z h
  funext t
  have := congrFun (congrFun h (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2
  simp only [unvecM, Prod.mk.eta, Equiv.apply_symm_apply] at this
  exact this

omit hcomm hE hF in
/-- A map out of a simple summand vanishing at a nonzero vector vanishes. -/
theorem Idem.hom_eq_zero (he : Idem θ e) {Y : Matrix (Fin a) (Fin a) (ZMod p)}
    (hY : Y ∈ Hom θ e i j) {w : Fin a → ZMod p} (hw : w ∈ LinearMap.range (Matrix.toLin' (e j)))
    (hw0 : w ≠ 0) (hYw : Y *ᵥ w = 0) : Y = 0 := by
  let W : Submodule (ZMod p) (Fin a → ZMod p) :=
    LinearMap.range (Matrix.toLin' (e j)) ⊓ LinearMap.ker (Matrix.toLin' Y)
  have hW : Invariant θ W := by
    rintro q v ⟨⟨u, rfl⟩, hv2⟩
    have hv2' : Y *ᵥ (Matrix.toLin' (e j) u) = 0 := hv2
    refine ⟨⟨θ q *ᵥ u, ?_⟩, ?_⟩
    · simp only [Matrix.toLin'_apply]
      rw [Matrix.mulVec_mulVec, he.comm j q, ← Matrix.mulVec_mulVec]
    · change Y *ᵥ (θ q *ᵥ _) = 0
      rw [Matrix.mulVec_mulVec, hY.2 q, ← Matrix.mulVec_mulVec, hv2', Matrix.mulVec_zero]
  rcases (he.simple j).2.2 W hW inf_le_left with h | h
  · exfalso
    have : w ∈ W := ⟨hw, hYw⟩
    rw [h] at this
    exact hw0 ((Submodule.mem_bot _).1 this)
  · have hYe : Y * e j = 0 := matrix_eq_of_mulVec fun v => by
      have hv : e j *ᵥ v ∈ W := by rw [h]; exact ⟨v, rfl⟩
      have : Y *ᵥ (e j *ᵥ v) = 0 := hv.2
      rw [← Matrix.mulVec_mulVec, this, Matrix.zero_mulVec]
    rw [← hY.1, Matrix.mul_assoc, hYe, Matrix.mul_zero]

/-- **The space of maps has dimension at most `a`**: a map out of a simple summand is determined
by the image of one nonzero vector. -/
theorem homBasis_length_le (he : Idem θ e) : (homBasis p a gens E F).length ≤ a := by
  set K := homBasis p a gens E F
  have hli : LinearIndependent (ZMod p) fun t : Fin K.length => V[a * a] K[t] :=
    FpLA.kernel_linearIndependent _ _ _
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (he.simple j).2.1
  let Φ : (Fin (a * a) → ZMod p) →ₗ[ZMod p] (Fin a → ZMod p) :=
    { toFun := fun y => unvecM y *ᵥ w
      map_add' := fun y z => by
        have : unvecM (y + z) = unvecM y + unvecM z := by ext; simp [unvecM]
        rw [this, Matrix.add_mulVec]
      map_smul' := fun c y => by
        have : unvecM (c • y) = c • unvecM y := by ext; simp [unvecM]
        rw [this]
        funext k
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }
  have hdisj : Disjoint (Submodule.span (ZMod p) (Set.range fun t : Fin K.length => V[a * a] K[t]))
      (LinearMap.ker Φ) := by
    rw [Submodule.disjoint_def]
    intro z hz hzk
    rw [← spanVecs_eq_span_range] at hz
    have hY := (mem_hom_iff hcomm hE hF z).1 hz
    have h0 := Idem.hom_eq_zero he hY hw hw0 hzk
    exact unvecM_injective (h0.trans (by ext; simp [unvecM]))
  have := (hli.map hdisj).fintype_card_le_finrank
  simpa using this

theorem homElems_mem {budget : ℕ} {X : FMat} (hX : X ∈ homElems p a budget gens E F) :
    (M[a] X) ∈ Hom θ e i j := by
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hX
  rw [vecToMat_dec', ← mem_hom_iff hcomm hE hF, combo_dec, spanVecs_eq_span_range]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- **All maps are listed** when `p^a ≤ budget`. -/
theorem homElems_complete (he : Idem θ e) {budget : ℕ} (hb : p ^ a ≤ budget)
    {Y : Matrix (Fin a) (Fin a) (ZMod p)} (hY : Y ∈ Hom θ e i j) :
    ∃ X ∈ homElems p a budget gens E F, (M[a] X) = Y := by
  set K := homBasis p a gens E F
  have hvec : vecM Y ∈ spanVecs (decFp p) (a * a) K := by
    rw [mem_hom_iff hcomm hE hF, unvecM_vecM]; exact hY
  rw [spanVecs_eq_span_range, Submodule.mem_span_range_iff_exists_fun] at hvec
  obtain ⟨c, hc⟩ := hvec
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hbK : p ^ K.length ≤ budget :=
    le_trans (Nat.pow_le_pow_right hp1 (homBasis_length_le hcomm hE hF he)) hb
  obtain ⟨w, hw, hwc⟩ := allVecs_complete (p := p) hbK c
  refine ⟨vecToMat a (combo p (a * a) w K), List.mem_map.2 ⟨w, hw, rfl⟩, ?_⟩
  rw [vecToMat_dec', combo_dec, hwc, hc, unvecM_vecM]

end Hom

end Semantics

end GroupIso.GroupIsoSec.ModAlg
