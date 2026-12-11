import GroupIso.GroupIsoSec.ModuleTransport.Mult
import GroupIso.GroupIsoSec.ModuleTransport.AutGens

/-!
# An isomorphism of isomorphic sums of simple modules

`group:matching-sums-simple-modules`, in the proof of `group:module-transport`: "match the simple summands to obtain a
linear intertwiner". Both modules are decomposed into simple summands; each summand of the first
is matched with an unused isomorphic summand of the second, and the matched isomorphisms (nonzero
solutions of linear equations, `crossBasis`) are added (`isoAlg`). Matching never gets stuck
because multiplicities are intrinsic (`card_iso_eq`), and the sum is an isomorphism
(`iso_of_matching`).
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Module Turing.MultiTapeTM GroupIso.CayleyTable

/-! ### The matched sum is an isomorphism -/

section Matching

variable {K : Type*} [Field K] {G : Type*} [Monoid G] {a : ℕ}

theorem iso_of_matching {θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) K} {n₁ n₂ : ℕ}
    {e : Fin n₁ → Matrix (Fin a) (Fin a) K} {f : Fin n₂ → Matrix (Fin a) (Fin a) K}
    (he : Idem θ₁ e) (hf : Idem θ₂ f) (π : Fin n₁ → Fin n₂) (hπ : Function.Injective π)
    (X : Fin n₁ → Matrix (Fin a) (Fin a) K) (hX : ∀ i, X i ∈ HomP θ₁ θ₂ (e i) (f (π i)))
    (hX0 : ∀ i, X i ≠ 0) :
    IsUnit (∑ i, X i) ∧ ∀ q, (∑ i, X i) * θ₁ q = θ₂ q * ∑ i, X i := by
  have hc : ∀ q, (∑ i, X i) * θ₁ q = θ₂ q * ∑ i, X i := by
    intro q
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hX i).2 q
  refine ⟨?_, hc⟩
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hinj : ∀ v, (∑ i, X i) *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hcomp : ∀ i, X i *ᵥ v = 0 := by
      intro i
      have hfX : ∀ l, f (π i) * X l = if l = i then X l else 0 := by
        intro l
        rw [← (hX l).1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hf.mul]
        split_ifs with h1 h2 h2
        · subst h2; rw [(hX l).1]
        · exact absurd (hπ h1).symm h2
        · subst h2; exact absurd rfl h1
        · simp
      have := congrArg (fun w => f (π i) *ᵥ w) hv
      simp only [Matrix.mulVec_mulVec, Finset.mul_sum, Matrix.mulVec_zero] at this
      rw [Matrix.sum_mulVec] at this
      simp only [hfX] at this
      rw [Finset.sum_eq_single i] at this
      · simpa using this
      · intro l _ hl; simp [hl]
      · simp
    have hev : ∀ i, e i *ᵥ v = 0 := by
      intro i
      obtain ⟨Y, -, hYX, -⟩ := schur_pair (he.simpleProj i) (hf.simpleProj (π i)) (hX i) (hX0 i)
      rw [← hYX, ← Matrix.mulVec_mulVec, hcomp i, Matrix.mulVec_zero]
    calc v = (∑ i, e i) *ᵥ v := by rw [he.sum, Matrix.one_mulVec]
      _ = 0 := by rw [Matrix.sum_mulVec]; exact Finset.sum_eq_zero fun i _ => hev i
  intro v w hvw
  have := hinj (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self])
  exact sub_eq_zero.1 this

end Matching

/-! ### Maps between two modules, by linear equations -/

/-- The coefficient row of `(Y T₁ - T₂ Y)_{kl}`. -/
def commRow2 (p a : ℕ) (T₁ T₂ : FMat) (k l : ℕ) : FVec :=
  (List.range (a * a)).map fun t =>
    [((if t / a == k then FpLA.entry p T₁ (t % a) l else 0) +
      (p - (if t % a == l then FpLA.entry p T₂ k (t / a) else 0) % p)) % max p 1]

/-- The pairs of corresponding generators. -/
def crossPairs (gens₁ gens₂ : List FMat) : List (FMat × FMat) :=
  (List.range gens₁.length).map fun r => (gens₁.getD r [], gens₂.getD r [])

/-- The linear system of the maps `Y` with `Y T₁ = T₂ Y` on the generators and `Y = F Y E`. -/
def crossRows (p a : ℕ) (gens₁ gens₂ : List FMat) (E F : FMat) : List FVec :=
  (crossPairs gens₁ gens₂).flatMap (fun TT => (List.range a).flatMap fun k =>
    (List.range a).map fun l => commRow2 p a TT.1 TT.2 k l) ++
  (List.range a).flatMap fun k => (List.range a).map fun l => projRow p a F E k l

/-- A basis of its solutions, as `a²`-vectors. -/
def crossBasis (p a : ℕ) (gens₁ gens₂ : List FMat) (E F : FMat) : List FVec :=
  FpLA.kernel p (crossRows p a gens₁ gens₂ E F).length (a * a) (crossRows p a gens₁ gens₂ E F)

section Semantics

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

theorem commRow2_dot (a : ℕ) (T₁ T₂ : FMat) (k l : Fin a) (y : Fin (a * a) → ZMod p) :
    ∑ t : Fin (a * a), decFp p ((commRow2 p a T₁ T₂ k l).getD t []) * y t =
      (unvecM y * (M[a] T₁) - (M[a] T₂) * unvecM y) k l := by
  rw [sum_fpe]
  have h1 : ∀ u w : Fin a, decFp p ((commRow2 p a T₁ T₂ k l).getD (finProdFinEquiv (u, w)) []) =
      (if u = k then (M[a] T₁) w l else 0) - (if w = l then (M[a] T₂) k u else 0) := by
    intro u w
    rw [commRow2, getD_map_range _ _ _ (finProdFinEquiv (u, w)).2]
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
  have hA : ∑ u : Fin a, ∑ w : Fin a, (if u = k then (M[a] T₁) w l else 0) *
      y (finProdFinEquiv (u, w)) = ∑ w, y (finProdFinEquiv (k, w)) * (M[a] T₁) w l := by
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro u _ hu; simp [hu]
    · simp
  have hB : ∑ u : Fin a, ∑ w : Fin a, (if w = l then (M[a] T₂) k u else 0) *
      y (finProdFinEquiv (u, w)) = ∑ u, (M[a] T₂) k u * y (finProdFinEquiv (u, l)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single l]
    · simp
    · intro w _ hw; simp [hw]
    · simp
  calc ∑ u : Fin a, ∑ w : Fin a, decFp p ((commRow2 p a T₁ T₂ k l).getD
        (finProdFinEquiv (u, w)) []) * y (finProdFinEquiv (u, w))
      = ∑ u : Fin a, ∑ w : Fin a, ((if u = k then (M[a] T₁) w l else 0) *
          y (finProdFinEquiv (u, w)) - (if w = l then (M[a] T₂) k u else 0) *
            y (finProdFinEquiv (u, w))) := by simp only [h1, sub_mul]
    _ = _ := by simp only [Finset.sum_sub_distrib]; rw [hA, hB]
    _ = _ := by simp [Matrix.sub_apply, Matrix.mul_apply, unvecM]

/-- **The kernel is the space of maps** between the two modules with `Y = F Y E`. -/
theorem mem_crossBasis_span (a : ℕ) (gens₁ gens₂ : List FMat) (E F : FMat)
    (y : Fin (a * a) → ZMod p) :
    y ∈ spanVecs (decFp p) (a * a) (crossBasis p a gens₁ gens₂ E F) ↔
      (∀ r < gens₁.length, unvecM y * (M[a] (gens₁.getD r [])) =
        (M[a] (gens₂.getD r [])) * unvecM y) ∧ (M[a] F) * unvecM y * (M[a] E) = unvecM y := by
  rw [crossBasis, FpLA.kernel_span, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hrow : (decMat (decFp p) (crossRows p a gens₁ gens₂ E F).length (a * a)
      (crossRows p a gens₁ gens₂ E F) *ᵥ y = 0) ↔
      ∀ R ∈ crossRows p a gens₁ gens₂ E F, ∑ t : Fin (a * a), decFp p (R.getD t []) * y t = 0 := by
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
  have hmem : ∀ R, R ∈ crossRows p a gens₁ gens₂ E F ↔
      (∃ r < gens₁.length, ∃ k < a, ∃ l < a,
        R = commRow2 p a (gens₁.getD r []) (gens₂.getD r []) k l) ∨
        ∃ k < a, ∃ l < a, R = projRow p a F E k l := by
    intro R
    simp only [crossRows, crossPairs, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    constructor
    · rintro (⟨_, ⟨r, hr, rfl⟩, k, hk, l, hl, rfl⟩ | ⟨k, hk, l, hl, rfl⟩)
      · exact Or.inl ⟨r, hr, k, hk, l, hl, rfl⟩
      · exact Or.inr ⟨k, hk, l, hl, rfl⟩
    · rintro (⟨r, hr, k, hk, l, hl, rfl⟩ | ⟨k, hk, l, hl, rfl⟩)
      · exact Or.inl ⟨_, ⟨r, hr, rfl⟩, k, hk, l, hl, rfl⟩
      · exact Or.inr ⟨k, hk, l, hl, rfl⟩
  constructor
  · intro h
    refine ⟨fun r hr => ?_, ?_⟩
    · ext k l
      have := h _ ((hmem _).2 (Or.inl ⟨r, hr, k, k.2, l, l.2, rfl⟩))
      rw [commRow2_dot] at this
      exact sub_eq_zero.1 (by simpa using this)
    · ext k l
      have := h _ ((hmem _).2 (Or.inr ⟨k, k.2, l, l.2, rfl⟩))
      rw [projRow_dot] at this
      exact (sub_eq_zero.1 (by simpa using this)).symm
  · rintro ⟨h1, h2⟩ R hR
    rcases (hmem R).1 hR with ⟨r, hr, k, hk, l, hl, rfl⟩ | ⟨k, hk, l, hl, rfl⟩
    · have := commRow2_dot a (gens₁.getD r []) (gens₂.getD r []) ⟨k, hk⟩ ⟨l, hl⟩ y
      rw [h1 r hr, sub_self] at this
      exact this
    · have := projRow_dot a F E ⟨k, hk⟩ ⟨l, hl⟩ y
      rw [h2, sub_self] at this
      exact this

omit [Fact p.Prime] in
/-- Intertwining on the generators is intertwining on `Q`. -/
theorem intertwine_gens_iff {A : ActedTable} {hQ : IsGroupTable A.Q} (hgens : A.QGensOK hQ)
    {a : ℕ} {gens₁ gens₂ : List FMat} (hlen₁ : gens₁.length = A.qgens.length)
    (hlen₂ : gens₂.length = A.qgens.length)
    {θ₁ θ₂ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)}
    (hθ₁ : A.QHomOK hQ (gens₁.map (decMat (decFp A.p) a a)) θ₁)
    (hθ₂ : A.QHomOK hQ (gens₂.map (decMat (decFp A.p) a a)) θ₂)
    (Y : Matrix (Fin a) (Fin a) (ZMod A.p)) :
    (∀ r < gens₁.length, Y * decMat (decFp A.p) a a (gens₁.getD r []) =
      decMat (decFp A.p) a a (gens₂.getD r []) * Y) ↔
      (letI := hQ.group; ∀ q, Y * θ₁ q = θ₂ q * Y) := by
  let := hQ.group
  have hval : ∀ r (hr : r < A.qgens.length), decMat (decFp A.p) a a (gens₁.getD r []) =
      θ₁ ⟨A.qgens[r], hgens.1 _ (List.getElem_mem hr)⟩ ∧
      decMat (decFp A.p) a a (gens₂.getD r []) = θ₂ ⟨A.qgens[r], hgens.1 _ (List.getElem_mem hr)⟩ := by
    intro r hr
    have h1 := hθ₁ r hr (hgens.1 _ (List.getElem_mem hr))
    have h2 := hθ₂ r hr (hgens.1 _ (List.getElem_mem hr))
    rw [List.getD_eq_getElem _ _ (by simp [hlen₁, hr]), List.getElem_map] at h1
    rw [List.getD_eq_getElem _ _ (by simp [hlen₂, hr]), List.getElem_map] at h2
    rw [List.getD_eq_getElem _ _ (by rw [hlen₁]; exact hr),
      List.getD_eq_getElem _ _ (by rw [hlen₂]; exact hr)]
    exact ⟨h1.symm, h2.symm⟩
  constructor
  · intro hY
    have hpow : ∀ q : TableGroup A.Q, Y * θ₁ q = θ₂ q * Y → ∀ n : ℕ,
        Y * θ₁ (q ^ n) = θ₂ (q ^ n) * Y := by
      intro q hq n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, map_mul, map_mul, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hq,
          ← Matrix.mul_assoc]
    let S : Subgroup (TableGroup A.Q) :=
      { carrier := {q | Y * θ₁ q = θ₂ q * Y}
        one_mem' := by simp
        mul_mem' := fun {q r} hq hr => by
          show Y * θ₁ (q * r) = θ₂ (q * r) * Y
          rw [map_mul, map_mul, ← Matrix.mul_assoc, hq, Matrix.mul_assoc, hr, ← Matrix.mul_assoc]
        inv_mem' := fun {q} hq => by
          have hord : 0 < orderOf q := (isOfFinOrder_of_finite q).orderOf_pos
          have hinv : q⁻¹ = q ^ (orderOf q - 1) := by
            refine inv_eq_of_mul_eq_one_right ?_
            rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
          show Y * θ₁ q⁻¹ = θ₂ q⁻¹ * Y
          rw [hinv]
          exact hpow q hq _ }
    have hle : Subgroup.closure {x : TableGroup A.Q | x.1 ∈ A.qgens} ≤ S := by
      rw [Subgroup.closure_le]
      intro x hx
      obtain ⟨r, hr, hrx⟩ := List.getElem_of_mem (show x.1 ∈ A.qgens from hx)
      have hxr : x = ⟨A.qgens[r], hgens.1 _ (List.getElem_mem hr)⟩ := Fin.ext hrx.symm
      show Y * θ₁ x = θ₂ x * Y
      rw [hxr, ← (hval r hr).1, ← (hval r hr).2]
      exact hY r (by rw [hlen₁]; exact hr)
    intro q
    rw [hgens.2] at hle
    exact hle (Subgroup.mem_top q)
  · intro hY r hr
    have hr' : r < A.qgens.length := hlen₁ ▸ hr
    rw [(hval r hr').1, (hval r hr').2]
    exact hY _

end Semantics

/-! ### The matching algorithm -/

/-- The zero `a × a` matrix. -/
def zeroMatL (a : ℕ) : FMat := (List.range a).map fun _ => (List.range a).map fun _ => [0]

/-- The summands of the second module isomorphic to the `i`-th summand of the first, and not yet
used. -/
def isoCands (p a : ℕ) (gens₁ gens₂ es fs : List FMat) (used : List ℕ) (i : ℕ) : List ℕ :=
  (List.range fs.length).filter fun j =>
    !(used.any (· == j)) && !(crossBasis p a gens₁ gens₂ (es.getD i []) (fs.getD j [])).isEmpty

/-- Match the `i`-th summand with the first candidate and add the isomorphism. -/
def isoStep (p a : ℕ) (gens₁ gens₂ es fs : List FMat) (st : List ℕ × FMat) (i : ℕ) :
    List ℕ × FMat :=
  if (isoCands p a gens₁ gens₂ es fs st.1 i).isEmpty then st else
    (st.1 ++ [(isoCands p a gens₁ gens₂ es fs st.1 i).headD 0], matAddF p a st.2
      (vecToMat a ((crossBasis p a gens₁ gens₂ (es.getD i [])
        (fs.getD ((isoCands p a gens₁ gens₂ es fs st.1 i).headD 0) [])).headD [])))

/-- The matched sum, for listed projections. -/
def isoOf (p a : ℕ) (gens₁ gens₂ es fs : List FMat) : FMat :=
  ((List.range es.length).foldl (isoStep p a gens₁ gens₂ es fs) ([], zeroMatL a)).2

/-- **An isomorphism of isomorphic sums of simple modules** (`group:matching-sums-simple-modules`). -/
def isoAlg (p a budget : ℕ) (gens₁ gens₂ : List FMat) : FMat :=
  isoOf p a gens₁ gens₂ (projsL p a (decomp p a budget gens₁)) (projsL p a (decomp p a budget gens₂))

/-! ### Correctness of the matching -/

section Correct

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

theorem zeroMatL_dec (a : ℕ) : (M[a] (zeroMatL a)) = 0 := by
  ext i j
  simp only [decMat_apply, zeroMatL, Matrix.zero_apply]
  rw [velt_mat a _ i.2 j.2]
  simp

variable {G : Type*} [Monoid G] {a : ℕ} {θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) (ZMod p)}
  {n₁ n₂ : ℕ} {e : Fin n₁ → Matrix (Fin a) (Fin a) (ZMod p)}
  {f : Fin n₂ → Matrix (Fin a) (Fin a) (ZMod p)} {gens₁ gens₂ es fs : List FMat}

/-- The summand `i` and the summand `j` are isomorphic exactly when the system has a solution. -/
theorem crossBasis_ne_nil_iff (hcomm : ∀ Y, (∀ r < gens₁.length, Y * (M[a] (gens₁.getD r [])) =
      (M[a] (gens₂.getD r [])) * Y) ↔ ∀ q, Y * θ₁ q = θ₂ q * Y)
    {i : Fin n₁} {j : Fin n₂} {E F : FMat} (hE : (M[a] E) = e i) (hF : (M[a] F) = f j) :
    crossBasis p a gens₁ gens₂ E F ≠ [] ↔ IsoSum θ₁ θ₂ (e i) (f j) := by
  have hmem : ∀ y, y ∈ spanVecs (decFp p) (a * a) (crossBasis p a gens₁ gens₂ E F) ↔
      unvecM y ∈ HomP θ₁ θ₂ (e i) (f j) := fun y => by
    rw [mem_crossBasis_span, hcomm, hE, hF]
    exact and_comm
  constructor
  · intro hne
    obtain ⟨b, rest, hb⟩ := List.exists_cons_of_ne_nil hne
    have hli : LinearIndependent (ZMod p) fun t : Fin (crossBasis p a gens₁ gens₂ E F).length =>
        V[a * a] (crossBasis p a gens₁ gens₂ E F)[t] := FpLA.kernel_linearIndependent _ _ _
    have hlen : 0 < (crossBasis p a gens₁ gens₂ E F).length := by rw [hb]; simp
    have h00 := hli.ne_zero ⟨0, hlen⟩
    have hb0 : (crossBasis p a gens₁ gens₂ E F)[0]'hlen = b := by simp [hb]
    have h0 : (V[a * a] b) ≠ 0 := by rw [← hb0]; exact h00
    refine ⟨unvecM (V[a * a] b), (hmem _).1 (mem_spanVecs_of_mem (by rw [hb]; simp)), fun h => h0 ?_⟩
    exact unvecM_injective (h.trans (by ext; simp [unvecM]))
  · rintro ⟨X, hX, hX0⟩ hnil
    have := (hmem (vecM X)).2 (by rw [unvecM_vecM]; exact hX)
    rw [hnil, spanVecs_nil, Submodule.mem_bot] at this
    apply hX0
    rw [← unvecM_vecM X, this]
    ext; simp [unvecM]

/-- The first solution of a solvable system is a nonzero map. -/
theorem crossBasis_head (hcomm : ∀ Y, (∀ r < gens₁.length, Y * (M[a] (gens₁.getD r [])) =
      (M[a] (gens₂.getD r [])) * Y) ↔ ∀ q, Y * θ₁ q = θ₂ q * Y)
    {i : Fin n₁} {j : Fin n₂} {E F : FMat} (hE : (M[a] E) = e i) (hF : (M[a] F) = f j)
    (hne : crossBasis p a gens₁ gens₂ E F ≠ []) :
    (M[a] (vecToMat a ((crossBasis p a gens₁ gens₂ E F).headD []))) ∈ HomP θ₁ θ₂ (e i) (f j) ∧
      (M[a] (vecToMat a ((crossBasis p a gens₁ gens₂ E F).headD []))) ≠ 0 := by
  obtain ⟨b, rest, hb⟩ := List.exists_cons_of_ne_nil hne
  have hli : LinearIndependent (ZMod p) fun t : Fin (crossBasis p a gens₁ gens₂ E F).length =>
      V[a * a] (crossBasis p a gens₁ gens₂ E F)[t] := FpLA.kernel_linearIndependent _ _ _
  have hlen : 0 < (crossBasis p a gens₁ gens₂ E F).length := by rw [hb]; simp
  have hb0 : (crossBasis p a gens₁ gens₂ E F)[0]'hlen = b := by simp [hb]
  have h0 : (V[a * a] b) ≠ 0 := by rw [← hb0]; exact hli.ne_zero ⟨0, hlen⟩
  rw [hb, List.headD_cons, vecToMat_dec']
  refine ⟨?_, fun h => h0 (unvecM_injective (h.trans (by ext; simp [unvecM])))⟩
  have hm := mem_spanVecs_of_mem (p := p) (n := a * a)
    (show b ∈ crossBasis p a gens₁ gens₂ E F by rw [hb]; simp)
  rw [mem_crossBasis_span, hcomm, hE, hF] at hm
  exact ⟨hm.2, hm.1⟩

/-- The invariant of the matching after the first `k` summands of the first module. -/
def IsoInv (θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) (ZMod p)) (e : Fin n₁ → Matrix (Fin a) (Fin a) (ZMod p))
    (f : Fin n₂ → Matrix (Fin a) (Fin a) (ZMod p)) (k : ℕ) (st : List ℕ × FMat) : Prop :=
  st.1.length = k ∧ st.1.Nodup ∧ (∀ j ∈ st.1, j < n₂) ∧
    ∃ X : ℕ → Matrix (Fin a) (Fin a) (ZMod p), (M[a] st.2) = ∑ i ∈ Finset.range k, X i ∧
      ∀ i (hin : i < n₁) (hjn : st.1.getD i 0 < n₂), i < k →
        X i ∈ HomP θ₁ θ₂ (e ⟨i, hin⟩) (f ⟨st.1.getD i 0, hjn⟩) ∧ X i ≠ 0

open Classical in
theorem isoStep_inv (he : Idem θ₁ e) (hf : Idem θ₂ f) (α₀ : GL (Fin a) (ZMod p))
    (hα₀ : ∀ q, α₀.val * θ₁ q = θ₂ q * α₀.val)
    (hcomm : ∀ Y, (∀ r < gens₁.length, Y * (M[a] (gens₁.getD r [])) =
      (M[a] (gens₂.getD r [])) * Y) ↔ ∀ q, Y * θ₁ q = θ₂ q * Y)
    (hes : ∀ i : Fin n₁, (M[a] (es.getD i [])) = e i) (hfs : ∀ j : Fin n₂, (M[a] (fs.getD j [])) = f j)
    (hfl : fs.length = n₂) {k : ℕ} (hk : k < n₁) {st : List ℕ × FMat}
    (h : IsoInv θ₁ θ₂ e f k st) :
    IsoInv θ₁ θ₂ e f (k + 1) (isoStep p a gens₁ gens₂ es fs st k) := by
  obtain ⟨hlen, hnd, hlt, X, hsum, hX⟩ := h
  let k' : Fin n₁ := ⟨k, hk⟩
  -- a candidate exists, by counting
  have hcand : isoCands p a gens₁ gens₂ es fs st.1 k ≠ [] := by
    intro hnil
    have hC : ∀ j : Fin n₂, IsoSum θ₁ θ₂ (e k') (f j) → (j : ℕ) ∈ st.1 := by
      intro j hj
      by_contra hjn
      have hne : crossBasis p a gens₁ gens₂ (es.getD k []) (fs.getD j []) ≠ [] :=
        (crossBasis_ne_nil_iff hcomm (hes k') (hfs j)).2 hj
      have : (j : ℕ) ∈ isoCands p a gens₁ gens₂ es fs st.1 k := by
        simp only [isoCands, List.mem_filter, List.mem_range, hfl, j.2, true_and,
          Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
        refine ⟨fun x hx hxj => hjn (hxj ▸ hx), ?_⟩
        simpa using hne
      rw [hnil] at this
      exact List.not_mem_nil this
    let C := Finset.univ.filter fun j : Fin n₂ => IsoSum θ₁ θ₂ (e k') (f j)
    let D := Finset.univ.filter fun l : Fin n₁ => IsoSum θ₁ θ₁ (e k') (e l)
    let t := (Finset.range k).filter fun i => ∃ hin : i < n₁, IsoSum θ₁ θ₁ (e k') (e ⟨i, hin⟩)
    have h1 : C.card ≤ t.card := by
      refine Finset.card_le_card_of_injOn (fun j : Fin n₂ => st.1.idxOf (j : ℕ)) ?_ ?_
      · intro j hj
        have hj' : IsoSum θ₁ θ₂ (e k') (f j) := (Finset.mem_filter.1 hj).2
        have hmem := hC j hj'
        have hi : st.1.idxOf (j : ℕ) < k := hlen ▸ List.idxOf_lt_length_iff.2 hmem
        have hget : st.1.getD (st.1.idxOf (j : ℕ)) 0 = j := by
          rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hmem), List.getElem_idxOf]
        simp only [t, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
        refine ⟨hi, hi.trans hk, ?_⟩
        have hjn : st.1.getD (st.1.idxOf (j : ℕ)) 0 < n₂ := by rw [hget]; exact j.2
        obtain ⟨hXm, hX0⟩ := hX _ (hi.trans hk) hjn hi
        have hfj : f ⟨st.1.getD (st.1.idxOf (j : ℕ)) 0, hjn⟩ = f j := by
          congr 1; exact Fin.ext hget
        rw [hfj] at hXm
        exact isoSum_trans (he.simpleProj k') (he.simpleProj _) (hf.simpleProj j) hj' ⟨_, hXm, hX0⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have hm₁ := hC j₁ (Finset.mem_filter.1 hj₁).2
        exact Fin.ext ((List.idxOf_inj hm₁).1 heq)
    have h2 : t.card < D.card := by
      have hk'D : k' ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ⟨e k', ⟨by rw [he.idem, he.idem], he.comm k'⟩, he.ne_zero k'⟩⟩
      have : t.card ≤ (D.erase k').card := by
        refine Finset.card_le_card_of_injOn
          (fun i : ℕ => if hin : i < n₁ then (⟨i, hin⟩ : Fin n₁) else k') ?_ ?_
        · intro i hi
          simp only [t, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
          obtain ⟨hik, hin, hiso⟩ := hi
          simp only [hin, dite_true]
          refine Finset.mem_erase.2 ⟨fun h' => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hiso⟩⟩
          have := congrArg Fin.val h'
          simp [k'] at this
          omega
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [t, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi₁ hi₂
          simp only [hi₁.2.1, hi₂.2.1, dite_true] at heq
          exact congrArg Fin.val heq
      rw [Finset.card_erase_of_mem hk'D] at this
      have : 0 < D.card := Finset.card_pos.2 ⟨k', hk'D⟩
      omega
    have h3 : C.card = D.card := card_iso_eq he hf α₀ hα₀ k'
    omega
  obtain ⟨j₀, rest, hj₀⟩ := List.exists_cons_of_ne_nil hcand
  have hj₀mem : j₀ ∈ isoCands p a gens₁ gens₂ es fs st.1 k := by rw [hj₀]; simp
  simp only [isoCands, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, beq_iff_eq] at hj₀mem
  obtain ⟨hj₀lt, hj₀new, hj₀ne⟩ := hj₀mem
  rw [hfl] at hj₀lt
  have hKne : crossBasis p a gens₁ gens₂ (es.getD k []) (fs.getD j₀ []) ≠ [] := by
    simpa using hj₀ne
  obtain ⟨hXm, hX0⟩ := crossBasis_head hcomm (hes k') (hfs ⟨j₀, hj₀lt⟩) hKne
  have hstep : isoStep p a gens₁ gens₂ es fs st k = (st.1 ++ [j₀], matAddF p a st.2
      (vecToMat a ((crossBasis p a gens₁ gens₂ (es.getD k []) (fs.getD j₀ [])).headD []))) := by
    simp only [isoStep, hj₀, List.isEmpty_cons, List.headD_cons, Bool.false_eq_true, ite_false]
  rw [hstep]
  set Xk := M[a] (vecToMat a ((crossBasis p a gens₁ gens₂ (es.getD k []) (fs.getD j₀ [])).headD []))
  have hnotin : j₀ ∉ st.1 := fun h' => hj₀new j₀ h' rfl
  refine ⟨by simp [hlen], List.nodup_append.2 ⟨hnd, by simp, fun x hx y hy => ?_⟩, fun j hj => ?_,
    Function.update X k Xk, ?_, fun i hin hjn hik => ?_⟩
  · simp only [List.mem_singleton] at hy
    exact fun hxy => hnotin (hy ▸ hxy ▸ hx)
  · rcases List.mem_append.1 hj with hj | hj
    · exact hlt j hj
    · rw [List.mem_singleton.1 hj]; exact hj₀lt
  · rw [matAddF_dec, hsum, Finset.sum_range_succ, Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.1 hi))]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hik with hik | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hik)]
      have hg : (st.1 ++ [j₀]).getD i 0 = st.1.getD i 0 := List.getD_append _ _ _ _ (hlen ▸ hik)
      have hjn' : st.1.getD i 0 < n₂ := hg ▸ hjn
      have := hX i hin hjn' hik
      have hff : f ⟨(st.1 ++ [j₀]).getD i 0, hjn⟩ = f ⟨st.1.getD i 0, hjn'⟩ := by
        congr 1; exact Fin.ext hg
      rw [hff]
      exact this
    · rw [Function.update_self]
      have hg : (st.1 ++ [j₀]).getD i 0 = j₀ := by
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]; rfl
      have hff : f ⟨(st.1 ++ [j₀]).getD i 0, hjn⟩ = f ⟨j₀, hj₀lt⟩ := by
        congr 1; exact Fin.ext hg
      rw [hff]
      exact ⟨hXm, hX0⟩

/-- **Correctness of the matching**: for decompositions of isomorphic modules, the matched sum is
an isomorphism. -/
theorem isoOf_spec (he : Idem θ₁ e) (hf : Idem θ₂ f) (α₀ : GL (Fin a) (ZMod p))
    (hα₀ : ∀ q, α₀.val * θ₁ q = θ₂ q * α₀.val)
    (hcomm : ∀ Y, (∀ r < gens₁.length, Y * (M[a] (gens₁.getD r [])) =
      (M[a] (gens₂.getD r [])) * Y) ↔ ∀ q, Y * θ₁ q = θ₂ q * Y)
    (hes : ∀ i : Fin n₁, (M[a] (es.getD i [])) = e i) (hesl : es.length = n₁)
    (hfs : ∀ j : Fin n₂, (M[a] (fs.getD j [])) = f j) (hfl : fs.length = n₂) :
    IsUnit (M[a] (isoOf p a gens₁ gens₂ es fs)) ∧
      ∀ q, (M[a] (isoOf p a gens₁ gens₂ es fs)) * θ₁ q = θ₂ q * (M[a] (isoOf p a gens₁ gens₂ es fs)) := by
  have hinv : ∀ k ≤ n₁, IsoInv θ₁ θ₂ e f k
      ((List.range k).foldl (isoStep p a gens₁ gens₂ es fs) ([], zeroMatL a)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨rfl, List.nodup_nil, by simp, fun _ => 0, by simp [zeroMatL_dec], ?_⟩
      intro i _ _ h
      exact absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact isoStep_inv he hf α₀ hα₀ hcomm hes hfs hfl (by omega) (ih (by omega))
  unfold isoOf
  rw [hesl]
  obtain ⟨hlen, hnd, hlt, X, hsum, hX⟩ := hinv n₁ le_rfl
  set st := (List.range n₁).foldl (isoStep p a gens₁ gens₂ es fs) ([], zeroMatL a)
  have hmem : ∀ i : Fin n₁, st.1.getD i 0 ∈ st.1 := fun i => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact i.2)]
    exact List.getElem_mem _
  let π : Fin n₁ → Fin n₂ := fun i => ⟨st.1.getD i 0, hlt _ (hmem i)⟩
  have hπ : Function.Injective π := by
    intro i₁ i₂ h
    have h' : st.1.getD i₁ 0 = st.1.getD i₂ 0 := congrArg Fin.val h
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact i₁.2),
      List.getD_eq_getElem _ _ (by rw [hlen]; exact i₂.2)] at h'
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h')
  have hsum' : (M[a] st.2) = ∑ i : Fin n₁, X i := by
    rw [hsum, Finset.sum_range]
  rw [hsum']
  exact iso_of_matching he hf π hπ (fun i => X i) (fun i => (hX i i.2 (π i).2 i.2).1)
    (fun i => (hX i i.2 (π i).2 i.2).2)

/-- **Correctness of the isomorphism** (`group:matching-sums-simple-modules`). -/
theorem isoAlg_spec {A : ActedTable} {hQ : IsGroupTable A.Q} [Fact A.p.Prime]
    (hgens : A.QGensOK hQ) {a budget : ℕ} (hb : A.p ^ a ≤ budget) {gens₁ gens₂ : List FMat}
    (hlen₁ : gens₁.length = A.qgens.length) (hlen₂ : gens₂.length = A.qgens.length)
    {θ₁ θ₂ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)}
    (hθ₁ : A.QHomOK hQ (gens₁.map (decMat (decFp A.p) a a)) θ₁)
    (hθ₂ : A.QHomOK hQ (gens₂.map (decMat (decFp A.p) a a)) θ₂)
    (hss₁ : letI := hQ.group; socle θ₁ = ⊤) (hss₂ : letI := hQ.group; socle θ₂ = ⊤)
    (α₀ : GL (Fin a) (ZMod A.p)) (hα₀ : letI := hQ.group; ∀ q, α₀.val * θ₁ q = θ₂ q * α₀.val) :
    IsUnit (decMat (decFp A.p) a a (isoAlg A.p a budget gens₁ gens₂)) ∧
      letI := hQ.group; ∀ q, decMat (decFp A.p) a a (isoAlg A.p a budget gens₁ gens₂) * θ₁ q =
        θ₂ q * decMat (decFp A.p) a a (isoAlg A.p a budget gens₁ gens₂) := by
  let := hQ.group
  have hcomm := intertwine_gens_iff hgens hlen₁ hlen₂ hθ₁ hθ₂
  have key : ∀ (gens : List FMat), gens.length = A.qgens.length →
      ∀ θ : TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p),
      A.QHomOK hQ (gens.map (decMat (decFp A.p) a a)) θ → socle θ = ⊤ →
      ∃ n, ∃ e : Fin n → Matrix (Fin a) (Fin a) (ZMod A.p), Idem θ e ∧
        (projsL A.p a (decomp A.p a budget gens)).length = n ∧
        ∀ i : Fin n, decMat (decFp A.p) a a ((projsL A.p a (decomp A.p a budget gens)).getD i []) =
          e i := by
    intro gens hlen θ hθ hss
    have hinv := ginv_iff_invariant hgens hlen hθ
    obtain ⟨hD, hlenB, -⟩ := decomp_spec hb θ gens hinv hss
    set st := decomp A.p a budget gens with hst
    have hDD : DecompData a θ st.1 st.2.1 st.2.2 :=
      ⟨hlenB, hD.len.trans hlenB, hD.li, hD.lab, hD.simple⟩
    have hP := hDD.isUnit
    refine ⟨st.2.2, projs (a := a) st.1 st.2.1 st.2.2, idem_of_decomp hDD, by simp [projsL],
      fun i => ?_⟩
    rw [projsL, getD_map_range _ _ _ i.2, projL_dec _ _ _ hP]
  obtain ⟨n₁, e, he, hel, hes⟩ := key gens₁ hlen₁ θ₁ hθ₁ hss₁
  obtain ⟨n₂, f, hf, hfl, hfs⟩ := key gens₂ hlen₂ θ₂ hθ₂ hss₂
  exact isoOf_spec he hf α₀ hα₀ hcomm hes hel hfs hfl

end Correct

/-! ### Polynomial time -/

section PolyTime

theorem commRow2_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × FMat × FMat) × ℕ × ℕ => commRow2 x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encFMat encFMat)))
      (encPair encUnary encUnary)) encFVec := by
  unfold commRow2
  polytime

@[fun_prop]
theorem commRow2_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p a k l : γ → ℕ} {T₁ T₂ : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hT₁ : ComputableInPolyTime T₁ enc encFMat) (hT₂ : ComputableInPolyTime T₂ enc encFMat)
    (hk : ComputableInPolyTime k enc encUnary) (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun x => commRow2 (p x) (a x) (T₁ x) (T₂ x) (k x) (l x)) enc encFVec :=
  commRow2_polyTime.comp (g := fun x => ((p x, a x, T₁ x, T₂ x), k x, l x))
    ((hp.prod (ha.prod (hT₁.prod hT₂))).prod (hk.prod hl))

/-- The encoding of the parameters `(p, a, gens₁, gens₂, E, F)`. -/
abbrev encCP : ℕ × ℕ × List FMat × List FMat × FMat × FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList encFMat) (encPair (encList encFMat)
    (encPair encFMat encFMat))))

theorem crossPairs_polyTime : ComputableInPolyTime (fun x : List FMat × List FMat =>
    crossPairs x.1 x.2) (encPair (encList encFMat) (encList encFMat))
    (encList (encPair encFMat encFMat)) := by
  unfold crossPairs
  have hf : ComputableInPolyTime (fun q : (List FMat × List FMat) × ℕ =>
      (q.1.1.getD q.2 [], q.1.2.getD q.2 []))
      (encPair (encPair (encList encFMat) (encList encFMat)) encUnary)
      (encPair encFMat encFMat) :=
    (ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) []).prod
      (ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) [])
  exact ComputableInPolyTime.mapWith (encA := encUnary) (encB := encPair encFMat encFMat)
    (f := fun q : (List FMat × List FMat) × ℕ => (q.1.1.getD q.2 [], q.1.2.getD q.2 []))
    (par := fun x : List FMat × List FMat => x)
    (list := fun x : List FMat × List FMat => List.range x.1.length) hf
    (by polytime) (by polytime)

theorem crossRows_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × List FMat × FMat × FMat =>
      crossRows x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encCP (encList encFVec) := by
  have hP : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × List FMat × FMat × FMat =>
      crossPairs x.2.2.1 x.2.2.2.1) encCP (encList (encPair encFMat encFMat)) :=
    crossPairs_polyTime.comp (g := fun x : ℕ × ℕ × List FMat × List FMat × FMat × FMat =>
      (x.2.2.1, x.2.2.2.1)) (by polytime)
  have hA := ComputableInPolyTime.flatMapWith (encP := encPair encUnary encUnary)
    (encA := encPair encFMat encFMat) (encB := encFVec)
    (f := fun q : (ℕ × ℕ) × (FMat × FMat) => (List.range q.1.2).flatMap fun k =>
      (List.range q.1.2).map fun l => commRow2 q.1.1 q.1.2 q.2.1 q.2.2 k l)
    (par := fun x : ℕ × ℕ × List FMat × List FMat × FMat × FMat => (x.1, x.2.1))
    (list := fun x : ℕ × ℕ × List FMat × List FMat × FMat × FMat => crossPairs x.2.2.1 x.2.2.2.1)
    (by polytime) (by polytime) hP
  have hB : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × List FMat × FMat × FMat =>
      (List.range x.2.1).flatMap fun k => (List.range x.2.1).map fun l =>
        projRow x.1 x.2.1 x.2.2.2.2.2 x.2.2.2.2.1 k l) encCP (encList encFVec) := by
    polytime
  unfold crossRows
  exact (ComputableInPolyTime.listAppend encFVec).comp (hA.prod hB)

theorem crossBasis_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × List FMat × FMat × FMat =>
      crossBasis x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encCP (encList encFVec) := by
  have := crossRows_polyTime
  have := FpLA.kernel_polyTime
  unfold crossBasis
  polytime

@[fun_prop]
theorem crossBasis_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p a : γ → ℕ}
    {g₁ g₂ : γ → List FMat} {E F : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hg₁ : ComputableInPolyTime g₁ enc (encList encFMat))
    (hg₂ : ComputableInPolyTime g₂ enc (encList encFMat))
    (hE : ComputableInPolyTime E enc encFMat) (hF : ComputableInPolyTime F enc encFMat) :
    ComputableInPolyTime (fun x => crossBasis (p x) (a x) (g₁ x) (g₂ x) (E x) (F x)) enc
      (encList encFVec) :=
  crossBasis_polyTime.comp (g := fun x => (p x, a x, g₁ x, g₂ x, E x, F x))
    (hp.prod (ha.prod (hg₁.prod (hg₂.prod (hE.prod hF)))))

/-- The encoding of the parameters `(p, a, gens₁, gens₂, es, fs)`. -/
abbrev encIP : ℕ × ℕ × List FMat × List FMat × List FMat × List FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList encFMat) (encPair (encList encFMat)
    (encPair (encList encFMat) (encList encFMat)))))

/-- The parameters of the candidate test. -/
abbrev encTP : (ℕ × ℕ × List FMat × List FMat × FMat × List FMat) × List ℕ ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary (encPair (encList encFMat) (encPair (encList encFMat)
    (encPair encFMat (encList encFMat)))))) (encList encUnary)

theorem isoCands_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FMat × List FMat × List FMat × List FMat) × List ℕ × ℕ =>
      isoCands x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2.1 x.2.2)
    (encPair encIP (encPair (encList encUnary) encUnary)) (encList encUnary) := by
  unfold isoCands
  have htest : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × List FMat × List FMat × FMat × List FMat) × List ℕ) × ℕ =>
        !(q.1.2.any (· == q.2)) && !(crossBasis q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1
          q.1.1.2.2.2.2.1 (q.1.1.2.2.2.2.2.getD q.2 [])).isEmpty)
      (encPair encTP encUnary) encBool := by
    polytime
  exact ComputableInPolyTime.filterWith (encP := encTP) (encA := encUnary) (test :=
      fun q : ((ℕ × ℕ × List FMat × List FMat × FMat × List FMat) × List ℕ) × ℕ =>
        !(q.1.2.any (· == q.2)) && !(crossBasis q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1
          q.1.1.2.2.2.2.1 (q.1.1.2.2.2.2.2.getD q.2 [])).isEmpty)
    (par := fun x : (ℕ × ℕ × List FMat × List FMat × List FMat × List FMat) × List ℕ × ℕ =>
      ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1.getD x.2.2 [], x.1.2.2.2.2.2), x.2.1))
    (list := fun x => List.range x.1.2.2.2.2.2.length) htest (by polytime) (by polytime)

@[fun_prop]
theorem isoCands_polyTime' {γ : Type} {enc : γ ↪ List Bool}
    {P : γ → ℕ × ℕ × List FMat × List FMat × List FMat × List FMat} {u : γ → List ℕ} {i : γ → ℕ}
    (hP : ComputableInPolyTime P enc encIP) (hu : ComputableInPolyTime u enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => isoCands (P x).1 (P x).2.1 (P x).2.2.1 (P x).2.2.2.1
      (P x).2.2.2.2.1 (P x).2.2.2.2.2 (u x) (i x)) enc (encList encUnary) :=
  isoCands_polyTime.comp (g := fun x => (P x, u x, i x)) (hP.prod (hu.prod hi))

theorem isoStep_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × ℕ × List FMat × List FMat × List FMat × List FMat) × (List ℕ × FMat)) × ℕ =>
      isoStep q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2.1 q.1.1.2.2.2.2.2 q.1.2 q.2)
    (encPair (encPair encIP (encPair (encList encUnary) encFMat)) encUnary)
    (encPair (encList encUnary) encFMat) := by
  unfold isoStep
  polytime

theorem length_matAddF_le (p a : ℕ) (A B : FMat) :
    (encFMat (matAddF p a A B)).length ≤ cleanMatSize p a := by
  unfold cleanMatSize encFMat
  refine (length_encList_le _ _ (b := a * (2 * (2 * p + 1) + 1)) fun row hrow => ?_).trans
    (by simp [matAddF])
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hrow
  refine (length_encList_le _ _ (b := 2 * p + 1) fun e he => ?_).trans (by simp)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  simp only [encFElt, encList_cons, encList_nil, List.length_append, length_frame, encUnary_apply,
    List.length_replicate, List.length_nil]
  have := Nat.mod_lt (FpLA.entry p A i j + FpLA.entry p B i j) (by omega : 0 < max p 1)
  omega

theorem length_zeroMatL_le (p a : ℕ) : (encFMat (zeroMatL a)).length ≤ cleanMatSize p a := by
  unfold cleanMatSize encFMat
  refine (length_encList_le _ _ (b := a * (2 * (2 * p + 1) + 1)) fun row hrow => ?_).trans
    (by simp [zeroMatL])
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hrow
  refine (length_encList_le _ _ (b := 2 * p + 1) fun e he => ?_).trans (by simp)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  simp only [encFElt, encList_cons, encList_nil, List.length_append, length_frame, encUnary_apply,
    List.length_replicate, List.length_nil]
  omega

/-- The reachable states of the matching after `k` steps. -/
def IsoBound (p a k nf : ℕ) (st : List ℕ × FMat) : Prop :=
  st.1.length ≤ k ∧ (∀ j ∈ st.1, j < nf) ∧ (encFMat st.2).length ≤ cleanMatSize p a

theorem isoStep_bound {p a k : ℕ} {gens₁ gens₂ es fs : List FMat} {st : List ℕ × FMat}
    (h : IsoBound p a k fs.length st) (i : ℕ) :
    IsoBound p a (k + 1) fs.length (isoStep p a gens₁ gens₂ es fs st i) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold isoStep
  split
  · exact ⟨by omega, h2, h3⟩
  · rename_i hne
    refine ⟨by simp; omega, fun j hj => ?_, length_matAddF_le _ _ _ _⟩
    rcases List.mem_append.1 hj with hj | hj
    · exact h2 j hj
    · rw [List.mem_singleton.1 hj]
      obtain ⟨c, rest, hc⟩ := List.exists_cons_of_ne_nil (by simpa using hne)
      have hmem : c ∈ isoCands p a gens₁ gens₂ es fs st.1 i := by rw [hc]; simp
      rw [hc, List.headD_cons]
      simp only [isoCands, List.mem_filter, List.mem_range] at hmem
      exact hmem.1

theorem isoOf_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FMat × List FMat × List FMat × List FMat =>
      isoOf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encIP encFMat := by
  have hz : ComputableInPolyTime (fun x : ℕ × ℕ × List FMat × List FMat × List FMat × List FMat =>
      (([] : List ℕ), zeroMatL x.2.1)) encIP (encPair (encList encUnary) encFMat) := by
    unfold zeroMatL
    polytime
  unfold isoOf
  have hfold := (ComputableInPolyTime.foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (encB := encPair (encList encUnary) encFMat)
    (par := fun x : ℕ × ℕ × List FMat × List FMat × List FMat × List FMat => x)
    (list := fun x => List.range x.2.2.2.2.1.length) (init := fun x => (([] : List ℕ), zeroMatL x.2.1))
    (step := fun q st i => isoStep q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 st i)
    (by polytime) (by polytime) hz isoStep_polyTime
    (fun x consumed st => IsoBound x.1 x.2.1 consumed.length x.2.2.2.2.2.length st)
    (fun x => ⟨by simp, by simp, length_zeroMatL_le _ _⟩)
    (fun x consumed st v _ h => by simpa using isoStep_bound h v)
    (size := fun x => 2 * (x.2.2.2.2.1.length * (2 * x.2.2.2.2.2.length + 1)) + 1 +
      cleanMatSize x.1 x.2.1) ?_ ?_).1
  · exact (ComputableInPolyTime.snd _ _).comp hfold
  · let N := fun x : ℕ × ℕ × List FMat × List FMat × List FMat × List FMat => (encIP x).length
    have hp : PolyBounded N fun x => x.1 := PolyBounded.mono PolyBounded.self fun x => by
      simp only [N, encIP, length_encPair, encUnary_apply, List.length_replicate]; omega
    have ha : PolyBounded N fun x => x.2.1 := PolyBounded.mono PolyBounded.self fun x => by
      simp only [N, encIP, length_encPair, encUnary_apply, List.length_replicate]; omega
    have he : PolyBounded N fun x => x.2.2.2.2.1.length := PolyBounded.mono PolyBounded.self
      fun x => by
        have := length_le_length_encList (enc := encFMat) x.2.2.2.2.1
        simp only [N, encIP, length_encPair]; omega
    have hf : PolyBounded N fun x => x.2.2.2.2.2.length := PolyBounded.mono PolyBounded.self
      fun x => by
        have := length_le_length_encList (enc := encFMat) x.2.2.2.2.2
        simp only [N, encIP, length_encPair]; omega
    unfold cleanMatSize
    exact (((PolyBounded.const 2).mul (he.mul (((PolyBounded.const 2).mul hf).add
      (PolyBounded.const 1)))).add (PolyBounded.const 1)).add (ha.mul (((PolyBounded.const 2).mul
      (ha.mul (((PolyBounded.const 2).mul (((PolyBounded.const 2).mul hp).add
        (PolyBounded.const 1))).add (PolyBounded.const 1)))).add (PolyBounded.const 1)))
  · intro x consumed st hpre ⟨h1, h2, h3⟩
    have hk : consumed.length ≤ x.2.2.2.2.1.length := by
      simpa using hpre.length_le
    have e1 := (length_encList_le encUnary st.1 (b := x.2.2.2.2.2.length) fun l hl => by
      simpa using (h2 l hl).le)
    have e2 : st.1.length * (2 * x.2.2.2.2.2.length + 1) ≤
        x.2.2.2.2.1.length * (2 * x.2.2.2.2.2.length + 1) := Nat.mul_le_mul_right _ (h1.trans hk)
    simp only [length_encPair]
    omega

theorem isoAlg_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × List FMat × List FMat => isoAlg x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair (encList encFMat)
      (encList encFMat))) encFMat := by
  let E := encPair (encPair encUnary (encPair encUnary encUnary)) (encPair (encList encFMat)
    (encList encFMat))
  have hd : ∀ sel : (ℕ × ℕ × ℕ) × List FMat × List FMat → List FMat,
      ComputableInPolyTime sel E (encList encFMat) →
      ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List FMat × List FMat =>
        projsL x.1.1 x.1.2.1 (decomp x.1.1 x.1.2.1 x.1.2.2 (sel x))) E (encList encFMat) := by
    intro sel hsel
    have h1 : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List FMat × List FMat =>
        decomp x.1.1 x.1.2.1 x.1.2.2 (sel x)) E encDState :=
      decomp_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ) × List FMat × List FMat => (x.1, sel x))
        ((ComputableInPolyTime.fst _ _).prod hsel)
    exact projsL_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ) × List FMat × List FMat =>
      (x.1.1, x.1.2.1, decomp x.1.1 x.1.2.1 x.1.2.2 (sel x))) (by polytime)
  have h₁ := hd (fun x => x.2.1) (by polytime)
  have h₂ := hd (fun x => x.2.2) (by polytime)
  unfold isoAlg
  exact isoOf_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ) × List FMat × List FMat =>
    (x.1.1, x.1.2.1, x.2.1, x.2.2, projsL x.1.1 x.1.2.1 (decomp x.1.1 x.1.2.1 x.1.2.2 x.2.1),
      projsL x.1.1 x.1.2.1 (decomp x.1.1 x.1.2.1 x.1.2.2 x.2.2))) (by polytime)

end PolyTime

end GroupIso.GroupIsoSec.ModAlg
