import GroupIso.GroupIsoSec.ModuleTransport.SocleLists

/-!
# Finding the socle: correctness

`group:finding-the-socle`, `group:matching-socle-its-quotient`. The socle algorithm of `SocleAlg.lean` meets `SocleSpec`:

* `cyc_spec`: `cyc v` spans the cyclic submodule `L_v`, the least subspace containing `v` that is
  invariant under the generator matrices. The closure `span{v} ⊆ W₁ ⊆ W₂ ⊆ …` stabilizes within
  `a` steps, since its dimension grows at each step until it does.
* `ginv_iff_invariant`: invariance under the generator matrices is invariance under `θ(Q)`.
* `simpleVecs_span`: the vectors passing the test span the socle (`group:finding-the-socle`): a nonzero
  `v` passes exactly when `L_v` is simple, and every vector of a simple submodule passes.
* `socOf_spec`: echelon insertion of these vectors and then of the unit vectors gives an
  invertible matrix whose first `s` columns span the socle, and solving gives the action on the
  quotient.
* `socle_step`: the operation of the recursion.
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Module Turing.MultiTapeTM GroupIso.CayleyTable

variable {p : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v

/-- `W` is invariant under the listed matrices. -/
def GInv (a : ℕ) (gens : List FMat) (W : Submodule (ZMod p) (Fin a → ZMod p)) : Prop :=
  ∀ A ∈ gens, ∀ w ∈ W, decMat (decFp p) a a A *ᵥ w ∈ W

/-- The `k`-th closure state. -/
def cycIter (p a : ℕ) (gens : List FMat) (v : FVec) (k : ℕ) : List FVec :=
  (List.range k).foldl (fun B _ => cycStep p a gens B) (cleanVecs p a a (FpLA.spanBasis p a [v]))

theorem cycIter_succ (a : ℕ) (gens : List FMat) (v : FVec) (k : ℕ) :
    cycIter p a gens v (k + 1) = cycStep p a gens (cycIter p a gens v k) := by
  simp [cycIter, List.range_succ, List.foldl_append]

/-- In a finite group, a subset closed under products is closed under inverses. -/
theorem stab_inv {G : Type*} [Group G] [Finite G] {a : ℕ}
    (θ : G →* Matrix (Fin a) (Fin a) (ZMod p)) (W : Submodule (ZMod p) (Fin a → ZMod p))
    (q : G) (hq : ∀ w ∈ W, θ q *ᵥ w ∈ W) : ∀ w ∈ W, θ q⁻¹ *ᵥ w ∈ W := by
  have hpow : ∀ n : ℕ, ∀ w ∈ W, θ (q ^ n) *ᵥ w ∈ W := by
    intro n
    induction n with
    | zero => intro w hw; simpa using hw
    | succ n ih =>
      intro w hw
      rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec]
      exact ih _ (hq w hw)
  have hord : 0 < orderOf q := (isOfFinOrder_of_finite q).orderOf_pos
  have hinv : q⁻¹ = q ^ (orderOf q - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
  rw [hinv]
  exact hpow _

/-- **Invariance under the generators** is invariance under `θ(Q)`. -/
theorem ginv_iff_invariant {A : ActedTable} {hQ : IsGroupTable A.Q} (hgens : A.QGensOK hQ)
    {a : ℕ} {gens : List FMat} (hlen : gens.length = A.qgens.length)
    {θ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)}
    (hθ : A.QHomOK hQ (gens.map (decMat (decFp A.p) a a)) θ)
    (W : Submodule (ZMod A.p) (Fin a → ZMod A.p)) :
    GInv (p := A.p) a gens W ↔ (letI := hQ.group; Invariant θ W) := by
  let := hQ.group
  constructor
  · intro hW
    let S : Subgroup (TableGroup A.Q) :=
      { carrier := {q | ∀ w ∈ W, θ q *ᵥ w ∈ W}
        one_mem' := fun w hw => by simpa using hw
        mul_mem' := fun {q r} hq hr w hw => by
          rw [map_mul, ← Matrix.mulVec_mulVec]; exact hq _ (hr w hw)
        inv_mem' := fun {q} hq => stab_inv θ W q hq }
    have hle : Subgroup.closure {x : TableGroup A.Q | x.1 ∈ A.qgens} ≤ S := by
      rw [Subgroup.closure_le]
      intro x hx
      obtain ⟨r, hr, hrx⟩ := List.getElem_of_mem (show x.1 ∈ A.qgens from hx)
      have hxr : x = ⟨A.qgens[r], hgens.1 _ (List.getElem_mem hr)⟩ := Fin.ext hrx.symm
      intro w hw
      rw [hxr, hθ r hr, List.getD_eq_getElem _ _ (by simp [hlen, hr]), List.getElem_map]
      exact hW _ (List.getElem_mem _) w hw
    intro q
    rw [hgens.2] at hle
    exact hle (Subgroup.mem_top q)
  · intro hW B hB w hw
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hB
    have hr' : r < A.qgens.length := hlen ▸ hr
    have h := hθ r hr' (hgens.1 _ (List.getElem_mem hr'))
    rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map] at h
    rw [← h]
    exact hW _ w hw

variable [Fact p.Prime]

/-! ### Spans of listed vectors -/

theorem mem_spanVecs_of_mem {n : ℕ} {l : List FVec} {v : FVec} (hv : v ∈ l) :
    (V[n] v) ∈ spanVecs (decFp p) n l :=
  Submodule.subset_span ⟨v, hv, rfl⟩

theorem spanVecs_le_iff {n : ℕ} {l : List FVec} {W : Submodule (ZMod p) (Fin n → ZMod p)} :
    spanVecs (decFp p) n l ≤ W ↔ ∀ v ∈ l, (V[n] v) ∈ W := by
  rw [spanVecs, Submodule.span_le]
  constructor
  · intro h v hv
    exact h ⟨v, hv, rfl⟩
  · rintro h _ ⟨v, hv, rfl⟩
    exact h v hv

theorem spanVecs_nil (n : ℕ) : spanVecs (decFp p) n [] = ⊥ :=
  le_bot_iff.1 (spanVecs_le_iff.2 fun _ hv => absurd hv (List.not_mem_nil))

theorem spanVecs_mono {n : ℕ} {l l' : List FVec} (h : ∀ v ∈ l, v ∈ l') :
    spanVecs (decFp p) n l ≤ spanVecs (decFp p) n l' :=
  spanVecs_le_iff.2 fun v hv => mem_spanVecs_of_mem (h v hv)

theorem memSpan_nil_iff (n : ℕ) (w : FVec) : FpLA.memSpan p n [] w = true ↔ (V[n] w) = 0 := by
  rw [FpLA.memSpan_iff, spanVecs_nil, Submodule.mem_bot]

/-- Spans of lists as spans of their indexed families. -/
theorem spanVecs_eq_span_range (n : ℕ) (l : List FVec) :
    spanVecs (decFp p) n l = Submodule.span (ZMod p) (Set.range fun i : Fin l.length => V[n] l[i]) := by
  rw [spanVecs]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, List.getElem_mem _, rfl⟩

/-! ### Invariance under the generator matrices -/

theorem ginv_top (a : ℕ) (gens : List FMat) : GInv a gens (⊤ : Submodule (ZMod p) _) :=
  fun _ _ _ _ => Submodule.mem_top

/-- One closure step. -/
theorem cycStep_spec (a : ℕ) (gens : List FMat) (B : List FVec) :
    spanVecs (decFp p) a B ≤ spanVecs (decFp p) a (cycStep p a gens B) ∧
      (∀ A ∈ gens, ∀ w ∈ spanVecs (decFp p) a B,
        decMat (decFp p) a a A *ᵥ w ∈ spanVecs (decFp p) a (cycStep p a gens B)) ∧
      ∀ W, GInv a gens W → spanVecs (decFp p) a B ≤ W →
        spanVecs (decFp p) a (cycStep p a gens B) ≤ W := by
  have heq : spanVecs (decFp p) a (cycStep p a gens B) =
      spanVecs (decFp p) a (B ++ gens.flatMap fun A => B.map (mulVecF p a A)) := by
    rw [cycStep, cleanVecs_spanBasis, FpLA.spanBasis_span]
  rw [heq]
  refine ⟨spanVecs_mono fun v hv => List.mem_append_left _ hv, fun A hA w hw => ?_, fun W hW hB => ?_⟩
  · have hle : spanVecs (decFp p) a B ≤ (spanVecs (decFp p) a
        (B ++ gens.flatMap fun A => B.map (mulVecF p a A))).comap
          (Matrix.toLin' (decMat (decFp p) a a A)) := by
      refine spanVecs_le_iff.2 fun v hv => ?_
      rw [Submodule.mem_comap, Matrix.toLin'_apply, ← mulVecF_dec]
      exact mem_spanVecs_of_mem (List.mem_append_right _
        (List.mem_flatMap.2 ⟨A, hA, List.mem_map.2 ⟨v, hv, rfl⟩⟩))
    exact hle hw
  · refine spanVecs_le_iff.2 fun v hv => ?_
    rcases List.mem_append.1 hv with hv | hv
    · exact hB (mem_spanVecs_of_mem hv)
    · obtain ⟨A, hA, hv⟩ := List.mem_flatMap.1 hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      rw [mulVecF_dec]
      exact hW A hA _ (hB (mem_spanVecs_of_mem hu))

theorem cycIter_zero_span (a : ℕ) (gens : List FMat) (v : FVec) :
    spanVecs (decFp p) a (cycIter p a gens v 0) = Submodule.span (ZMod p) {V[a] v} := by
  simp only [cycIter, List.range_zero, List.foldl_nil]
  rw [cleanVecs_spanBasis, FpLA.spanBasis_span, spanVecs]
  congr 1
  ext w
  simp [eq_comm]

/-- **The cyclic submodule** (`group:finding-the-socle`): `cyc v` spans the least subspace that contains `v`
and is invariant under the generator matrices. -/
theorem cyc_spec (a : ℕ) (gens : List FMat) (v : FVec) :
    GInv a gens (spanVecs (decFp p) a (cyc p a gens v)) ∧
      (V[a] v) ∈ spanVecs (decFp p) a (cyc p a gens v) ∧
      ∀ L, GInv a gens L → (V[a] v) ∈ L → spanVecs (decFp p) a (cyc p a gens v) ≤ L := by
  let W : ℕ → Submodule (ZMod p) (Fin a → ZMod p) :=
    fun k => spanVecs (decFp p) a (cycIter p a gens v k)
  have hW : ∀ k, W (k + 1) = spanVecs (decFp p) a (cycStep p a gens (cycIter p a gens v k)) :=
    fun k => by simp only [W, cycIter_succ]
  have hmem : ∀ k, (V[a] v) ∈ W k := by
    intro k
    induction k with
    | zero => simp only [W, cycIter_zero_span]; exact Submodule.mem_span_singleton_self _
    | succ k ih => rw [hW]; exact (cycStep_spec a gens _).1 ih
  have hmin : ∀ k L, GInv a gens L → (V[a] v) ∈ L → W k ≤ L := by
    intro k L hL hv
    induction k with
    | zero =>
      simp only [W, cycIter_zero_span]
      exact (Submodule.span_singleton_le_iff_mem _ _).2 hv
    | succ k ih => rw [hW]; exact (cycStep_spec a gens _).2.2 L hL ih
  have hstab : ∀ k, GInv a gens (W k) ∨ k ≤ finrank (ZMod p) (W k) := by
    intro k
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := cycStep_spec (p := p) a gens (cycIter p a gens v k)
      rw [hW]
      by_cases hg : GInv a gens (spanVecs (decFp p) a (cycStep p a gens (cycIter p a gens v k)))
      · exact Or.inl hg
      · right
        rcases ih with ih | ih
        · exact absurd (le_antisymm (h3 _ ih le_rfl) h1 ▸ ih) hg
        · have ih' : k ≤ finrank (ZMod p) (spanVecs (decFp p) a (cycIter p a gens v k)) := ih
          have hne : spanVecs (decFp p) a (cycIter p a gens v k) ≠
              spanVecs (decFp p) a (cycStep p a gens (cycIter p a gens v k)) := by
            intro he
            exact hg fun A hA w hw => h2 A hA w (by rw [he]; exact hw)
          have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h1 hne)
          omega
  have hcyc : cyc p a gens v = cycIter p a gens v a := rfl
  have hga : GInv a gens (W a) := by
    rcases hstab a with h | h
    · exact h
    · have htop : W a = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (by simpa using h))
      rw [htop]; exact ginv_top a gens
  rw [hcyc]
  exact ⟨hga, hmem a, hmin a⟩


/-! ### The minimality test -/

theorem isSimpleVec_iff (a : ℕ) (cs : List (FVec × List FVec)) (c : FVec × List FVec) :
    isSimpleVec p a cs c = true ↔ ∀ d ∈ cs, (V[a] d.1) ∈ spanVecs (decFp p) a c.2 →
      (V[a] d.1) = 0 ∨ (V[a] c.1) ∈ spanVecs (decFp p) a d.2 := by
  unfold isSimpleVec
  rw [List.all_eq_true]
  refine forall₂_congr fun d _ => ?_
  rw [← FpLA.memSpan_iff, ← FpLA.memSpan_iff, ← memSpan_nil_iff]
  cases FpLA.memSpan p a c.2 d.1 <;> cases FpLA.memSpan p a [] d.1 <;>
    cases FpLA.memSpan p a d.2 c.1 <;> simp

theorem mem_simpleVecs_iff (a budget : ℕ) (gens : List FMat) (v : FVec) :
    v ∈ simpleVecs p a budget gens ↔ v ∈ allVecs p a budget ∧
      ∀ w ∈ allVecs p a budget, (V[a] w) ∈ spanVecs (decFp p) a (cyc p a gens v) →
        (V[a] w) = 0 ∨ (V[a] v) ∈ spanVecs (decFp p) a (cyc p a gens w) := by
  unfold simpleVecs simpleOf
  simp only [List.mem_map, List.mem_filter, Prod.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨L, ⟨w, hw, hwL⟩, ht⟩
    simp only [Prod.mk.injEq] at hwL
    obtain ⟨rfl, rfl⟩ := hwL
    refine ⟨hw, fun w' hw' hm => ?_⟩
    exact (isSimpleVec_iff a _ _).1 ht (w', cyc p a gens w') (List.mem_map.2 ⟨w', hw', rfl⟩) hm
  · rintro ⟨hv, ht⟩
    refine ⟨cyc p a gens v, ⟨v, hv, rfl⟩, (isSimpleVec_iff a _ _).2 fun d hd hm => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd
    exact ht w hw hm

/-- **The socle is spanned by the vectors passing the test** (`group:finding-the-socle`): a nonzero `v`
passes exactly when `L_v` is simple, and every vector of a simple submodule passes. -/
theorem simpleVecs_span {G : Type*} [Monoid G] {a budget : ℕ} (hb : p ^ a ≤ budget)
    (θ : G →* Matrix (Fin a) (Fin a) (ZMod p)) (gens : List FMat)
    (hinv : ∀ W, GInv a gens W ↔ Invariant θ W) :
    spanVecs (decFp p) a (simpleVecs p a budget gens) = socle θ := by
  -- the cyclic submodules
  have hL : ∀ w, Invariant θ (spanVecs (decFp p) a (cyc p a gens w)) ∧
      (V[a] w) ∈ spanVecs (decFp p) a (cyc p a gens w) ∧
      ∀ W, Invariant θ W → (V[a] w) ∈ W → spanVecs (decFp p) a (cyc p a gens w) ≤ W := by
    intro w
    obtain ⟨h1, h2, h3⟩ := cyc_spec (p := p) a gens w
    exact ⟨(hinv _).1 h1, h2, fun W hW hw => h3 W ((hinv W).2 hW) hw⟩
  apply le_antisymm
  · refine spanVecs_le_iff.2 fun v hv => ?_
    obtain ⟨-, ht⟩ := (mem_simpleVecs_iff a budget gens v).1 hv
    by_cases h0 : (V[a] v) = 0
    · rw [h0]; exact Submodule.zero_mem _
    have hsimple : IsSimpleSub θ (spanVecs (decFp p) a (cyc p a gens v)) := by
      refine ⟨(hL v).1, fun hb' => h0 ?_, fun W' hW' hle => ?_⟩
      · have := (hL v).2.1
        rwa [hb', Submodule.mem_bot] at this
      by_cases hW0 : W' = ⊥
      · exact Or.inl hW0
      right
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
      obtain ⟨w, hw, rfl⟩ := allVecs_complete (p := p) hb x
      rcases ht w hw (hle hx) with h | h
      · exact absurd h hx0
      · exact le_antisymm hle ((hL v).2.2 W' hW' ((hL w).2.2 W' hW' hx h))
    exact le_sSup (α := Submodule (ZMod p) (Fin a → ZMod p)) hsimple (hL v).2.1
  · refine sSup_le fun S hS y hy => ?_
    obtain ⟨w, hw, rfl⟩ := allVecs_complete (p := p) hb y
    refine mem_spanVecs_of_mem ((mem_simpleVecs_iff a budget gens w).2 ⟨hw, fun w' hw' hm => ?_⟩)
    by_cases h0 : (V[a] w') = 0
    · exact Or.inl h0
    right
    have hLw : spanVecs (decFp p) a (cyc p a gens w) ≤ S := (hL w).2.2 S hS.1 hy
    have hLw' : spanVecs (decFp p) a (cyc p a gens w') ≤ S := (hL w').2.2 S hS.1 (hLw hm)
    rcases hS.2.2 _ (hL w').1 hLw' with h | h
    · exact absurd (h ▸ (hL w').2.1) (by rw [Submodule.mem_bot]; exact h0)
    · rw [h]; exact hy


/-! ### The adapted basis and the action on the quotient -/

theorem decVec_units (a j : ℕ) (hj : j < a) :
    (V[a] ((units a).getD j [])) = Pi.single (⟨j, hj⟩ : Fin a) 1 := by
  funext i
  rw [List.getD_eq_getElem _ _ (by simp [units, hj])]
  simp only [units, List.getElem_map, List.getElem_range, decVec, Pi.single_apply, Fin.ext_iff]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_range]
  split_ifs <;> simp [decFp]

theorem spanVecs_units (a : ℕ) : spanVecs (decFp p) a (units a) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  rw [pi_eq_sum_univ x]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have h := decVec_units (p := p) a j j.2
  have hmem : (units a).getD j [] ∈ units a := by
    rw [List.getD_eq_getElem _ _ (by simp [units])]
    exact List.getElem_mem _
  convert mem_spanVecs_of_mem (p := p) (n := a) hmem using 1
  rw [h]
  funext i
  simp [Pi.single_apply, eq_comm]

omit [Fact p.Prime] in
theorem decMat_colsToMat (a : ℕ) (cols : List FVec) (i j : Fin a) :
    decMat (decFp p) a a (colsToMat a cols) i j = (V[a] (cols.getD (j : ℕ) [])) i := by
  simp [decMat, colsToMat, decVec, List.getD_eq_getElem?_getD, velt, decFp]

omit [Fact p.Prime] in
theorem velt_lt_of_wf {n : ℕ} {v : FVec} (h : WellFormedVec p 1 n v) {i : ℕ} (hi : i < n) :
    velt v i < p := by
  obtain ⟨hlen, hent⟩ := h
  unfold velt
  rw [List.getD_eq_getElem _ _ (by omega)]
  obtain ⟨hl, hlt⟩ := hent (v[i]) (List.getElem_mem _)
  match he : v[i], hl, hlt with
  | [x], _, hlt => exact hlt x (by simp)

/-- The adapted columns: a basis of `F_p^a`, starting with a basis of the span of `S`. -/
theorem adaptedCols_spec (a : ℕ) (S : List FVec) :
    (adaptedCols p a S).length = a ∧ (∀ v ∈ adaptedCols p a S, WellFormedVec p 1 a v) ∧
      LinearIndependent (ZMod p) (fun i : Fin (adaptedCols p a S).length =>
        V[a] (adaptedCols p a S)[i]) ∧
      ∃ t, adaptedCols p a S = FpLA.spanBasis p a S ++ t := by
  have hcols : adaptedCols p a S = FpLA.spanBasis p a (S ++ units a) := by
    rw [adaptedCols, cleanVecs_spanBasis]
  suffices key : ∀ l : List FVec, l = FpLA.spanBasis p a (S ++ units a) →
      l.length = a ∧ (∀ v ∈ l, WellFormedVec p 1 a v) ∧
        LinearIndependent (ZMod p) (fun i : Fin l.length => V[a] l[i]) ∧
        ∃ t, l = FpLA.spanBasis p a S ++ t from key _ hcols
  rintro l rfl
  refine ⟨le_antisymm (spanBasis_length_le a _) ?_, FpLA.spanBasis_wellFormed a _,
    FpLA.spanBasis_linearIndependent a _, spanBasis_append a S (units a)⟩
  have htop : spanVecs (decFp p) a (FpLA.spanBasis p a (S ++ units a)) = ⊤ := by
    rw [FpLA.spanBasis_span]
    exact top_le_iff.1 ((spanVecs_units (p := p) a).symm ▸
      spanVecs_mono fun v hv => List.mem_append_right _ hv)
  have := finrank_range_le_card (R := ZMod p)
    (fun i : Fin (FpLA.spanBasis p a (S ++ units a)).length =>
      V[a] (FpLA.spanBasis p a (S ++ units a))[i])
  unfold Set.finrank at this
  rw [← spanVecs_eq_span_range, htop, finrank_top, Module.finrank_fin_fun] at this
  simpa using this

theorem colsToMat_spec (a : ℕ) (S : List FVec) :
    WellFormedMat p 1 a a (colsToMat a (adaptedCols p a S)) ∧
      IsUnit (decMat (decFp p) a a (colsToMat a (adaptedCols p a S))) := by
  obtain ⟨hlen, hwf, hli, -⟩ := adaptedCols_spec (p := p) a S
  refine ⟨⟨by simp [colsToMat], fun r hr => ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    refine ⟨rfl, fun x hx => ?_⟩
    rw [List.mem_singleton] at hx
    subst hx
    have hj' : j < (adaptedCols p a S).length := by simp at hj; omega
    rw [List.getD_eq_getElem _ _ hj']
    exact velt_lt_of_wf (hwf _ (List.getElem_mem _)) (by simpa using hi)
  · rw [← Matrix.linearIndependent_col_iff_isUnit]
    have heq : (decMat (decFp p) a a (colsToMat a (adaptedCols p a S))).col =
        (fun i : Fin (adaptedCols p a S).length => V[a] (adaptedCols p a S)[i]) ∘
          Fin.cast hlen.symm := by
      funext j i
      show decMat (decFp p) a a (colsToMat a (adaptedCols p a S)) i j = _
      rw [decMat_colsToMat, List.getD_eq_getElem _ _ (by omega)]
      rfl
    rw [heq]
    exact hli.comp _ (Fin.cast_injective _)

theorem colSpan_colsToMat (a : ℕ) (S : List FVec) :
    colSpan (FpLA.spanBasis p a S).length (decMat (decFp p) a a (colsToMat a (adaptedCols p a S))) =
      spanVecs (decFp p) a S := by
  obtain ⟨hlen, -, -, t, ht⟩ := adaptedCols_spec (p := p) a S
  have hs := spanBasis_length_le (p := p) a S
  rw [← FpLA.spanBasis_span, spanVecs, colSpan]
  simp only [decMat_colsToMat]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(FpLA.spanBasis p a S)[(j : ℕ)], List.getElem_mem _, ?_⟩
    rw [ht, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj]
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    refine ⟨⟨j, by omega⟩, hj, ?_⟩
    rw [ht, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj]

/-- **The action on the quotient** (`group:lifting-the-triples`): the entries of `quotMat` are those of the
lower right block of `P⁻¹ A P`. -/
theorem quotMat_spec (a s : ℕ) (hs : s ≤ a) (cols : List FVec) (hlen : cols.length = a)
    (hP : IsUnit (decMat (decFp p) a a (colsToMat a cols))) (A : FMat) :
    WellFormedMat p 1 (a - s) (a - s) (quotMat p a s (colsToMat a cols) cols A) ∧
      decMat (decFp p) (a - s) (a - s) (quotMat p a s (colsToMat a cols) cols A) =
        lowerRight s ((decMat (decFp p) a a (colsToMat a cols))⁻¹ * decMat (decFp p) a a A *
          decMat (decFp p) a a (colsToMat a cols)) := by
  set P := decMat (decFp p) a a (colsToMat a cols) with hPdef
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  -- each column of the quotient
  have hcol : ∀ j (hj : j < a - s), ∃ x, quotCol p a s (colsToMat a cols) cols A j = x ∧
      WellFormedVec p 1 a x ∧ (V[a] x) = (P⁻¹ * decMat (decFp p) a a A * P) *ᵥ
        Pi.single (⟨s + j, by omega⟩ : Fin a) 1 := by
    intro j hj
    set b := mulVecF p a A (cols.getD (s + j) [])
    have hex : ∃ x : Fin a → ZMod p, P *ᵥ x = V[a] b :=
      ⟨P⁻¹ *ᵥ (V[a] b), by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hdet,
        Matrix.one_mulVec]⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
      (fun h => ((FpLA.solve_eq_none_iff a a (colsToMat a cols) b).1 h) hex)
    obtain ⟨h1, h2⟩ := FpLA.solve_some hx
    refine ⟨x, by show (FpLA.solve p a a (colsToMat a cols) b).getD [] = x; rw [hx]; rfl, h2, ?_⟩
    have hcolj : (V[a] (cols.getD (s + j) [])) = P *ᵥ Pi.single (⟨s + j, by omega⟩ : Fin a) 1 := by
      funext i
      simp only [hPdef, decMat_colsToMat, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    calc (V[a] x) = P⁻¹ *ᵥ (P *ᵥ (V[a] x)) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
      _ = P⁻¹ *ᵥ (decMat (decFp p) a a A *ᵥ (V[a] (cols.getD (s + j) []))) := by
          rw [h1, mulVecF_dec]
      _ = _ := by rw [hcolj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨⟨by simp [quotMat, lowerOf], fun r hr => ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    refine ⟨rfl, fun y hy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    have hj' : j < a - s := by simpa using hj
    obtain ⟨x, hx, hwfx, -⟩ := hcol j hj'
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map, List.getElem_range, hx]
    exact velt_lt_of_wf hwfx (by simp at hi; omega)
  · funext i j
    obtain ⟨x, hx, -, hval⟩ := hcol j j.2
    have hent : decMat (decFp p) (a - s) (a - s) (quotMat p a s (colsToMat a cols) cols A) i j =
        (velt (quotCol p a s (colsToMat a cols) cols A j) (s + i) : ZMod p) := by
      simp [decMat, quotMat, lowerOf, List.getD_eq_getElem?_getD, decFp]
    rw [hent, hx]
    have := congrFun hval ⟨s + i, by omega⟩
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    simp only [lowerRight]
    rw [← this]
    rfl

/-- **The socle data from vectors spanning the socle.** -/
theorem socOf_spec {A : ActedTable} {hQ : IsGroupTable A.Q} [Fact A.p.Prime] {a : ℕ}
    {gens : List FMat} (hlen : gens.length = A.qgens.length)
    {θ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)}
    (hθ : A.QHomOK hQ (gens.map (decMat (decFp A.p) a a)) θ) {S : List FVec}
    (hS : spanVecs (decFp A.p) a S = (letI := hQ.group; socle θ)) :
    SocleSpec A hQ a θ (socOf A.p a S gens) := by
  let := hQ.group
  obtain ⟨hclen, -, -, -⟩ := adaptedCols_spec (p := A.p) a S
  obtain ⟨hPwf, hPunit⟩ := colsToMat_spec (p := A.p) a S
  have hs := spanBasis_length_le (p := A.p) a S
  refine ⟨hPwf, hPunit, hs, (colSpan_colsToMat a S).trans hS, by simp [socOf, hlen],
    fun r hr h => ?_⟩
  have hr' : r < gens.length := hlen ▸ hr
  have hθr := hθ r hr h
  rw [List.getD_eq_getElem _ _ (by simp [hr']), List.getElem_map] at hθr
  simp only [socOf]
  rw [List.getD_eq_getElem _ _ (by simp [hr']), List.getElem_map, hθr]
  exact quotMat_spec a _ hs _ hclen hPunit _

/-- **The socle data of one module** meet their specification. -/
theorem socOne_spec {A : ActedTable} {hQ : IsGroupTable A.Q} (hp : A.p.Prime)
    (hgens : A.QGensOK hQ) {a budget : ℕ} (hb : A.p ^ a ≤ budget) {gens : List FMat}
    (hlen : gens.length = A.qgens.length)
    {θ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)}
    (hθ : A.QHomOK hQ (gens.map (decMat (decFp A.p) a a)) θ) :
    SocleSpec A hQ a θ (socOne A.p a budget gens) := by
  have := Fact.mk hp
  let := hQ.group
  exact socOf_spec hlen hθ (simpleVecs_span hb θ gens (ginv_iff_invariant hgens hlen hθ))

/-- **Finding the socle** (`group:finding-the-socle`, `group:matching-socle-its-quotient`): the socle data of both modules of a
valid instance. -/
theorem soc_spec (I : ModuleCompatInst) (hI : I.Valid) : InstSocleSpec I (soc I) := by
  intro hQ θ θ' hθ hθ'
  have hgens : I.base.QGensOK hQ := hI.base.gens
  exact ⟨socOne_spec hI.base.prime hgens hI.budget hI.theta_len.1 hθ,
    socOne_spec hI.base.prime hgens hI.budget hI.theta_len.2 hθ'⟩

end GroupIso.GroupIsoSec.ModAlg
