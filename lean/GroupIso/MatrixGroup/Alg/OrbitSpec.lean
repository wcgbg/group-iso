import GroupIso.MatrixGroup.Alg.FlagSpec

/-!
# Orbits, greedy bases and coordinates: correctness

List-level facts for the block search in the proof of `thm:group-1`.

* `filter_iterate_fixed`: a closure loop whose states are filters of a fixed list `l`, each
  containing the previous one, is stable after `l.length` rounds.
* `orbit_spec`: `orbit u` is the orbit of `u` under `H = ⟨gens⟩`, as a sublist of `allVecs`.
* `selB_spec`: the greedy basis is a sublist of the orbit, independent modulo `span L`, and spans
  the orbit modulo `span L`.
* `coefs_spec`: the coordinates of a vector of `span(L ++ B)` in the columns `B ++ L`.
-/

namespace GroupIso.MatrixGroup.Alg

open GroupIso.GroupIsoSec.ModAlg Module Matrix

variable {p : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v

/-! ### Closure loops -/

section Iterate

theorem foldl_const_eq_iterate {α β : Type*} (f : β → β) (l : List α) (x : β) :
    l.foldl (fun y _ => f y) x = f^[l.length] x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]

theorem iterate_stable {β : Type*} {f : β → β} {x : β} {k : ℕ} (h : f (f^[k] x) = f^[k] x) :
    ∀ m, k ≤ m → f^[m] x = f^[k] x := by
  intro m hm
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · rw [Function.iterate_succ_apply', ih (by omega), h]

/-- A loop is stable after `N` rounds when a measure bounded by `N` grows at every change. -/
theorem iterate_fixed_of_measure {β : Type*} (f : β → β) (μ : β → ℕ) (x : β) (N : ℕ)
    (hinc : ∀ k, f^[k + 1] x ≠ f^[k] x → μ (f^[k] x) < μ (f^[k + 1] x))
    (hbd : ∀ k, μ (f^[k] x) ≤ N) : f (f^[N] x) = f^[N] x := by
  by_contra hne
  have hall : ∀ k ≤ N, f^[k + 1] x ≠ f^[k] x := by
    intro k hk he
    apply hne
    have he' : f (f^[k] x) = f^[k] x := by rw [← Function.iterate_succ_apply' f k x]; exact he
    rw [iterate_stable he' N hk, he']
  have key : ∀ k ≤ N + 1, k ≤ μ (f^[k] x) := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := hinc k (hall k (by omega))
      have := ih (by omega)
      omega
  have := key (N + 1) le_rfl
  have := hbd (N + 1)
  omega

theorem filter_sublist_filter_of_imp {α : Type*} (l : List α) {R S : α → Bool}
    (h : ∀ a ∈ l, R a = true → S a = true) : (l.filter R).Sublist (l.filter S) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [List.filter_cons]
    by_cases hR : R a = true
    · simp only [hR, h a List.mem_cons_self hR, ↓reduceIte]
      exact ih'.cons_cons a
    · simp only [hR, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact ih'.cons a
      · exact ih'

variable {α : Type*} (l : List α) (P : List α → α → Bool) (Q : α → Bool)

theorem filter_iterate_eq (k : ℕ) :
    ∃ R : α → Bool, (fun C => l.filter (P C))^[k] (l.filter Q) = l.filter R := by
  induction k with
  | zero => exact ⟨Q, rfl⟩
  | succ k _ =>
    exact ⟨P ((fun C => l.filter (P C))^[k] (l.filter Q)), by rw [Function.iterate_succ_apply']⟩

variable {P}

theorem filter_iterate_sublist (hP : ∀ C v, v ∈ C → P C v = true) (k : ℕ) :
    ((fun C => l.filter (P C))^[k] (l.filter Q)).Sublist
      ((fun C => l.filter (P C))^[k + 1] (l.filter Q)) := by
  obtain ⟨R, hR⟩ := filter_iterate_eq l P Q k
  rw [Function.iterate_succ_apply', hR]
  exact filter_sublist_filter_of_imp l fun a ha hRa => hP _ a (List.mem_filter.2 ⟨ha, hRa⟩)

theorem filter_iterate_mono (hP : ∀ C v, v ∈ C → P C v = true) {k m : ℕ} (hkm : k ≤ m) {v : α}
    (hv : v ∈ (fun C => l.filter (P C))^[k] (l.filter Q)) :
    v ∈ (fun C => l.filter (P C))^[m] (l.filter Q) := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact hv
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact hv
    · exact (filter_iterate_sublist l Q hP m).subset (ih (by omega))

theorem filter_iterate_subset (k : ℕ) {v : α}
    (hv : v ∈ (fun C => l.filter (P C))^[k] (l.filter Q)) : v ∈ l := by
  obtain ⟨R, hR⟩ := filter_iterate_eq l P Q k
  rw [hR] at hv
  exact List.mem_of_mem_filter hv

/-- **A closure loop on filters of `l` is stable after `l.length` rounds.** -/
theorem filter_iterate_fixed (hP : ∀ C v, v ∈ C → P C v = true) {N : ℕ} (hN : l.length ≤ N) :
    l.filter (P ((fun C => l.filter (P C))^[N] (l.filter Q))) =
      (fun C => l.filter (P C))^[N] (l.filter Q) := by
  refine iterate_fixed_of_measure (fun C => l.filter (P C)) List.length _ N (fun k hk => ?_)
    (fun k => ?_)
  · have hs := filter_iterate_sublist l Q hP k
    exact lt_of_le_of_ne hs.length_le fun he => hk (hs.eq_of_length he).symm
  · obtain ⟨R, hR⟩ := filter_iterate_eq l P Q k
    rw [hR]
    exact (List.length_filter_le _ _).trans hN

end Iterate

/-! ### All vectors -/

section AllVecs

variable [Fact p.Prime] {d : ℕ}

theorem mem_allVecs_iff {budget : ℕ} (hb : p ^ d ≤ budget) (w : FVec) :
    w ∈ allVecs p d budget ↔ IsDigitVec p d w :=
  (allVecs_iter budget (Fact.out : p.Prime).one_lt.le d hb).2 w

theorem length_allVecs {budget : ℕ} (hb : p ^ d ≤ budget) : (allVecs p d budget).length ≤ budget :=
  (allVecs_iter budget (Fact.out : p.Prime).one_lt.le d hb).1.le.trans hb

theorem dotRow_lt (A : FMat) (i : ℕ) (v : FVec) (n : ℕ) : dotRow p A i v n < p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hm : max p 1 = p := max_eq_left hp
  unfold dotRow
  rw [hm]
  have : ∀ (l : List ℕ) (init : ℕ), init < p →
      l.foldl (fun acc j => (acc + FpLA.entry p A i j * velt v j) % p) init < p := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons j l ih => exact fun _ _ => ih _ (Nat.mod_lt _ hp)
  exact this _ 0 hp

theorem mulVecF_isDigit (M : FMat) (v : FVec) : IsDigitVec p d (mulVecF p d M v) := by
  refine ⟨by simp [mulVecF], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact ⟨_, dotRow_lt M i v d, rfl⟩

omit [Fact p.Prime] in
theorem isDigitVec_wf {w : FVec} (h : IsDigitVec p d w) : WellFormedVec p 1 d w := by
  refine ⟨h.1, fun e he => ?_⟩
  obtain ⟨c, hc, rfl⟩ := h.2 e he
  simp [hc]

end AllVecs

/-! ### Orbits -/

section Orbit

variable [Fact p.Prime] {d : ℕ} (gens : List FMat)

/-- The predicate of the orbit closure step. -/
def orbP (p d : ℕ) (gens : List FMat) (Ω : List FVec) (v : FVec) : Bool :=
  decide (v ∈ Ω) || gens.any fun g => Ω.any fun w => decide (mulVecF p d g w = v)

omit [Fact p.Prime] in
theorem orbit_eq (budget : ℕ) (u : FVec) :
    orbit p d budget gens u = (fun Ω => (allVecs p d budget).filter (orbP p d gens Ω))^[budget]
      ((allVecs p d budget).filter fun v => decide (v = u)) := by
  rw [orbit, foldl_const_eq_iterate, List.length_range]
  rfl

omit [Fact p.Prime] in
theorem orbP_of_mem (Ω : List FVec) (v : FVec) (hv : v ∈ Ω) : orbP p d gens Ω v = true := by
  simp [orbP, hv]

/-- **The orbit** (`thm:group-1`): `orbit u` lists vectors of `allVecs`; it contains `u`,
its members are images of `u` under `H`, and it is closed under the generator matrices. -/
theorem orbit_spec (hgens : ∀ M ∈ gens, MatOK p d M) {budget : ℕ} (hb : p ^ d ≤ budget)
    {u : FVec} (hu : u ∈ allVecs p d budget) :
    (∀ v ∈ orbit p d budget gens u, v ∈ allVecs p d budget) ∧ u ∈ orbit p d budget gens u ∧
      (∀ v ∈ orbit p d budget gens u, ∃ g ∈ matGroup p d gens,
        (V[d] v) = (g : Vec p d →ₗ[ZMod p] Vec p d) (V[d] u)) ∧
      ∀ v ∈ orbit p d budget gens u, ∀ M ∈ gens, mulVecF p d M v ∈ orbit p d budget gens u := by
  rw [orbit_eq]
  set l := allVecs p d budget
  set f := fun Ω => l.filter (orbP p d gens Ω)
  have hP := orbP_of_mem (p := p) (d := d) gens
  refine ⟨fun v hv => filter_iterate_subset l _ budget hv, ?_, ?_, ?_⟩
  · exact filter_iterate_mono l _ hP (Nat.zero_le budget) (List.mem_filter.2 ⟨hu, by simp⟩)
  · intro v hv
    suffices h : ∀ k, ∀ v ∈ f^[k] (l.filter fun v => decide (v = u)), ∃ g ∈ matGroup p d gens,
        (V[d] v) = (g : Vec p d →ₗ[ZMod p] Vec p d) (V[d] u) from h budget v hv
    intro k
    induction k with
    | zero =>
      intro v hv
      obtain ⟨-, hvu⟩ := List.mem_filter.1 hv
      rw [of_decide_eq_true hvu]
      exact ⟨1, Subgroup.one_mem _, rfl⟩
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply'] at hv
      obtain ⟨-, hvP⟩ := List.mem_filter.1 hv
      simp only [orbP, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hvP
      rcases hvP with hv' | ⟨M, hM, w, hw, hwv⟩
      · exact ih v hv'
      · obtain ⟨g, hg, hgw⟩ := ih w hw
        obtain ⟨gM, hgM, hgMe⟩ := gen_mem gens hgens hM
        refine ⟨gM * g, Subgroup.mul_mem _ hgM hg, ?_⟩
        rw [← hwv, mulVecF_dec, hgw, Units.val_mul, Module.End.mul_eq_comp,
          LinearMap.comp_apply, hgMe, matLin_apply]
  · intro v hv M hM
    have hfix := filter_iterate_fixed l (fun v => decide (v = u)) hP (length_allVecs hb)
    rw [← hfix]
    refine List.mem_filter.2 ⟨(mem_allVecs_iff hb _).2 (mulVecF_isDigit M v), ?_⟩
    simp only [orbP, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    exact Or.inr ⟨M, hM, v, hv, by simp⟩

/-- The decoded orbit is closed under `H`. -/
theorem orbit_closed (hgens : ∀ M ∈ gens, MatOK p d M) {budget : ℕ} (hb : p ^ d ≤ budget)
    {u : FVec} (hu : u ∈ allVecs p d budget) {g : GLin (ZMod p) (Vec p d)}
    (hg : g ∈ matGroup p d gens) {v : FVec} (hv : v ∈ orbit p d budget gens u) :
    ∃ w ∈ orbit p d budget gens u, (V[d] w) = (g : Vec p d →ₗ[ZMod p] Vec p d) (V[d] v) := by
  have hcl := (orbit_spec gens hgens hb hu).2.2.2
  obtain ⟨w, hw, hwv⟩ := closed_of_gens gens {x | ∃ w ∈ orbit p d budget gens u, (V[d] w) = x}
    (fun M hM x ⟨w, hw, hwx⟩ => ⟨_, hcl w hw M hM, by rw [mulVecF_dec, hwx]⟩) g hg (V[d] v)
    ⟨v, hv, rfl⟩
  exact ⟨w, hw, hwv⟩

end Orbit

/-! ### The greedy basis -/

section Greedy

variable [Fact p.Prime] {d : ℕ}

theorem linIndep_append_singleton {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (f : FVec → M) (B : List FVec) (x : FVec)
    (hB : LinearIndependent (ZMod p) fun i : Fin B.length => f B[i])
    (hx : f x ∉ Submodule.span (ZMod p) (Set.range fun i : Fin B.length => f B[i])) :
    LinearIndependent (ZMod p) fun i : Fin (B ++ [x]).length => f (B ++ [x])[i] := by
  have h := hB.finSnoc hx
  let e : Fin (B.length + 1) ≃ Fin (B ++ [x]).length := finCongr (by simp)
  have he : (fun i : Fin (B ++ [x]).length => f (B ++ [x])[i]) ∘ e =
      Fin.snoc (fun i : Fin B.length => f B[i]) (f x) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [e]
    · simp only [Function.comp_apply, Fin.snoc_castSucc, e, finCongr_apply]
      exact congrArg f (List.getElem_append_left j.2)
  rw [← he] at h
  exact (linearIndependent_equiv e).1 h

/-- The invariant of the greedy basis. -/
def SelInv (d : ℕ) (L processed B : List FVec) : Prop :=
  B.Sublist processed ∧
    LinearIndependent (ZMod p) (fun i : Fin B.length => (vecSpan p d L).mkQ (V[d] B[i])) ∧
    ∀ x ∈ processed, (V[d] x) ∈ vecSpan p d L ⊔ vecSpan p d B

theorem selInv_fold (L : List FVec) :
    ∀ (l processed B : List FVec), SelInv (p := p) d L processed B →
      SelInv (p := p) d L (processed ++ l) (l.foldl (selStep p d L) B)
  | [], processed, B, h => by simpa using h
  | x :: l, processed, B, h => by
    rw [List.foldl_cons, show processed ++ x :: l = (processed ++ [x]) ++ l by simp]
    refine selInv_fold L l _ _ ?_
    obtain ⟨hsub, hind, hspan⟩ := h
    unfold selStep
    by_cases hx : FpLA.memSpan p d (L ++ B) x = true
    · simp only [hx, ↓reduceIte]
      refine ⟨hsub.trans (List.sublist_append_left _ _), hind, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact hspan y hy
      · rw [List.mem_singleton.1 hy, ← vecSpan_append, vecSpan, ← FpLA.memSpan_iff]
        exact hx
    · have hx' : FpLA.memSpan p d (L ++ B) x = false := by simpa using hx
      simp only [hx', Bool.false_eq_true, ↓reduceIte]
      have hxn : (V[d] x) ∉ vecSpan p d L ⊔ vecSpan p d B := by
        rw [← vecSpan_append, vecSpan, ← FpLA.memSpan_iff]; exact hx
      have hmono : vecSpan p d B ≤ vecSpan p d (B ++ [x]) := by
        rw [vecSpan_append]; exact le_sup_left
      refine ⟨hsub.append (List.Sublist.refl _), linIndep_append_singleton
        (fun v => (vecSpan p d L).mkQ (V[d] v)) B x hind ?_,
        fun y hy => ?_⟩
      · intro hmem
        apply hxn
        rw [← Submodule.comap_map_mkQ, Submodule.mem_comap]
        have : Set.range (fun i : Fin B.length => (vecSpan p d L).mkQ (V[d] B[i])) =
            (vecSpan p d L).mkQ '' Set.range (fun i : Fin B.length => V[d] B[i]) := by
          rw [← Set.range_comp]; rfl
        rw [this, ← Submodule.map_span] at hmem
        rwa [show vecSpan p d B = Submodule.span (ZMod p)
          (Set.range fun i : Fin B.length => V[d] B[i]) from spanVecs_eq_span_range d B]
      · rcases List.mem_append.1 hy with hy | hy
        · exact sup_le_sup_left hmono _ (hspan y hy)
        · rw [List.mem_singleton.1 hy]
          exact Submodule.mem_sup_right (mem_vecSpan_of_mem (by simp))

/-- **The greedy basis** (`thm:group-1`): a sublist of `Ω`, independent modulo `span L`,
spanning `Ω` modulo `span L`. -/
theorem selB_spec (L Ω : List FVec) :
    (selB p d L Ω).Sublist Ω ∧
      LinearIndependent (ZMod p)
        (fun i : Fin (selB p d L Ω).length => (vecSpan p d L).mkQ (V[d] (selB p d L Ω)[i])) ∧
      ∀ x ∈ Ω, (V[d] x) ∈ vecSpan p d L ⊔ vecSpan p d (selB p d L Ω) := by
  have h0 : SelInv (p := p) d L [] [] :=
    haveI : IsEmpty (Fin ([] : List FVec).length) := Fin.isEmpty'
    ⟨List.Sublist.slnil, linearIndependent_empty_type, fun _ h => absurd h List.not_mem_nil⟩
  have := selInv_fold L Ω [] [] h0
  rwa [List.nil_append] at this

end Greedy

/-! ### Coordinates -/

section Coords

variable [Fact p.Prime] {d : ℕ}

theorem decMat_colsMatR (N : ℕ) (vs : List FVec) (y : Fin vs.length → ZMod p) :
    decMat (decFp p) N vs.length (colsMatR N vs) *ᵥ y = ∑ t : Fin vs.length, y t • V[N] vs[t] := by
  funext k
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm]
  congr 1
  simp [decMat, colsMatR, decVec, decFp, velt, List.getD_eq_getElem?_getD]

theorem velt_coefs_lt (L B : List FVec) (x : FVec) (k : ℕ) :
    velt (coefs p d L B x) k < p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold coefs
  cases hs : FpLA.solve p d (B ++ L).length (colsMatR d (B ++ L)) x with
  | none => simp [velt, hp]
  | some c =>
    have hwf := (FpLA.solve_some hs).2
    simp only [Option.getD_some, velt]
    by_cases hk : k < c.length
    · rw [List.getD_eq_getElem _ _ hk]
      obtain ⟨hl, hlt⟩ := hwf.2 c[k] (List.getElem_mem _)
      match he : c[k], hl, hlt with
      | [a], _, hlt => simpa using hlt a (by simp)
    · rw [List.getD_eq_default _ _ (by omega)]
      simpa using hp

/-- **Coordinates modulo `span L`** (`thm:group-1`): a vector of `span L + span B` is, modulo
`span L`, the combination of `B` with coefficients `coefs`. -/
theorem coefs_spec (L B : List FVec) (x : FVec)
    (hx : (V[d] x) ∈ vecSpan p d L ⊔ vecSpan p d B) :
    (V[d] x) - ∑ t : Fin B.length, (velt (coefs p d L B x) t : ZMod p) • (V[d] B[t]) ∈
      vecSpan p d L := by
  have hex : ∃ y, decMat (decFp p) d (B ++ L).length (colsMatR d (B ++ L)) *ᵥ y = V[d] x := by
    have hx' : (V[d] x) ∈ vecSpan p d (B ++ L) := by rw [vecSpan_append, sup_comm]; exact hx
    rw [vecSpan, spanVecs_eq_span_range, Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨y, hy⟩ := hx'
    exact ⟨y, by rw [decMat_colsMatR, hy]⟩
  obtain ⟨c, hc⟩ : ∃ c, FpLA.solve p d (B ++ L).length (colsMatR d (B ++ L)) x = some c := by
    cases hs : FpLA.solve p d (B ++ L).length (colsMatR d (B ++ L)) x with
    | none => exact absurd hex ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
    | some c => exact ⟨c, rfl⟩
  have hsol := (FpLA.solve_some hc).1
  rw [decMat_colsMatR] at hsol
  have hco : coefs p d L B x = c := by unfold coefs; rw [hc]; rfl
  rw [hco, ← hsol]
  -- split the sum over `B ++ L`
  set g : ℕ → Vec p d := fun t => (velt c t : ZMod p) • V[d] ((B ++ L).getD t [])
  have h1 : ∑ t : Fin (B ++ L).length, (V[(B ++ L).length] c) t • (V[d] (B ++ L)[t]) =
      ∑ t ∈ Finset.range (B ++ L).length, g t := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [g, decVec, decFp, velt]
    rw [List.getD_eq_getElem _ _ t.2]
    rfl
  have h2 : ∑ t : Fin B.length, (velt c t : ZMod p) • (V[d] B[t]) =
      ∑ t ∈ Finset.range B.length, g t := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [g]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left t.2]
    rfl
  rw [h1, h2, List.length_append, Finset.sum_range_add, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
  have ht' : t < L.length := Finset.mem_range.1 ht
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
  simp only [add_tsub_cancel_left]
  exact mem_vecSpan_of_mem (List.getElem_mem _)

end Coords

end GroupIso.MatrixGroup.Alg
