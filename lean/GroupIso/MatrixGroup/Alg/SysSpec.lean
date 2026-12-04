import GroupIso.MatrixGroup.Alg.OrbitSpec

/-!
# The block system of a seed: correctness

`thm:group-1`: the block system of a seed `u ∈ U \ L` (`thm:group-1`) computed by `sysOf`
satisfies the hypotheses `ClsHyp` of `Blocks.lean`; hence its blocks decompose `U/L`, are
permuted transitively by `H`, contain the seed, and lie in one part of every two-part
decomposition modulo `L` covering the orbit of the seed.

* `comp_mem_self`, `comp_closed`, `comp_min`, `comp_eq_of_mem`: the components of the supports
  are the least closed sets, and they partition the indices; `reps` lists one index per
  component.
* `sys_clsHyp`: the data of `sysOf` satisfy `ClsHyp`.
* `sys_spec`: the properties of the blocks used by `thm:group-1`.
-/

namespace GroupIso.MatrixGroup.Alg

open GroupIso.GroupIsoSec.ModAlg Module Matrix

variable {p : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v

/-! ### Components -/

section Comp

variable (S : List (List ℕ)) (n : ℕ)

/-- The predicate of the component closure step. -/
def compP (S : List (List ℕ)) (C : List ℕ) (k : ℕ) : Bool :=
  decide (k ∈ C) || S.any fun s => decide (k ∈ s) && s.any fun j => decide (j ∈ C)

theorem comp_eq (k : ℕ) : comp S n k =
    (fun C => (List.range n).filter (compP S C))^[n]
      ((List.range n).filter fun j => decide (j = k)) := by
  rw [comp, foldl_const_eq_iterate, List.length_range]
  rfl

theorem compP_of_mem (C : List ℕ) (k : ℕ) (hk : k ∈ C) : compP S C k = true := by
  simp [compP, hk]

theorem comp_mem_self {k : ℕ} (hk : k < n) : k ∈ comp S n k := by
  rw [comp_eq]
  exact filter_iterate_mono _ _ (compP_of_mem S) (Nat.zero_le n)
    (List.mem_filter.2 ⟨List.mem_range.2 hk, by simp⟩)

theorem comp_lt {k j : ℕ} (hj : j ∈ comp S n k) : j < n := by
  rw [comp_eq] at hj
  exact List.mem_range.1 (filter_iterate_subset _ _ _ hj)

variable {S n}

/-- The components are closed: a support meeting a component lies in it. -/
theorem comp_closed (hS : ∀ s ∈ S, ∀ i ∈ s, i < n) (k : ℕ) {s : List ℕ} (hs : s ∈ S)
    (hmeet : ∃ i ∈ s, i ∈ comp S n k) : ∀ i ∈ s, i ∈ comp S n k := by
  intro i hi
  have hfix := filter_iterate_fixed (List.range n) (fun j => decide (j = k)) (compP_of_mem S)
    (N := n) (by simp)
  rw [comp_eq, ← hfix]
  refine List.mem_filter.2 ⟨List.mem_range.2 (hS s hs i hi), ?_⟩
  simp only [compP, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  obtain ⟨i', hi's, hi'⟩ := hmeet
  rw [comp_eq] at hi'
  exact Or.inr ⟨s, hs, hi, i', hi's, hi'⟩

/-- The components are least: a closed set containing `k` contains its component. -/
theorem comp_min (k : ℕ) (T : ℕ → Prop) (hT : ∀ s ∈ S, (∃ i ∈ s, T i) → ∀ i ∈ s, T i)
    (hk : T k) : ∀ j ∈ comp S n k, T j := by
  rw [comp_eq]
  suffices h : ∀ m, ∀ j ∈ (fun C => (List.range n).filter (compP S C))^[m]
      ((List.range n).filter fun j => decide (j = k)), T j from h n
  intro m
  induction m with
  | zero =>
    intro j hj
    obtain ⟨-, hjk⟩ := List.mem_filter.1 hj
    rw [of_decide_eq_true hjk]
    exact hk
  | succ m ih =>
    intro j hj
    rw [Function.iterate_succ_apply'] at hj
    obtain ⟨-, hjP⟩ := List.mem_filter.1 hj
    simp only [compP, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true] at hjP
    rcases hjP with hj' | ⟨s, hs, hjs, i, his, hi⟩
    · exact ih j hj'
    · exact hT s hs ⟨i, his, ih i hi⟩ j hjs

/-- Components through a common index are equal. -/
theorem comp_eq_of_mem (hS : ∀ s ∈ S, ∀ i ∈ s, i < n) {k j : ℕ} (hj : j ∈ comp S n k) (i : ℕ) :
    i ∈ comp S n j ↔ i ∈ comp S n k := by
  have hjn := comp_lt S n hj
  have hsub : ∀ i, i ∈ comp S n j → i ∈ comp S n k :=
    comp_min j (· ∈ comp S n k) (fun s hs hm => comp_closed hS k hs hm) hj
  have hkj : k ∈ comp S n j := by
    by_contra hkj
    have := comp_min k (· ∉ comp S n j) (fun s hs ⟨i, his, hi⟩ i' hi's hi' =>
      hi (comp_closed hS j hs ⟨i', hi's, hi'⟩ i his)) hkj j hj
    exact this (comp_mem_self S n hjn)
  exact ⟨hsub i, comp_min k (· ∈ comp S n j) (fun s hs hm => comp_closed hS j hs hm) hkj i⟩

theorem mem_reps {r : ℕ} : r ∈ reps S n ↔ r < n ∧ ∀ j ∈ comp S n r, r ≤ j := by
  simp [reps, List.all_eq_true]

/-- Every index lies in the component of a representative. -/
theorem exists_rep (hS : ∀ s ∈ S, ∀ i ∈ s, i < n) {k : ℕ} (hk : k < n) :
    ∃ r ∈ reps S n, k ∈ comp S n r := by
  classical
  have hex : ∃ r, r ∈ comp S n k := ⟨k, comp_mem_self S n hk⟩
  set r := Nat.find hex
  have hr : r ∈ comp S n k := Nat.find_spec hex
  refine ⟨r, mem_reps.2 ⟨comp_lt S n hr, fun j hj => ?_⟩, (comp_eq_of_mem hS hr k).2
    (comp_mem_self S n hk)⟩
  exact Nat.find_min' hex ((comp_eq_of_mem hS hr j).1 hj)

/-- Components of distinct representatives are disjoint. -/
theorem rep_eq_of_mem (hS : ∀ s ∈ S, ∀ i ∈ s, i < n) {r r' i : ℕ} (hr : r ∈ reps S n)
    (hr' : r' ∈ reps S n) (hi : i ∈ comp S n r) (hi' : i ∈ comp S n r') : r = r' := by
  have e1 := comp_eq_of_mem hS hi
  have e2 := comp_eq_of_mem hS hi'
  have h1 : r ∈ comp S n r' := (e2 r).1 ((e1 r).2 (comp_mem_self S n (mem_reps.1 hr).1))
  have h2 : r' ∈ comp S n r := (e1 r').1 ((e2 r').2 (comp_mem_self S n (mem_reps.1 hr').1))
  exact le_antisymm ((mem_reps.1 hr).2 r' h2) ((mem_reps.1 hr').2 r h1)

theorem reps_nodup : (reps S n).Nodup :=
  List.Nodup.filter _ List.nodup_range

end Comp

/-! ### The system of a seed -/

section Sys

variable [Fact p.Prime] {d : ℕ} (budget : ℕ) (gens : List FMat) (Ll : List FVec) (u : FVec)

theorem cast_ne_zero_iff {a : ℕ} (ha : a < p) : (a : ZMod p) ≠ 0 ↔ 0 < a := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  constructor
  · intro h; rcases Nat.eq_zero_or_pos a with h0 | h0
    · exact absurd (h0 ▸ dvd_zero p) h
    · exact h0
  · intro h hd; exact absurd (Nat.le_of_dvd h hd) (by omega)

/-- The orbit of the seed. -/
abbrev Ωs : List FVec := orbit p d budget gens u
/-- The greedy basis. -/
abbrev Bs : List FVec := selB p d Ll (Ωs (p := p) (d := d) budget gens u)
/-- The supports. -/
abbrev Ss : List (List ℕ) :=
  (Ωs (p := p) (d := d) budget gens u).map (supp p d Ll (Bs (p := p) (d := d) budget gens Ll u))

omit [Fact p.Prime] in
theorem sysOf_eq : sysOf p d budget gens Ll u =
    (reps (Ss (p := p) (d := d) budget gens Ll u) (Bs (p := p) (d := d) budget gens Ll u).length).map
      fun k => (comp (Ss (p := p) (d := d) budget gens Ll u)
        (Bs (p := p) (d := d) budget gens Ll u).length k).map fun j =>
          (Bs (p := p) (d := d) budget gens Ll u).getD j [] := rfl

omit [Fact p.Prime] in
theorem supp_lt : ∀ s ∈ Ss (p := p) (d := d) budget gens Ll u, ∀ i ∈ s,
    i < (Bs (p := p) (d := d) budget gens Ll u).length := by
  intro s hs i hi
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs
  exact List.mem_range.1 (List.mem_of_mem_filter hi)

/-- The basis vectors. -/
noncomputable def bvec : Fin (Bs (p := p) (d := d) budget gens Ll u).length → Vec p d :=
  fun k => V[d] (Bs (p := p) (d := d) budget gens Ll u)[k]

/-- The orbit vectors. -/
noncomputable def ωvec : Fin (Ωs (p := p) (d := d) budget gens u).length → Vec p d :=
  fun j => V[d] (Ωs (p := p) (d := d) budget gens u)[j]

/-- The coordinates. -/
def cvec (j : Fin (Ωs (p := p) (d := d) budget gens u).length)
    (k : Fin (Bs (p := p) (d := d) budget gens Ll u).length) : ZMod p :=
  (velt (coefs p d Ll (Bs (p := p) (d := d) budget gens Ll u)
    (Ωs (p := p) (d := d) budget gens u)[j]) k : ZMod p)

/-- The classes: the components of the representatives. -/
def clsv (a : Fin (sysOf p d budget gens Ll u).length) :
    Set (Fin (Bs (p := p) (d := d) budget gens Ll u).length) :=
  {k | (k : ℕ) ∈ comp (Ss (p := p) (d := d) budget gens Ll u)
    (Bs (p := p) (d := d) budget gens Ll u).length
    ((reps (Ss (p := p) (d := d) budget gens Ll u)
      (Bs (p := p) (d := d) budget gens Ll u).length).getD a 0)}

theorem mem_supp_iff (j : Fin (Ωs (p := p) (d := d) budget gens u).length) (i : ℕ) :
    i ∈ supp p d Ll (Bs (p := p) (d := d) budget gens Ll u) (Ωs (p := p) (d := d) budget gens u)[j]
      ↔ ∃ h : i < (Bs (p := p) (d := d) budget gens Ll u).length,
        cvec budget gens Ll u j ⟨i, h⟩ ≠ 0 := by
  simp only [supp, List.mem_filter, List.mem_range, decide_eq_true_eq, cvec]
  constructor
  · rintro ⟨hi, hpos⟩
    exact ⟨hi, (cast_ne_zero_iff (velt_coefs_lt _ _ _ _)).2 hpos⟩
  · rintro ⟨hi, hne⟩
    exact ⟨hi, (cast_ne_zero_iff (velt_coefs_lt _ _ _ _)).1 hne⟩

omit [Fact p.Prime] in
theorem sysOf_length : (sysOf p d budget gens Ll u).length = (reps (Ss (p := p) (d := d) budget
    gens Ll u) (Bs (p := p) (d := d) budget gens Ll u).length).length := by
  rw [sysOf_eq, List.length_map]

omit [Fact p.Prime] in
theorem reps_getD_mem (a : Fin (sysOf p d budget gens Ll u).length) :
    (reps (Ss (p := p) (d := d) budget gens Ll u)
      (Bs (p := p) (d := d) budget gens Ll u).length).getD a 0 ∈
    reps (Ss (p := p) (d := d) budget gens Ll u) (Bs (p := p) (d := d) budget gens Ll u).length := by
  have ha := lt_of_lt_of_eq a.2 (sysOf_length budget gens Ll u)
  rw [List.getD_eq_getElem _ _ ha]
  exact List.getElem_mem _

variable {budget gens Ll u}

/-- The hypotheses of an irreducible layer `span Ul / span Ll` and a seed `u ∈ U \ L`. -/
structure SeedHyp (budget : ℕ) (gens : List FMat) (Ll Ul : List FVec) (u : FVec) : Prop where
  hgens : ∀ M ∈ gens, MatOK p d M
  hbudget : p ^ d ≤ budget
  invL : IsInvariant (matGroup p d gens) (vecSpan p d Ll)
  irr : IsIrreducibleRel (matGroup p d gens) (vecSpan p d Ll) (vecSpan p d Ul)
  invU : IsInvariant (matGroup p d gens) (vecSpan p d Ul)
  mem : u ∈ allVecs p d budget
  memU : (V[d] u) ∈ vecSpan p d Ul
  notL : (V[d] u) ∉ vecSpan p d Ll

variable {Ul : List FVec} (hs : SeedHyp (p := p) (d := d) budget gens Ll Ul u)
include hs

theorem SeedHyp.orbit_mem {v : FVec} (hv : v ∈ Ωs (p := p) (d := d) budget gens u) :
    ∃ g ∈ matGroup p d gens, (V[d] v) = (g : Vec p d →ₗ[ZMod p] Vec p d) (V[d] u) :=
  (orbit_spec gens hs.hgens hs.hbudget hs.mem).2.2.1 v hv

theorem SeedHyp.orbit_U {v : FVec} (hv : v ∈ Ωs (p := p) (d := d) budget gens u) :
    (V[d] v) ∈ vecSpan p d Ul := by
  obtain ⟨g, hg, e⟩ := hs.orbit_mem hv
  rw [e]; exact hs.invU g hg _ hs.memU

theorem SeedHyp.orbit_notL {v : FVec} (hv : v ∈ Ωs (p := p) (d := d) budget gens u) :
    (V[d] v) ∉ vecSpan p d Ll := by
  obtain ⟨g, hg, e⟩ := hs.orbit_mem hv
  intro hL
  apply hs.notL
  have := hs.invL _ (Subgroup.inv_mem _ hg) _ hL
  rwa [e, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Module.End.one_eq_id, LinearMap.id_apply] at this

/-- The orbit spans `U` modulo `L`. -/
theorem SeedHyp.span_orbit : vecSpan p d Ul ≤ vecSpan p d Ll ⊔
    Submodule.span (ZMod p) {x | ∃ v ∈ Ωs (p := p) (d := d) budget gens u, (V[d] v) = x} := by
  set W := vecSpan p d Ll ⊔
    Submodule.span (ZMod p) {x | ∃ v ∈ Ωs (p := p) (d := d) budget gens u, (V[d] v) = x}
  have hWinv : IsInvariant (matGroup p d gens) W := by
    intro g hg w hw
    have hle : W ≤ W.comap (g : Vec p d →ₗ[ZMod p] Vec p d) := by
      refine sup_le (fun x hx => hs.invL g hg x hx |> fun h => ?_) (Submodule.span_le.2 ?_)
      · exact Submodule.mem_sup_left h
      · rintro _ ⟨v, hv, rfl⟩
        obtain ⟨w', hw', e⟩ := orbit_closed gens hs.hgens hs.hbudget hs.mem hg hv
        show (g : Vec p d →ₗ[ZMod p] Vec p d) (V[d] v) ∈ W
        rw [← e]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨w', hw', rfl⟩)
    exact hle hw
  have hWU : W ≤ vecSpan p d Ul := sup_le hs.irr.1.le (Submodule.span_le.2 fun _ ⟨v, hv, e⟩ =>
    e ▸ hs.orbit_U hv)
  rcases hs.irr.2 W hWinv le_sup_left hWU with h | h
  · exfalso
    have hu := (orbit_spec gens hs.hgens hs.hbudget hs.mem).2.1
    apply hs.notL
    rw [← h]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨u, hu, rfl⟩)
  · exact h.ge

/-- **The data of the system of a seed satisfy `ClsHyp`.** -/
theorem sys_clsHyp : ClsHyp (vecSpan p d Ll) (vecSpan p d Ul) (bvec budget gens Ll u)
    (ωvec budget gens u) (cvec budget gens Ll u) (clsv budget gens Ll u) := by
  have hsel := selB_spec (p := p) (d := d) Ll (Ωs (p := p) (d := d) budget gens u)
  have hS := supp_lt (p := p) (d := d) budget gens Ll u
  have hBΩ : ∀ k : Fin (Bs (p := p) (d := d) budget gens Ll u).length,
      (Bs (p := p) (d := d) budget gens Ll u)[k] ∈ Ωs (p := p) (d := d) budget gens u :=
    fun k => hsel.1.subset (List.getElem_mem _)
  refine ⟨hsel.2.1, fun k => ?_, fun j => ?_, fun k => hs.orbit_U (hBΩ k), ?_, hs.irr.1.le,
    fun k => ?_, fun a a' haa => ?_, fun a => ?_, fun a j hj k hk => ?_, fun a T hT hmeet => ?_⟩
  · obtain ⟨j, hj, e⟩ := List.getElem_of_mem (hBΩ k)
    exact ⟨⟨j, hj⟩, by simp only [ωvec, bvec]; exact congrArg _ e⟩
  · exact coefs_spec Ll _ _ (hsel.2.2 _ (List.getElem_mem _))
  · refine hs.span_orbit.trans (sup_le le_sup_left (Submodule.span_le.2 ?_))
    rintro _ ⟨v, hv, rfl⟩
    have h1 := hsel.2.2 v hv
    have hle : vecSpan p d Ll ⊔ vecSpan p d (selB p d Ll (Ωs (p := p) (d := d) budget gens u)) ≤
        vecSpan p d Ll ⊔ Submodule.span (ZMod p) (Set.range (bvec budget gens Ll u)) :=
      sup_le_sup_left (by rw [vecSpan, spanVecs_eq_span_range]; exact le_rfl) _
    exact hle h1
  · obtain ⟨r, hr, hkr⟩ := exists_rep hS k.2
    obtain ⟨a, ha, e⟩ := List.getElem_of_mem hr
    refine ⟨⟨a, by rw [sysOf_length]; exact ha⟩, ?_⟩
    show (k : ℕ) ∈ comp _ _ _
    rw [List.getD_eq_getElem _ _ ha, e]
    exact hkr
  · rw [Set.disjoint_left]
    intro k hk hk'
    apply haa
    have h1 := reps_getD_mem budget gens Ll u a
    have h2 := reps_getD_mem budget gens Ll u a'
    have := rep_eq_of_mem hS h1 h2 hk hk'
    have ha := lt_of_lt_of_eq a.2 (sysOf_length budget gens Ll u)
    have ha' := lt_of_lt_of_eq a'.2 (sysOf_length budget gens Ll u)
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ ha'] at this
    exact Fin.ext ((reps_nodup (S := Ss (p := p) (d := d) budget gens Ll u)
      (n := (Bs (p := p) (d := d) budget gens Ll u).length)).getElem_inj_iff.1 this)
  · have h1 := reps_getD_mem budget gens Ll u a
    have hr := (mem_reps.1 h1).1
    exact ⟨⟨_, hr⟩, comp_mem_self _ _ hr⟩
  · obtain ⟨k, hka, hk0⟩ := hj
    have hs' : supp p d Ll (Bs (p := p) (d := d) budget gens Ll u)
        (Ωs (p := p) (d := d) budget gens u)[j] ∈ Ss (p := p) (d := d) budget gens Ll u :=
      List.mem_map_of_mem (List.getElem_mem _)
    have hk1 := (mem_supp_iff budget gens Ll u j k).2 ⟨k.2, hk0⟩
    have hk2 := (mem_supp_iff budget gens Ll u j _).2 ⟨_, hk⟩
    exact comp_closed hS _ hs' ⟨k, hk1, hka⟩ _ hk2
  · obtain ⟨k, hka, hkT⟩ := hmeet
    have h1 := reps_getD_mem budget gens Ll u a
    let T' : ℕ → Prop := fun i => ∃ h : i < (Bs (p := p) (d := d) budget gens Ll u).length,
      (⟨i, h⟩ : Fin _) ∈ T
    have hT' : ∀ s ∈ Ss (p := p) (d := d) budget gens Ll u, (∃ i ∈ s, T' i) → ∀ i ∈ s, T' i := by
      intro s hs' ⟨i, his, hi⟩ i' hi's
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs'
      obtain ⟨j, hjΩ, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨hi1, hi2⟩ := (mem_supp_iff budget gens Ll u ⟨j, hjΩ⟩ i).1 his
      obtain ⟨hi'1, hi'2⟩ := (mem_supp_iff budget gens Ll u ⟨j, hjΩ⟩ i').1 hi's
      obtain ⟨_, hiT⟩ := hi
      exact ⟨hi'1, hT ⟨j, hjΩ⟩ ⟨⟨i, hi1⟩, hiT, hi2⟩ _ hi'2⟩
    intro k' hk'
    have hk'k : (k' : ℕ) ∈ comp _ _ (k : ℕ) := (comp_eq_of_mem hS hka _).2 hk'
    obtain ⟨_, hk'T⟩ := comp_min (k : ℕ) T' hT' ⟨k.2, hkT⟩ _ hk'k
    exact hk'T

end Sys

end GroupIso.MatrixGroup.Alg
