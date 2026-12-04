import GroupIso.Deg2.W6Cl.ShiftModel

/-!
# The scalar-shift tuples in odd characteristic: correctness

The specification of `W5Cl.odd_shifts` for the algorithm `shiftAlg` of `W6Cl/ShiftAlg.lean`
(`family:projected-equation-construction`, with `family:scalar-shifts`):

* every listed vector lies in the correlated scalar subspace `C` (it passes `FpLA.memSpan`);
* every shift realized by an element `g` of `D` is listed: the coordinates of the realized shifts
  of the summands form, for each factor, a path of the factor search with the nonzero solution
  `N = g_i` (`factorSearch_mem`, with the count `countOK`); the forced shifts of the trivial
  summands are those of `trivVec`; at most `∏_i d_i² ≤ budget²` combinations are formed
  (`combineL_mem`), and their sum is the realized shift (`unflat_injective`).
-/

namespace GroupIso.W6Cl

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA

noncomputable section

/-! ### The correlated scalar subspace in coordinates -/

section Rel

variable (M : ModelPres) {P : ℕ} [hP : Fact P.Prime] (hp : ∀ j, (M.S j).field.p = P)
include hp

/-- `unflat` as an additive map. -/
def unflatHom (N : ℕ) : (Fin N → ZMod P) →+ M.Amb where
  toFun := M.unflat
  map_zero' := unflat_zero' M hp
  map_add' := unflat_add' M hp

theorem unflat_mem_relSub {w : Fin M.dim → ZMod P} (hw : w ∈ spanVecs (decFp P) M.dim M.rel) :
    M.unflat w ∈ M.relSub P := by
  refine Submodule.span_induction (p := fun w _ => M.unflat w ∈ M.relSub P) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨r, hr, rfl⟩
    exact AddSubgroup.subset_closure ⟨r, hr, rfl⟩
  · rw [unflat_zero' M hp]; exact AddSubgroup.zero_mem _
  · intro u v _ _ hu hv
    rw [unflat_add' M hp]; exact AddSubgroup.add_mem _ hu hv
  · intro c u _ hu
    have : c • u = c.val • u := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod P), ZMod.natCast_zmod_val]
    rw [this]
    have h2 : M.unflat (c.val • u) = c.val • M.unflat u :=
      (unflatHom M hp M.dim).map_nsmul c.val u
    rw [h2]
    exact AddSubgroup.nsmul_mem _ hu _

theorem exists_span_of_relSub {A : M.Amb} (hA : A ∈ M.relSub P) :
    ∃ w ∈ spanVecs (decFp P) M.dim M.rel, M.unflat w = A := by
  induction hA using AddSubgroup.closure_induction with
  | mem A hA =>
    obtain ⟨r, hr, rfl⟩ := hA
    exact ⟨_, Submodule.subset_span ⟨r, hr, rfl⟩, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, unflat_zero' M hp⟩
  | add A B _ _ hA hB =>
    obtain ⟨u, hu, rfl⟩ := hA
    obtain ⟨v, hv, rfl⟩ := hB
    exact ⟨u + v, Submodule.add_mem _ hu hv, unflat_add' M hp u v⟩
  | neg A _ hA =>
    obtain ⟨u, hu, rfl⟩ := hA
    refine ⟨-u, Submodule.neg_mem _ hu, ?_⟩
    have := unflat_add' M hp (-u) u
    rw [neg_add_cancel, unflat_zero' M hp] at this
    exact eq_neg_of_add_eq_zero_left this.symm

end Rel

/-! ### Sums of shift vectors, summand by summand -/

theorem sum_component {ι : Type*} {α : ι → Type*} [∀ i, AddCommMonoid (α i)] [DecidableEq ι]
    (L : List ι) (hL : L.Nodup) (F : ι → ∀ i, α i) (hF : ∀ j j', j ≠ j' → F j j' = 0) (j' : ι) :
    (L.map F).sum j' = if j' ∈ L then F j' j' else 0 := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ih (List.nodup_cons.1 hL).2]
    by_cases h : j = j'
    · subst h
      simp [(List.nodup_cons.1 hL).1]
    · rw [hF j j' h, zero_add]
      simp [Ne.symm h]

/-! ### The combinations -/

section Comb

variable (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec)

/-- The bound on the number of tuples of factor `i`. -/
def mF (i : ℕ) : ℕ := max (dN J.dims i * dN J.dims i) 1

theorem length_factorSearch (i : ℕ) : (factorSearch J summ rel x y i).length ≤ mF J i := by
  unfold factorSearch
  rw [List.length_map]
  exact (factorSearch_good J summ rel x y i _).1

theorem prod_range_mono (f : ℕ → ℕ) (hf : ∀ i, 1 ≤ f i) {k n : ℕ} (h : k ≤ n) :
    ((List.range k).map f).prod ≤ ((List.range n).map f).prod := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [List.range_succ, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact ih.trans (Nat.le_mul_of_pos_right _ (hf n))

/-- **The combinations contain the sums of tuples of the factors** while their number stays below
`budget²`. -/
theorem combineL_mem (w : ℕ → FVec) (hw : ∀ i < J.dims.length, w i ∈ factorSearch J summ rel x y i)
    (hb : ((List.range J.dims.length).map (mF J)).prod ≤ J.budget * J.budget) :
    (List.range J.dims.length).foldl (fun u i => vecAddP J.field.p (mdimS summ) u (w i))
      (trivVec J.field.p summ rel x y) ∈ combineL J summ rel x y := by
  suffices h : ∀ k ≤ J.dims.length,
      (List.range k).foldl (fun u i => vecAddP J.field.p (mdimS summ) u (w i))
        (trivVec J.field.p summ rel x y) ∈
          (List.range k).foldl (combStep J summ rel x y) [trivVec J.field.p summ rel x y] ∧
      ((List.range k).foldl (combStep J summ rel x y) [trivVec J.field.p summ rel x y]).length ≤
        ((List.range k).map (mF J)).prod from (h _ le_rfl).1
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hpos : ∀ i, 1 ≤ mF J i := fun i => le_max_right _ _
    have hprod : ((List.range (k + 1)).map (mF J)).prod =
        ((List.range k).map (mF J)).prod * mF J k := by
      rw [List.range_succ, List.map_append, List.prod_append]; simp
    have hmono : ((List.range (k + 1)).map (mF J)).prod ≤
        ((List.range J.dims.length).map (mF J)).prod := prod_range_mono _ hpos hk
    set acc := (List.range k).foldl (combStep J summ rel x y) [trivVec J.field.p summ rel x y]
    have hlen : (acc.flatMap fun u => (factorSearch J summ rel x y k).map
        (vecAddP J.field.p (mdimS summ) u)).length ≤ ((List.range (k + 1)).map (mF J)).prod := by
      rw [List.length_flatMap, hprod]
      simp only [List.length_map]
      rw [List.map_const', List.sum_replicate, smul_eq_mul]
      exact Nat.mul_le_mul h2 (length_factorSearch J summ rel x y k)
    have htake : (acc.flatMap fun u => (factorSearch J summ rel x y k).map
        (vecAddP J.field.p (mdimS summ) u)).take (J.budget * J.budget) =
        acc.flatMap fun u => (factorSearch J summ rel x y k).map (vecAddP J.field.p (mdimS summ) u) :=
      List.take_of_length_le (hlen.trans (hmono.trans hb))
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_⟩
    · show _ ∈ (acc.flatMap fun u => (factorSearch J summ rel x y k).map
        (vecAddP J.field.p (mdimS summ) u)).take (J.budget * J.budget)
      rw [htake]
      exact List.mem_flatMap.2 ⟨_, h1, List.mem_map.2 ⟨w k, hw k (by omega), rfl⟩⟩
    · show ((acc.flatMap fun u => (factorSearch J summ rel x y k).map
        (vecAddP J.field.p (mdimS summ) u)).take (J.budget * J.budget)).length ≤ _
      rw [htake, ← List.range_succ]
      exact hlen

theorem prod_range_pow (q : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map fun i => q ^ f i).prod = q ^ ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.sum_append, ih,
      pow_add]
    simp

/-- On a valid instance, `∏_i max(d_i², 1) ≤ budget²`. -/
theorem prod_mF_le [Fact J.field.p.Prime] (hb : J.field.p ^ J.dims.sum ≤ J.budget) :
    ((List.range J.dims.length).map (mF J)).prod ≤ J.budget * J.budget := by
  have hp2 : 2 ≤ J.field.p := (Fact.out : J.field.p.Prime).two_le
  have h1 : ∀ i, mF J i ≤ J.field.p ^ dN J.dims i * J.field.p ^ dN J.dims i := by
    intro i
    have h := (Nat.lt_pow_self (n := dN J.dims i) hp2).le
    have h1 : 1 ≤ J.field.p ^ dN J.dims i := Nat.one_le_pow _ _ (by omega)
    exact max_le (Nat.mul_le_mul h h) (Nat.one_le_iff_ne_zero.2 (by positivity))
  have hsum : ((List.range J.dims.length).map (dN J.dims)).sum = J.dims.sum := by
    congr 1
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    simp only [List.getElem_map, List.getElem_range, dN]
    rw [List.getD_eq_getElem]
  calc ((List.range J.dims.length).map (mF J)).prod
      ≤ ((List.range J.dims.length).map fun i =>
          J.field.p ^ dN J.dims i * J.field.p ^ dN J.dims i).prod :=
        List.prod_le_prod (fun i _ => h1 i)
    _ = J.field.p ^ J.dims.sum * J.field.p ^ J.dims.sum := by
        rw [List.prod_map_mul, prod_range_pow, hsum]
    _ ≤ J.budget * J.budget := Nat.mul_le_mul hb hb

end Comb

end

end GroupIso.W6Cl
