import GroupIso.ThreeTensor.TTI2.Deep.G4.Restrict

/-!
# Step G4: the algorithm and its correctness

Step G4 of Algorithm `tensor:algorithm` (`tensor:G4`, with the orbit procedure at
`tensor:G5`) and `tensor:balanced-subspace` (`tensor:G4-proof`): if an irreducible argument
`V_k` has a decomposition into `s ≥ 2` blocks permuted by `H` (`findK4`), let `L` be the sum of
the first `⌊s/2⌋` blocks; enumerate the orbit `H · L` with representatives `u` and the stabilizer
`K = Stab_H(L)`; in each coset `uK`, the restricted comparison `(tensor:restricted-call)`
(`rCall`) is split along `L`, as in Step G1: the quotient call compares the top layer `V_k/L`, the
fibre call the bottom layer `L` (`qCallG`, `fCallG`).

* `g4A`, `fib4A`: the step and its fibre builder.
* `g4_correct`: on every initialized call with `N ≠ 0` and irreducible arguments, `g4A` passes
  exactly when no argument has a permuted decomposition, and otherwise returns a correct plan of
  the shape `TTI2.G4Shape`.
-/

namespace GroupIso.W5Deep

open Matrix Module
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL instM permInvL permRep_permInvL genGroup_le
  closure_eq_genGroup)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan plQ plR SplitOK tr_subsetT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (membA membA_spec parOK_of_tinv dims_pos')

/-! ### The algorithm -/

/-- The representatives `u_j = t_j⁻¹` of the left cosets `u_j K` (the orbit `H · L`). -/
noncomputable def repsL (f : CallSt) (k : ℕ) : List (List ℕ) := (orbL f.1 k).map (permInvL f.1.m)

/-- **The plan of Step G4** on the argument `k`: the representatives `u_j`, and for each the
comparison on the top layer `V_k/L` of the restricted comparison on `u_j K`. -/
noncomputable def plan4 (f : CallSt) (k : ℕ) : TPlan :=
  (repsL f k, (repsL f k).map fun u => qCallG (rCall f u (gensKL f.1 k)) k (subL f.1 k))

/-- **Step G4** (`tensor:group-reductions`): split an argument with permuted summands by the orbit of
the balanced subspace `L`; `none` if no argument has a permuted decomposition. -/
noncomputable def g4A (f : CallSt) : Option TLoc :=
  (findK4 f.1).elim none fun k => some (some (plan4 f k), none)

/-- **The fibre builder of Step G4**: after the answer `x.2.2 = (a, gs)` of the quotient call of
the coset `x.2.1`, the comparison on the bottom layer `L` of the restricted comparison. -/
noncomputable def fib4A (x : GroupIso.ThreeTensor.TTI.FibIn) : CallSt :=
  (findK4 x.1.1).elim (trivFib x) fun k =>
    fCallG membA (rCall x.1 ((repsL x.1 k).getD x.2.1 []) (gensKL x.1.1 k), 0, x.2.2) k
      (subL x.1.1 k)

/-! ### Correctness -/

variable {R : TRoot}

theorem g4A_none_iff (f : CallSt) : g4A f = none ↔ findK4 f.1 = none := by
  unfold g4A
  cases findK4 f.1 <;> simp

/-- **Step G4 is correct** (`tensor:group-reductions`, `tensor:G4-proof`). -/
theorem g4_correct : ∀ (R : TRoot) (f : CallSt), TInv R f → Initialized f → ¬ ZeroN f →
    (∀ k < 3, IrredArg f k) →
    (g4A f = none ↔ ∀ k < 3, PrimArg f k) ∧
      ∀ o, g4A f = some o → LocCorrect R (TInv R) fib4A f o ∧ G4Shape R fib4A f o := by
  intro R f hf hi hz hirr
  refine ⟨(g4A_none_iff f).trans (findK4_none_iff hf hz hirr), fun o ho => ?_⟩
  cases hk4 : findK4 f.1 with
  | none => simp [g4A, hk4] at ho
  | some k =>
  simp only [g4A, hk4, Option.elim_some, Option.some.injEq] at ho
  subst ho
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  have hm : f.1.m = R.m := hf.ok.2
  have hk := k4_lt hk4
  have hs2 := k4_two hk4
  obtain ⟨hl0, hld, hl3, hq3, hsd⟩ := half_dims hf hk hz (hirr k hk) hs2
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨L', hL', hP, hL0, hL2, hcov⟩ := orbit_spec hf hz hirr hk4 hρ
  obtain ⟨hKp, hKg, hKl, hKH⟩ := gensKL_spec hf hz hirr hk4 hρ
  set gK := gensKL f.1 k
  set Ls := subL f.1 k
  have hlenO : (orbL f.1 k).length = L'.length := hL'.length_eq
  -- the representatives
  have hrep : ∀ j < L'.length, PermRep f.1.m ((repsL f k).getD j []) (L'.getD j 1)⁻¹ ∧
      (L'.getD j 1)⁻¹ ∈ f.1.H := by
    intro j hj
    have h := (List.forall₂_iff_get.1 hL').2 j (hlenO ▸ hj) hj
    simp only [List.get_eq_getElem] at h
    rw [repsL, List.getD_eq_getElem _ _ (by simp [hlenO, hj]), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
    exact ⟨permRep_permInvL h.1, f.1.H.inv_mem h.2⟩
  have hgKlen : gK.length ≤ R.L * R.L := by
    calc gK.length ≤ f.1.m * f.1.m := hKl
      _ ≤ R.L * R.L := by rw [hm]; exact Nat.mul_le_mul hf.m_le hf.m_le
  -- the restricted comparisons
  set rC : ℕ → CallSt := fun j => rCall f ((repsL f k).getD j []) gK
  have hrT : ∀ j < L'.length, TInv R (rC j) := fun j hj =>
    tinv_rCall hf (hrep j hj).1 (hrep j hj).2 hKp hKH hgKlen
  have hgs : ∀ j < L'.length, GSplit R (rC j) k Ls := by
    intro j hj
    have hF := fibIn_rCall hf (hrep j hj).1 (hrep j hj).2 hKp hKH
    obtain ⟨hind, hwf⟩ := isBasisL_subL (f := f) (k := k)
    refine ⟨hrT j hj, hi, hk, hind, hwf, hl0, hld, fun ρr hρr g u hu => ?_⟩
    obtain rfl := GroupIso.Deg2.Alg.rep_unique hρr
      (GroupIso.Deg2.Alg2.resRep_ok hv hf.ok.1.2.1 membA_spec hF hρ)
    have hgK : g.1 ∈ stabD k ρ := by rw [← hKg]; exact g.2
    obtain ⟨hgH, hmap⟩ := (mem_stabD k ρ g.1).1 hgK
    have h2 : ρ k ⟨g.1, hgH⟩ *ᵥ u ∈ GroupIso.MatrixGroup.vecSpan (pOf f) (f.1.d k) (subL f.1 k) := by
      rw [← hmap]; exact ⟨u, hu, rfl⟩
    exact h2
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  have hlenP : (plan4 f k).1.length = L'.length := by simp [plan4, repsL, hlenO]
  have hplQ : ∀ j < L'.length, plQ f (plan4 f k) j = qCallG (rC j) k Ls := by
    intro j hj
    simp only [plQ, plan4]
    rw [List.getD_eq_getElem _ _ (by simp [repsL, hlenO, hj]), List.getElem_map,
      ← List.getD_eq_getElem _ [] (by simp [repsL, hlenO, hj])]
  have hfib : ∀ j a gs, fib4A (f, j, (a, gs)) = fCallG membA (rC j, 0, (a, gs)) k Ls := by
    intro j a gs; simp only [fib4A, hk4, Option.elim_some]; rfl
  have hgrpq : ∀ j < L'.length, grp (plQ f (plan4 f k) j) f.1.m = genGroup f.1.m gK := by
    intro j hj; rw [hplQ j hj]; rfl
  have htrr : ∀ j < L'.length, tr (rC j) f.1.m =
      {x | x ∈ genGroup f.1.m gK ∧ (L'.getD j 1)⁻¹ * x ∈ tr f f.1.m} :=
    fun j hj => (tr_rCall hf (hrep j hj).1 (hrep j hj).2 hKp hKH _ (hrep j hj).1).2
  have hKleH : genGroup f.1.m gK ≤ f.1.H := genGroup_le hKH
  have hL0' : 0 < (plan4 f k).1.length := hlenP ▸ hL0
  refine ⟨⟨fun h => by simp at h, fun pl hpl => ?_⟩, fun pl hpl => ?_⟩
  · obtain rfl : pl = plan4 f k := by simpa using hpl.symm
    refine ⟨hL0', by simp [plan4], ?_, fun j hj => ?_, fun g hg => ?_, fun j hj => ?_,
      fun j hj a gs hpost => ?_⟩
    · rw [hgrpq 0 hL0]; exact hKleH
    · rw [hlenP] at hj; exact ⟨_, (hrep j hj).1, (hrep j hj).2⟩
    · have hgH : g ∈ f.1.H := tr_subsetT hf.ok hg
      obtain ⟨j, hj, hD⟩ := hcov g⁻¹ (f.1.H.inv_mem hgH)
      refine ⟨j, hlenP ▸ hj, _, (hrep j hj).1, ?_⟩
      rw [hgrpq 0 hL0, hKg, inv_inv]
      have := (stabD k ρ).inv_mem hD
      simpa [_root_.mul_inv_rev] using this
    · rw [hlenP] at hj
      have := (hgs j hj).fact
      obtain ⟨hqT, -, -, -, hqtr⟩ := (hgs j hj).q_props
      refine ⟨hplQ j hj ▸ hqT, by rw [hgrpq j hj, hgrpq 0 hL0], fun r hr h hh hrh => ?_⟩
      obtain rfl := hr.unique (hrep j hj).1
      rw [hplQ j hj]
      apply hqtr
      rw [htrr j hj]
      rw [hgrpq 0 hL0] at hh
      exact ⟨hh, hrh⟩
    · rw [hlenP] at hj
      rw [hplQ j hj] at hpost
      have := (hgs j hj).fact
      obtain ⟨hφT, -, -, hφg, hφtr⟩ := (hgs j hj).fib_props hpost
      rw [hfib]
      refine ⟨hφT, hφg, fun r a' hr ha' => ?_⟩
      obtain rfl := hr.unique (hrep j hj).1
      obtain ⟨⟨a'', ha'', ha''K, -, gs', hgs', hgsK, -⟩, -⟩ := hpost
      obtain rfl := ha''.unique ha'
      have hK : grp (qCallG (rC j) k Ls) f.1.m = genGroup f.1.m gK := rfl
      rw [hK] at ha''K hgsK
      have hgsle : genGroup f.1.m gs ≤ genGroup f.1.m gK := by
        rw [← closure_eq_genGroup hgs', Subgroup.closure_le]
        exact fun g hg => hgsK g hg
      rw [hφtr a'' ha', htrr j hj]
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, -, h⟩; exact ⟨hx, by rwa [mul_assoc]⟩
      · rintro ⟨hx, h⟩; exact ⟨hx, Subgroup.mul_mem _ ha''K (hgsle hx), by rwa [← mul_assoc]⟩
  · obtain rfl : pl = plan4 f k := by simpa using hpl.symm
    refine ⟨k, (blocksK f.1 k).length, hs2, hsd, hlenP ▸ hL2, fun j hj => ?_⟩
    rw [hlenP] at hj
    have := (hgs j hj).fact
    obtain ⟨-, hqC, hqL, hqd, -⟩ := (hgs j hj).q_props
    have hcar : ∀ {q : CallSt}, CarriesOrig ⟨f.1.m, RL⟩ (rC j) q → CarriesOrig ⟨f.1.m, RL⟩ f q :=
      fun hq => carries_rCall hf (hrep j hj).1 (hrep j hj).2 hKp hKH hq
    rw [hplQ j hj]
    refine ⟨⟨⟨hqL.book, hqL.k_lt, hqL.other, hqL.lt⟩, by rw [hqd]; exact hq3, hcar hqC⟩,
      fun a gs hpost => ?_⟩
    obtain ⟨-, hφC, hφL, -, -⟩ := (hgs j hj).fib_props hpost
    rw [hfib]
    refine ⟨⟨⟨hφL.1.book, hφL.1.k_lt, hφL.1.other, hφL.1.lt⟩, hφL.2⟩, ?_, hcar hφC⟩
    have h1 := hφL.2
    rw [hqd] at h1
    have h2 : (fCallG membA (rC j, 0, (a, gs)) k Ls).1.d k = Ls.length := by
      change (rC j).1.d k - Ls.length + _ = (rC j).1.d k at h1
      have := hld
      change Ls.length < (rC j).1.d k at this
      omega
    rw [h2]; exact hl3

end GroupIso.W5Deep
