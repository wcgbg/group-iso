import GroupIso.ThreeTensor.TTI2.Deep.G5.Find
import GroupIso.ThreeTensor.TTI2.Deep.G4.Main

/-!
# Step G5: the algorithm and its correctness

Step G5 of Algorithm `tensor:algorithm` (`tensor:G5`) and `tensor:balanced-subspace`
(`tensor:G4-proof`): if an argument `V_k ≅ X^{⊕ m}` carries `m ≥ 2` copies of a large natural
module (`findK5`), let `L` be the sum of the first `⌊m/2⌋` copies; enumerate the orbit `H · L`
with representatives `u` and the stabilizer `K = Stab_H(L)`; in each coset `uK`, the restricted
comparison `(tensor:restricted-call)` (`W5Deep.rCall`) is split along `L`, as in Steps G1 and G4:
the quotient call compares the top layer `V_k/L`, the fibre call the bottom layer `L`
(`W5Deep.qCallG`, `W5Deep.fCallG`, the split of Step G4).

* `g5A C`, `fib5A C`: the step for the threshold constant `C` (`T_cl = p^{C d}`) and its fibre
  builder.
* `G5Layers`: the shape of its plans: in each coset, the quotient call and the fibre calls are the
  two layers of a split of one argument, each of dimension at most `2 dim V_k / 3` in that
  argument, and they carry the original spaces.
* `g5_correct`: on every initialized call satisfying the invariant, a plan of `g5A C` is correct
  and has the shape `G5Layers`. The correctness needs no structure theory: the plan splits along a
  listed subspace `L` in the cosets of its stabilizer, which the search has enumerated completely
  (`findK5` tests the dimensions and the length of the search).
-/

namespace GroupIso.W6Deep

open Matrix Module
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL instM permInvL permRep_permInvL genGroup_le
  closure_eq_genGroup)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan plQ plR SplitOK tr_subsetT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (membA membA_spec)
open GroupIso.W5Deep (rCall qCallG fCallG GSplit tinv_rCall fibIn_rCall tr_rCall carries_rCall
  Rep4)

/-! ### The algorithm -/

/-- A succinct generating set of `K = Stab_H(L)` for the subspace `L` of Step G5. -/
noncomputable def gK5 (I : QTMTInst) (k : ℕ) : List (List ℕ) := gensKL5 I k (subL5 I k)

/-- The representatives `u_j = t_j⁻¹` of the left cosets `u_j K` (the orbit `H · L`). -/
noncomputable def repsL5 (f : CallSt) (k : ℕ) : List (List ℕ) :=
  (orbL5 f.1 k (subL5 f.1 k)).map (permInvL f.1.m)

/-- **The plan of Step G5** on the argument `k`: the representatives `u_j`, and for each the
comparison on the top layer `V_k/L` of the restricted comparison on `u_j K`. -/
noncomputable def plan5 (f : CallSt) (k : ℕ) : TPlan :=
  (repsL5 f k, (repsL5 f k).map fun u => qCallG (rCall f u (gK5 f.1 k)) k (subL5 f.1 k))

/-- **Step G5** (`tensor:G5`) for the threshold constant `C`: split an argument with
repeated copies of a large natural module by the orbit of the sum `L` of the first half of the
copies; `none` if no argument passes the test. -/
noncomputable def g5A (C : ℕ) (f : CallSt) : Option TLoc :=
  (findK5 C f).elim none fun k => some (some (plan5 f k), none)

/-- **The fibre builder of Step G5**: after the answer `x.2.2 = (a, gs)` of the quotient call of
the coset `x.2.1`, the comparison on the bottom layer `L` of the restricted comparison. -/
noncomputable def fib5A (C : ℕ) (x : GroupIso.ThreeTensor.TTI.FibIn) : CallSt :=
  (findK5 C x.1).elim (trivFib x) fun k =>
    fCallG membA (rCall x.1 ((repsL5 x.1 k).getD x.2.1 []) (gK5 x.1.1 k), 0, x.2.2) k
      (subL5 x.1.1 k)

/-! ### The shape of the plans -/

/-- **The shape of a plan of Step G5** (`tensor:G5` and `tensor:balanced-subspace`,
`tensor:G4-proof`): for an argument `k` with `dim V_k > 0`, in each coset the quotient call is a layer
of a split of `V_k`, the fibre calls after its complete answers are the complementary layers,
both have dimension at most `2 dim V_k / 3` in the argument `k`, and the children carry the
original spaces. -/
def G5Layers (R : TRoot) (fib : GroupIso.ThreeTensor.TTI.FibIn → CallSt) (f : CallSt) (o : TLoc) :
    Prop :=
  ∀ pl, o.1 = some pl → ∃ k < 3, 0 < f.1.d k ∧ ∀ j < pl.1.length,
    (QLayer f (plQ f pl j) k ∧ 3 * (plQ f pl j).1.d k ≤ 2 * f.1.d k ∧
        CarriesOrig R f (plQ f pl j)) ∧
      ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
        FLayer f (plQ f pl j) (fib (f, j, (a, gs))) k ∧
          3 * (fib (f, j, (a, gs))).1.d k ≤ 2 * f.1.d k ∧ CarriesOrig R f (fib (f, j, (a, gs)))

/-! ### Correctness -/

variable {R : TRoot}

/-- **Step G5 is correct** (`tensor:G5`, `tensor:G4-proof`): on every initialized call satisfying
the invariant, a plan of `g5A C` is a correct plan of the shape `G5Layers`. -/
theorem g5_correct (C : ℕ) : ∀ (R : TRoot) (f : CallSt), TInv R f → Initialized f →
    ∀ o, g5A C f = some o → LocCorrect R (TInv R) (fib5A C) f o ∧ G5Layers R (fib5A C) f o := by
  intro R f hf hi o ho
  cases hk5 : findK5 C f with
  | none => simp [g5A, hk5] at ho
  | some k =>
  simp only [g5A, hk5, Option.elim_some, Option.some.injEq] at ho
  subst ho
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  have hm : f.1.m = R.m := hf.ok.2
  obtain ⟨hk, htest⟩ := findK5_spec hk5
  obtain ⟨hl0, hld, hl3, hq3, hd0⟩ := test5_dims htest
  have hN := test5_orbit htest
  obtain ⟨ρ, hρ⟩ := hv.rep
  set Ls := subL5 f.1 k
  obtain ⟨L', hL', hP, hL0, -, hcov⟩ := orbit_spec5 hf k Ls hρ hN
  obtain ⟨hKp, hKg, hKl, hKH⟩ := gensKL5_spec hf k Ls hρ hN
  set gK := gK5 f.1 k
  replace hKp : PermsOK f.1.m gK := hKp
  replace hKg : genGroup f.1.m gK = stabD5 k Ls ρ := hKg
  replace hKl : gK.length ≤ f.1.m * f.1.m := hKl
  replace hKH : ∀ l ∈ gK, ∀ σ, PermRep f.1.m l σ → σ ∈ f.1.H := hKH
  have hlenO : (orbL5 f.1 k Ls).length = L'.length := hL'.length_eq
  -- the representatives
  have hrep : ∀ j < L'.length, PermRep f.1.m ((repsL5 f k).getD j []) (L'.getD j 1)⁻¹ ∧
      (L'.getD j 1)⁻¹ ∈ f.1.H := by
    intro j hj
    have h := (List.forall₂_iff_get.1 hL').2 j (hlenO ▸ hj) hj
    simp only [List.get_eq_getElem] at h
    rw [repsL5, List.getD_eq_getElem _ _ (by simp [Ls, hlenO, hj]), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
    exact ⟨permRep_permInvL h.1, f.1.H.inv_mem h.2⟩
  have hgKlen : gK.length ≤ R.L * R.L := by
    calc gK.length ≤ f.1.m * f.1.m := hKl
      _ ≤ R.L * R.L := by rw [hm]; exact Nat.mul_le_mul hf.m_le hf.m_le
  -- the restricted comparisons
  set rC : ℕ → CallSt := fun j => rCall f ((repsL5 f k).getD j []) gK
  have hrT : ∀ j < L'.length, TInv R (rC j) := fun j hj =>
    tinv_rCall hf (hrep j hj).1 (hrep j hj).2 hKp hKH hgKlen
  have hgs : ∀ j < L'.length, GSplit R (rC j) k Ls := by
    intro j hj
    have hF := fibIn_rCall hf (hrep j hj).1 (hrep j hj).2 hKp hKH
    obtain ⟨hind, hwf⟩ : GroupIso.MatrixGroup.Alg.IsBasisL (p := pOf f) (f.1.d k) Ls :=
      ⟨FpLA.spanBasis_linearIndependent _ _, FpLA.spanBasis_wellFormed _ _⟩
    refine ⟨hrT j hj, hi, hk, hind, hwf, hl0, hld, fun ρr hρr g u hu => ?_⟩
    obtain rfl := GroupIso.Deg2.Alg.rep_unique hρr
      (GroupIso.Deg2.Alg2.resRep_ok hv hf.ok.1.2.1 membA_spec hF hρ)
    have hgK : g.1 ∈ stabD5 k Ls ρ := by rw [← hKg]; exact g.2
    obtain ⟨hgH, hmap⟩ := (mem_stabD5 k Ls ρ g.1).1 hgK
    have h2 : ρ k ⟨g.1, hgH⟩ *ᵥ u ∈ GroupIso.MatrixGroup.vecSpan (pOf f) (f.1.d k) Ls := by
      rw [← hmap]; exact ⟨u, hu, rfl⟩
    exact h2
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  have hlenP : (plan5 f k).1.length = L'.length := by simp [plan5, repsL5, Ls, hlenO]
  have hplQ : ∀ j < L'.length, plQ f (plan5 f k) j = qCallG (rC j) k Ls := by
    intro j hj
    simp only [plQ, plan5]
    rw [List.getD_eq_getElem _ _ (by simp [repsL5, Ls, hlenO, hj]), List.getElem_map,
      ← List.getD_eq_getElem _ [] (by simp [repsL5, Ls, hlenO, hj])]
  have hfib : ∀ j a gs, fib5A C (f, j, (a, gs)) = fCallG membA (rC j, 0, (a, gs)) k Ls := by
    intro j a gs; simp only [fib5A, hk5, Option.elim_some]; rfl
  have hgrpq : ∀ j < L'.length, grp (plQ f (plan5 f k) j) f.1.m = genGroup f.1.m gK := by
    intro j hj; rw [hplQ j hj]; rfl
  have htrr : ∀ j < L'.length, tr (rC j) f.1.m =
      {x | x ∈ genGroup f.1.m gK ∧ (L'.getD j 1)⁻¹ * x ∈ tr f f.1.m} :=
    fun j hj => (tr_rCall hf (hrep j hj).1 (hrep j hj).2 hKp hKH _ (hrep j hj).1).2
  have hKleH : genGroup f.1.m gK ≤ f.1.H := genGroup_le hKH
  have hL0' : 0 < (plan5 f k).1.length := hlenP ▸ hL0
  refine ⟨⟨fun h => by simp at h, fun pl hpl => ?_⟩, fun pl hpl => ?_⟩
  · obtain rfl : pl = plan5 f k := by simpa using hpl.symm
    refine ⟨hL0', by simp [plan5], ?_, fun j hj => ?_, fun g hg => ?_, fun j hj => ?_,
      fun j hj a gs hpost => ?_⟩
    · rw [hgrpq 0 hL0]; exact hKleH
    · rw [hlenP] at hj; exact ⟨_, (hrep j hj).1, (hrep j hj).2⟩
    · have hgH : g ∈ f.1.H := tr_subsetT hf.ok hg
      obtain ⟨j, hj, hD⟩ := hcov g⁻¹ (f.1.H.inv_mem hgH)
      refine ⟨j, hlenP ▸ hj, _, (hrep j hj).1, ?_⟩
      rw [hgrpq 0 hL0, hKg, inv_inv]
      have := (stabD5 k Ls ρ).inv_mem hD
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
  · obtain rfl : pl = plan5 f k := by simpa using hpl.symm
    refine ⟨k, hk, hd0, fun j hj => ?_⟩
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

end GroupIso.W6Deep
