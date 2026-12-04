import GroupIso.ThreeTensor.TTI2.Deep.T.Aug
import GroupIso.ThreeTensor.TTI2.Deep.G4.Restrict
import GroupIso.ThreeTensor.TTI2.Deep.Img

/-!
# Steps T0–T4: the restricted comparisons of a family of candidate cosets

The outcome (ii) of `tensor:tensor-reduction` and Steps T1–T4 of Algorithm
`tensor:algorithm` (`tensor:tensor-reductions`): the candidates for the transporter are covered by
cosets `u_j K` of one subgroup `K = ⟨gs⟩ < H`; in each coset the whole tensor equation is
retained by `(tensor:restricted-call)` (`tensor:the-tensor-reductions`), and the comparison is solved by a
recursive call from Step G1 with the same reference dimensions; the answers are combined by
`(tensor:union-return)` (`tensor:algorithm`); if no coset is left, the answer is emptiness.

In the plan of the machine (`TTI.SplitOK`) the coset `u_j K` is the quotient call
`qT f gs u_j`: the restricted comparison `W5Deep.rCall f u_j gs` (group `K`, transporter
`{h ∈ K : u_j h ∈ Trans(f)}`) with the original spaces listed (`augC`); its complete answer is
the answer for the coset, so the fibre call is the trivial comparison with group the source
stabilizer and `N = 0` (`fibT`, with the bookkeeping of the call: the same reference dimensions,
`tensor:the-tensor-reductions`).

* `CoverOK R f us gs`: the representatives `u_j` and the generators `gs` of `K` lie in `H`,
  there are at most `L²` generators (succinct generating sets, `tensor:group-local-bounds`), and the
  cosets `u_j K` cover the transporter of `f`.
* `locT f us gs`: the local output: emptiness if there is no coset, the plan otherwise.
* `locT_correct`, `locT_keep`, `locT_shape`: on an initialized call satisfying the invariant, the
  output is correct (`LocCorrect`), its children keep the bookkeeping and the prime (`G5Keep`),
  and, when `|K| ≤ |H|/2` on the original spaces, they make the progress of `G5Shape`: the
  quotient calls keep the argument dimensions, carry the original spaces and have a group of at
  most half the order; the fibre calls have `N = 0`.
-/

namespace GroupIso.W11DeepT

open Matrix
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL instM genGroup_le closure_eq_genGroup
  permsOK_of_forall₂)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan FibIn plQ plR SplitOK tr_subsetT
  rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (imgCard origCard G5Keep)
open GroupIso.W5Deep (rCall tinv_rCall tr_rCall carries_rCall)

/-! ### Definitions -/

/-- **The trivial fibre of a candidate coset** (`tensor:algorithm`): the trivial comparison with
group `⟨gs⟩` (the source stabilizer of the coset) and `N = 0`, with the bookkeeping of the call. -/
def fibT (x : FibIn) : CallSt := (trivInst x.1.1 x.2.2.2, x.1.2)

/-- **The comparison in the coset `u ⟨gs⟩`** (`(tensor:restricted-call)`, `tensor:the-tensor-reductions`),
with the original spaces listed. -/
noncomputable def qT (f : CallSt) (gs : List (List ℕ)) (u : List ℕ) : CallSt :=
  augC (rCall f u gs)

/-- The plan of the cosets `u ⟨gs⟩`, `u ∈ us`. -/
noncomputable def planT (f : CallSt) (us gs : List (List ℕ)) : TPlan := (us, us.map (qT f gs))

/-- **The local output for a family of candidate cosets** `u ⟨gs⟩`, `u ∈ us` (`tensor:algorithm`):
emptiness if the family is empty, otherwise the plan of the restricted comparisons. -/
noncomputable def locT (f : CallSt) (us gs : List (List ℕ)) : TLoc :=
  if us.length = 0 then (none, none) else (some (planT f us gs), none)

/-- **A family of candidate cosets** `u ⟨gs⟩`, `u ∈ us`, for the call `f`: representatives and
generators in `H`, at most `L²` generators, and the cosets cover the transporter. -/
structure CoverOK (R : TRoot) (f : CallSt) (us gs : List (List ℕ)) : Prop where
  reps : ∀ u ∈ us, ∃ σ, PermRep f.1.m u σ ∧ σ ∈ f.1.H
  perms : PermsOK f.1.m gs
  gsH : ∀ l ∈ gs, ∀ σ, PermRep f.1.m l σ → σ ∈ f.1.H
  len : gs.length ≤ R.L * R.L
  cover : ∀ g ∈ tr f R.m, ∃ u ∈ us, ∃ r, PermRep R.m u r ∧ r⁻¹ * g ∈ genGroup R.m gs

/-! ### The trivial fibre -/

variable {R : TRoot}

theorem zeroN_fibT (x : FibIn) : ZeroN (fibT x) :=
  (Submodule.eq_bot_iff _).2 fun v _ => trivInst_vec x.1.1 x.2.2.2 v

theorem callOK_fibT {x : FibIn} (hf : TInv R x.1) (hgs : PermsOK R.m x.2.2.2) :
    CallOK R (fibT x) :=
  ⟨trivInst_valid hf.ok.1 (hf.ok.2 ▸ hgs), hf.ok.2⟩

/-- **The trivial fibre of a candidate coset satisfies the invariant.** -/
theorem tinv_fibT {x : FibIn} (hf : TInv R x.1) (hi : Initialized x.1)
    (hgs : PermsOK R.m x.2.2.2) (hlen : x.2.2.2.length ≤ R.L * R.L) : TInv R (fibT x) := by
  have hL : 1 ≤ R.L := le_trans (hf.ok.1.1.one_lt.le) hf.p_le
  have hb := bookOK_of_init hf hi
  refine ⟨callOK_fibT hf hgs, Or.inl ⟨rfl, hL⟩, rfl, rfl, hf.m_le, hf.p_le, hlen,
    by simpa [fibT, trivInst] using hlen, by simp [fibT, trivInst], Or.inr ⟨hb.len, hb.rest,
      fun i _ => by simp [fibT, trivInst_d], hb.ref_le, hb.pd_le⟩⟩

/-- **The trivial fibre has the whole group as transporter.** -/
theorem tr_fibT {x : FibIn} (hf : TInv R x.1) (hgs : PermsOK R.m x.2.2.2) :
    tr (fibT x) R.m = genGroup R.m x.2.2.2 :=
  tr_eq_grp (callOK_fibT hf hgs) (zeroN_fibT x)

/-! ### The restricted comparisons -/

section Coset

variable {f : CallSt} {us gs : List (List ℕ)}

theorem qT_book (u : List ℕ) : (qT f gs u).2 = f.2 := rfl

theorem pOf_qT (u : List ℕ) : pOf (qT f gs u) = pOf f := rfl

theorem grp_qT (u : List ℕ) (m : ℕ) : grp (qT f gs u) m = genGroup m gs := rfl

theorem qT_d (u : List ℕ) {i : ℕ} (hi : i < 3) : (qT f gs u).1.d i = f.1.d i :=
  augI_d _ hi

variable (hf : TInv R f) (hi : Initialized f) (hc : CoverOK R f us gs)
include hf hi hc

theorem tinv_qT {u : List ℕ} (hu : u ∈ us) : TInv R (qT f gs u) := by
  obtain ⟨u', hu', huH⟩ := hc.reps u hu
  exact tinv_augC (tinv_rCall hf hu' huH hc.perms hc.gsH hc.len) hi

omit hi in
theorem tr_qT {u : List ℕ} (hu : u ∈ us) (r : Equiv.Perm (Fin R.m)) (hr : PermRep R.m u r) :
    tr (qT f gs u) R.m = {x | x ∈ genGroup R.m gs ∧ r * x ∈ tr f R.m} := by
  obtain ⟨u', hu', huH⟩ := hc.reps u hu
  rw [qT, tr_augC (tinv_rCall hf hu' huH hc.perms hc.gsH hc.len)]
  exact (tr_rCall hf hu' huH hc.perms hc.gsH r hr).2

omit hi in
theorem carries_qT {u : List ℕ} (hu : u ∈ us) : CarriesOrig R f (qT f gs u) := by
  obtain ⟨u', hu', huH⟩ := hc.reps u hu
  exact carries_rCall hf hu' huH hc.perms hc.gsH
    (carries_augC (tinv_rCall hf hu' huH hc.perms hc.gsH hc.len))

omit hi in
theorem rep_mem {u : List ℕ} (hu : u ∈ us) : ∃ r, PermRep R.m u r ∧ r ∈ grp f R.m := by
  have hm : f.1.m = R.m := hf.ok.2
  obtain ⟨u', hu', huH⟩ := hc.reps u hu
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm ⊢
  subst hm
  exact ⟨u', hu', huH⟩

omit hi in
theorem gs_le : genGroup R.m gs ≤ grp f R.m := by
  have hm : f.1.m = R.m := hf.ok.2
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm ⊢
  subst hm
  exact genGroup_le hc.gsH

omit hi in
theorem gs_perms : PermsOK R.m gs := hf.ok.2 ▸ hc.perms

end Coset

/-! ### Correctness -/

variable {f : CallSt} {us gs : List (List ℕ)}

theorem locT_nil (h : us.length = 0) : locT f us gs = (none, none) := by
  simp [locT, h]

theorem locT_cons (h : us.length ≠ 0) : locT f us gs = (some (planT f us gs), none) := by
  simp [locT, h]

theorem planT_getD {j : ℕ} (hj : j < us.length) :
    plQ f (planT f us gs) j = qT f gs (us.getD j []) ∧ plR (planT f us gs) j = us.getD j [] := by
  refine ⟨?_, rfl⟩
  simp only [plQ, planT]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

theorem getD_mem {j : ℕ} (hj : j < us.length) : us.getD j [] ∈ us := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

/-- **The local output of a family of candidate cosets is correct** (`tensor:algorithm`): on an
initialized call satisfying the invariant, emptiness if no coset is left, otherwise a correct
plan: the restricted comparisons `qT f gs u_j` satisfy the invariant, have group `⟨gs⟩` and
transporters `{h ∈ ⟨gs⟩ : u_j h ∈ Trans(f)}`, and the trivial fibres `fibT` complete them. -/
theorem locT_correct (hf : TInv R f) (hi : Initialized f) (hc : CoverOK R f us gs) :
    LocCorrect R (TInv R) fibT f (locT f us gs) := by
  by_cases h0 : us.length = 0
  · rw [locT_nil h0]
    refine ⟨fun _ => ⟨fun g _ hg => ?_, fun w gs' h => by simp at h⟩, fun pl h => by simp at h⟩
    obtain ⟨u, hu, -⟩ := hc.cover g hg
    rw [List.length_eq_zero_iff] at h0
    simp [h0] at hu
  rw [locT_cons h0]
  refine ⟨fun h => by simp at h, fun pl hpl => ?_⟩
  simp only [Option.some.injEq] at hpl
  subst hpl
  have hpos : 0 < us.length := Nat.pos_of_ne_zero h0
  have hg0 : grp (plQ f (planT f us gs) 0) R.m = genGroup R.m gs := by
    rw [(planT_getD hpos).1, grp_qT]
  refine ⟨hpos, by simp [planT], ?_, fun j hj => ?_, fun g hg => ?_, fun j hj => ?_,
    fun j hj a gs' hpost => ?_⟩
  all_goals try replace hj : j < us.length := hj
  · rw [hg0]; exact gs_le hf hc
  · rw [(planT_getD hj).2]; exact rep_mem hf hc (getD_mem hj)
  · obtain ⟨u, hu, r, hr, hrg⟩ := hc.cover g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    refine ⟨j, hj, r, ?_, by rw [hg0]; exact hrg⟩
    rw [(planT_getD hj).2, List.getD_eq_getElem _ _ hj]; exact hr
  · obtain ⟨hq, -⟩ := planT_getD (f := f) (gs := gs) hj
    rw [hq]
    refine ⟨tinv_qT hf hi hc (getD_mem hj), by rw [grp_qT, hg0], fun r hr h hh hrh => ?_⟩
    rw [(planT_getD hj).2] at hr
    rw [tr_qT hf hc (getD_mem hj) r hr]
    rw [hg0] at hh
    exact ⟨hh, hrh⟩
  · obtain ⟨hq, -⟩ := planT_getD (f := f) (gs := gs) hj
    rw [hq] at hpost
    obtain ⟨⟨a'', ha'', ha''K, ha''T, gs'', hgs'', hgsK, hcl⟩, hlen⟩ := hpost
    have hpgs : PermsOK R.m gs' := permsOK_of_forall₂ hgs''
    refine ⟨tinv_fibT hf hi hpgs (hlen a gs' rfl), rfl, fun r a' hr ha' => ?_⟩
    rw [(planT_getD hj).2] at hr
    obtain rfl := ha''.unique ha'
    rw [tr_fibT hf hpgs]
    ext k
    refine ⟨fun hk => ⟨hk, ?_⟩, fun hk => hk.1⟩
    rw [← closure_eq_genGroup hgs''] at hk
    have h1 := ((hcl k).1 hk).2
    rw [tr_qT hf hc (getD_mem hj) r hr] at h1
    rw [mul_assoc]
    exact h1.2

/-- **The children of a family of candidate cosets keep the bookkeeping and the prime**
(`tensor:the-tensor-reductions`: the recursive calls use the same reference dimensions). -/
theorem locT_keep {g : CallSt → TLoc} (hg : g f = locT f us gs) : G5Keep R g fibT f := by
  intro pl hpl
  rw [hg] at hpl
  by_cases h0 : us.length = 0
  · rw [locT_nil h0] at hpl; simp at hpl
  rw [locT_cons h0] at hpl
  simp only [Option.some.injEq] at hpl
  subst hpl
  refine ⟨fun j hj => ?_, fun j hj a gs' _ => ⟨rfl, rfl⟩⟩
  rw [(planT_getD (by simpa [planT] using hj)).1]
  exact ⟨rfl, rfl⟩

/-- **The children of a family of candidate cosets make progress** (`tensor:tensor-reduction`(ii)): when the image of `K = ⟨gs⟩` on the original spaces has at most half the
order of that of `H`, every quotient call keeps the argument dimensions, carries the original
spaces and has a group of at most half the order, and every fibre call has `N = 0`. The
conclusion is `W3Deep.G5Shape R g fibT f` (`TTI2/Deep/Steps.lean`), unfolded, so that this file
does not import the dispatcher of the remaining steps. -/
theorem locT_shape (hf : TInv R f) (hc : CoverOK R f us gs)
    (hhalf : 2 * imgCard R f (genGroup R.m gs) ≤ origCard R f) {g : CallSt → TLoc}
    (hg : g f = locT f us gs) :
    ∀ pl, (g f).1 = some pl →
      (∀ j < pl.1.length, SmallerNow (plQ f pl j) ∨
        ((∀ i < 3, (plQ f pl j).1.d i ≤ f.1.d i) ∧ CarriesOrig R f (plQ f pl j) ∧
          2 * imgCard R f (grp (plQ f pl j) R.m) ≤ origCard R f)) ∧
      ∀ j < pl.1.length, ∀ a gs', PostT R (plQ f pl j) (some (a, gs')) →
        SmallerNow (fibT (f, j, (a, gs'))) ∨ ZeroN (fibT (f, j, (a, gs'))) := by
  intro pl hpl
  rw [hg] at hpl
  by_cases h0 : us.length = 0
  · rw [locT_nil h0] at hpl; simp at hpl
  rw [locT_cons h0] at hpl
  simp only [Option.some.injEq] at hpl
  subst hpl
  refine ⟨fun j hj => ?_, fun j hj a gs' _ => Or.inr (zeroN_fibT _)⟩
  have hj' : j < us.length := by simpa [planT] using hj
  rw [(planT_getD hj').1]
  exact Or.inr ⟨fun i hi3 => (qT_d _ hi3).le, carries_qT hf hc (getD_mem hj'),
    by rw [grp_qT]; exact hhalf⟩

end GroupIso.W11DeepT
