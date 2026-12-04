import GroupIso.ThreeTensor.TTI.Machine
import GroupIso.Deg2.Alg.Rules

/-!
# Correctness of the machine for the recursive tensor comparison

`tensor:algorithm` (the restricted call, `transport:fiber` and the union return of Algorithm
`tensor:algorithm`), `tensor:cost-recursion` (the three forms of reduction), `tensor:cost-recursion`
(`tensor:algorithm-correctness`) and `tensor:cost-recursion` (`tensor:algorithm-running-time`, in the form of a
potential). Given a local step that is correct on every call satisfying an invariant `Inv`
(`LocOK`), and a potential `pot` that pays for the children of each plan, the machine returns the
complete transporter of every call satisfying `Inv` whose potential is below the fuel
(`solve_correct`).

* `TRoot`: the parameters of a run fixed at its root: the permutation degree `m` and the size
  bound `L` of the answers.
* `CallOK`, `PostT`: the calls are valid degree-3 instances over `F_p` (`def:QTMT-deg3`, the form
  of `tensor:state`), and a correct answer is the complete transporter with at most `L²`
  generators.
* `SplitOK`: a correct plan. Its cosets `r_j H'` cover the transporter; the quotient call of the
  coset `j` has group `H'` and contains every `h ∈ H'` with `r_j h ∈ Trans`; after a complete
  quotient answer `a K`, the fibre call has group `K` and transporter `{k ∈ K : r_j a k ∈ Trans}`
  (`transport:fiber`, and `(tensor:restricted-call)`, `tensor:the-tensor-reductions`).
* `SplitPot`: the potential of the call pays for all its cosets (the recurrences
  `(tensor:cost-recurrences)`, `tensor:cost-recursion`).
* `AccInv`, `accInv_fib`, `post_final`: the union return `(tensor:union-return)` (`tensor:algorithm`), incrementally; the proofs follow `Deg2/Alg/Combine.lean`.
-/

namespace GroupIso.ThreeTensor.TTI

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt Res encRes run cmOf addPiece compress permMulL
  permInvL grp tr instM pOf Rules run_correct SgOK compress_spec permRep_permMulL
  permRep_permInvL permInvL_decPerm closure_eq_genGroup forall₂_decPerm decPerm_permRep
  decPerm_mem_genGroup genGroup_le genGroup_mono permsOK_of_forall₂ trans_coset)

/-! ### Semantics of calls -/

/-- The parameters of a run fixed at its root: the permutation degree `m` of the group encoding
(`struct:permutation-operations`; it is the same in every call) and the bound `L` with at most `L²` stabilizer
generators in every answer. -/
structure TRoot where
  m : ℕ
  L : ℕ

variable (R : TRoot)

/-- **A well-formed call**: a valid degree-3 quotient tensor module transporter instance over
`F_p` (`def:QTMT-deg3`; the inputs of `tensor:state` are of this form, `tensor:state`) whose
group has the permutation degree of the root. -/
def CallOK (f : CallSt) : Prop := f.1.ValidFp 3 ∧ f.1.m = R.m

/-- **A correct answer** for the call `f`: the complete transporter `Trans_{H,α}(x, y)`, as
emptiness or a witness and generators of the source stabilizer (`tensor:state`), with at most
`L²` generators. -/
def PostT (f : CallSt) (out : TransOut) : Prop :=
  TransOutSpec (grp f R.m) (tr f R.m) out ∧ ∀ w gs, out = some (w, gs) → gs.length ≤ R.L * R.L

/-- Answers listing permutations of `Fin m`, with at most `L²` generators. -/
def SmallAnsT (out : TransOut) : Prop :=
  ∀ w gs, out = some (w, gs) → PermsOK R.m (w :: gs) ∧ gs.length ≤ R.L * R.L

section Sem

variable {R} {f : CallSt}

theorem instM_eq (h : f.1.m = R.m) : instM f R.m = f.1 := by
  obtain ⟨⟨fl, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  dsimp only at h
  subst h
  rfl

theorem callOK_valid (hf : CallOK R f) : (instM f R.m).ValidOver (decFp (pOf f)) 3 := by
  rw [instM_eq hf.2]; exact hf.1.2.2

theorem callOK_prime (hf : CallOK R f) : Fact (pOf f).Prime := ⟨hf.1.1⟩

theorem callOK_pair (hf : CallOK R f) : ∃ ρ ch, (instM f R.m).RepOK (decFp (pOf f)) ρ ∧
    (instM f R.m).CocycleOK (decFp (pOf f)) ρ ch := by
  obtain ⟨ρ, hρ⟩ := (callOK_valid hf).rep
  obtain ⟨ch, hch⟩ := (callOK_valid hf).cocycle ρ hρ
  exact ⟨ρ, ch, hρ, hch⟩

/-- The transporter of a call lies in its group. -/
theorem tr_subsetT (hf : CallOK R f) : tr f R.m ⊆ grp f R.m := fun σ hσ => by
  obtain ⟨ρ, ch, hρ, hch⟩ := callOK_pair hf
  obtain ⟨h, rfl, -⟩ := hσ ρ ch hρ hch
  exact h.2

/-- The transporter of a call is closed under `(a, b, c) ↦ a b⁻¹ c`: it is empty or a coset of
the source stabilizer. -/
theorem tr_cosetT (hf : CallOK R f) {a b c : Equiv.Perm (Fin R.m)} (ha : a ∈ tr f R.m)
    (hb : b ∈ tr f R.m) (hc : c ∈ tr f R.m) : a * b⁻¹ * c ∈ tr f R.m := fun ρ ch hρ hch => by
  have := callOK_prime hf
  exact trans_coset (callOK_valid hf) rfl hρ hch (ha ρ ch hρ hch) (hb ρ ch hρ hch)
    (hc ρ ch hρ hch)

/-- Correct answers list permutations. -/
theorem smallAns_of_postT {out : TransOut} (h : PostT R f out) : SmallAnsT R out := by
  intro w gs hout
  subst hout
  obtain ⟨⟨w', hw, -, -, gs', hgs, -, -⟩, hlen⟩ := h
  refine ⟨fun l hl => ?_, hlen w gs rfl⟩
  rcases List.mem_cons.1 hl with rfl | hl
  · exact ⟨w', hw⟩
  · exact permsOK_of_forall₂ hgs l hl

end Sem

/-! ### The specification of the local step -/

/-- **A correct plan** of the call `f` (`tensor:algorithm`, `transport:fiber` at `transport:fiber`),
with `H' =` the group of the first quotient call:

* there is at least one coset, and one quotient call per coset;
* the representatives `r_j` lie in `H ≥ H'`, and the cosets `r_j H'` cover the transporter
  (they need not cover `H`: a step may discard the cosets that fail a necessary condition, as the
  canonical subspaces of Steps T3(a) and T4 do, `tensor:T3`, `tensor:recursive-3-tensor-isomorphism-algorithm-its-analysis`);
* the quotient call of the coset `j` satisfies `Inv`, has group `H'`, and its transporter
  contains every `h ∈ H'` with `r_j h ∈ Trans(f)`;
* after any complete answer `a ⟨gs⟩` of that quotient call, the fibre call satisfies `Inv`, has
  group `⟨gs⟩` and transporter `{k ∈ ⟨gs⟩ : r_j a k ∈ Trans(f)}`. -/
structure SplitOK (Inv : CallSt → Prop) (fib : FibIn → CallSt) (f : CallSt) (pl : TPlan) :
    Prop where
  pos : 0 < pl.1.length
  len : pl.2.length = pl.1.length
  le : grp (plQ f pl 0) R.m ≤ grp f R.m
  reps : ∀ j < pl.1.length, ∃ r, PermRep R.m (plR pl j) r ∧ r ∈ grp f R.m
  cover : ∀ g ∈ tr f R.m, ∃ j < pl.1.length, ∃ r, PermRep R.m (plR pl j) r ∧
    r⁻¹ * g ∈ grp (plQ f pl 0) R.m
  quot : ∀ j < pl.1.length, Inv (plQ f pl j) ∧ grp (plQ f pl j) R.m = grp (plQ f pl 0) R.m ∧
    ∀ r, PermRep R.m (plR pl j) r → ∀ h ∈ grp (plQ f pl 0) R.m, r * h ∈ tr f R.m →
      h ∈ tr (plQ f pl j) R.m
  fib : ∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
    Inv (fib (f, j, (a, gs))) ∧ grp (fib (f, j, (a, gs))) R.m = genGroup R.m gs ∧
    ∀ r a', PermRep R.m (plR pl j) r → PermRep R.m a a' →
      tr (fib (f, j, (a, gs))) R.m = {k | k ∈ genGroup R.m gs ∧ r * a' * k ∈ tr f R.m}

/-- **The potential pays for a plan** (`(tensor:cost-recurrences)`, `tensor:cost-recursion`): with
bounds `W_q` on the potentials of the quotient calls and `W_f` on those of the fibre calls (after
any complete quotient answer), `#cosets · (W_q + W_f + 4) + 2 ≤ pot(f)`. -/
def SplitPot (pot : CallSt → ℕ) (fib : FibIn → CallSt) (f : CallSt) (pl : TPlan) : Prop :=
  ∃ Wq Wf : ℕ, (∀ j < pl.1.length, pot (plQ f pl j) ≤ Wq) ∧
    (∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
      pot (fib (f, j, (a, gs))) ≤ Wf) ∧
    pl.1.length * (Wq + Wf + 4) + 2 ≤ pot f

/-- **The specification of the local step** at the call `f`: a complete answer, or a correct plan
paid for by the potential. -/
def LocOK (Inv : CallSt → Prop) (pot : CallSt → ℕ) (fib : FibIn → CallSt) (f : CallSt)
    (o : TLoc) : Prop :=
  (o.1 = none → PostT R f o.2) ∧
    ∀ pl, o.1 = some pl → SplitOK R Inv fib f pl ∧ SplitPot R pot fib f pl

/-! ### Potential of frames -/

open Classical in
/-- The bounds `(W_q, W_f)` of a plan paid for by the potential (`(0, 0)` otherwise). -/
noncomputable def WP (pot : CallSt → ℕ) (fib : FibIn → CallSt) (f : CallSt) (pl : TPlan) :
    ℕ × ℕ :=
  if h : SplitPot R pot fib f pl then (h.choose, h.choose_spec.choose) else (0, 0)

theorem WP_spec {pot : CallSt → ℕ} {fib : FibIn → CallSt} {f : CallSt} {pl : TPlan}
    (h : SplitPot R pot fib f pl) :
    (∀ j < pl.1.length, pot (plQ f pl j) ≤ (WP R pot fib f pl).1) ∧
    (∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) →
      pot (fib (f, j, (a, gs))) ≤ (WP R pot fib f pl).2) ∧
    pl.1.length * ((WP R pot fib f pl).1 + (WP R pot fib f pl).2 + 4) + 2 ≤ pot f := by
  simp only [WP, h, ↓reduceDIte]
  exact h.choose_spec.choose_spec

variable (S : Steps)

/-- **The potential of a frame**: the potential of a call; for a continuation at the coset `j`,
the bound still to be spent on the remaining cosets (a fibre call when waiting for a quotient
answer, and two calls for every later coset). -/
noncomputable def potF (pot : CallSt → ℕ) (fr : TFrame) : ℕ :=
  fr.2.elim (pot fr.1) fun k =>
    (if k.2.1.isSome then 0 else (WP R pot S.fib fr.1 (planOf S fr.1)).2 + 2) +
      ((planOf S fr.1).1.length - k.1 - 1) *
        ((WP R pot S.fib fr.1 (planOf S fr.1)).1 + (WP R pot S.fib fr.1 (planOf S fr.1)).2 + 4)

/-! ### The combined answer of a plan -/

variable (Inv : CallSt → Prop) (pot : CallSt → ℕ)

/-- **The context of a plan** of the call `f`. -/
structure Ctx (f : CallSt) : Prop where
  inv : Inv f
  ok : CallOK R f
  some_pl : (S.loc f).1 = some (planOf S f)
  split : SplitOK R Inv S.fib f (planOf S f)
  pot : SplitPot R pot S.fib f (planOf S f)

/-- **The combined answer after `j` cosets** of the plan of `f`: its witness lies in the
transporter and its generators in the source stabilizer, and every solution in a processed coset
is reached from the witness by the generators. -/
structure AccInv (f : CallSt) (j : ℕ) (acc : TransOut) : Prop where
  ok : ∀ w gs, acc = some (w, gs) → gs.length ≤ R.L * R.L ∧ PermsOK R.m (w :: gs) ∧
    decPerm R.m w ∈ tr f R.m ∧
      ∀ l ∈ gs, decPerm R.m l ∈ grp f R.m ∧ decPerm R.m w * decPerm R.m l ∈ tr f R.m
  cov : ∀ j' < j, ∀ r, PermRep R.m (plR (planOf S f) j') r →
    ∀ h ∈ grp (plQ f (planOf S f) 0) R.m, r * h ∈ tr f R.m →
      ∃ w gs, acc = some (w, gs) ∧ (decPerm R.m w)⁻¹ * (r * h) ∈ genGroup R.m gs

variable {R S Inv pot} {f : CallSt} {j : ℕ}

theorem accInv_zero : AccInv R S f 0 none where
  ok w gs h := by simp at h
  cov j' hj' := absurd hj' (Nat.not_lt_zero _)

theorem smallAns_of_accInv {acc : TransOut} (h : AccInv R S f j acc) : SmallAnsT R acc :=
  fun w gs hacc => by
    obtain ⟨hlen, hperm, -⟩ := h.ok w gs hacc
    exact ⟨hperm, hlen⟩

/-- A coset whose quotient call is empty has no solution. -/
theorem accInv_skip (hc : Ctx R S Inv pot f) (hj : j < (planOf S f).1.length)
    {acc : TransOut} (hacc : AccInv R S f j acc) (hq : PostT R (plQ f (planOf S f) j) none) :
    AccInv R S f (j + 1) acc := by
  refine ⟨hacc.ok, fun j' hj' r hr h hh hrh => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
  · exact hacc.cov j' hj' r hr h hh hrh
  · have hgq := (hc.split.quot j' hj).2.1
    exact absurd ((hc.split.quot j' hj).2.2 r hr h hh hrh) (hq.1 h (hgq ▸ hh))

/-- The data of a nonempty quotient answer `a K` of the coset `j` and its fibre. -/
theorem fib_facts (hc : Ctx R S Inv pot f) (hj : j < (planOf S f).1.length)
    {aj : List ℕ} {gsa : List (List ℕ)} (hq : PostT R (plQ f (planOf S f) j) (some (aj, gsa)))
    {r : Equiv.Perm (Fin R.m)} (hr : PermRep R.m (plR (planOf S f) j) r) :
    ∃ a, PermRep R.m aj a ∧ genGroup R.m gsa ≤ grp (plQ f (planOf S f) 0) R.m ∧
      grp (S.fib (f, j, (aj, gsa))) R.m = genGroup R.m gsa ∧
      tr (S.fib (f, j, (aj, gsa))) R.m = {k | k ∈ genGroup R.m gsa ∧ r * a * k ∈ tr f R.m} ∧
      Inv (S.fib (f, j, (aj, gsa))) ∧
      ∀ h ∈ grp (plQ f (planOf S f) 0) R.m, r * h ∈ tr f R.m →
        a⁻¹ * h ∈ genGroup R.m gsa ∧ r * a * (a⁻¹ * h) ∈ tr f R.m := by
  have hgq := (hc.split.quot j hj).2.1
  obtain ⟨hpre, hgrp, htr⟩ := hc.split.fib j hj aj gsa hq
  obtain ⟨⟨a, ha, haH, haT, gsa', hgsa, hgsaK, hcl⟩, -⟩ := hq
  have hK : genGroup R.m gsa ≤ grp (plQ f (planOf S f) 0) R.m := by
    rw [← closure_eq_genGroup hgsa, Subgroup.closure_le]
    intro g hg; exact hgq ▸ hgsaK g hg
  refine ⟨a, ha, hK, hgrp, htr r a hr ha, hpre, fun h hh hrh => ?_⟩
  have hhq := (hc.split.quot j hj).2.2 r hr h hh hrh
  have : a⁻¹ * h ∈ Subgroup.closure {g | g ∈ gsa'} := (hcl _).2
    ⟨(grp _ _).mul_mem ((grp _ _).inv_mem haH) (hgq ▸ hh), by rwa [mul_inv_cancel_left]⟩
  rw [closure_eq_genGroup hgsa] at this
  exact ⟨this, by rwa [mul_assoc, mul_inv_cancel_left]⟩

/-- **Adding the answer of a coset** (`(tensor:union-return)`, `tensor:algorithm`, with
`transport:fiber`). -/
theorem accInv_fib (hc : Ctx R S Inv pot f) (hj : j < (planOf S f).1.length)
    {acc : TransOut} (hacc : AccInv R S f j acc) (hsg : SgOK S.sg) (hmL : R.m ≤ R.L)
    {aj : List ℕ} {gsa : List (List ℕ)} (hq : PostT R (plQ f (planOf S f) j) (some (aj, gsa)))
    {b : TransOut} (hb : PostT R (S.fib (f, j, (aj, gsa))) b) :
    AccInv R S f (j + 1) (accAfter S f j aj acc b) := by
  have hf := hc.ok
  obtain ⟨r, hr, hrH⟩ := hc.split.reps j hj
  obtain ⟨a, ha, hK, hgrp, htr, -, hsol⟩ := fib_facts hc hj hq hr
  have hH' : grp (plQ f (planOf S f) 0) R.m ≤ grp f R.m := hc.split.le
  have hTH := tr_subsetT hf
  have hcm : cmOf f = R.m := hf.2
  have hmono : ∀ (gs gs' : List (List ℕ)), genGroup R.m gs ≤ genGroup R.m gs' →
      ∀ w, (∀ j' < j, ∀ r, PermRep R.m (plR (planOf S f) j') r →
        ∀ h ∈ grp (plQ f (planOf S f) 0) R.m, r * h ∈ tr f R.m →
          ∃ w₁ gs₁, acc = some (w₁, gs₁) ∧ (decPerm R.m w₁)⁻¹ * (r * h) ∈ genGroup R.m gs₁) →
      acc = some (w, gs) → ∀ j' < j, ∀ r, PermRep R.m (plR (planOf S f) j') r →
        ∀ h ∈ grp (plQ f (planOf S f) 0) R.m, r * h ∈ tr f R.m →
          (decPerm R.m w)⁻¹ * (r * h) ∈ genGroup R.m gs' := by
    intro gs gs' hle w hcov hacc j' hj' r' hr' h hh hrh
    obtain ⟨w₁, gs₁, h1, h2⟩ := hcov j' hj' r' hr' h hh hrh
    rw [hacc] at h1
    cases h1
    exact hle h2
  rcases b with _ | ⟨bw, gsb⟩
  · refine ⟨hacc.ok, fun j' hj' r' hr' h hh hrh => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
    · exact hacc.cov j' hj' r' hr' h hh hrh
    · rw [hr'.unique hr] at hrh
      obtain ⟨hk, hkT⟩ := hsol h hh hrh
      exact absurd (htr ▸ (⟨hk, hkT⟩ : a⁻¹ * h ∈ {k | k ∈ genGroup R.m gsa ∧ r * a * k ∈ tr f R.m}))
        (hb.1 _ (hgrp ▸ hk))
  · obtain ⟨⟨b', hb', hbK, hbT, gsb', hgsb, hgsbK, hclb⟩, hlenb⟩ := hb
    rw [hgrp] at hbK hgsbK hclb
    rw [htr] at hbT hclb
    obtain ⟨-, hbT⟩ := hbT
    have hpb : PermsOK R.m gsb := permsOK_of_forall₂ hgsb
    have hrab : r * a * b' ∈ tr f R.m := hbT
    have hF2 : ∀ x, x ∈ genGroup R.m gsb → x ∈ genGroup R.m gsa ∧ r * a * b' * x ∈ tr f R.m := by
      intro x hx
      rw [← closure_eq_genGroup hgsb] at hx
      obtain ⟨hxK, -, hxT⟩ := (hclb x).1 hx
      exact ⟨hxK, by rwa [mul_assoc (r * a)]⟩
    have hF3 : ∀ h ∈ grp (plQ f (planOf S f) 0) R.m, r * h ∈ tr f R.m →
        (r * a * b')⁻¹ * (r * h) ∈ genGroup R.m gsb := by
      intro h hh hrh
      obtain ⟨hk, hkT⟩ := hsol h hh hrh
      have e : (r * a * b')⁻¹ * (r * h) = b'⁻¹ * (a⁻¹ * h) := by group
      rw [e, ← closure_eq_genGroup hgsb]
      refine (hclb _).2 ⟨(genGroup R.m gsa).mul_mem ((genGroup R.m gsa).inv_mem hbK) hk,
        (genGroup R.m gsa).mul_mem hbK
          ((genGroup R.m gsa).mul_mem ((genGroup R.m gsa).inv_mem hbK) hk), ?_⟩
      rwa [mul_inv_cancel_left]
    have hwnew : PermRep R.m (permMulL R.m (permMulL R.m (plR (planOf S f) j) aj) bw)
        (r * a * b') := permRep_permMulL (permRep_permMulL hr ha) hb'
    have hdw := decPerm_eq hwnew
    rcases hacc0 : acc with _ | ⟨w0, gs0⟩
    · have hcs := compress_spec hsg hpb
      simp only [accAfter, Option.elim_some, addPiece, Option.elim_none, hcm]
      refine ⟨fun w gs hout => ?_, fun j' hj' r' hr' h hh hrh => ?_⟩
      · cases hout
        refine ⟨hcs.2.2.trans (Nat.mul_le_mul hmL hmL), ?_, by rw [hdw]; exact hrab,
          fun l hl => ?_⟩
        · intro l hl
          rcases List.mem_cons.1 hl with rfl | hl
          · exact ⟨_, hwnew⟩
          · exact hpb l (hcs.1 l hl)
        · have hlg : decPerm R.m l ∈ genGroup R.m gsb :=
            decPerm_mem_genGroup (hcs.1 l hl) (hpb l (hcs.1 l hl))
          obtain ⟨h1, h2⟩ := hF2 _ hlg
          exact ⟨hH' (hK h1), by rw [hdw]; exact h2⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
        · obtain ⟨_, _, h1, -⟩ := hacc.cov j' hj' r' hr' h hh hrh
          rw [hacc0] at h1; cases h1
        · rw [hr'.unique hr] at hrh ⊢
          refine ⟨_, _, rfl, ?_⟩
          rw [hdw, hcs.2.1]
          exact hF3 h hh hrh
    · obtain ⟨hlen0, hperm0, hw0T, hgs0⟩ := hacc.ok w0 gs0 hacc0
      set q := permMulL R.m (permInvL R.m w0)
        (permMulL R.m (permMulL R.m (plR (planOf S f) j) aj) bw)
      have hq' : PermRep R.m q ((decPerm R.m w0)⁻¹ * (r * a * b')) :=
        permRep_permMulL (permInvL_decPerm (hperm0 w0 (List.mem_cons_self ..))) hwnew
      have hpall : PermsOK R.m (gs0 ++ gsb ++ [q]) := by
        intro l hl
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with (hl | hl) | rfl
        · exact hperm0 l (List.mem_cons_of_mem _ hl)
        · exact hpb l hl
        · exact ⟨_, hq'⟩
      have hcs := compress_spec hsg hpall
      have hsub : ∀ gs', (∀ l ∈ gs', l ∈ gs0 ++ gsb ++ [q]) →
          genGroup R.m gs' ≤ genGroup R.m (compress S.sg R.m (gs0 ++ gsb ++ [q])) :=
        fun gs' h' => hcs.2.1 ▸ genGroup_mono h'
      simp only [accAfter, Option.elim_some, addPiece, hcm]
      refine ⟨fun w gs hout => ?_, fun j' hj' r' hr' h hh hrh => ?_⟩
      · cases hout
        refine ⟨hcs.2.2.trans (Nat.mul_le_mul hmL hmL), ?_, hw0T, fun l hl => ?_⟩
        · intro l hl
          rcases List.mem_cons.1 hl with rfl | hl
          · exact hperm0 l (List.mem_cons_self ..)
          · exact hpall l (hcs.1 l hl)
        · have hl' := hcs.1 l hl
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl'
          rcases hl' with (hl' | hl') | rfl
          · exact hgs0 l hl'
          · obtain ⟨h1, h2⟩ := hF2 _ (decPerm_mem_genGroup hl' (hpb l hl'))
            refine ⟨hH' (hK h1), ?_⟩
            have := tr_cosetT hf hw0T hrab h2
            rwa [mul_assoc (decPerm R.m w0), inv_mul_cancel_left] at this
          · rw [decPerm_eq hq']
            refine ⟨(grp f R.m).mul_mem ((grp f R.m).inv_mem (hTH hw0T)) (hTH hrab), ?_⟩
            rwa [mul_inv_cancel_left]
      · refine ⟨_, _, rfl, ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
        · exact hmono gs0 _ (hsub gs0 fun l hl => by simp [hl]) w0
            (fun j'' hj'' => hacc.cov j'' hj'') hacc0 j' hj' r' hr' h hh hrh
        · rw [hr'.unique hr] at hrh ⊢
          have e : (decPerm R.m w0)⁻¹ * (r * h) =
              ((decPerm R.m w0)⁻¹ * (r * a * b')) * ((r * a * b')⁻¹ * (r * h)) := by group
          rw [e]
          refine Subgroup.mul_mem _ ?_ ?_
          · rw [← decPerm_eq hq']
            exact hsub [q] (fun l hl => by simp at hl; simp [hl])
              (decPerm_mem_genGroup (List.mem_singleton_self q) ⟨_, hq'⟩)
          · exact hsub gsb (fun l hl => by simp [hl]) (hF3 h hh hrh)

/-- **The combined answer of a complete plan** is the complete transporter
(`(tensor:union-return)`, `tensor:algorithm`). -/
theorem post_final (hc : Ctx R S Inv pot f) {acc : TransOut}
    (hacc : AccInv R S f (planOf S f).1.length acc) : PostT R f acc := by
  have hf := hc.ok
  have hTH := tr_subsetT hf
  rcases acc with _ | ⟨w, gs⟩
  · refine ⟨fun h hH hT => ?_, fun _ _ h => by cases h⟩
    obtain ⟨j', hj', r, hr, hrh⟩ := hc.split.cover h hT
    obtain ⟨_, _, h1, -⟩ := hacc.cov j' hj' r hr _ hrh (by rwa [mul_inv_cancel_left])
    cases h1
  · obtain ⟨hlen, hperm, hwT, hgs⟩ := hacc.ok w gs rfl
    have hw := decPerm_permRep (hperm w (List.mem_cons_self ..))
    have hpg : PermsOK R.m gs := fun l hl => hperm l (List.mem_cons_of_mem _ hl)
    set w' := decPerm R.m w
    let K : Subgroup (Equiv.Perm (Fin R.m)) :=
      { carrier := {h | h ∈ grp f R.m ∧ w' * h ∈ tr f R.m}
        one_mem' := ⟨(grp f R.m).one_mem, by rwa [mul_one]⟩
        mul_mem' := fun {x y} hx hy => ⟨(grp f R.m).mul_mem hx.1 hy.1, by
          have := tr_cosetT hf hx.2 hwT hy.2
          have e : w' * (x * y) = w' * x * w'⁻¹ * (w' * y) := by group
          rwa [e]⟩
        inv_mem' := fun {x} hx => ⟨(grp f R.m).inv_mem hx.1, by
          have := tr_cosetT hf hwT hx.2 hwT
          have e : w' * x⁻¹ = w' * (w' * x)⁻¹ * w' := by group
          rwa [e]⟩ }
    refine ⟨⟨w', hw, hTH hwT, hwT, gs.map (decPerm R.m), forall₂_decPerm hpg, fun g hg => ?_,
      fun h => ?_⟩, fun _ _ h => by cases h; exact hlen⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact (hgs l hl).1
    · rw [← genGroup_eq_closure_decPerm hpg]
      constructor
      · intro hh
        have : genGroup R.m gs ≤ K := genGroup_le fun l hl σ hσ => by
          rw [← decPerm_eq hσ]; exact hgs l hl
        exact this hh
      · rintro ⟨hH, hT⟩
        obtain ⟨j', hj', r, hr, hrh⟩ := hc.split.cover (w' * h) hT
        obtain ⟨_, _, h1, h2⟩ := hacc.cov j' hj' r hr _ hrh (by rwa [mul_inv_cancel_left])
        cases h1
        rwa [mul_inv_cancel_left, inv_mul_cancel_left] at h2

end GroupIso.ThreeTensor.TTI
