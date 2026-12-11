import GroupIso.Deg2.Alg.Correct

/-!
# Combining the coset answers of a split

`rewrite:common-algorithm` (R3(d)–(e)), `rewrite:step-flag` (R1(c)–(e)), `prelim:transporter-unions` (`transport:union`) and
`transport:fiber`. During a split the continuation keeps the combined answer `acc` of
the cosets processed so far (`AccInv`): its witness lies in the transporter, its generators in the
source stabilizer, and every solution in a processed coset is reached from the witness by the
generators. A coset whose quotient call or fibre call is empty has no solution (`accInv_skip`,
`accInv_fib`); otherwise its answer `r_j a_j b ⟨gs⟩` is added (`addPiece`). After the last coset
the combined answer is the complete transporter (`post_final`).
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

variable (A : Algs) (R : RootPar)

/-- **The context of a split** of the call `f` with tag `0` (R1) or `1` (R3): the call is valid
with `Q ≠ 0`, and the plan satisfies the specifications of `step_flag` or `step_split`. -/
structure SplitCtx (f : CallSt) (tag : ℕ) : Prop where
  pre : Pre f R
  m_pos : 1 ≤ mOf f
  tag_le : tag ≤ 1
  ok : SplitOK R f (planOf A tag f) (qA A tag) (fA A tag)
  w0 : tag = 0 → SplitW R f (planOf A tag f) (qA A tag) (fA A tag) 1 1 ∧
    (planOf A tag f).1.length = 1 ∧ 1 ≤ mOf (qOf A tag f 0) ∧ mOf (qOf A tag f 0) < mOf f
  w1 : tag = 1 → SplitW R f (planOf A tag f) (qA A tag) (fA A tag) (3 * R.r - 1) (3 * R.r) ∧
    (planOf A tag f).1.length ≤ 2 ^ bnum f ∧ 3 * R.r ≤ bnum f

/-- **The combined answer after `j` cosets** of a split of `f`. -/
structure AccInv (f : CallSt) (tag j : ℕ) (acc : TransOut) : Prop where
  ok : ∀ w gs, acc = some (w, gs) → gs.length ≤ R.L * R.L ∧ PermsOK R.m (w :: gs) ∧
    decPerm R.m w ∈ tr f R.m ∧
      ∀ l ∈ gs, decPerm R.m l ∈ grp f R.m ∧ decPerm R.m w * decPerm R.m l ∈ tr f R.m
  cov : ∀ j' < j, ∀ r, PermRep R.m ((planOf A tag f).1.getD j' []) r →
    ∀ h ∈ grp (qOf A tag f 0) R.m, r * h ∈ tr f R.m →
      ∃ w gs, acc = some (w, gs) ∧ (decPerm R.m w)⁻¹ * (r * h) ∈ genGroup R.m gs

variable {A R} {f : CallSt} {tag j : ℕ}

theorem accInv_zero : AccInv A R f tag 0 none where
  ok w gs h := by simp at h
  cov j' hj' := absurd hj' (Nat.not_lt_zero _)

theorem smallAns_of_accInv {acc : TransOut} (h : AccInv A R f tag j acc) : SmallAns R acc :=
  fun w gs hacc => by
    obtain ⟨hlen, hperm, -⟩ := h.ok w gs hacc
    exact ⟨hperm, hlen⟩

/-- The solutions in the coset `j` are found in the transporter of its quotient call. -/
theorem mem_tr_quot (hc : SplitCtx A R f tag) (hj : j < (planOf A tag f).1.length) {r h}
    (hr : PermRep R.m ((planOf A tag f).1.getD j []) r) (hh : h ∈ grp (qOf A tag f 0) R.m)
    (hrh : r * h ∈ tr f R.m) : h ∈ tr (qOf A tag f j) R.m :=
  (hc.ok.quot j hj).2.2 r hr h hh hrh

/-- A coset whose quotient call is empty has no solution. -/
theorem accInv_skip (hc : SplitCtx A R f tag) (hj : j < (planOf A tag f).1.length)
    {acc : TransOut} (hacc : AccInv A R f tag j acc) (hq : Post (qOf A tag f j) R none) :
    AccInv A R f tag (j + 1) acc := by
  refine ⟨hacc.ok, fun j' hj' r hr h hh hrh => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
  · exact hacc.cov j' hj' r hr h hh hrh
  · have hgq : grp (qOf A tag f j') R.m = grp (qOf A tag f 0) R.m := (hc.ok.quot j' hj).2.1
    exact absurd (mem_tr_quot hc hj hr hh hrh) (hq.1 h (hgq ▸ hh))

/-- The data of a nonempty quotient answer `a K` of the coset `j` and its fibre `φ`. -/
theorem fib_facts (hc : SplitCtx A R f tag) (hj : j < (planOf A tag f).1.length)
    {aj : List ℕ} {gsa : List (List ℕ)} (hq : Post (qOf A tag f j) R (some (aj, gsa)))
    {r : Equiv.Perm (Fin R.m)} (hr : PermRep R.m ((planOf A tag f).1.getD j []) r) :
    ∃ a, PermRep R.m aj a ∧ genGroup R.m gsa ≤ grp (qOf A tag f 0) R.m ∧
      grp (fOf A tag f j (aj, gsa)) R.m = genGroup R.m gsa ∧
      tr (fOf A tag f j (aj, gsa)) R.m = {k | k ∈ genGroup R.m gsa ∧ r * a * k ∈ tr f R.m} ∧
      Pre (fOf A tag f j (aj, gsa)) R ∧
      ∀ h ∈ grp (qOf A tag f 0) R.m, r * h ∈ tr f R.m →
        a⁻¹ * h ∈ genGroup R.m gsa ∧ r * a * (a⁻¹ * h) ∈ tr f R.m := by
  have hgq : grp (qOf A tag f j) R.m = grp (qOf A tag f 0) R.m := (hc.ok.quot j hj).2.1
  obtain ⟨hpre, hgrp, htr⟩ := hc.ok.fib j hj aj gsa hq
  obtain ⟨⟨a, ha, haH, haT, gsa', hgsa, hgsaK, hcl⟩, -⟩ := hq
  have hK : genGroup R.m gsa ≤ grp (qOf A tag f 0) R.m := by
    rw [← closure_eq_genGroup hgsa, Subgroup.closure_le]
    intro g hg; exact hgq ▸ hgsaK g hg
  refine ⟨a, ha, hK, hgrp, htr r a hr ha, hpre, fun h hh hrh => ?_⟩
  have hhq := mem_tr_quot hc hj hr hh hrh
  have : a⁻¹ * h ∈ Subgroup.closure {g | g ∈ gsa'} := (hcl _).2
    ⟨(grp _ _).mul_mem ((grp _ _).inv_mem haH) (hgq ▸ hh), by rwa [mul_inv_cancel_left]⟩
  rw [closure_eq_genGroup hgsa] at this
  exact ⟨this, by rwa [mul_assoc, mul_inv_cancel_left]⟩

/-- **Adding the answer of a coset** (`rewrite:step-split` and `transport:union`). -/
theorem accInv_fib (hc : SplitCtx A R f tag) (hj : j < (planOf A tag f).1.length)
    {acc : TransOut} (hacc : AccInv A R f tag j acc) (hsg : SgOK A.sg) (hmL : R.m ≤ R.L)
    {aj : List ℕ} {gsa : List (List ℕ)} (hq : Post (qOf A tag f j) R (some (aj, gsa)))
    {b : TransOut} (hb : Post (fOf A tag f j (aj, gsa)) R b) :
    AccInv A R f tag (j + 1) (accAfter A tag f j aj acc b) := by
  have hf := hc.pre
  obtain ⟨r, hr, hrH⟩ := hc.ok.reps j hj
  obtain ⟨a, ha, hK, hgrp, htr, -, hsol⟩ := fib_facts hc hj hq hr
  have hH' : grp (qOf A tag f 0) R.m ≤ grp f R.m := hc.ok.le
  have hTH := tr_subset hf
  have hcm : cmOf f = R.m := hf.m_eq
  -- earlier cosets stay covered when the answer only grows
  have hmono : ∀ (gs gs' : List (List ℕ)), genGroup R.m gs ≤ genGroup R.m gs' →
      ∀ w, (∀ j' < j, ∀ r, PermRep R.m ((planOf A tag f).1.getD j' []) r →
        ∀ h ∈ grp (qOf A tag f 0) R.m, r * h ∈ tr f R.m →
          ∃ w₁ gs₁, acc = some (w₁, gs₁) ∧ (decPerm R.m w₁)⁻¹ * (r * h) ∈ genGroup R.m gs₁) →
      acc = some (w, gs) → ∀ j' < j, ∀ r, PermRep R.m ((planOf A tag f).1.getD j' []) r →
        ∀ h ∈ grp (qOf A tag f 0) R.m, r * h ∈ tr f R.m →
          (decPerm R.m w)⁻¹ * (r * h) ∈ genGroup R.m gs' := by
    intro gs gs' hle w hcov hacc j' hj' r' hr' h hh hrh
    obtain ⟨w₁, gs₁, h1, h2⟩ := hcov j' hj' r' hr' h hh hrh
    rw [hacc] at h1
    cases h1
    exact hle h2
  rcases b with _ | ⟨bw, gsb⟩
  · -- the fibre is empty: the coset has no solution
    refine ⟨hacc.ok, fun j' hj' r' hr' h hh hrh => ?_⟩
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
    -- the stabilizer generators of the coset
    have hF2 : ∀ x, x ∈ genGroup R.m gsb → x ∈ genGroup R.m gsa ∧ r * a * b' * x ∈ tr f R.m := by
      intro x hx
      rw [← closure_eq_genGroup hgsb] at hx
      obtain ⟨hxK, -, hxT⟩ := (hclb x).1 hx
      exact ⟨hxK, by rwa [mul_assoc (r * a)]⟩
    -- every solution of the coset
    have hF3 : ∀ h ∈ grp (qOf A tag f 0) R.m, r * h ∈ tr f R.m →
        (r * a * b')⁻¹ * (r * h) ∈ genGroup R.m gsb := by
      intro h hh hrh
      obtain ⟨hk, hkT⟩ := hsol h hh hrh
      have e : (r * a * b')⁻¹ * (r * h) = b'⁻¹ * (a⁻¹ * h) := by group
      rw [e, ← closure_eq_genGroup hgsb]
      refine (hclb _).2 ⟨(genGroup R.m gsa).mul_mem ((genGroup R.m gsa).inv_mem hbK) hk,
        (genGroup R.m gsa).mul_mem hbK ((genGroup R.m gsa).mul_mem ((genGroup R.m gsa).inv_mem hbK) hk), ?_⟩
      rwa [mul_inv_cancel_left]
    have hwnew : PermRep R.m (permMulL R.m (permMulL R.m ((planOf A tag f).1.getD j []) aj) bw)
        (r * a * b') := permRep_permMulL (permRep_permMulL hr ha) hb'
    have hdw := decPerm_eq hwnew
    -- the new answer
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
        (permMulL R.m (permMulL R.m ((planOf A tag f).1.getD j []) aj) bw)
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
          genGroup R.m gs' ≤ genGroup R.m (compress A.sg R.m (gs0 ++ gsb ++ [q])) :=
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
            have := tr_coset hf hw0T hrab h2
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

/-- **The combined answer of a complete split** is the complete transporter (`rewrite:step-split`, `transport:union`). -/
theorem post_final (hc : SplitCtx A R f tag) {acc : TransOut}
    (hacc : AccInv A R f tag (planOf A tag f).1.length acc) : Post f R acc := by
  have hf := hc.pre
  have hTH := tr_subset hf
  rcases acc with _ | ⟨w, gs⟩
  · refine ⟨fun h hH hT => ?_, fun _ _ h => by cases h⟩
    obtain ⟨j', hj', r, hr, hrh⟩ := hc.ok.cover h hH
    obtain ⟨_, _, h1, -⟩ := hacc.cov j' hj' r hr _ hrh (by rwa [mul_inv_cancel_left])
    cases h1
  · obtain ⟨hlen, hperm, hwT, hgs⟩ := hacc.ok w gs rfl
    have hw := decPerm_permRep (hperm w (List.mem_cons_self ..))
    have hpg : PermsOK R.m gs := fun l hl => hperm l (List.mem_cons_of_mem _ hl)
    set w' := decPerm R.m w
    -- the source stabilizer `{h ∈ H : w' h ∈ T}`
    let S : Subgroup (Equiv.Perm (Fin R.m)) :=
      { carrier := {h | h ∈ grp f R.m ∧ w' * h ∈ tr f R.m}
        one_mem' := ⟨(grp f R.m).one_mem, by rwa [mul_one]⟩
        mul_mem' := fun {x y} hx hy => ⟨(grp f R.m).mul_mem hx.1 hy.1, by
          have := tr_coset hf hx.2 hwT hy.2
          have e : w' * (x * y) = w' * x * w'⁻¹ * (w' * y) := by group
          rwa [e]⟩
        inv_mem' := fun {x} hx => ⟨(grp f R.m).inv_mem hx.1, by
          have := tr_coset hf hwT hx.2 hwT
          have e : w' * x⁻¹ = w' * (w' * x)⁻¹ * w' := by group
          rwa [e]⟩ }
    refine ⟨⟨w', hw, hTH hwT, hwT, gs.map (decPerm R.m), forall₂_decPerm hpg, fun g hg => ?_,
      fun h => ?_⟩, fun _ _ h => by cases h; exact hlen⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact (hgs l hl).1
    · rw [← genGroup_eq_closure_decPerm hpg]
      constructor
      · intro hh
        have : genGroup R.m gs ≤ S := genGroup_le fun l hl σ hσ => by
          rw [← decPerm_eq hσ]; exact hgs l hl
        exact this hh
      · rintro ⟨hH, hT⟩
        obtain ⟨j', hj', r, hr, hrh⟩ := hc.ok.cover (w' * h) ((grp f R.m).mul_mem (hTH hwT) hH)
        obtain ⟨_, _, h1, h2⟩ := hacc.cov j' hj' r hr _ hrh (by rwa [mul_inv_cancel_left])
        cases h1
        rwa [mul_inv_cancel_left, inv_mul_cancel_left] at h2

end GroupIso.Deg2.Alg
