import GroupIso.MTC.Leaves.W7.SQOrbit

/-!
# The semisimple step from its orbits

For `GroupIso.MTC.Leaves.starq_semisimple` (`lem:semisimple-quotient`). Given algorithms for
a fixed factor (`fA`) and for an exchanged pair of factors (`pA`), each satisfying `OrbSpec` on
its orbit, `glueAlg fA pA`:

1. computes the orbit partner `π(j)` of every factor (`piL`);
2. runs `fA` on the factors with `π(j) = j` and `pA` on the pairs `j < π(j)` (`orbRes`);
3. combines the solutions: the component `k` is taken from the solution on the orbit of `k`, whose
   least element is `min(k, π(k))`; it returns `none` if some orbit has no solution;
4. concatenates the generators.

`glueAlg_spec`: the result satisfies `StarQInst.Spec`. The solution is checked factor by factor,
since `τ(w)` on an orbit depends only on `w` there (`tau_agree`). A unitary unit is the product of
its restrictions to the orbits (`uRestr_or`), each unitary (`uRestr_unitary`) and hence generated
by the generators of its orbit.

All proved.
-/

namespace GroupIso.W7MTC

open GroupIso.MTC.Leaves GroupIso.W8ClOdd

/-! ### The algorithm -/

/-- The result on the orbit with least element `j`: `fA` if `π(j) = j`, `pA` if `j < π(j)`, and an
empty result (with a dummy solution) if `π(j) < j`. -/
def orbRes (fA : StarQInst × ℕ → StarQOut) (pA : StarQInst × ℕ × ℕ → StarQOut) (x : StarQInst)
    (j : ℕ) : StarQOut :=
  if piL x j = j then fA (x, j) else if j < piL x j then pA (x, j, piL x j) else (some [], [])

/-- The results on all factors. -/
def resL (fA : StarQInst × ℕ → StarQOut) (pA : StarQInst × ℕ × ℕ → StarQOut) (x : StarQInst) :
    List StarQOut :=
  (List.range x.sizes.length).map (orbRes fA pA x)

/-- The combined solution: the component `k` from the result on the orbit of `k`. -/
def solL (x : StarQInst) (res : List StarQOut) : List FMat :=
  (List.range x.sizes.length).map fun k =>
    (((res.getD (min k (piL x k)) (none, [])).1.getD []).getD k [])

/-- **The semisimple step from its orbits** (`lem:semisimple-quotient`). -/
def glueAlg (fA : StarQInst × ℕ → StarQOut) (pA : StarQInst × ℕ × ℕ → StarQOut) (x : StarQInst) :
    StarQOut :=
  (if (resL fA pA x).all (fun r => r.1.isSome) then some (solL x (resL fA pA x)) else none,
    (resL fA pA x).flatMap Prod.snd)

/-! ### Lists of generators -/

theorem forall₂_flatMap_exists {α β ι : Type*} (R : α → β → Prop) (L : List ι) (f : ι → List α)
    (P : ι → List β → Prop) (h : ∀ i ∈ L, ∃ bs, List.Forall₂ R (f i) bs ∧ P i bs) :
    ∃ bs, List.Forall₂ R (L.flatMap f) bs ∧ (∀ b ∈ bs, ∃ i ∈ L, ∃ bs', P i bs' ∧ b ∈ bs') ∧
      ∀ i ∈ L, ∃ bs', P i bs' ∧ ∀ b ∈ bs', b ∈ bs := by
  induction L with
  | nil => exact ⟨[], List.Forall₂.nil, by simp, by simp⟩
  | cons i L ih =>
    obtain ⟨bi, hbi, hPi⟩ := h i (List.mem_cons_self ..)
    obtain ⟨bL, hbL, h1, h2⟩ := ih fun i' hi' => h i' (List.mem_cons_of_mem _ hi')
    refine ⟨bi ++ bL, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons]; exact List.rel_append hbi hbL
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact ⟨i, List.mem_cons_self .., bi, hPi, hb⟩
      · obtain ⟨i', hi', bs', hP', hb'⟩ := h1 b hb
        exact ⟨i', List.mem_cons_of_mem _ hi', bs', hP', hb'⟩
    · intro i' hi'
      rcases List.mem_cons.1 hi' with rfl | hi'
      · exact ⟨bi, hPi, fun b hb => List.mem_append_left _ hb⟩
      · obtain ⟨bs', hP', hb'⟩ := h2 i' hi'
        exact ⟨bs', hP', fun b hb => List.mem_append_right _ (hb' b hb)⟩

/-! ### Correctness -/

section Spec

variable {fA : StarQInst × ℕ → StarQOut} {pA : StarQInst × ℕ × ℕ → StarQOut} {x : StarQInst}
  (hfA : ∀ j (hj : j < x.Q.t),
    (∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j, hj⟩)) → OrbSpec x [j] (fA (x, j)))
  (hpA : ∀ j j' (hj : j < x.Q.t) (hj' : j' < x.Q.t), j ≠ j' →
    (∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j', hj'⟩)) →
    OrbSpec x [j, j'] (pA (x, j, j')))
  (hx : SValid x)

/-- The least element `min(k, π(k))` of the orbit of `k`. -/
abbrev rep (x : StarQInst) (k : ℕ) : ℕ := min k (piL x k)

variable {τ : x.Target →+ x.Target} (hτ : x.InvOK τ)

include hx hτ in
theorem piL_lt_g (k : Fin x.Q.t) : piL x k < x.Q.t := (tau_eP_piL_g hx hτ k).1

theorem rep_lt (k : Fin x.Q.t) : rep x k < x.Q.t := lt_of_le_of_lt (min_le_left _ _) k.isLt

include hx hτ in
/-- The orbit of a factor is stable under `π`. -/
theorem rep_piL_g (k : Fin x.Q.t) : rep x (piL x k) = rep x k := by
  have := piL_piL_g hx hτ k
  simp only [rep, this, min_comm]

include hx hτ in
/-- The least element of an orbit is not larger than its partner. -/
theorem rep_le_piL_g (k : Fin x.Q.t) : rep x k ≤ piL x (rep x k) := by
  rcases le_total (k : ℕ) (piL x k) with h | h
  · rw [rep, min_eq_left h]; exact h
  · rw [rep, min_eq_right h]
    have := piL_piL_g hx hτ k
    rw [this]; exact h

include hx hτ in
/-- The idempotent of an orbit is `τ`-stable. -/
theorem tau_eP_rep_g (j : ℕ) : τ (eP x fun k => rep x k = j) = eP x fun k => rep x k = j :=
  tau_eP_inv_g hτ hx _ fun k k' hk' hk => by
    rw [← hk]
    have h := rep_piL_g hx hτ k
    rw [← hk'] at h
    exact h

include hx hτ in
/-- The members of the orbit with least element `j`. -/
theorem mem_orb_iff_g (j : Fin x.Q.t) (hj : (j : ℕ) ≤ piL x j) (k : Fin x.Q.t) :
    ((k : ℕ) ∈ (if piL x j = j then [(j : ℕ)] else [(j : ℕ), piL x j]) ↔ rep x k = j) := by
  have hjj := piL_piL_g hx hτ j
  have hkk := piL_piL_g hx hτ k
  split_ifs with h
  · rw [List.mem_singleton]
    constructor
    · intro hk; rw [rep, hk, h, min_self]
    · intro hk
      rcases le_total (k : ℕ) (piL x k) with h' | h'
      · rw [rep, min_eq_left h'] at hk; exact hk
      · rw [rep, min_eq_right h'] at hk
        rw [← hkk, hk, h]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (hk | hk)
      · rw [rep, hk]; exact min_eq_left hj
      · have : piL x k = j := by
          have := congrArg (piL x) hk
          rw [hjj] at this; exact this
        rw [rep, this, hk]; exact min_eq_right hj
    · intro hk
      rcases le_total (k : ℕ) (piL x k) with h' | h'
      · rw [rep, min_eq_left h'] at hk; exact Or.inl hk
      · rw [rep, min_eq_right h'] at hk
        right
        rw [← hk, hkk]

include hfA hpA hx hτ in
/-- **The result on the orbit with least element `j` satisfies `OrbSpec`.** -/
theorem orbRes_spec_g (j : Fin x.Q.t) (hj : (j : ℕ) ≤ piL x j) :
    OrbSpec x (if piL x j = j then [(j : ℕ)] else [(j : ℕ), piL x j]) (orbRes fA pA x j) := by
  have hlt := piL_lt_g hx hτ j
  unfold orbRes
  split_ifs with h h'
  · refine hfA j j.isLt fun τ' hτ' => ?_
    obtain ⟨h1, e1⟩ := tau_eP_piL_g hx hτ' j
    rw [e1]
    exact eP_congr fun k => by rw [Fin.ext_iff, Fin.ext_iff]; simp only [h]
  · refine hpA j (piL x j) j.isLt hlt (fun h'' => h h''.symm) fun τ' hτ' => ?_
    obtain ⟨h1, e1⟩ := tau_eP_piL_g hx hτ' j
    exact e1
  · exact absurd (lt_of_le_of_ne hj (fun h'' => h h''.symm)) h'

include hfA hpA hx in
/-- **Correctness of the semisimple step from its orbits.** -/
theorem glueAlg_spec_g : x.Spec (glueAlg fA pA x) := by
  intro τ hτ
  have hR : ∀ j : ℕ, j < x.Q.t → (resL fA pA x).getD j (none, []) = orbRes fA pA x j :=
    fun j hj => getD_range_map x.sizes.length _ _ hj
  have hrepF : ∀ k : Fin x.Q.t, ∃ j : Fin x.Q.t, (j : ℕ) = rep x k ∧ (j : ℕ) ≤ piL x j :=
    fun k => ⟨⟨rep x k, rep_lt k⟩, rfl, rep_le_piL_g hx hτ k⟩
  constructor
  · -- the solution
    by_cases hall : (resL fA pA x).all (fun r => r.1.isSome) = true
    · have hsome : ∀ j : ℕ, j < x.Q.t → ∃ W, (orbRes fA pA x j).1 = some W := fun j hj => by
        have := List.all_eq_true.1 hall (orbRes fA pA x j)
          (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
        exact Option.isSome_iff_exists.1 this
      have hcomp : ∀ k : Fin x.Q.t, x.decT (solL x (resL fA pA x)) k =
          x.decT ((orbRes fA pA x (rep x k)).1.getD []) k := fun k => by
        rw [decT_apply, decT_apply, solL, getD_range_map x.sizes.length _ _ k.isLt,
          hR _ (rep_lt k)]
      have hspecO : ∀ k : Fin x.Q.t, IsUnit (x.decT ((orbRes fA pA x (rep x k)).1.getD [])) ∧
          ∀ k' : Fin x.Q.t, rep x k' = rep x k →
            (τ (x.decT ((orbRes fA pA x (rep x k)).1.getD [])) *
              x.decT ((orbRes fA pA x (rep x k)).1.getD [])) k' = x.decT x.h k' := fun k => by
        obtain ⟨j, hj, hjle⟩ := hrepF k
        obtain ⟨W, hW⟩ := hsome j j.isLt
        have hs := (orbRes_spec_g hfA hpA hx hτ j hjle τ hτ).1
        rw [hW] at hs
        rw [← hj, hW, Option.getD_some]
        refine ⟨hs.1, fun k' hk' => hs.2 k' ((mem_orb_iff_g hx hτ j hjle k').2 hk')⟩
      simp only [glueAlg, hall, ite_true]
      refine ⟨Pi.isUnit_iff.2 fun k => ?_, funext fun k => ?_⟩
      · rw [hcomp k]; exact Pi.isUnit_iff.1 (hspecO k).1 k
      · rw [Pi.mul_apply, hcomp k, tau_agree hτ (fun k' => rep x k' = rep x k)
          (tau_eP_rep_g hx hτ _) (fun k' hk' => by rw [hcomp k', hk']) k rfl, ← Pi.mul_apply]
        exact (hspecO k).2 k rfl
    · have hall' := Bool.eq_false_iff.2 hall
      rw [List.all_eq_false] at hall'
      obtain ⟨r, hr, hnone⟩ := hall'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
      have hj := List.mem_range.1 hj
      simp only [glueAlg, hall, Bool.false_eq_true, ite_false]
      rintro ⟨y, hy⟩
      by_cases hjle : j ≤ piL x j
      · have hs := (orbRes_spec_g hfA hpA hx hτ ⟨j, hj⟩ hjle τ hτ).1
        rw [Option.not_isSome_iff_eq_none.1 hnone] at hs
        exact hs ⟨y, fun k _ => congrFun hy k⟩
      · have : orbRes fA pA x j = (some [], []) := by
          unfold orbRes
          rw [ite_eq_right (fun h => hjle (le_of_eq h.symm)), ite_eq_right (fun h => hjle h.le)]
        rw [this] at hnone
        exact hnone rfl
  · -- the generators
    obtain ⟨us, hus, h1, h2⟩ := forall₂_flatMap_exists
      (fun (l : List FMat) (u : x.Targetˣ) => x.decT l = u) (List.range x.sizes.length)
      (fun j => (orbRes fA pA x j).2)
      (fun j bs => (∀ u ∈ bs, τ u * u = 1) ∧ (∀ hj : j < x.Q.t, j ≤ piL x j →
        ∀ u : x.Targetˣ, τ u * u = 1 → (∀ k : Fin x.Q.t, rep x k ≠ j → (u : x.Target) k = 1) →
          u ∈ Subgroup.closure {v | v ∈ bs})) (fun j hj => by
        have hj := List.mem_range.1 hj
        by_cases hjle : j ≤ piL x j
        · obtain ⟨bs, hbs, hb1, hb2⟩ := (orbRes_spec_g hfA hpA hx hτ ⟨j, hj⟩ hjle τ hτ).2
          refine ⟨bs, hbs, fun u hu => (hb1 u hu).1, fun _ _ u hu hsupp => hb2 u hu fun k hk => ?_⟩
          exact hsupp k fun h => hk ((mem_orb_iff_g hx hτ ⟨j, hj⟩ hjle k).2 h)
        · have : orbRes fA pA x j = (some [], []) := by
            unfold orbRes
            rw [ite_eq_right (fun h => hjle (le_of_eq h.symm)), ite_eq_right (fun h => hjle h.le)]
          rw [this]
          exact ⟨[], List.Forall₂.nil, by simp, fun _ h => absurd h hjle⟩)
    refine ⟨us, ?_, fun u hu => ?_, fun u hu => ?_⟩
    · simp only [glueAlg, resL, List.flatMap_map]
      exact hus
    · obtain ⟨j, -, bs', hP, hb⟩ := h1 u hu
      exact hP.1 u hb
    · have key : ∀ n, uRestr u (fun k => rep x k < n) ∈ Subgroup.closure {v | v ∈ us} := by
        intro n
        induction n with
        | zero =>
          rw [uRestr_false u _ fun k h => Nat.not_lt_zero _ h]
          exact Subgroup.one_mem _
        | succ n ih =>
          by_cases hn : n < x.Q.t ∧ n ≤ piL x n
          · rw [uRestr_or u (fun k : Fin x.Q.t => rep x k = n) (fun k : Fin x.Q.t => rep x k < n) _
              (fun k => by omega) (fun k h1 h2 => by omega)]
            refine Subgroup.mul_mem _ ?_ ih
            obtain ⟨bs', hP, hsub⟩ := h2 n (List.mem_range.2 hn.1)
            refine Subgroup.closure_mono (fun v hv => hsub v hv) (hP.2 hn.1 hn.2 _
              (uRestr_unitary hτ u hu _ (tau_eP_rep_g hx hτ n)) fun k hk => uRestr_apply_neg u hk)
          · have hne : ∀ k : Fin x.Q.t, rep x k ≠ n := fun k hk =>
              hn ⟨hk ▸ rep_lt k, hk ▸ rep_le_piL_g hx hτ k⟩
            have : (fun k : Fin x.Q.t => rep x k < n + 1) = fun k : Fin x.Q.t => rep x k < n :=
              funext fun k => propext ⟨fun h => lt_of_le_of_ne (Nat.lt_succ_iff.1 h) (hne k),
                fun h => Nat.lt_succ_of_lt h⟩
            rw [this]; exact ih
      have := key x.Q.t
      rwa [uRestr_true u _ fun k => rep_lt k] at this

end Spec

/-! ### The same statements in characteristic two -/

section Valid

variable {x : StarQInst} (hx : x.Valid) {τ : x.Target →+ x.Target} (hτ : x.InvOK τ)
include hx hτ

end Valid

section ValidSpec

variable {fA : StarQInst × ℕ → StarQOut} {pA : StarQInst × ℕ × ℕ → StarQOut}
  (hfA : ∀ x j, x.Valid → ∀ hj : j < x.Q.t,
    (∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j, hj⟩)) → OrbSpec x [j] (fA (x, j)))
  (hpA : ∀ x j j', x.Valid → ∀ (hj : j < x.Q.t) (hj' : j' < x.Q.t), j ≠ j' →
    (∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j', hj'⟩)) →
    OrbSpec x [j, j'] (pA (x, j, j')))
  {x : StarQInst} (hx : x.Valid)

include hfA hpA hx in
/-- **The result on the orbit with least element `j` satisfies `OrbSpec`.** -/
theorem orbRes_spec {τ : x.Target →+ x.Target} (hτ : x.InvOK τ) (j : Fin x.Q.t)
    (hj : (j : ℕ) ≤ piL x j) :
    OrbSpec x (if piL x j = j then [(j : ℕ)] else [(j : ℕ), piL x j]) (orbRes fA pA x j) :=
  orbRes_spec_g (fun j hj h => hfA x j hx hj h)
    (fun j j' hj hj' hne h => hpA x j j' hx hj hj' hne h)
    (SValid.of_valid hx) hτ j hj

include hfA hpA hx in
/-- **Correctness of the semisimple step from its orbits.** -/
theorem glueAlg_spec : x.Spec (glueAlg fA pA x) :=
  glueAlg_spec_g (fun j hj h => hfA x j hx hj h)
    (fun j j' hj hj' hne h => hpA x j j' hx hj hj' hne h)
    (SValid.of_valid hx)

end ValidSpec

end GroupIso.W7MTC
