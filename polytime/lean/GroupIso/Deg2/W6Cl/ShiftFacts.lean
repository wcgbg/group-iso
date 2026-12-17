import GroupIso.Deg2.W6Cl.ShiftSpec
import GroupIso.Deg2.W6Cl.ShiftReal

/-!
# The scalar-shift tuples in odd characteristic: facts on the target model

Facts on the target model used by the correctness of `shiftAlg` (`family:projected-equation-construction`, with the
odd target models of `family:odd-target-models`):

* `decMat_xMat`, `dec_forcedL`: the first copies read by the algorithm decode to the first copies
  of the flattened vectors (times `Iᵀ`);
* `fst_zero_of_inactive`: on a summand where every relation vanishes on the first copy, `C` has
  zero first copies;
* `exists_rel_ne_of_active`: on an active summand some relation has a nonzero first copy;
* `mem_sigma_iff'`: the elements of `Σ` are scalar in the first copies and zero in the second;
* `natGL_mem_initB`: the action of `D` on `V_i` lies in the double commutant.
-/

namespace GroupIso.W6Cl

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA

noncomputable section

/-- `BasicOK` determines the action (as `W5Cogen.basicOK_unique`). -/
theorem basicOK_unique' {I : ReprRedInst} {F : FieldPres} {a : ℕ} {src : Option (ℕ × Bool)}
    {E : FMat} {ρ ρ' : I.grp →* GL (Fin a) F.K} (h : I.BasicOK F a src E ρ)
    (h' : I.BasicOK F a src E ρ') : ρ = ρ' := by
  match src, h, h' with
  | none, h, h' => ext1 g; rw [h g, h' g]
  | some (i, δ), ⟨_, hb, hρ⟩, ⟨_, _, hρ'⟩ =>
    ext1 g
    refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun c => ?_))
    obtain ⟨v, rfl⟩ := hb.2 c
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← hρ, ← hρ']

theorem mul_idR_transpose_apply {L : Type*} [Field L] {a b : ℕ} (X : Matrix (Fin a) (Fin b) L)
    (r c : Fin a) (hc : (c : ℕ) < b) :
    (X * (idR (L := L) a b)ᵀ : Matrix (Fin a) (Fin a) L) r c = X r ⟨c, hc⟩ := by
  simp only [Matrix.mul_apply, transpose_apply, idR, scalarRect]
  rw [Finset.sum_eq_single ⟨c, hc⟩]
  · simp
  · intro k _ hk
    rw [ite_eq_right (fun h => hk (Fin.ext h.symm)), mul_zero]
  · simp

section Model

variable (M : ModelPres) {P : ℕ} [hP : Fact P.Prime]

/-- **The first copy read by the algorithm** (`xMat`, an `a × a` matrix over the summand field)
is the first copy of the flattened vector times `Iᵀ`. -/
theorem decMat_xMat [∀ j, Fact (M.S j).field.p.Prime]
    [∀ j, Fact (Irreducible (M.S j).field.toPoly)] (j : Fin M.s) (_hV : (M.S j).field.Valid) (hp : (M.S j).field.p = P)
    (x : FVec) (hab : (M.S j).a ≤ (M.S j).b) :
    decMat (M.S j).field.dec (M.S j).a (M.S j).a
        (xMat x (M.off j) (M.S j).a (M.S j).b (degL (M.S j))) =
      (M.unflat (decVec (decFp P) M.dim x) j).1 * (idR (M.S j).a (M.S j).b)ᵀ := by
  have hle := off_add_size_le M j
  have hsz : (M.S j).size = 2 * ((M.S j).a * (M.S j).b * (M.S j).field.deg) := rfl
  ext r c
  have hc : (c : ℕ) < (M.S j).b := by omega
  rw [mul_idR_transpose_apply _ _ _ hc]
  simp only [decMat, xMat, ModelPres.unflat, SumPres.unflat]
  rw [getD_map_range _ _ r.2, getD_map_range _ _ c.2,
    dec_eq_coef _ (by simp only [xEnt, List.length_map, List.length_range]; rfl)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hk : M.off j + ((r : ℕ) * (M.S j).b + c) * (M.S j).field.deg + t < M.dim := by
    have := idx_first_lt r.2 hc t.2; omega
  rw [vget_decVec _ hk, cast_val_natCast hp]
  simp only [xEnt]
  rw [getD_map_range _ _ (show (t : ℕ) < degL (M.S j) from t.2)]
  rfl

/-- **The forced shift** `x_j(0,0) - y_j(0,0)` decodes to the difference of the `(0,0)` entries. -/
theorem dec_forcedL (j : Fin M.s) (_hV : (M.S j).field.Valid) (hp : (M.S j).field.p = P)
    (x y : FVec) (ha : 0 < (M.S j).a) (hb : 0 < (M.S j).b) :
    (M.S j).field.dec (forcedL P (M.off j) (degL (M.S j)) x y) =
      (M.unflat (decVec (decFp P) M.dim x) j).1 ⟨0, ha⟩ ⟨0, hb⟩ -
        (M.unflat (decVec (decFp P) M.dim y) j).1 ⟨0, ha⟩ ⟨0, hb⟩ := by
  have hle := off_add_size_le M j
  have hsz : (M.S j).size = 2 * ((M.S j).a * (M.S j).b * (M.S j).field.deg) := rfl
  simp only [ModelPres.unflat, SumPres.unflat]
  rw [dec_eq_coef _ (by simp only [forcedL, List.length_map, List.length_range]; rfl),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hk : M.off j + ((0 : ℕ) * (M.S j).b + 0) * (M.S j).field.deg + t < M.dim := by
    have := idx_first_lt ha hb t.2; omega
  simp only [Nat.zero_mul, Nat.add_zero] at hk ⊢
  rw [vget_decVec _ hk, vget_decVec _ hk, cast_val_natCast hp, cast_val_natCast hp, ← sub_mul,
    ← map_sub]
  congr 2
  simp only [forcedL]
  rw [getD_map_range _ _ (show (t : ℕ) < degL (M.S j) from t.2)]
  subst hp
  rw [cast_md, Nat.cast_add, Nat.cast_sub (md_le _ _), ZMod.natCast_self, cast_md]
  ring

/-- **Inactive summands**: if every listed relation vanishes on the first copy of summand `j`, then
the elements of `C` have zero first copy there. -/
theorem fst_zero_of_inactive (hp : ∀ j, (M.S j).field.p = P) (j : Fin M.s)
    (hact : activeS P M.rel M.summands j = false) {A : M.Amb} (hA : A ∈ M.relSub P) :
    (A j).1 = 0 := by
  have hgd : M.summands.getD j defS = M.S j := List.getD_eq_getElem _ _ j.2
  have hle := off_add_size_le M j
  have hsz : (M.S j).size = 2 * ((M.S j).a * (M.S j).b * (M.S j).field.deg) := rfl
  simp only [activeS, relHit, hgd, offM_getD, List.any_eq_false, Bool.not_eq_true,
    decide_eq_false_iff_not, not_lt, Nat.le_zero, List.mem_range] at hact
  induction hA using AddSubgroup.closure_induction with
  | mem A hA =>
    obtain ⟨r, hr, rfl⟩ := hA
    ext x y
    simp only [ModelPres.unflat, SumPres.unflat, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h1 := idx_first_lt x.2 y.2 t.2
    have hk : M.off j + ((x : ℕ) * (M.S j).b + y) * (M.S j).field.deg + t < M.dim := by omega
    have h0 := hact r hr (((x : ℕ) * (M.S j).b + y) * (M.S j).field.deg + t) h1
    rw [vget_decVec _ hk, cast_val_natCast (hp j), Nat.add_assoc]
    rw [md_eq] at h0
    have : ((vel r (M.off j + (((x : ℕ) * (M.S j).b + y) * (M.S j).field.deg + t)) : ℕ) :
        ZMod (M.S j).field.p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, hp j]; exact Nat.dvd_of_mod_eq_zero h0
    rw [this]; simp
  | zero => rfl
  | add A B _ _ hA hB => simp [hA, hB]
  | neg A _ hA => simp [hA]

/-- **Active summands**: some listed relation has a nonzero first copy on summand `j`. -/
theorem exists_rel_ne_of_active (hV : ∀ j, (M.S j).field.Valid) (hp : ∀ j, (M.S j).field.p = P)
    (j : Fin M.s) (hact : activeS P M.rel M.summands j = true) :
    ∃ r ∈ M.rel, (M.unflat (decVec (decFp P) M.dim r) j).1 ≠ 0 := by
  have hgd : M.summands.getD j defS = M.S j := List.getD_eq_getElem _ _ j.2
  have hle := off_add_size_le M j
  set S := M.S j
  have hsz : S.size = 2 * (S.a * S.b * S.field.deg) := rfl
  simp only [activeS, relHit, hgd, offM_getD, List.any_eq_true, decide_eq_true_eq,
    List.mem_range] at hact
  obtain ⟨r, hr, k, hk, hpos⟩ := hact
  refine ⟨r, hr, fun h0 => ?_⟩
  have hf : 0 < S.field.deg := (hV j).deg_pos
  have hb : 0 < S.b := by
    rcases Nat.eq_zero_or_pos S.b with h | h
    · rw [h] at hk; simp at hk
    · exact h
  have hkb : k / S.field.deg / S.b < S.a := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul (by
      calc k < S.a * S.b * S.field.deg := hk
        _ = S.field.deg * S.b * S.a := by ring)
  set x : Fin S.a := ⟨k / S.field.deg / S.b, hkb⟩
  set y : Fin S.b := ⟨k / S.field.deg % S.b, Nat.mod_lt _ hb⟩
  set t : Fin S.field.deg := ⟨k % S.field.deg, Nat.mod_lt _ hf⟩
  have hkt : k = ((x : ℕ) * S.b + y) * S.field.deg + t := decomp3 k S.b S.field.deg
  have hsum := congrArg (fun A => A x y) h0
  simp only [ModelPres.unflat, SumPres.unflat, Matrix.zero_apply] at hsum
  have hc := coef_eq_zero_of_sum (hV j) _ hsum t
  have hk' : M.off j + ((x : ℕ) * S.b + y) * S.field.deg + t < M.dim := by
    have := idx_first_lt x.2 y.2 t.2; omega
  rw [vget_decVec _ hk', cast_val_natCast (hp j), Nat.add_assoc, ← hkt, ZMod.natCast_eq_zero_iff,
    hp j] at hc
  rw [md_eq, Nat.mod_eq_zero_of_dvd hc] at hpos
  exact lt_irrefl 0 hpos

/-- **The fixed scalar subspace**: its elements are scalar in the first copies and zero in the
second copies, and fixed. -/
theorem mem_sigma_iff' {G : Type*} [Group G] {ρ : Representation ℤ G M.Amb} {A : M.Amb}
    (hA : A ∈ M.sigma ρ) :
    (∀ j, (A j).2 = 0 ∧ ∃ c, (A j).1 = scalarRect c ∧ ((M.S j).a ≠ (M.S j).b → (A j).1 = 0)) ∧
      ∀ g, ρ g A = A := by
  rw [ModelPres.sigma, AddSubgroup.mem_inf, AddSubgroup.mem_pi] at hA
  refine ⟨fun j => ?_, hA.2⟩
  obtain ⟨h1, h2⟩ := AddSubgroup.mem_prod.1 (hA.1 j (Set.mem_univ _))
  refine ⟨AddSubgroup.mem_bot.1 h2, ?_⟩
  unfold scalarSub at h1
  split_ifs at h1 with hab
  · obtain ⟨c, hc⟩ := AddMonoidHom.mem_range.1 h1
    exact ⟨c, hc.symm, fun h => absurd hab h⟩
  · rw [AddSubgroup.mem_bot] at h1
    exact ⟨0, by rw [h1]; ext; simp [scalarRect], fun _ => h1⟩

end Model

/-! ### The action of `D` on `V_i` lies in the double commutant -/

theorem natGL_mem_initB {J : QTMTInst} [Fact J.field.p.Prime] {i : ℕ}
    (hi : i < (Deg2.Cl.toRR J).t) (g : (Deg2.Cl.toRR J).grp) :
    (((Deg2.Cl.toRR J).natGL i g : GL (Fin ((Deg2.Cl.toRR J).d i)) (ZMod (Deg2.Cl.toRR J).p)) :
      Matrix (Fin ((Deg2.Cl.toRR J).d i)) (Fin ((Deg2.Cl.toRR J).d i)) (ZMod (Deg2.Cl.toRR J).p)) ∈
      spanM J.field.p (dN J.dims i) (initB J i) := by
  refine (dcomm_span _ _ _).2 fun C hC => ?_
  rw [natGL_of_lt hi]
  obtain ⟨g, hg⟩ := g
  show Commute _ C
  refine grp_induction (Deg2.Cl.toRR J) (P := fun h : (Deg2.Cl.toRR J).Amb =>
    Commute (((h ⟨i, hi⟩ : GL (Fin ((Deg2.Cl.toRR J).d i)) (ZMod (Deg2.Cl.toRR J).p))) :
      Matrix (Fin ((Deg2.Cl.toRR J).d i)) (Fin ((Deg2.Cl.toRR J).d i)) (ZMod (Deg2.Cl.toRR J).p))
      C) ?_ ?_ ?_ ?_ hg
  · rintro h ⟨k, hk, hh⟩
    rw [hh ⟨i, hi⟩]
    refine (hC _ (List.mem_map.2 ⟨_, List.getElem_mem hk, ?_⟩)).symm
    rw [List.getD_eq_getElem _ _ hk]
  · simp only [Pi.one_apply, Units.val_one]; exact Commute.one_left C
  · intro h h' hh hh'
    simp only [Pi.mul_apply, Units.val_mul]
    exact hh.mul_left hh'
  · intro h hh
    simp only [Pi.inv_apply]
    exact hh.units_inv_left

end

end GroupIso.W6Cl
