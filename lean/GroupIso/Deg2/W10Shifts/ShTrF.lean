import GroupIso.Deg2.W10Shifts.ShTrE
import GroupIso.Deg2.W10Shifts.ShPolyTime

/-!
# The scalar-shift tuples in characteristic two: combinations and their decoding

For `W10Shifts.combineL2_tracked` (`family:projected-equation-construction`):

* `combineL2_mem`: the sum of one surviving tuple of every factor with the forced shifts is a
  combination of `combineL2` while there are at most `budget²` combinations;
* `unflat_cOf2_apply`, `unflat_trivVec2_apply`: the decoding of the shift vector of a path and of
  the forced shifts, summand by summand.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W6Cl GroupIso.W9Forms Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg

noncomputable section

/-! ### The combinations -/

section Comb

variable (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec)

theorem length_factorSearch2 (i : ℕ) : (factorSearch2 J summ rel x y i).length ≤ mF J i := by
  unfold factorSearch2
  rw [List.length_map]
  exact (factorSearch2_good J summ rel x y i _).1

/-- **The combinations contain the sums of tuples of the factors.** -/
theorem combineL2_mem (w : ℕ → FVec)
    (hw : ∀ i < J.dims.length, w i ∈ factorSearch2 J summ rel x y i)
    (hb : ((List.range J.dims.length).map (mF J)).prod ≤ J.budget * J.budget) :
    (List.range J.dims.length).foldl (fun u i => vecAddP J.field.p (mdimS summ) u (w i))
      (trivVec2 J.field.p summ rel x y) ∈ combineL2 J summ rel x y := by
  suffices h : ∀ k ≤ J.dims.length,
      (List.range k).foldl (fun u i => vecAddP J.field.p (mdimS summ) u (w i))
        (trivVec2 J.field.p summ rel x y) ∈
          (List.range k).foldl (combStep2 J summ rel x y) [trivVec2 J.field.p summ rel x y] ∧
      ((List.range k).foldl (combStep2 J summ rel x y) [trivVec2 J.field.p summ rel x y]).length ≤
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
    set acc := (List.range k).foldl (combStep2 J summ rel x y) [trivVec2 J.field.p summ rel x y]
    have hlen : (acc.flatMap fun u => (factorSearch2 J summ rel x y k).map
        (vecAddP J.field.p (mdimS summ) u)).length ≤ ((List.range (k + 1)).map (mF J)).prod := by
      rw [List.length_flatMap, hprod]
      simp only [List.length_map]
      rw [List.map_const', List.sum_replicate, smul_eq_mul]
      exact Nat.mul_le_mul h2 (length_factorSearch2 J summ rel x y k)
    have htake : (acc.flatMap fun u => (factorSearch2 J summ rel x y k).map
        (vecAddP J.field.p (mdimS summ) u)).take (J.budget * J.budget) =
        acc.flatMap fun u => (factorSearch2 J summ rel x y k).map
          (vecAddP J.field.p (mdimS summ) u) :=
      List.take_of_length_le (hlen.trans (hmono.trans hb))
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_⟩
    · show _ ∈ (acc.flatMap fun u => (factorSearch2 J summ rel x y k).map
        (vecAddP J.field.p (mdimS summ) u)).take (J.budget * J.budget)
      rw [htake]
      exact List.mem_flatMap.2 ⟨_, h1, List.mem_map.2 ⟨w k, hw k (by omega), rfl⟩⟩
    · show ((acc.flatMap fun u => (factorSearch2 J summ rel x y k).map
        (vecAddP J.field.p (mdimS summ) u)).take (J.budget * J.budget)).length ≤ _
      rw [htake, ← List.range_succ]
      exact hlen

theorem cOf2_map (i : ℕ) (L : List ℕ) (pick : ℕ → FVec) :
    cOf2 J summ rel i (L.map fun j => (j, pick j)) =
      L.foldl (fun c j => vecAddP J.field.p (mdimS summ) c (qJ J summ rel i j (pick j)).1)
        (zeroV (mdimS summ)) := by
  unfold cOf2
  rw [List.foldl_map]

theorem foldl_trivStep2 (L : List ℕ) (acc : FVec) :
    L.foldl (trivStep2 J.field.p summ rel x y) acc =
      (L.filter fun j => actS J.field.p summ rel j && !(summ.getD j defS).src₁.isSome).foldl
        (fun c j => vecAddP J.field.p (mdimS summ) c (forced2 J.field.p summ x y j)) acc := by
  induction L generalizing acc with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldl_cons, ih, List.filter_cons]
    unfold trivStep2
    by_cases h1 : actS J.field.p summ rel j = true
    · by_cases h2 : (summ.getD j defS).src₁.isSome = true
      · rw [ite_eq_left h1, ite_eq_left h2]
        simp only [h1, h2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
      · rw [ite_eq_left h1, ite_eq_right h2]
        simp only [Bool.not_eq_true] at h2
        simp only [h1, h2, Bool.not_false, Bool.and_self, ite_true, List.foldl_cons]
    · rw [ite_eq_right h1]
      simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.false_and, Bool.false_eq_true, ite_false]

end Comb

/-! ### Sums over summands -/

theorem sum_single_apply {s : ℕ} {α : Fin s → Type*} [∀ j, AddCommMonoid (α j)] (L : List ℕ)
    (hL : L.Nodup) (F : ℕ → ∀ j, α j) (j' : Fin s) (hF : ∀ j ∈ L, j ≠ (j' : ℕ) → F j j' = 0) :
    (L.map F).sum j' = if (j' : ℕ) ∈ L then F j' j' else 0 := by
  induction L with
  | nil => simp
  | cons j L ih =>
    have hjL := (List.nodup_cons.1 hL).1
    rw [List.map_cons, List.sum_cons, Pi.add_apply,
      ih (List.nodup_cons.1 hL).2 fun j hj => hF j (List.mem_cons_of_mem _ hj)]
    by_cases hj : j = (j' : ℕ)
    · subst hj
      rw [ite_eq_right hjL, add_zero, ite_eq_left List.mem_cons_self]
    · rw [hF j List.mem_cons_self hj, zero_add]
      simp only [List.mem_cons]
      by_cases h : (j' : ℕ) ∈ L
      · rw [ite_eq_left h, ite_eq_left (Or.inr h)]
      · rw [ite_eq_right h, ite_eq_right]
        rintro (h' | h')
        · exact hj h'.symm
        · exact h h'

/-! ### Decoding in the model -/

section Model

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "V[" n "] " v => decVec (decFp R.p) n v

theorem trkC_sub (S : SumPres) (X Y : S.Amb) : trkC S (X - Y) = trkC S X - trkC S Y := by
  unfold trkC; split_ifs <;> rfl

theorem trkPut_zero (S : SumPres) : trkPut S 0 = 0 := by
  unfold trkPut; split_ifs <;> rfl

theorem trkPartS_of_trk {S : SumPres} (h : trk S = true) (X : S.Amb) :
    trkPartS S X = trkPut S (trkC S X) := by
  simp [trkPartS, h]

theorem trkPartS_of_not_trk {S : SumPres} (h : trk S = false) (X : S.Amb) : trkPartS S X = 0 := by
  simp [trkPartS, h]

variable (M : ModelPres)

theorem trkC_rep {G : Type*} [Group G] (ρ₁ : ∀ j, G →* GL (Fin (M.S j).a) (M.S j).L)
    (ρ₂ : ∀ j, G →* GL (Fin (M.S j).b) (M.S j).L) (g : G) (X : M.Amb) (j : Fin M.s) :
    trkC (M.S j) (M.rep ρ₁ ρ₂ g X j) = (ρ₁ j g : Matrix (Fin (M.S j).a) (Fin (M.S j).a) (M.S j).L) *
      trkC (M.S j) (X j) * (ρ₂ j g : Matrix (Fin (M.S j).b) (Fin (M.S j).b) (M.S j).L)ᵀ := by
  unfold trkC; split_ifs <;> rfl

omit hR in
theorem isJob2_spec {p : ℕ} {rel : List FVec} {i j : ℕ} (h : isJob2 p M.summands rel i j = true) :
    ∃ jF : Fin M.s, (jF : ℕ) = j ∧ actS p M.summands rel j = true ∧
      ∃ δ, (M.S jF).src₁ = some (i, δ) := by
  unfold isJob2 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hact, hsome⟩, hi⟩ := h
  have hj : j < M.s := by
    by_contra hj
    rw [List.getD_eq_default _ _ (by simpa using hj)] at hsome
    simp [defS] at hsome
  refine ⟨⟨j, hj⟩, rfl, hact, ?_⟩
  have hg : M.summands.getD j defS = M.S ⟨j, hj⟩ := List.getD_eq_getElem _ _ hj
  rw [hg] at hsome hi
  obtain ⟨⟨i', δ⟩, he⟩ := Option.isSome_iff_exists.1 hsome
  rw [he] at hi
  simp only [Option.getD_some] at hi
  exact ⟨δ, by rw [he, hi]⟩

variable [∀ j, Fact (M.S j).field.p.Prime] [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

theorem unflat_zeroV (hP : ∀ j, (M.S j).field.p = R.p) :
    M.unflat (V[M.dim] (zeroV (mdimS M.summands))) = 0 := by
  have : (V[M.dim] (zeroV (mdimS M.summands))) = 0 := by
    funext k
    simp only [decVec, zeroV, Pi.zero_apply]
    rw [Deg2.Alg2.FpA.getD_map_range _ _ (by rw [mdimS_eq M]; exact k.2), decFp_singleton,
      Nat.cast_zero]
  rw [this, unflat_zero' M hP]

/-- **A row placed on the tracked copy of a summand**, summand by summand. -/
theorem unflat_padRow_at (hP : ∀ j, (M.S j).field.p = R.p) {j : ℕ} (hj : j < M.s) (u : FVec)
    (j' : Fin M.s) :
    M.unflat (V[M.dim] (padRow (mdimS M.summands) (tOff M.summands j)
        (mS (M.summands.getD j defS)) u)) j' =
      if j = (j' : ℕ) then trkPut (M.S j') (Coord R.p (M.S j') (V[mJ M j'] u)) else 0 := by
  by_cases h : j = (j' : ℕ)
  · subst h
    rw [ite_eq_left rfl, getD_S M j']
    exact unflat_padRow_self M hP j' u
  · rw [ite_eq_right h]
    have hg : M.summands.getD j defS = M.S ⟨j, hj⟩ := List.getD_eq_getElem _ _ hj
    rw [hg]
    exact unflat_padRow_ne M hP ⟨j, hj⟩ u (fun e => h (congrArg Fin.val e).symm)

/-- **The forced shift** on the tracked copy: `x - y`. -/
theorem unflat_forced2_self (hP : ∀ j, (M.S j).field.p = R.p) (x y : FVec) (j : Fin M.s) :
    M.unflat (V[M.dim] (forced2 R.p M.summands x y j)) j =
      trkPut (M.S j) (trkC (M.S j) (M.unflat (V[M.dim] x) j) -
        trkC (M.S j) (M.unflat (V[M.dim] y) j)) := by
  unfold forced2
  rw [unflat_padRow_at M hP j.2 _ j, ite_eq_left rfl, ← Coord_sliceL_trk (R := R) M x j,
    ← Coord_sliceL_trk (R := R) M y j]
  congr 1
  have e : (V[mJ M j] ((List.range (mS (M.summands.getD j defS))).map fun k =>
      [md R.p (vel x (tOff M.summands j + k) + (R.p - md R.p (vel y (tOff M.summands j + k))))])) =
      (V[mJ M j] (sliceL x (tOff M.summands j) (mJ M j))) -
        V[mJ M j] (sliceL y (tOff M.summands j) (mJ M j)) := by
    funext k
    have hk : (k : ℕ) < mS (M.summands.getD j defS) := by rw [getD_S]; exact k.2
    simp only [decVec, Pi.sub_apply]
    rw [Deg2.Alg2.FpA.getD_map_range _ _ hk, sliceL_getD _ _ _ _ k.2, sliceL_getD _ _ _ _ k.2,
        decFp_singleton,
      cast_md]
    have hle : md R.p (vel y (tOff M.summands j + k)) ≤ R.p := (md_lt _).le
    rw [Nat.cast_add, Nat.cast_sub hle, cast_md, ZMod.natCast_self, zero_sub]
    show _ = ((vel x (tOff M.summands j + k) : ℕ) : ZMod R.p) -
      ((vel y (tOff M.summands j + k) : ℕ) : ZMod R.p)
    ring
  rw [e]
  exact eq_sub_of_add_eq ((Coord_add (hP j) _ _).symm.trans (by rw [sub_add_cancel]))

end Model

end

end GroupIso.W10Shifts
