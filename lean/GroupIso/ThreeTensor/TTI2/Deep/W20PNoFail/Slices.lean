import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Main

/-!
# The self-dual pattern: the contractions of the insertions of the other pairs

The insertions of the other pairs (`W18Paired.jSl`) in the coordinates of a call of Step G7, for
the description of the subspaces `U_ξ`, `W_ξ` of `TTI2/Deep/W18Paired/Math.lean` in the
self-dual pattern (`tensor:pairing-coordinate-formulas`(i); the projections of
`tensor:removing-pairing-terms-from-marked-contractions` kill exactly these terms):

* `slcN_sw02`, …: the slices of a vector along two different arguments are the same entries;
* `jZ_single`: a vector whose slices along `i'` are one invariant pairing at one index and zero
  elsewhere lies in the span of the insertions at `i'`;
* `jl_con`, `jl_mem`: the columns of the contractions of the insertions at `l = othL i` are the
  vectors `Φ ξ` for the invariant pairings `Φ` of `V_j` and `V_i` (`j = othJ i`);
* `jj_con`, `jj_mem`: the rows of the contractions of the insertions at `j` are the vectors
  `(Ψ ξ)ᵀ` for the invariant pairings `Ψ` of `V_l` and `V_i`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W20PNoFail

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL insV jPart bSp lcC1)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (pairSp commSub transpose_mem)
open GroupIso.W17Bal (Ten con slcN unslcN unslcL D_eq unslcN_single InJ)
open GroupIso.W18Paired (jZ jSl inJ_of_jZ Uof Wof)

/-! ### Slices along two arguments -/

section Sw

variable {K : Type*} [Field K] {d : ℕ → ℕ} {n : ℕ} (t : Fin n → K)

theorem slcN_sw02 (k : Fin (d 0)) (r : Fin (d 1)) (s : Fin (d 2)) :
    slcN d 0 t k r s = slcN d 2 t s k r := by
  show GroupIso.W17Bal.vN t _ = GroupIso.W17Bal.vN t _
  congr 1

theorem slcN_sw01 (k : Fin (d 0)) (r : Fin (d 1)) (s : Fin (d 2)) :
    slcN d 0 t k r s = slcN d 1 t r k s := by
  show GroupIso.W17Bal.vN t _ = GroupIso.W17Bal.vN t _
  congr 1

theorem slcN_sw12 (k : Fin (d 1)) (r : Fin (d 0)) (s : Fin (d 2)) :
    slcN d 1 t k r s = slcN d 2 t s r k := by
  show GroupIso.W17Bal.vN t _ = GroupIso.W17Bal.vN t _
  congr 1

theorem slcN_sw10 (k : Fin (d 1)) (r : Fin (d 0)) (s : Fin (d 2)) :
    slcN d 1 t k r s = slcN d 0 t r k s := by
  show GroupIso.W17Bal.vN t _ = GroupIso.W17Bal.vN t _
  congr 1

theorem slcN_sw21 (k : Fin (d 2)) (r : Fin (d 0)) (s : Fin (d 1)) :
    slcN d 2 t k r s = slcN d 1 t s r k := by
  show GroupIso.W17Bal.vN t _ = GroupIso.W17Bal.vN t _
  congr 1

theorem slcN_sw20 (k : Fin (d 2)) (r : Fin (d 0)) (s : Fin (d 1)) :
    slcN d 2 t k r s = slcN d 0 t r s k := by
  show GroupIso.W17Bal.vN t _ = GroupIso.W17Bal.vN t _
  congr 1

end Sw

/-! ### Contractions of reindexed tensors -/

section Con

variable {K : Type*} [Field K] {a b c : ℕ}

theorem con_col (T : Ten K a b c) (M : Fin c → Matrix (Fin a) (Fin b) K)
    (hT : ∀ k r s, T k r s = M s k r) (ξ : Fin a → K) (v : Fin c → K) :
    con T ξ *ᵥ v = (∑ s, v s • (M s)ᵀ) *ᵥ ξ := by
  funext r
  simp only [con, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hT]
  ring

theorem con_col' (T : Ten K a b c) (M : Fin c → Matrix (Fin b) (Fin a) K)
    (hT : ∀ k r s, T k r s = M s r k) (ξ : Fin a → K) (v : Fin c → K) :
    con T ξ *ᵥ v = (∑ s, v s • M s) *ᵥ ξ := by
  funext r
  simp only [con, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hT]
  ring

theorem con_row (T : Ten K a b c) (N : Fin b → Matrix (Fin a) (Fin c) K)
    (hT : ∀ k r s, T k r s = N r k s) (ξ : Fin a → K) (w : Fin c → K) (r : Fin b) :
    (con T ξ *ᵥ w) r = dotProduct ((N r)ᵀ *ᵥ ξ) w := by
  simp only [con, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hT]
  ring

theorem con_row' (T : Ten K a b c) (N : Fin b → Matrix (Fin c) (Fin a) K)
    (hT : ∀ k r s, T k r s = N r s k) (ξ : Fin a → K) (w : Fin c → K) (r : Fin b) :
    (con T ξ *ᵥ w) r = dotProduct (N r *ᵥ ξ) w := by
  simp only [con, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hT]
  ring

theorem sum_single_smul {K : Type*} [Field K] {c a b : ℕ} (M : Fin c → Matrix (Fin a) (Fin b) K)
    (s₀ : Fin c) : ∑ s, (Pi.single s₀ (1 : K) : Fin c → K) s • M s = M s₀ := by
  rw [Finset.sum_eq_single s₀ (fun s _ hs => by rw [Pi.single_eq_of_ne hs, zero_smul])
    (fun h => absurd (Finset.mem_univ s₀) h), Pi.single_eq_same, one_smul]

theorem con_col_single (T : Ten K a b c) (M : Fin c → Matrix (Fin a) (Fin b) K)
    (hT : ∀ k r s, T k r s = M s k r) (ξ : Fin a → K) (s₀ : Fin c) :
    con T ξ *ᵥ Pi.single s₀ 1 = (M s₀)ᵀ *ᵥ ξ := by
  rw [con_col T M hT ξ, sum_single_smul (fun s => (M s)ᵀ) s₀]

theorem con_col'_single (T : Ten K a b c) (M : Fin c → Matrix (Fin b) (Fin a) K)
    (hT : ∀ k r s, T k r s = M s r k) (ξ : Fin a → K) (s₀ : Fin c) :
    con T ξ *ᵥ Pi.single s₀ 1 = M s₀ *ᵥ ξ := by
  rw [con_col' T M hT ξ, sum_single_smul M s₀]

theorem con_col_at (T : Ten K a b c) (M : Fin c → Matrix (Fin a) (Fin b) K)
    (hT : ∀ k r s, T k r s = M s k r) (ξ : Fin a → K) (s₀ : Fin c) {X : Matrix (Fin b) (Fin a) K}
    (hX : (M s₀)ᵀ = X) : con T ξ *ᵥ Pi.single s₀ 1 = X *ᵥ ξ := by
  rw [con_col_single T M hT ξ s₀, hX]

theorem con_col'_at (T : Ten K a b c) (M : Fin c → Matrix (Fin b) (Fin a) K)
    (hT : ∀ k r s, T k r s = M s r k) (ξ : Fin a → K) (s₀ : Fin c) {X : Matrix (Fin b) (Fin a) K}
    (hX : M s₀ = X) : con T ξ *ᵥ Pi.single s₀ 1 = X *ᵥ ξ := by
  rw [con_col'_single T M hT ξ s₀, hX]

theorem con_row_at (T : Ten K a b c) (N : Fin b → Matrix (Fin a) (Fin c) K)
    (hT : ∀ k r s, T k r s = N r k s) (ξ : Fin a → K) (w : Fin c → K) (r : Fin b)
    {X : Matrix (Fin c) (Fin a) K} (hX : (N r)ᵀ = X) :
    (con T ξ *ᵥ w) r = dotProduct (X *ᵥ ξ) w := by
  rw [con_row T N hT ξ w r, hX]

theorem con_row'_at (T : Ten K a b c) (N : Fin b → Matrix (Fin c) (Fin a) K)
    (hT : ∀ k r s, T k r s = N r s k) (ξ : Fin a → K) (w : Fin c → K) (r : Fin b)
    {X : Matrix (Fin c) (Fin a) K} (hX : N r = X) :
    (con T ξ *ᵥ w) r = dotProduct (X *ᵥ ξ) w := by
  rw [con_row' T N hT ξ w r, hX]

end Con

/-! ### The insertions at the call -/

section Call

variable {R : TRoot} {C : ℕ} {g : CallSt} (hg : TInv R g) (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg g k)
include hg hC hρ hirr

/-- **A vector whose slices along `i'` are one invariant pairing at one index and zero elsewhere
lies in the span of the insertions at `i'`.** -/
theorem jZ_single {i' : ℕ} (hi' : i' < 3)
    {M : Matrix (Fin (g.1.d (othJ i'))) (Fin (g.1.d (othL i'))) (ZMod g.1.field.p)}
    (hM : M ∈ pairSp (Dh C g ρ) (ρ (othJ i')) (ρ (othL i'))) (s₀ : Fin (g.1.d i')) :
    unslcN g.1.d i' g.1.D (Pi.single s₀ M) ∈ jZ C g i' := by
  have hD : g.1.D = g.1.d 0 * g.1.d 1 * g.1.d 2 := D_eq hg.shape
  have e : M = vmat (vmat.symm M) := (LinearEquiv.apply_symm_apply _ _).symm
  have hmem : vmat.symm M ∈ spanVecs (decFp g.1.field.p) (g.1.d (othJ i') * g.1.d (othL i'))
      (bSp C g.1 (othJ i') (othL i')) :=
    (GroupIso.W16Jz.span_bB hg hC hρ hirr i' _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hM)
  rw [e]
  refine Submodule.span_induction (p := fun η' _ =>
    unslcN g.1.d i' g.1.D (Pi.single s₀ (vmat η')) ∈ jZ C g i') (fun w hw => ?_) ?_
    (fun x y _ _ hx hy => ?_) (fun c x _ hx => ?_) hmem
  · obtain ⟨η, hη, rfl⟩ := hw
    rw [unslcN_single hD hi' η s₀]
    exact Submodule.subset_span ⟨_, List.mem_flatMap.2 ⟨η, hη,
      List.mem_map.2 ⟨s₀, List.mem_range.2 s₀.2, rfl⟩⟩, rfl⟩
  · show unslcL g.1.d i' g.1.D (Pi.single s₀ (vmat 0)) ∈ _
    rw [map_zero, Pi.single_zero, map_zero]; exact Submodule.zero_mem _
  · show unslcL g.1.d i' g.1.D (Pi.single s₀ (vmat (x + y))) ∈ _
    rw [map_add, Pi.single_add, map_add]; exact Submodule.add_mem _ hx hy
  · show unslcL g.1.d i' g.1.D (Pi.single s₀ (vmat (c • x))) ∈ _
    rw [map_smul, Pi.single_smul, map_smul]; exact Submodule.smul_mem _ _ hx

/-- **The columns of the contractions of the insertions at `l = othL i`** are the vectors `Φ ξ`
for invariant pairings `Φ` of `V_j` and `V_i`. -/
theorem jl_con {i : ℕ} (hi : i < 3) {t : Fin g.1.D → ZMod g.1.field.p} (ht : t ∈ jZ C g (othL i))
    (ξ : Fin (g.1.d i) → ZMod g.1.field.p) (v : Fin (g.1.d (othL i)) → ZMod g.1.field.p) :
    ∃ Φ ∈ pairSp (Dh C g ρ) (ρ (othJ i)) (ρ i), con (slcN g.1.d i t) ξ *ᵥ v = Φ *ᵥ ξ := by
  have hJ := inJ_of_jZ hg hC hρ hirr (GroupIso.W16Jz.othL_lt' i) ht
  interval_cases i
  · exact ⟨_, Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (transpose_mem (hJ s)),
      con_col _ _ (fun k r s => slcN_sw02 t k r s) ξ v⟩
  · exact ⟨_, Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hJ s),
      con_col' _ _ (fun k r s => slcN_sw12 t k r s) ξ v⟩
  · exact ⟨_, Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hJ s),
      con_col' _ _ (fun k r s => slcN_sw21 t k r s) ξ v⟩

/-- **Every vector `Φ ξ` is a column of a contraction of the insertions at `l = othL i`.** -/
theorem jl_mem {i : ℕ} (hi : i < 3) (hpos : 0 < g.1.d (othL i))
    {Φ : Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hΦ : Φ ∈ pairSp (Dh C g ρ) (ρ (othJ i)) (ρ i)) (ξ : Fin (g.1.d i) → ZMod g.1.field.p) :
    Φ *ᵥ ξ ∈ Uof (jSl C g i (othL i)) ξ := by
  have hD : g.1.D = g.1.d 0 * g.1.d 1 * g.1.d 2 := D_eq hg.shape
  interval_cases i
  · let s₀ : Fin (g.1.d 2) := ⟨0, hpos⟩
    have ht := jZ_single hg hC hρ hirr (i' := 2) (by norm_num) (transpose_mem hΦ) s₀
    have hsl := GroupIso.W17Bal.slcN_unslcN (K := ZMod g.1.field.p) (d := g.1.d) (i := 2)
      (by norm_num) hD (Pi.single s₀ Φᵀ)
    have e := con_col_at (slcN g.1.d 0 (unslcN g.1.d 2 g.1.D (Pi.single s₀ Φᵀ)))
      (slcN g.1.d 2 (unslcN g.1.d 2 g.1.D (Pi.single s₀ Φᵀ))) (fun k r s => slcN_sw02 _ k r s) ξ
      s₀ (X := Φ) ((congrArg Matrix.transpose ((congrFun hsl s₀).trans
        (Pi.single_eq_same _ _))).trans (Matrix.transpose_transpose _))
    rw [← e]
    exact Submodule.subset_span ⟨_, ⟨_, ht, rfl⟩, _, rfl⟩
  · let s₀ : Fin (g.1.d 2) := ⟨0, hpos⟩
    have ht := jZ_single hg hC hρ hirr (i' := 2) (by norm_num) hΦ s₀
    have hsl := GroupIso.W17Bal.slcN_unslcN (K := ZMod g.1.field.p) (d := g.1.d) (i := 2)
      (by norm_num) hD (Pi.single s₀ Φ)
    have e := con_col'_at (slcN g.1.d 1 (unslcN g.1.d 2 g.1.D (Pi.single s₀ Φ)))
      (slcN g.1.d 2 (unslcN g.1.d 2 g.1.D (Pi.single s₀ Φ))) (fun k r s => slcN_sw12 _ k r s) ξ
      s₀ (X := Φ) ((congrFun hsl s₀).trans (Pi.single_eq_same _ _))
    rw [← e]
    exact Submodule.subset_span ⟨_, ⟨_, ht, rfl⟩, _, rfl⟩
  · let s₀ : Fin (g.1.d 1) := ⟨0, hpos⟩
    have ht := jZ_single hg hC hρ hirr (i' := 1) (by norm_num) hΦ s₀
    have hsl := GroupIso.W17Bal.slcN_unslcN (K := ZMod g.1.field.p) (d := g.1.d) (i := 1)
      (by norm_num) hD (Pi.single s₀ Φ)
    have e := con_col'_at (slcN g.1.d 2 (unslcN g.1.d 1 g.1.D (Pi.single s₀ Φ)))
      (slcN g.1.d 1 (unslcN g.1.d 1 g.1.D (Pi.single s₀ Φ))) (fun k r s => slcN_sw21 _ k r s) ξ
      s₀ (X := Φ) ((congrFun hsl s₀).trans (Pi.single_eq_same _ _))
    rw [← e]
    exact Submodule.subset_span ⟨_, ⟨_, ht, rfl⟩, _, rfl⟩

/-- **The rows of the contractions of the insertions at `j = othJ i`** are the vectors `(Ψ ξ)ᵀ`
for invariant pairings `Ψ` of `V_l` and `V_i`. -/
theorem jj_con {i : ℕ} (hi : i < 3) {t : Fin g.1.D → ZMod g.1.field.p} (ht : t ∈ jZ C g (othJ i))
    (ξ : Fin (g.1.d i) → ZMod g.1.field.p) (w : Fin (g.1.d (othL i)) → ZMod g.1.field.p) :
    ∃ Ψ : Fin (g.1.d (othJ i)) → Matrix (Fin (g.1.d (othL i))) (Fin (g.1.d i)) (ZMod g.1.field.p),
      (∀ r, Ψ r ∈ pairSp (Dh C g ρ) (ρ (othL i)) (ρ i)) ∧
      ∀ r, (con (slcN g.1.d i t) ξ *ᵥ w) r = dotProduct (Ψ r *ᵥ ξ) w := by
  have hJ := inJ_of_jZ hg hC hρ hirr (GroupIso.W16Jz.othJ_lt' i) ht
  interval_cases i
  · exact ⟨fun r => (slcN g.1.d 1 t r)ᵀ, fun r => transpose_mem (hJ r),
      con_row _ _ (fun k r s => slcN_sw01 t k r s) ξ w⟩
  · exact ⟨fun r => (slcN g.1.d 0 t r)ᵀ, fun r => transpose_mem (hJ r),
      con_row _ _ (fun k r s => slcN_sw10 t k r s) ξ w⟩
  · exact ⟨fun r => slcN g.1.d 0 t r, fun r => hJ r,
      con_row' _ _ (fun k r s => slcN_sw20 t k r s) ξ w⟩

/-- **A vector killed by the contractions of the insertions at `j = othJ i`** is orthogonal to
every `Ψ ξ`. -/
theorem jj_mem {i : ℕ} (hi : i < 3) (hpos : 0 < g.1.d (othJ i))
    {Ψ : Matrix (Fin (g.1.d (othL i))) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hΨ : Ψ ∈ pairSp (Dh C g ρ) (ρ (othL i)) (ρ i)) (ξ : Fin (g.1.d i) → ZMod g.1.field.p)
    {w : Fin (g.1.d (othL i)) → ZMod g.1.field.p} (hw : w ∈ Wof (jSl C g i (othJ i)) ξ) :
    dotProduct (Ψ *ᵥ ξ) w = 0 := by
  have hD : g.1.D = g.1.d 0 * g.1.d 1 * g.1.d 2 := D_eq hg.shape
  interval_cases i
  · let r₀ : Fin (g.1.d 1) := ⟨0, hpos⟩
    have ht := jZ_single hg hC hρ hirr (i' := 1) (by norm_num) (transpose_mem hΨ) r₀
    have hsl := GroupIso.W17Bal.slcN_unslcN (K := ZMod g.1.field.p) (d := g.1.d) (i := 1)
      (by norm_num) hD (Pi.single r₀ Ψᵀ)
    have e := con_row_at (slcN g.1.d 0 (unslcN g.1.d 1 g.1.D (Pi.single r₀ Ψᵀ)))
      (slcN g.1.d 1 (unslcN g.1.d 1 g.1.D (Pi.single r₀ Ψᵀ))) (fun k r s => slcN_sw01 _ k r s) ξ
      w r₀ (X := Ψ) ((congrArg Matrix.transpose ((congrFun hsl r₀).trans
        (Pi.single_eq_same _ _))).trans (Matrix.transpose_transpose _))
    rw [hw _ ⟨_, ht, rfl⟩] at e
    exact e.symm
  · let r₀ : Fin (g.1.d 0) := ⟨0, hpos⟩
    have ht := jZ_single hg hC hρ hirr (i' := 0) (by norm_num) (transpose_mem hΨ) r₀
    have hsl := GroupIso.W17Bal.slcN_unslcN (K := ZMod g.1.field.p) (d := g.1.d) (i := 0)
      (by norm_num) hD (Pi.single r₀ Ψᵀ)
    have e := con_row_at (slcN g.1.d 1 (unslcN g.1.d 0 g.1.D (Pi.single r₀ Ψᵀ)))
      (slcN g.1.d 0 (unslcN g.1.d 0 g.1.D (Pi.single r₀ Ψᵀ))) (fun k r s => slcN_sw10 _ k r s) ξ
      w r₀ (X := Ψ) ((congrArg Matrix.transpose ((congrFun hsl r₀).trans
        (Pi.single_eq_same _ _))).trans (Matrix.transpose_transpose _))
    rw [hw _ ⟨_, ht, rfl⟩] at e
    exact e.symm
  · let r₀ : Fin (g.1.d 0) := ⟨0, hpos⟩
    have ht := jZ_single hg hC hρ hirr (i' := 0) (by norm_num) hΨ r₀
    have hsl := GroupIso.W17Bal.slcN_unslcN (K := ZMod g.1.field.p) (d := g.1.d) (i := 0)
      (by norm_num) hD (Pi.single r₀ Ψ)
    have e := con_row'_at (slcN g.1.d 2 (unslcN g.1.d 0 g.1.D (Pi.single r₀ Ψ)))
      (slcN g.1.d 0 (unslcN g.1.d 0 g.1.D (Pi.single r₀ Ψ))) (fun k r s => slcN_sw20 _ k r s) ξ
      w r₀ (X := Ψ) ((congrFun hsl r₀).trans (Pi.single_eq_same _ _))
    rw [hw _ ⟨_, ht, rfl⟩] at e
    exact e.symm

end Call

end GroupIso.W20PNoFail
