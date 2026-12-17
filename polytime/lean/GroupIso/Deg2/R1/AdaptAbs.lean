import GroupIso.Deg2.R1.Spec

/-!
# Block triangular coordinates from an invariant flag

`matrix:step-1-invariant-subspaces-imprimitive-systems` (invariant composition flags) and `transport:the-induced-flag`. Let `B` be an invertible matrix
whose columns are a basis adapted to a flag: `V_j = B · C_j`, where `C_j` is spanned by the
coordinates of level below `j` (`cSub`). Then

* `tri_of_inv`: a matrix leaving every `V_j` invariant is block upper triangular in the basis:
  `(B⁻¹ M B)_{ab} = 0` when `b` has a smaller level than `a`;
* `irr_of_flag`: if moreover `V_{ℓ+1}/V_ℓ` is irreducible under a group of such matrices, the
  diagonal block of level `ℓ` (the compression to the coordinates of level `ℓ`) is irreducible.
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg Matrix

section Abs

variable {K : Type*} [Field K] {d : ℕ} (lev : ℕ → ℕ)

/-- The coordinates of level below `j`. -/
def cSub (d j : ℕ) : Submodule K (Fin d → K) where
  carrier := {x | ∀ k : Fin d, j ≤ lev k → x k = 0}
  add_mem' := fun ha hb k hk => by simp [ha k hk, hb k hk]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c x hx k hk => by simp [hx k hk]

variable {lev}

variable {B Bi : Matrix (Fin d) (Fin d) K}

/-- **Block triangularity**: a matrix leaving every `V_j = B · C_j` invariant is block upper
triangular in the basis `B`. -/
theorem tri_of_inv (hBi : Bi * B = 1) {M : Matrix (Fin d) (Fin d) K}
    (hM : ∀ j, ((cSub lev d j).map (Matrix.toLin' B)).map (Matrix.toLin' M) ≤
      (cSub lev d j).map (Matrix.toLin' B)) {a b : ℕ} (hab : lev b < lev a) :
    mv (Bi * M * B) a b = 0 := by
  by_cases h : a < d ∧ b < d
  · rw [mv, dite_eq_left h]
    set x : Fin d → K := Pi.single ⟨b, h.2⟩ 1
    have hx : x ∈ cSub (K := K) lev d (lev b + 1) := by
      intro k hk
      simp only [x, Pi.single_apply]
      rw [ite_eq_right]
      intro he
      rw [he] at hk
      simp at hk
    have h1 := hM (lev b + 1) ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨y, hy, hye⟩ := h1
    simp only [Matrix.toLin'_apply] at hye
    have e : (Bi * M * B).mulVec x = y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hye, Matrix.mulVec_mulVec, hBi,
        Matrix.one_mulVec]
    have := congrFun e ⟨a, h.1⟩
    rw [Matrix.mulVec_single_one] at this
    simp only [Matrix.col_apply] at this
    rw [this]
    exact hy ⟨a, h.1⟩ (by simp; omega)
  · rw [mv, dite_eq_right h]

/-- The selection matrix of the coordinates `sel 0, …, sel (n-1)`. -/
def selMat (d n : ℕ) (sel : ℕ → ℕ) : Matrix (Fin d) (Fin n) K :=
  fun k a => if (k : ℕ) = sel a then 1 else 0

theorem selMat_mulVec {n : ℕ} {sel : ℕ → ℕ} (hinj : ∀ a < n, ∀ b < n, sel a = sel b → a = b)
    (w : Fin n → K) (a : Fin n) (hlt : sel a < d) :
    (selMat d n sel).mulVec w ⟨sel a, hlt⟩ = w a := by
  simp only [Matrix.mulVec, dotProduct, selMat]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    have hne : ¬ (sel a = sel b) := fun he => hb (Fin.ext (hinj a a.2 b b.2 he).symm)
    rw [ite_eq_right (by simpa using hne), zero_mul]
  · simp

theorem selMat_mulVec_zero {n : ℕ} {sel : ℕ → ℕ} (w : Fin n → K) (k : Fin d)
    (hk : ∀ a : Fin n, sel a ≠ k) : (selMat d n sel).mulVec w k = 0 := by
  simp only [Matrix.mulVec, dotProduct, selMat]
  exact Finset.sum_eq_zero fun a _ => by rw [ite_eq_right (fun he => hk a he.symm), zero_mul]

theorem selMat_T_mulVec {n : ℕ} {sel : ℕ → ℕ} (hlt : ∀ a < n, sel a < d) (y : Fin d → K)
    (a : Fin n) : (selMat d n sel)ᵀ.mulVec y a = y ⟨sel a, hlt a a.2⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, selMat]
  rw [Finset.sum_eq_single ⟨sel a, hlt a a.2⟩]
  · simp
  · intro k _ hk
    rw [ite_eq_right (fun he => hk (Fin.ext he)), zero_mul]
  · simp

theorem compF_eq_sel {n : ℕ} {sel : ℕ → ℕ} (hlt : ∀ a < n, sel a < d)
    (N : Matrix (Fin d) (Fin d) K) (w : Fin n → K) :
    (compF N n sel).mulVec w = (selMat d n sel)ᵀ.mulVec (N.mulVec ((selMat d n sel).mulVec w)) := by
  funext a
  rw [selMat_T_mulVec hlt]
  simp only [Matrix.mulVec, dotProduct, compF, Matrix.of_apply]
  symm
  calc ∑ l : Fin d, N ⟨sel a, hlt a a.2⟩ l * (∑ b : Fin n, selMat d n sel l b * w b)
      = ∑ b : Fin n, N ⟨sel a, hlt a a.2⟩ ⟨sel b, hlt b b.2⟩ * w b := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single ⟨sel b, hlt b b.2⟩]
        · simp [selMat]
        · intro l _ hl
          simp only [selMat]
          rw [ite_eq_right (fun he => hl (Fin.ext he)), zero_mul, mul_zero]
        · simp
    _ = _ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mv, dite_eq_left ⟨hlt a a.2, hlt b b.2⟩]

variable {ℓ : ℕ}

/-- The coordinates of level `ℓ`, listed by `sel`. -/
structure LevSel (lv : ℕ → ℕ) (d ℓ n : ℕ) (sel : ℕ → ℕ) : Prop where
  lt : ∀ a < n, sel a < d
  inj : ∀ a < n, ∀ b < n, sel a = sel b → a = b
  hlev : ∀ a < n, lv (sel a) = ℓ
  surj : ∀ k < d, lv k = ℓ → ∃ a < n, sel a = k

/-- **The diagonal block of a level is irreducible** when the factor of the flag is. -/
theorem irr_of_flag {R : RootPar} [Fact R.p.Prime] {G : Type*} [Group G]
    {B Bi : Matrix (Fin d) (Fin d) (ZMod R.p)} (hBi : Bi * B = 1) (hBBi : B * Bi = 1)
    {lev : ℕ → ℕ} (ρ : G →* Matrix (Fin d) (Fin d) (ZMod R.p))
    (hinv : ∀ g j, ((cSub lev d j).map (Matrix.toLin' B)).map (Matrix.toLin' (ρ g)) ≤
      (cSub lev d j).map (Matrix.toLin' B))
    (hirr : ∀ W : Submodule (ZMod R.p) (Fin d → ZMod R.p),
      (∀ g, W.map (Matrix.toLin' (ρ g)) ≤ W) → (cSub lev d ℓ).map (Matrix.toLin' B) ≤ W →
        W ≤ (cSub lev d (ℓ + 1)).map (Matrix.toLin' B) →
          W = (cSub lev d ℓ).map (Matrix.toLin' B) ∨ W = (cSub lev d (ℓ + 1)).map (Matrix.toLin' B))
    {n : ℕ} {sel : ℕ → ℕ} (hs : LevSel lev d ℓ n sel) :
    IrrFam R fun g => compF (Bi * ρ g * B) n sel := by
  intro W' hW'
  set E := selMat (K := ZMod R.p) d n sel
  set V := fun j => (cSub (K := ZMod R.p) lev d j).map (Matrix.toLin' B)
  set W := V ℓ ⊔ W'.map (Matrix.toLin' (B * E))
  -- the vector `E w'` has only coordinates of level `ℓ`
  have hE : ∀ w' : Fin n → ZMod R.p, ∀ k : Fin d, lev k ≠ ℓ → E.mulVec w' k = 0 := by
    intro w' k hk
    refine selMat_mulVec_zero w' k fun a he => hk ?_
    rw [← he]; exact hs.hlev a a.2
  have hEℓ : ∀ w' : Fin n → ZMod R.p, E.mulVec w' ∈ cSub lev d (ℓ + 1) := by
    intro w' k hk
    exact hE w' k (by omega)
  -- decomposition of a vector of level at most `ℓ`
  have hdec : ∀ y : Fin d → ZMod R.p, y ∈ cSub lev d (ℓ + 1) →
      y - E.mulVec (Eᵀ.mulVec y) ∈ cSub lev d ℓ := by
    intro y hy k hk
    rcases Nat.lt_or_ge ℓ (lev k) with h | h
    · rw [Pi.sub_apply, hy k h, hE _ k (by omega), sub_zero]
    · obtain ⟨a, ha, he⟩ := hs.surj k k.2 (le_antisymm h hk)
      have hk' : k = ⟨sel a, hs.lt a ha⟩ := Fin.ext he.symm
      rw [Pi.sub_apply, hk', selMat_mulVec hs.inj _ ⟨a, ha⟩, selMat_T_mulVec hs.lt]
      exact sub_self _
  have hBE : ∀ v, (B * E).mulVec v = B.mulVec (E.mulVec v) := fun v => (Matrix.mulVec_mulVec _ _ _).symm
  -- `W` is invariant
  have hWinv : ∀ g, W.map (Matrix.toLin' (ρ g)) ≤ W := by
    intro g
    rw [Submodule.map_sup]
    refine sup_le (le_sup_of_le_left (hinv g ℓ)) ?_
    rintro _ ⟨_, ⟨w', hw', rfl⟩, rfl⟩
    simp only [Matrix.toLin'_apply]
    set N := Bi * ρ g * B
    set y := N.mulVec (E.mulVec w')
    -- `ρ g (B E w') = B y`
    have hy1 : (ρ g).mulVec ((B * E).mulVec w') = B.mulVec y := by
      have e : B * (Bi * ρ g * B) = ρ g * B := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBBi, Matrix.one_mul]
      rw [show (ρ g).mulVec ((B * E).mulVec w') = (ρ g * B * E).mulVec w' by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc],
        show B.mulVec y = (B * (Bi * ρ g * B) * E).mulVec w' by
          simp only [y, N]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc], e]
    -- `y` has level at most `ℓ`
    have hyl : y ∈ cSub lev d (ℓ + 1) := by
      intro k hk
      simp only [y, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : lev l = ℓ
      · have := tri_of_inv hBi (M := ρ g) (fun j => hinv g j) (a := k) (b := l) (by omega)
        rw [mv_fin] at this
        rw [show N k l = 0 from this, zero_mul]
      · rw [show ∑ x, E l x * w' x = (E *ᵥ w') l from rfl, hE w' l hl, mul_zero]
    have hcomp : Eᵀ.mulVec y ∈ W' := by
      have := hW' g ⟨w', hw', rfl⟩
      simp only [Matrix.toLin'_apply] at this
      rw [compF_eq_sel hs.lt] at this
      exact this
    rw [hy1]
    have e : y = (y - E.mulVec (Eᵀ.mulVec y)) + E.mulVec (Eᵀ.mulVec y) := by abel
    rw [e, Matrix.mulVec_add]
    refine Submodule.add_mem_sup ⟨_, hdec y hyl, rfl⟩ ⟨_, hcomp, ?_⟩
    simp only [Matrix.toLin'_apply, hBE]
  have hle1 : V ℓ ≤ W := le_sup_left
  have hle2 : W ≤ V (ℓ + 1) := by
    refine sup_le (Submodule.map_mono fun x hx k hk => hx k (by omega)) ?_
    rintro _ ⟨w', -, rfl⟩
    exact ⟨_, hEℓ w', by simp only [Matrix.toLin'_apply, hBE]⟩
  rcases hirr W hWinv hle1 hle2 with h | h
  · left
    rw [eq_bot_iff]
    intro w' hw'
    have hmem : (B * E).mulVec w' ∈ V ℓ := by
      show _ ∈ (cSub lev d ℓ).map (Matrix.toLin' B)
      rw [← h]; exact Submodule.mem_sup_right ⟨w', hw', rfl⟩
    obtain ⟨c, hc, hce⟩ := hmem
    simp only [Matrix.toLin'_apply, hBE] at hce
    have hinj : c = E.mulVec w' := by
      have := congrArg Bi.mulVec hce
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBi, Matrix.one_mulVec,
        Matrix.one_mulVec] at this
    rw [Submodule.mem_bot]
    funext a
    have := congrFun hinj ⟨sel a, hs.lt a a.2⟩
    rw [selMat_mulVec hs.inj, hc _ (by rw [hs.hlev a a.2])] at this
    exact this.symm
  · right
    rw [eq_top_iff]
    intro w' _
    -- every unit vector of `K^n` lies in `W'`
    have hunit : ∀ a : Fin n, (Pi.single a 1 : Fin n → ZMod R.p) ∈ W' := by
      intro a
      have hv : B.mulVec (Pi.single ⟨sel a, hs.lt a a.2⟩ 1) ∈ V (ℓ + 1) :=
        ⟨_, fun k hk => by
          simp only [Pi.single_apply]
          rw [ite_eq_right]
          intro he
          rw [he] at hk
          simp only at hk
          rw [hs.hlev a a.2] at hk
          omega, rfl⟩
      change _ ∈ (cSub lev d (ℓ + 1)).map (Matrix.toLin' B) at hv
      rw [← h] at hv
      obtain ⟨_, ⟨c, hc, rfl⟩, _, ⟨u, hu, rfl⟩, he⟩ := Submodule.mem_sup.1 hv
      simp only [Matrix.toLin'_apply, hBE] at he
      rw [← Matrix.mulVec_add] at he
      have he' : c + E.mulVec u = Pi.single ⟨sel a, hs.lt a a.2⟩ 1 := by
        have := congrArg Bi.mulVec he
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBi, Matrix.one_mulVec,
          Matrix.one_mulVec] at this
      have hu' : u = Pi.single a 1 := by
        funext b
        have := congrFun he' ⟨sel b, hs.lt b b.2⟩
        rw [Pi.add_apply, hc _ (by rw [hs.hlev b b.2]), zero_add, selMat_mulVec hs.inj] at this
        rw [this]
        simp only [Pi.single_apply, Fin.ext_iff]
        by_cases hab : (b : ℕ) = a
        · rw [ite_eq_left hab, ite_eq_left (congrArg sel hab)]
        · rw [ite_eq_right hab, ite_eq_right (fun he => hab (hs.inj b b.2 a a.2 he))]
      rw [← hu']; exact hu
    have : w' = ∑ a : Fin n, w' a • (Pi.single a 1 : Fin n → ZMod R.p) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hunit a)

end Abs

end GroupIso.Deg2.R1
