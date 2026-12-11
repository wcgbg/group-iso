import GroupIso.Deg2.Alg.Combine

/-!
# The potential of the recursion

`transport:the-recursion-tree-bound` and the proof of `transport:tree`. A call with parameters `b, v`
and `m = dim Q` has weight `4 p^{k₀ (b + λ v)} (2m - 1)` with `k₀ = 12 r` (`wt`); `λ` is at least
the conversion constant `a` of R2, so R1 (`ℓ = 1`) and R2 do not increase the weight
(`transport:tree`). The weight of a call pays for its whole subtree:

* R1 with `ℓ ≥ 2` (`split_R1`): the quotient and the fibre have positive dimensions adding to `m`,
  so their weights add to at most the weight of the parent minus `4p^{k₀ e}`;
* R3 (`split_R3`): at most `2^b` cosets, each with two children whose `b` drops by a factor
  `(3r - 1)/(3r)`, so that `2^b p^{-k₀ b/(3r)} ≤ 2^b 2^{-4b}` pays for all of them
  (`transport_balanced`, `transport:balanced`; `transport_tree_split`);
* a local fibre (`loc_fibre`) has smaller dimension.

The potential of a continuation (`potF`) is the weight still to be spent on the remaining cosets.
-/

namespace GroupIso.Deg2.Alg

variable (R : RootPar) (A : Algs) (lam : ℕ)

/-- `k₀ = 12 r`. -/
def k0 : ℕ := 12 * R.r

/-- The weight `4 p^{k₀ e} (2m - 1)` of a call with exponent `e = b + λ v` and dimension `m`. -/
def wt (e m : ℕ) : ℕ := 4 * R.p ^ (k0 R * e) * (2 * m - 1)

/-- The exponent `e = b + λ v` of a call. -/
noncomputable def eOf (f : CallSt) : ℕ := bnum f + lam * vOf f

/-- The bound on `b` in the children of a split. -/
def bqOf (tag : ℕ) (f : CallSt) : ℕ :=
  if tag = 0 then bnum f else (3 * R.r - 1) * bnum f / (3 * R.r)

/-- The bound on the exponent in the children of a split. -/
noncomputable def eqOf (tag : ℕ) (f : CallSt) : ℕ := bqOf R tag f + lam * vOf f

/-- The weight bound of the quotient calls of a split. -/
noncomputable def Wq (tag : ℕ) (f : CallSt) : ℕ := wt R (eqOf R lam tag f) (mOf (qOf A tag f 0))

/-- The weight bound of the fibre calls of a split. -/
noncomputable def Wf (tag : ℕ) (f : CallSt) : ℕ :=
  wt R (eqOf R lam tag f) (mOf f - mOf (qOf A tag f 0))

/-- **The potential of a frame**: the weight of a call; for a continuation, the weight still to be
spent on the remaining coset cases (a fibre call when waiting for a quotient answer, and two calls
for every later coset). -/
noncomputable def potF (fr : Frame) : ℕ :=
  fr.2.elim (wt R (eOf lam fr.1) (mOf fr.1)) fun k =>
    if k.1 = 2 then 0
    else (if k.2.2.1.isSome then 0 else Wf R A lam k.1 fr.1 + 2) +
      ((planOf A k.1 fr.1).1.length - k.2.1 - 1) *
        (Wq R A lam k.1 fr.1 + Wf R A lam k.1 fr.1 + 4)

variable {R A lam} {f : CallSt} {tag : ℕ}

theorem wt_mono (hp : 1 ≤ R.p) {e e' m m' : ℕ} (he : e ≤ e') (hm : m ≤ m') :
    wt R e m ≤ wt R e' m' := by
  unfold wt
  have h1 : R.p ^ (k0 R * e) ≤ R.p ^ (k0 R * e') :=
    Nat.pow_le_pow_right hp (Nat.mul_le_mul_left _ he)
  have h2 : 2 * m - 1 ≤ 2 * m' - 1 := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h2

theorem bq_le {tag : ℕ} {f c : CallSt} (htag : tag ≤ 1)
    (h0 : tag = 0 → 1 * bnum c ≤ 1 * bnum f)
    (h1 : tag = 1 → 3 * R.r * bnum c ≤ (3 * R.r - 1) * bnum f) (hr : 1 ≤ R.r) :
    bnum c ≤ bqOf R tag f := by
  unfold bqOf
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 htag with rfl | rfl
  · simpa using h0 rfl
  · simp only [one_ne_zero, ↓reduceIte]
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact h1 rfl

/-- The quotient calls of a split have weight at most `Wq`. -/
theorem quot_le_Wq (hc : SplitCtx A R f tag) (hr : 1 ≤ R.r) {j : ℕ}
    (hj : j < (planOf A tag f).1.length) :
    wt R (eOf lam (qOf A tag f j)) (mOf (qOf A tag f j)) ≤ Wq R A lam tag f := by
  have hp : 1 ≤ R.p := (hc.pre.prime.one_lt).le
  have hW : SplitW R f (planOf A tag f) (qA A tag) (fA A tag)
      (if tag = 0 then 1 else 3 * R.r - 1) (if tag = 0 then 1 else 3 * R.r) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc.tag_le with rfl | rfl
    · simpa using (hc.w0 rfl).1
    · simpa using (hc.w1 rfl).1
  have hb := hW.bq j hj
  refine wt_mono hp (Nat.add_le_add (bq_le hc.tag_le (fun h => by simpa [h, qOf, fOf] using hb.1)
    (fun h => by simpa [h, qOf, fOf] using hb.1) hr) (Nat.mul_le_mul_left _ hb.2)) (hW.mq j hj).le

/-- The fibre calls of a split have weight at most `Wf`. -/
theorem fib_le_Wf (hc : SplitCtx A R f tag) (hr : 1 ≤ R.r) {j : ℕ}
    (hj : j < (planOf A tag f).1.length) {a : List ℕ} {gs : List (List ℕ)}
    (hq : Post (qOf A tag f j) R (some (a, gs))) :
    wt R (eOf lam (fOf A tag f j (a, gs))) (mOf (fOf A tag f j (a, gs))) ≤ Wf R A lam tag f := by
  have hp : 1 ≤ R.p := (hc.pre.prime.one_lt).le
  have hW : SplitW R f (planOf A tag f) (qA A tag) (fA A tag)
      (if tag = 0 then 1 else 3 * R.r - 1) (if tag = 0 then 1 else 3 * R.r) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc.tag_le with rfl | rfl
    · simpa using (hc.w0 rfl).1
    · simpa using (hc.w1 rfl).1
  have hb := hW.bf j hj a gs hq
  have hm := hW.mf j hj a gs hq
  refine wt_mono hp (Nat.add_le_add (bq_le hc.tag_le (fun h => by simpa [h, qOf, fOf] using hb.1)
    (fun h => by simpa [h, qOf, fOf] using hb.1) hr) (Nat.mul_le_mul_left _ hb.2)) ?_
  change mOf (fA A tag (f, planOf A tag f, j, (a, gs))) ≤ mOf f - mOf (qA A tag (f, planOf A tag f, 0))
  omega

/-- **The weights of R1** (`ℓ ≥ 2`): the quotient and the fibre, and the steps between them, fit
in the weight of the call. -/
theorem split_R1 (hc : SplitCtx A R f 0) :
    Wq R A lam 0 f + Wf R A lam 0 f + 4 ≤ wt R (eOf lam f) (mOf f) := by
  obtain ⟨-, -, h1, h2⟩ := hc.w0 rfl
  have hp : 1 ≤ R.p := (hc.pre.prime.one_lt).le
  have he : eqOf R lam 0 f = eOf lam f := by simp [eqOf, bqOf, eOf]
  simp only [Wq, Wf, wt, he]
  set P := 4 * R.p ^ (k0 R * eOf lam f)
  have hP : 4 ≤ P := by
    have : 1 ≤ R.p ^ (k0 R * eOf lam f) := Nat.one_le_pow _ _ hp
    simp only [P]; omega
  set mq := mOf (qOf A 0 f 0)
  have e1 : 2 * mq - 1 + (2 * (mOf f - mq) - 1) + 1 = 2 * mOf f - 1 := by omega
  calc P * (2 * mq - 1) + P * (2 * (mOf f - mq) - 1) + 4
      ≤ P * (2 * mq - 1) + P * (2 * (mOf f - mq) - 1) + P := by omega
    _ = P * (2 * mOf f - 1) := by rw [← e1]; ring

/-- **The weights of R3**: all coset cases fit in the weight of the call (`transport:balanced`,
`transport_tree_split`). -/
theorem split_R3 (hc : SplitCtx A R f 1) (hr : 1 ≤ R.r) :
    (planOf A 1 f).1.length * (Wq R A lam 1 f + Wf R A lam 1 f + 4) ≤
      wt R (eOf lam f) (mOf f) := by
  obtain ⟨hW, hk, hb⟩ := hc.w1 rfl
  have hp1 : 2 ≤ R.p := hc.pre.prime.two_le
  have hm := hc.m_pos
  set b := bnum f
  set m := mOf f
  set mq := mOf (qOf A 1 f 0)
  have hmq : mq ≤ m := hW.mq_le
  set bq := (3 * R.r - 1) * b / (3 * R.r)
  have hbq : 3 * R.r * bq ≤ (3 * R.r - 1) * b := by
    rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hbqb : bq ≤ b := by
    have : (3 * R.r - 1) * b ≤ 3 * R.r * b := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    nlinarith
  have hgap : b ≤ 3 * R.r * (b - bq) := by
    rw [Nat.mul_sub]
    have : 3 * R.r * b - (3 * R.r - 1) * b = b := by
      rw [← Nat.sub_mul]; simp [Nat.sub_sub_self (show 1 ≤ 3 * R.r by omega)]
    omega
  have hb1 : 1 ≤ b := by omega
  have he : eqOf R lam 1 f = bq + lam * vOf f := by simp [eqOf, bqOf, bq, b]
  have he' : eOf lam f = (bq + lam * vOf f) + (b - bq) := by simp only [eOf, b]; omega
  set P' := R.p ^ (k0 R * (bq + lam * vOf f))
  set X := R.p ^ (k0 R * (b - bq))
  have hP' : 1 ≤ P' := Nat.one_le_pow _ _ (by omega)
  have hPX : R.p ^ (k0 R * eOf lam f) = P' * X := by
    rw [he', Nat.mul_add, pow_add]
  -- `3 · 2^b ≤ p^{k₀ (b - b_q)}`
  have hX : 3 * 2 ^ b ≤ X := by
    have h1 : 2 ^ (4 * b) ≤ X := by
      calc 2 ^ (4 * b) ≤ 2 ^ (k0 R * (b - bq)) :=
            Nat.pow_le_pow_right (by norm_num) (by simp only [k0]; nlinarith)
        _ ≤ X := Nat.pow_le_pow_left hp1 _
    have h2 : 3 * 2 ^ b ≤ 2 ^ (4 * b) := by
      have : 2 ^ (4 * b) = 2 ^ b * 2 ^ (3 * b) := by rw [← pow_add]; ring_nf
      rw [this]
      have : 8 ≤ 2 ^ (3 * b) :=
        (show (8 : ℕ) = 2 ^ 3 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    omega
  simp only [Wq, Wf, wt, he, hPX]
  -- each coset costs at most `12 P' m`
  have hcost : 4 * P' * (2 * mq - 1) + 4 * P' * (2 * (m - mq) - 1) + 4 ≤ 12 * P' * m := by
    have e1 : 2 * mq - 1 + (2 * (m - mq) - 1) ≤ 2 * m := by omega
    have : 4 * P' * (2 * mq - 1) + 4 * P' * (2 * (m - mq) - 1) ≤ 4 * P' * (2 * m) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ e1
    nlinarith
  have hkb : (planOf A 1 f).1.length ≤ 2 ^ b := hk
  calc (planOf A 1 f).1.length *
        (4 * P' * (2 * mq - 1) + 4 * P' * (2 * (m - mq) - 1) + 4)
      ≤ 2 ^ b * (12 * P' * m) := Nat.mul_le_mul hkb hcost
    _ = 4 * P' * (3 * 2 ^ b) * m := by ring
    _ ≤ 4 * P' * X * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX)
    _ ≤ 4 * (P' * X) * (2 * m - 1) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)

/-- **A local fibre** has smaller dimension and no larger exponent. -/
theorem loc_fibre (hp : 1 ≤ R.p) {e e' m m' : ℕ} (he : e' ≤ e) (hm : m' < m) :
    wt R e' m' + 2 ≤ wt R e m := by
  have h1 := wt_mono (R := R) hp he (le_refl m')
  unfold wt at h1 ⊢
  have : 1 ≤ R.p ^ (k0 R * e) := Nat.one_le_pow _ _ hp
  have h2 : 4 * R.p ^ (k0 R * e) * (2 * m' - 1) + 2 ≤ 4 * R.p ^ (k0 R * e) * (2 * m - 1) := by
    have e2 : 2 * m' - 1 + 1 ≤ 2 * m - 1 := by omega
    calc 4 * R.p ^ (k0 R * e) * (2 * m' - 1) + 2 ≤ 4 * R.p ^ (k0 R * e) * (2 * m' - 1) +
          4 * R.p ^ (k0 R * e) * 1 := by omega
      _ = 4 * R.p ^ (k0 R * e) * (2 * m' - 1 + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ e2
  omega

end GroupIso.Deg2.Alg
