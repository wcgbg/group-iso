import GroupIso.Prelim.TensorMatrixValues

/-!
# Evaluation on the bases of the argument factors: coordinates

`transport:degree-two-evaluation` (proof of `transport:degree-two-evaluation`): "On `D × 1`, all argument
factors are fixed pointwise. Evaluating on their bases therefore identifies the module with fixed
copies of tensor modules having at most two moving active factors." In coordinates: a tensor
summand `c = F_1 ⊗ ⋯ ⊗ F_n` whose auxiliary factors (`ax`) act trivially is the direct sum of
`nA c = ∏_{aux} dim F_j` copies of the tensor product `actF c` of its active factors, in order.

The coordinates of `c` are mixed-radix numbers in the digits of the factors (first factor most
significant, `compMat`). The copy index `a` collects the digits of the auxiliary factors and the
coordinate `b` of the copy those of the active factors (both in order); `srcC c a b` is the
coordinate of `c` with these digits. On the whole tensor module, the coordinate `k` of the
expanded module `expZ cnt Z` (each summand `c` replaced by `cnt c = nA c` copies of `actF c`)
comes from the coordinate `srcS Z k` of `Z`.

* `mv_compMat_srcC`, `mv_shapeMat_expZ`: if the auxiliary factor matrices are identities, the
  entries of the expanded matrix are those of the old one at the source coordinates;
* `srcS_lt`, `srcS_inj`: the source map is a permutation of the coordinates;
* `mulVec_phi`: the coordinate change `phi` intertwines the two matrices (with extra
  coordinates, carrying zeros, appended to the expanded module).

Matrices are compared through their entries at natural-number indices (`mv`).
-/

namespace GroupIso.Deg2.W3Eval

open GroupIso.GroupIsoSec.CohomAlg Matrix

section Index

variable (d : ℕ → ℕ) (ax : ℕ → Bool)

/-- The auxiliary factors of a summand, in order. -/
def auxF (c : Component) : Component := c.filter fun f => ax f.idx

/-- The active factors of a summand, in order. -/
def actF (c : Component) : Component := c.filter fun f => !ax f.idx

/-- The number of copies: the dimension of the auxiliary part of a summand. -/
def nA (c : Component) : ℕ := compDim d (auxF ax c)

/-- The dimension of the active part of a summand. -/
def dA (c : Component) : ℕ := compDim d (actF ax c)

/-- The coordinate of the summand `c` whose auxiliary digits form `a` and whose active digits
form `b` (mixed radix, first factor most significant). -/
def srcC : Component → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | f :: c, a, b =>
    if ax f.idx then a / nA d ax c * compDim d c + srcC c (a % nA d ax c) b
    else b / dA d ax c * compDim d c + srcC c a (b % dA d ax c)

/-- The source coordinate, in `Z`, of the coordinate `k` of the expanded module. -/
def srcS : TensorShape → ℕ → ℕ
  | [], _ => 0
  | c :: Z, k =>
    if k < compDim d c then srcC d ax c (k / dA d ax c) (k % dA d ax c)
    else compDim d c + srcS Z (k - compDim d c)

/-- The expanded tensor module: each summand `c` replaced by `cnt c` copies of its active part. -/
def expZ (cnt : Component → ℕ) (Z : TensorShape) : TensorShape :=
  Z.flatMap fun c => List.replicate (cnt c) (actF ax c)

variable {d ax}

@[simp] theorem auxF_nil : auxF ax [] = [] := rfl
@[simp] theorem actF_nil : actF ax [] = [] := rfl

theorem auxF_cons_aux {f : Factor} {c : Component} (h : ax f.idx = true) :
    auxF ax (f :: c) = f :: auxF ax c := by
  simp [auxF, h]

theorem auxF_cons_act {f : Factor} {c : Component} (h : ax f.idx = false) :
    auxF ax (f :: c) = auxF ax c := by
  simp [auxF, h]

theorem actF_cons_aux {f : Factor} {c : Component} (h : ax f.idx = true) :
    actF ax (f :: c) = actF ax c := by
  simp [actF, h]

theorem actF_cons_act {f : Factor} {c : Component} (h : ax f.idx = false) :
    actF ax (f :: c) = f :: actF ax c := by
  simp [actF, h]

@[simp] theorem compDim_nil : compDim d [] = 1 := rfl

theorem nA_nil : nA d ax [] = 1 := rfl
theorem dA_nil : dA d ax [] = 1 := rfl

theorem nA_cons_aux {f : Factor} {c : Component} (h : ax f.idx = true) :
    nA d ax (f :: c) = d f.idx * nA d ax c := by
  rw [nA, auxF_cons_aux h, compDim_cons]; rfl

theorem nA_cons_act {f : Factor} {c : Component} (h : ax f.idx = false) :
    nA d ax (f :: c) = nA d ax c := by
  rw [nA, auxF_cons_act h]; rfl

theorem dA_cons_aux {f : Factor} {c : Component} (h : ax f.idx = true) :
    dA d ax (f :: c) = dA d ax c := by
  rw [dA, actF_cons_aux h]; rfl

theorem dA_cons_act {f : Factor} {c : Component} (h : ax f.idx = false) :
    dA d ax (f :: c) = d f.idx * dA d ax c := by
  rw [dA, actF_cons_act h, compDim_cons]; rfl

/-- The dimension of a summand is the number of copies times the dimension of a copy. -/
theorem compDim_eq_nA_mul (c : Component) : compDim d c = nA d ax c * dA d ax c := by
  induction c with
  | nil => rfl
  | cons f c ih =>
    rw [compDim_cons, ih]
    cases h : ax f.idx
    · rw [nA_cons_act h, dA_cons_act h]; ring
    · rw [nA_cons_aux h, dA_cons_aux h]; ring

theorem srcC_lt (c : Component) {a b : ℕ} (ha : a < nA d ax c) (hb : b < dA d ax c) :
    srcC d ax c a b < compDim d c := by
  induction c generalizing a b with
  | nil => simp [srcC]
  | cons f c ih =>
    rw [compDim_cons]
    simp only [srcC]
    cases h : ax f.idx
    · rw [nA_cons_act h] at ha
      rw [dA_cons_act h] at hb
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hd : 0 < dA d ax c := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hb; simp at hb
      have h1 := ih ha (Nat.mod_lt b hd)
      have h2 : b / dA d ax c < d f.idx := (Nat.div_lt_iff_lt_mul hd).2 hb
      calc b / dA d ax c * compDim d c + srcC d ax c a (b % dA d ax c)
          < (b / dA d ax c + 1) * compDim d c := by rw [Nat.succ_mul]; omega
        _ ≤ d f.idx * compDim d c := Nat.mul_le_mul_right _ h2
    · rw [nA_cons_aux h] at ha
      rw [dA_cons_aux h] at hb
      simp only [↓reduceIte]
      have hn : 0 < nA d ax c := Nat.pos_of_ne_zero fun h0 => by rw [h0] at ha; simp at ha
      have h1 := ih (Nat.mod_lt a hn) hb
      have h2 : a / nA d ax c < d f.idx := (Nat.div_lt_iff_lt_mul hn).2 ha
      calc a / nA d ax c * compDim d c + srcC d ax c (a % nA d ax c) b
          < (a / nA d ax c + 1) * compDim d c := by rw [Nat.succ_mul]; omega
        _ ≤ d f.idx * compDim d c := Nat.mul_le_mul_right _ h2

theorem shapeDim_cons (c : Component) (Z : TensorShape) :
    shapeDim d (c :: Z) = compDim d c + shapeDim d Z := by
  simp [shapeDim]

theorem shapeDim_append (Z Z' : TensorShape) :
    shapeDim d (Z ++ Z') = shapeDim d Z + shapeDim d Z' := by
  simp [shapeDim]

theorem shapeDim_replicate (n : ℕ) (c : Component) :
    shapeDim d (List.replicate n c) = n * compDim d c := by
  induction n with
  | zero => simp [shapeDim]
  | succ n ih => rw [List.replicate_succ, shapeDim_cons, ih]; ring

theorem shapeDim_expZ {cnt : Component → ℕ} {Z : TensorShape}
    (hcnt : ∀ c ∈ Z, cnt c * dA d ax c = compDim d c) :
    shapeDim d (expZ ax cnt Z) = shapeDim d Z := by
  induction Z with
  | nil => rfl
  | cons c Z ih =>
    have e : expZ ax cnt (c :: Z) = List.replicate (cnt c) (actF ax c) ++ expZ ax cnt Z := by
      simp [expZ]
    rw [e, shapeDim_append, shapeDim_replicate, shapeDim_cons,
      ih fun c' hc' => hcnt c' (List.mem_cons_of_mem _ hc')]
    exact congrArg (· + shapeDim d Z) (hcnt c (List.mem_cons_self ..))

theorem srcS_lt (Z : TensorShape) {k : ℕ} (hk : k < shapeDim d Z) : srcS d ax Z k < shapeDim d Z := by
  induction Z generalizing k with
  | nil => simp [shapeDim] at hk
  | cons c Z ih =>
    rw [shapeDim_cons] at hk ⊢
    simp only [srcS]
    split_ifs with h
    · have hd : 0 < dA d ax c := by
        rcases Nat.eq_zero_or_pos (dA d ax c) with h0 | h0
        · rw [compDim_eq_nA_mul (ax := ax), h0, Nat.mul_zero] at h; omega
        · exact h0
      have hk1 : k / dA d ax c < nA d ax c := by
        rw [Nat.div_lt_iff_lt_mul hd, ← compDim_eq_nA_mul]; exact h
      have := srcC_lt c hk1 (Nat.mod_lt k hd)
      omega
    · have := ih (k := k - compDim d c) (by omega)
      omega

end Index

/-! ### Entries of the matrices -/

section Entries

variable {K : Type*} [CommRing K] {d : ℕ → ℕ} {ax : ℕ → Bool}

theorem mv_one' {n i j : ℕ} (hi : i < n) (hj : j < n) :
    mv (1 : Matrix (Fin n) (Fin n) K) i j = if i = j then 1 else 0 := by
  simp only [mv, dite_eq_left (And.intro hi hj), Matrix.one_apply, Fin.mk.injEq]

/-- The entries of a Kronecker product in a block whose first digit is read by `q`. -/
theorem mv_kron_digits {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    {q q' s s' : ℕ} (hs : s < b) (hs' : s' < b) :
    mv (kron A B) (q * b + s) (q' * b + s') = mv A q q' * mv B s s' := by
  have hb : 0 < b := by omega
  rw [mv_kron]
  rw [Nat.add_comm (q * b), Nat.add_comm (q' * b), Nat.add_mul_div_right _ _ hb,
    Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hs, Nat.div_eq_of_lt hs', Nat.add_mul_mod_self_right,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs', zero_add, zero_add]

/-- **The entries of a summand at source coordinates.** If the auxiliary factor matrices are
identities, the entry of `c` at the coordinates with digits `(a, b)` and `(a', b')` is `0` unless
`a = a'`, and then it is the entry of the active part at `(b, b')`. -/
theorem mv_compMat_srcC (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (c : Component) (hM : ∀ f ∈ c, ax f.idx = true → factorMat p d M f = 1)
    {a a' b b' : ℕ} (ha : a < nA d ax c) (ha' : a' < nA d ax c) (hb : b < dA d ax c)
    (hb' : b' < dA d ax c) :
    mv (compMat p d M c) (srcC d ax c a b) (srcC d ax c a' b') =
      (if a = a' then 1 else 0) * mv (compMat p d M (actF ax c)) b b' := by
  induction c generalizing a a' b b' with
  | nil =>
    rw [nA_nil] at ha ha'
    rw [dA_nil] at hb hb'
    obtain rfl : a = 0 := by omega
    obtain rfl : a' = 0 := by omega
    obtain rfl : b = 0 := by omega
    obtain rfl : b' = 0 := by omega
    simp [srcC, compMat]
  | cons f c ih =>
    have hc : ∀ g ∈ c, ax g.idx = true → factorMat p d M g = 1 :=
      fun g hg => hM g (List.mem_cons_of_mem _ hg)
    cases h : ax f.idx
    · rw [nA_cons_act h] at ha ha'
      rw [dA_cons_act h] at hb hb'
      have hd : 0 < dA d ax c := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hb; simp at hb
      have hs : ∀ x y, srcC d ax (f :: c) x y =
          y / dA d ax c * compDim d c + srcC d ax c x (y % dA d ax c) := fun x y => by
        simp [srcC, h]
      rw [hs, hs, actF_cons_act h]
      show mv (kron (factorMat p d M f) (compMat p d M c)) _ _ =
        _ * mv (kron (factorMat p d M f) (compMat p d M (actF ax c))) b b'
      rw [mv_kron_digits _ _ (srcC_lt c ha (Nat.mod_lt b hd)) (srcC_lt c ha' (Nat.mod_lt b' hd)),
        ih hc ha ha' (Nat.mod_lt b hd) (Nat.mod_lt b' hd)]
      have hk := mv_kron_digits (factorMat p d M f) (compMat p d M (actF ax c))
        (q := b / dA d ax c) (q' := b' / dA d ax c) (s := b % dA d ax c) (s' := b' % dA d ax c)
        (Nat.mod_lt b hd) (Nat.mod_lt b' hd)
      rw [show b / dA d ax c * compDim d (actF ax c) + b % dA d ax c = b from
          Nat.div_add_mod' b _,
        show b' / dA d ax c * compDim d (actF ax c) + b' % dA d ax c = b' from
          Nat.div_add_mod' b' _] at hk
      rw [hk]
      ring
    · rw [nA_cons_aux h] at ha ha'
      rw [dA_cons_aux h] at hb hb'
      have hn : 0 < nA d ax c := Nat.pos_of_ne_zero fun h0 => by rw [h0] at ha; simp at ha
      have hs : ∀ x y, srcC d ax (f :: c) x y =
          x / nA d ax c * compDim d c + srcC d ax c (x % nA d ax c) y := fun x y => by
        simp [srcC, h]
      rw [hs, hs, actF_cons_aux h]
      show mv (kron (factorMat p d M f) (compMat p d M c)) _ _ = _
      rw [mv_kron_digits _ _ (srcC_lt c (Nat.mod_lt a hn) hb) (srcC_lt c (Nat.mod_lt a' hn) hb'),
        ih hc (Nat.mod_lt a hn) (Nat.mod_lt a' hn) hb hb', hM f (List.mem_cons_self ..) h]
      have hq : a / nA d ax c < d f.idx := (Nat.div_lt_iff_lt_mul hn).2 ha
      have hq' : a' / nA d ax c < d f.idx := (Nat.div_lt_iff_lt_mul hn).2 ha'
      rw [mv_one' hq hq', ← mul_assoc]
      congr 1
      have e1 := Nat.div_add_mod a (nA d ax c)
      have e2 := Nat.div_add_mod a' (nA d ax c)
      by_cases hh : a = a'
      · subst hh; simp
      · rw [ite_eq_right hh]
        by_cases h1 : a / nA d ax c = a' / nA d ax c
        · have h2 : ¬ a % nA d ax c = a' % nA d ax c := fun h2 =>
            hh (by rw [← e1, ← e2, h1, h2])
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]

/-- The entries of a block-diagonal sum of two tensor modules. -/
theorem mv_shapeMat_append (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (Z Z' : TensorShape) (i j : ℕ) :
    mv (shapeMat p d M (Z ++ Z')) i j =
      if i < shapeDim d Z then (if j < shapeDim d Z then mv (shapeMat p d M Z) i j else 0)
      else (if j < shapeDim d Z then 0
        else mv (shapeMat p d M Z') (i - shapeDim d Z) (j - shapeDim d Z)) := by
  induction Z generalizing i j with
  | nil => simp [shapeDim]
  | cons c Z ih =>
    show mv (blockSum (compMat p d M c) (shapeMat p d M (Z ++ Z'))) i j =
      if i < shapeDim d (c :: Z) then
        (if j < shapeDim d (c :: Z) then mv (blockSum (compMat p d M c) (shapeMat p d M Z)) i j
          else 0)
      else (if j < shapeDim d (c :: Z) then 0
        else mv (shapeMat p d M Z') (i - shapeDim d (c :: Z)) (j - shapeDim d (c :: Z)))
    rw [mv_blockSum, mv_blockSum, ih, shapeDim_cons]
    split_ifs <;> first | rfl | (exfalso; omega) | rw [Nat.sub_sub, Nat.sub_sub]

theorem mv_shapeMat_append' (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (Z Z' : TensorShape) {n : ℕ} (hn : shapeDim d Z = n) (i j : ℕ) :
    mv (shapeMat p d M (Z ++ Z')) i j =
      if i < n then (if j < n then mv (shapeMat p d M Z) i j else 0)
      else (if j < n then 0 else mv (shapeMat p d M Z') (i - n) (j - n)) := by
  subst hn; exact mv_shapeMat_append p M Z Z' i j

/-- The entries of `n` copies of one summand. -/
theorem mv_shapeMat_replicate (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (A : Component) (n : ℕ) {i j : ℕ} (hi : i < n * compDim d A) (hj : j < n * compDim d A) :
    mv (shapeMat p d M (List.replicate n A)) i j =
      if i / compDim d A = j / compDim d A then
        mv (compMat p d M A) (i % compDim d A) (j % compDim d A) else 0 := by
  have hP0 : 0 < compDim d A := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hi; omega
  induction n generalizing i j with
  | zero => simp at hi
  | succ n ih =>
    show mv (blockSum (compMat p d M A) (shapeMat p d M (List.replicate n A))) i j = _
    rw [mv_blockSum]
    rw [Nat.succ_mul] at hi hj
    by_cases hi' : i < compDim d A <;> by_cases hj' : j < compDim d A
    · rw [ite_eq_left hi', ite_eq_left hj', Nat.div_eq_of_lt hi', Nat.div_eq_of_lt hj',
        ite_eq_left rfl, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj']
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hj')
      rw [ite_eq_left hi', ite_eq_right hj', Nat.div_eq_of_lt hi', Nat.add_div_left _ hP0]
      exact (ite_eq_right (Nat.succ_ne_zero _).symm).symm
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi')
      rw [ite_eq_right hi', ite_eq_left hj', Nat.div_eq_of_lt hj', Nat.add_div_left _ hP0]
      exact (ite_eq_right (Nat.succ_ne_zero _)).symm
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi')
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hj')
      rw [ite_eq_right hi', ite_eq_right hj', Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
        ih (by omega) (by omega), Nat.add_div_left _ hP0, Nat.add_div_left _ hP0]
      simp only [Nat.add_right_cancel_iff, Nat.add_mod_left]

/-- **The entries of the expanded module at source coordinates.** -/
theorem mv_shapeMat_expZ (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    {cnt : Component → ℕ} (Z : TensorShape) (hcnt : ∀ c ∈ Z, cnt c * dA d ax c = compDim d c)
    (hM : ∀ c ∈ Z, ∀ f ∈ c, ax f.idx = true → factorMat p d M f = 1) {k l : ℕ}
    (hk : k < shapeDim d Z) (hl : l < shapeDim d Z) :
    mv (shapeMat p d M (expZ ax cnt Z)) k l =
      mv (shapeMat p d M Z) (srcS d ax Z k) (srcS d ax Z l) := by
  induction Z generalizing k l with
  | nil => simp [shapeDim] at hk
  | cons c Z ih =>
    have hc := hcnt c (List.mem_cons_self ..)
    have hZ : ∀ c' ∈ Z, cnt c' * dA d ax c' = compDim d c' :=
      fun c' hc' => hcnt c' (List.mem_cons_of_mem _ hc')
    have hMZ : ∀ c' ∈ Z, ∀ f ∈ c', ax f.idx = true → factorMat p d M f = 1 :=
      fun c' hc' => hM c' (List.mem_cons_of_mem _ hc')
    rw [shapeDim_cons] at hk hl
    have hrep : shapeDim d (List.replicate (cnt c) (actF ax c)) = compDim d c := by
      rw [shapeDim_replicate]; exact hc
    have e : expZ ax cnt (c :: Z) = List.replicate (cnt c) (actF ax c) ++ expZ ax cnt Z := by
      simp [expZ]
    rw [e, mv_shapeMat_append' p M _ _ hrep]
    show _ = mv (blockSum (compMat p d M c) (shapeMat p d M Z)) _ _
    rw [mv_blockSum]
    have hS1 : ∀ x, x < compDim d c →
        srcS d ax (c :: Z) x = srcC d ax c (x / dA d ax c) (x % dA d ax c) := fun x hx => by
      simp [srcS, hx]
    have hS2 : ∀ x, ¬ x < compDim d c →
        srcS d ax (c :: Z) x = compDim d c + srcS d ax Z (x - compDim d c) := fun x hx => by
      simp [srcS, hx]
    have hsrc : ∀ x, x < compDim d c → srcC d ax c (x / dA d ax c) (x % dA d ax c) < compDim d c ∧
        x / dA d ax c < nA d ax c ∧ x % dA d ax c < dA d ax c := by
      intro x hx
      have hd : 0 < dA d ax c := by
        rcases Nat.eq_zero_or_pos (dA d ax c) with h0 | h0
        · rw [compDim_eq_nA_mul (ax := ax), h0, Nat.mul_zero] at hx; omega
        · exact h0
      have hx1 : x / dA d ax c < nA d ax c := by
        rw [Nat.div_lt_iff_lt_mul hd, ← compDim_eq_nA_mul]; exact hx
      exact ⟨srcC_lt c hx1 (Nat.mod_lt x hd), hx1, Nat.mod_lt x hd⟩
    by_cases hk' : k < compDim d c <;> by_cases hl' : l < compDim d c
    · obtain ⟨s1, a1, b1⟩ := hsrc k hk'
      obtain ⟨s2, a2, b2⟩ := hsrc l hl'
      rw [hS1 k hk', hS1 l hl', ite_eq_left hk', ite_eq_left hl', ite_eq_left s1, ite_eq_left s2,
        mv_compMat_srcC p M c (hM c (List.mem_cons_self ..)) a1 a2 b1 b2,
        mv_shapeMat_replicate p M _ _ (lt_of_lt_of_eq hk' hc.symm) (lt_of_lt_of_eq hl' hc.symm)]
      split_ifs <;> simp_all [dA]
    · obtain ⟨s1, -, -⟩ := hsrc k hk'
      rw [hS1 k hk', hS2 l hl', ite_eq_left hk', ite_eq_right hl', ite_eq_left s1,
        ite_eq_right (by omega)]
    · obtain ⟨s2, -, -⟩ := hsrc l hl'
      rw [hS2 k hk', hS1 l hl', ite_eq_right hk', ite_eq_left hl', ite_eq_right (by omega),
        ite_eq_left s2]
    · rw [hS2 k hk', hS2 l hl', ite_eq_right hk', ite_eq_right hl', ite_eq_right (by omega),
        ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
        ih hZ hMZ (by omega) (by omega)]

end Entries

/-! ### The source map is a permutation -/

section Perm

variable {d : ℕ → ℕ} {ax : ℕ → Bool}

theorem compMat_eq_one {K : Type*} [CommRing K] (p : ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (c : Component)
    (h : ∀ f ∈ c, factorMat p d M f = 1) : compMat p d M c = 1 := by
  induction c with
  | nil => rfl
  | cons f c ih =>
    show kron (factorMat p d M f) (compMat p d M c) = 1
    rw [h f (List.mem_cons_self ..), ih fun g hg => h g (List.mem_cons_of_mem _ hg)]
    exact kron_one

theorem shapeMat_eq_one {K : Type*} [CommRing K] (p : ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (Z : TensorShape)
    (h : ∀ c ∈ Z, ∀ f ∈ c, factorMat p d M f = 1) : shapeMat p d M Z = 1 := by
  induction Z with
  | nil => rfl
  | cons c Z ih =>
    show blockSum (compMat p d M c) (shapeMat p d M Z) = 1
    rw [compMat_eq_one p M c (h c (List.mem_cons_self ..)),
      ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]
    exact blockSum_one

/-- The factor matrices of the identity family, with `p = 1` (no twist). -/
theorem factorMat_one_one (f : Factor) :
    factorMat (K := ℤ) 1 d (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) ℤ)) f = 1 := by
  unfold factorMat
  simp only [one_pow, pow_one]
  have : (1 : Matrix (Fin (d f.idx)) (Fin (d f.idx)) ℤ).map (fun x => x) = 1 := by
    ext i j; simp
  rw [this]
  split <;> simp

/-- **The source map is injective** on the coordinates of `Z`: apply `mv_shapeMat_expZ` to the
identity matrices. -/
theorem srcS_inj {cnt : Component → ℕ} (Z : TensorShape)
    (hcnt : ∀ c ∈ Z, cnt c * dA d ax c = compDim d c) {k l : ℕ} (hk : k < shapeDim d Z)
    (hl : l < shapeDim d Z) (h : srcS d ax Z k = srcS d ax Z l) : k = l := by
  have key := mv_shapeMat_expZ (K := ℤ) 1 (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) ℤ)) Z hcnt
    (fun c _ f _ _ => factorMat_one_one f) hk hl
  rw [shapeMat_eq_one 1 _ _ (fun c _ f _ => factorMat_one_one f),
    shapeMat_eq_one 1 _ _ (fun c _ f _ => factorMat_one_one f)] at key
  have hdim := shapeDim_expZ (ax := ax) hcnt
  rw [mv_one' (by rw [hdim]; exact hk) (by rw [hdim]; exact hl),
    mv_one' (srcS_lt Z hk) (srcS_lt Z hl), ite_eq_left h] at key
  by_contra hne
  rw [ite_eq_right hne] at key
  exact zero_ne_one key

end Perm

/-! ### The coordinate change -/

section Phi

variable {K : Type*} [CommRing K]

/-- The coordinate change from `Z` (dimension `n`) to the expanded module followed by extra
coordinates (dimension `n'`): the coordinate `k < n` of the new vector is the coordinate `src k`
of the old one, the extra coordinates are `0`. -/
def phi (n n' : ℕ) (src : ℕ → ℕ) (v : Fin n → K) : Fin n' → K :=
  fun k => if (k : ℕ) < n then vv v (src k) else 0

/-- `phi` as a linear map. -/
def phiL (n n' : ℕ) (src : ℕ → ℕ) : (Fin n → K) →ₗ[K] (Fin n' → K) where
  toFun := phi n n' src
  map_add' v w := by
    funext k; simp only [phi, vv, Pi.add_apply]; split_ifs <;> simp
  map_smul' a v := by
    funext k; simp only [phi, vv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem phiL_apply (n n' : ℕ) (src : ℕ → ℕ) (v : Fin n → K) : phiL n n' src v = phi n n' src v :=
  rfl

variable {n n' : ℕ} {src : ℕ → ℕ}

/-- A source map that is a permutation of `[0, n)`, as an equivalence. -/
noncomputable def srcEquiv (hlt : ∀ k < n, src k < n)
    (hinj : ∀ k l, k < n → l < n → src k = src l → k = l) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun k => ⟨src k, hlt k k.2⟩) (Finite.injective_iff_bijective.1 fun k l h =>
    Fin.ext (hinj k l k.2 l.2 (congrArg Fin.val h)))

theorem phi_injective (hn : n ≤ n') (hlt : ∀ k < n, src k < n)
    (hinj : ∀ k l, k < n → l < n → src k = src l → k = l) :
    Function.Injective (phi (K := K) n n' src) := by
  intro v w h
  funext m
  obtain ⟨k, rfl⟩ := (srcEquiv hlt hinj).surjective m
  have := congrFun h ⟨k, by omega⟩
  simp only [phi, k.2, ↓reduceIte, vv, hlt k k.2, dite_true] at this
  exact this

/-- **The coordinate change intertwines the matrices.** If `L'` agrees with `L` at the source
coordinates on the first `n` coordinates and has no entries from the first `n` coordinates to
the extra ones, then `L' (phi v) = phi (L v)`. -/
theorem mulVec_phi (L : Matrix (Fin n) (Fin n) K) (L' : Matrix (Fin n') (Fin n') K)
    (hn : n ≤ n') (hlt : ∀ k < n, src k < n)
    (hinj : ∀ k l, k < n → l < n → src k = src l → k = l)
    (hL : ∀ k l, k < n → l < n → mv L' k l = mv L (src k) (src l))
    (hL0 : ∀ k l, n ≤ k → l < n → mv L' k l = 0) (v : Fin n → K) :
    L' *ᵥ phi n n' src v = phi n n' src (L *ᵥ v) := by
  set e := srcEquiv hlt hinj
  have hsplit : ∀ g : Fin n' → K, (∀ l : Fin n', n ≤ (l : ℕ) → g l = 0) →
      ∑ l : Fin n', g l = ∑ l : Fin n, g ⟨l, by omega⟩ := by
    intro g hg
    set G : ℕ → K := fun l => if h : l < n' then g ⟨l, h⟩ else 0 with hG
    have h1 : ∑ l : Fin n', g l = ∑ l ∈ Finset.range n', G l := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun l _ => by simp [G, l.2]
    have h2 : ∑ l : Fin n, g ⟨l, by omega⟩ = ∑ l ∈ Finset.range n, G l := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun l _ => by simp [G, show (l : ℕ) < n' by omega]
    rw [h1, h2]
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 hn) fun l hl hl' => ?_
    simp only [Finset.mem_range] at hl hl'
    simp only [G, dite_eq_left hl]
    exact hg _ (by simpa using hl')
  funext k
  have hL1 : ∀ l : Fin n, L' k ⟨l, by omega⟩ = mv L' k l := fun l => by
    simp [mv, k.2, show (l : ℕ) < n' by omega]
  show ∑ l : Fin n', L' k l * phi n n' src v l = phi n n' src (L *ᵥ v) k
  rw [hsplit (fun l => L' k l * phi n n' src v l) (fun l hl => by simp [phi, not_lt.2 hl])]
  have hphi : ∀ l : Fin n, phi n n' src v ⟨l, by omega⟩ = v (e l) := fun l => by
    simp only [phi, l.2, ↓reduceIte, vv, hlt l l.2, dite_true]; rfl
  simp only [hphi, hL1]
  by_cases hk : (k : ℕ) < n
  · have hsk := hlt k hk
    have h3 : phi n n' src (L *ᵥ v) k = ∑ m : Fin n, L ⟨src k, hsk⟩ m * v m := by
      simp [phi, hk, vv, hsk, mulVec, dotProduct]
    rw [h3, ← e.sum_comp (fun m => L ⟨src k, hsk⟩ m * v m)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsl := hlt l l.2
    rw [hL k l hk l.2]
    congr 1
    simp only [mv, hsk, hsl, and_self, dite_true]
    rfl
  · have h3 : phi n n' src (L *ᵥ v) k = 0 := by simp [phi, hk]
    rw [h3]
    exact Finset.sum_eq_zero fun l _ => by rw [hL0 k l (by omega) l.2, zero_mul]

end Phi

end GroupIso.Deg2.W3Eval
