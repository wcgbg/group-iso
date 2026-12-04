import GroupIso.Classical.Alg.Cogen.W20.SymRho

/-!
# The action matrices of the symmetric-square model

A helper for `W19CogenTy.twoTargetFacts_symOut` (`family:representation-reduction`), namespace
`GroupIso.W20CogenSpO`. For the summand `S = symSum p a poly n E` over `L = F_p[X]/(poly)`
(`f = [L : F_p]`, `N = 2 n² f`) and a list `R` whose decoding `R_d` represents a matrix `ρ` over
`L` in power-basis coordinates (`rd (R_d w) = ρ · rd w`), the matrix `symAct p n f R` acts on the
flattened coordinates as `A ↦ ρ A ρᵀ` on both copies of `Mat(n, L)` (`unflat_symAct`).
-/

namespace GroupIso.W20CogenSpO

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg

/-! ### Index arithmetic -/

theorem fidx_div {n f c x y t : ℕ} (hx : x < n) (hy : y < n) (ht : t < f) :
    fidx n f c x y t / (n * n * f) = c ∧ fidx n f c x y t % (n * n * f) = (x * n + y) * f + t := by
  have hlt : (x * n + y) * f + t < n * n * f := by
    have h1 : x * n + y < n * n := by nlinarith
    calc (x * n + y) * f + t < (x * n + y) * f + f := by omega
      _ = (x * n + y + 1) * f := by ring
      _ ≤ n * n * f := Nat.mul_le_mul_right _ h1
  have he : fidx n f c x y t = (x * n + y) * f + t + n * n * f * c := by unfold fidx; ring
  rw [he, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, rfl⟩

theorem inner_div {n f x y t : ℕ} (_hx : x < n) (hy : y < n) (ht : t < f) :
    ((x * n + y) * f + t) / f / n = x ∧ ((x * n + y) * f + t) / f % n = y ∧
      ((x * n + y) * f + t) % f = t := by
  have hf : 0 < f := by omega
  have h1 : ((x * n + y) * f + t) / f = x * n + y := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hf, Nat.div_eq_of_lt ht, zero_add]
  have h2 : ((x * n + y) * f + t) % f = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [h1, h2]
  refine ⟨?_, ?_, rfl⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

/-! ### The entries -/

variable {F : FieldPres} [Fact F.p.Prime]

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

/-- **The entry of one copy, read in `L`.** -/
theorem symEntry_cast (n : ℕ) {d : ℕ} (hd : d = n * F.deg) (R : FMat) {x y u w : ℕ} (hx : x < n)
    (hy : y < n) (hu : u < n) (hw : w < n) {t s : ℕ} (ht : t < F.deg) (hs : s < F.deg) :
    ((symEntry F.p n F.deg R ((x * n + y) * F.deg + t) ((u * n + w) * F.deg + s) : ℕ) :
      ZMod F.p) = ∑ r : Fin F.deg,
        decMat (decFp F.p) d d R (⟨x * F.deg + t, hd ▸ idx_lt hx ht⟩ : Fin d)
          (⟨u * F.deg + r, hd ▸ idx_lt hu r.2⟩ : Fin d) *
        decMat (decFp F.p) d d R (⟨y * F.deg + r, hd ▸ idx_lt hy r.2⟩ : Fin d)
          (⟨w * F.deg + s, hd ▸ idx_lt hw hs⟩ : Fin d) := by
  obtain ⟨h1, h2, h3⟩ := inner_div hx hy ht
  obtain ⟨h4, h5, h6⟩ := inner_div hu hw hs
  rw [symEntry, dotRow_cast]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [symRowL, symColL, List.getD_cons_zero, h1, h2, h3, h4, h5, h6]
  rw [GroupIso.FqLA.getD_map_range _ _ _ r.2]
  simp only [velt, decMat, decFp, List.headD_cons]
  rw [GroupIso.FqLA.getD_map_range _ _ _ r.2]
  simp [FpLA.entry, ZMod.natCast_mod]

theorem fidx_inj {n f c x y t c' x' y' t' : ℕ} (hx : x < n) (hy : y < n) (ht : t < f)
    (hx' : x' < n) (hy' : y' < n) (ht' : t' < f) (h : fidx n f c x y t = fidx n f c' x' y' t') :
    c = c' ∧ x = x' ∧ y = y' ∧ t = t' := by
  obtain ⟨h1, h2⟩ := fidx_div (c := c) hx hy ht
  obtain ⟨h1', h2'⟩ := fidx_div (c := c') hx' hy' ht'
  rw [h] at h1 h2
  obtain ⟨h3, h4, h5⟩ := inner_div hx hy ht
  obtain ⟨h3', h4', h5'⟩ := inner_div hx' hy' ht'
  have e : (x * n + y) * f + t = (x' * n + y') * f + t' := by rw [← h2, h2']
  refine ⟨h1.symm.trans h1', ?_, ?_, ?_⟩
  · rw [← h3, ← h3', e]
  · rw [← h4, ← h4', e]
  · rw [← h5, ← h5', e]

/-- The column `k` of the decoded action matrix. -/
theorem symAct_mulVec_single (n : ℕ) (R : FMat) {k : ℕ} (hk : k < 2 * (n * n * F.deg))
    (z : ZMod F.p) :
    decMat (decFp F.p) (2 * (n * n * F.deg)) (2 * (n * n * F.deg)) (symAct F.p n F.deg R) *ᵥ
      Pi.single ⟨k, hk⟩ z = fun i : Fin (2 * (n * n * F.deg)) =>
        (symActEntry F.p n F.deg R (i : ℕ) k : ZMod F.p) * z := by
  funext i
  rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply]
  simp only [decMat, symAct]
  rw [GroupIso.FqLA.getD_map_range _ _ _ i.2, GroupIso.FqLA.getD_map_range _ _ _ hk]
  rfl

section Single

variable (S : SumPres) [Fact S.field.p.Prime]

local notation "θS" => AdjoinRoot.root (FieldPres.toPoly S.field)

/-- The image of a unit vector: the first copy. -/
theorem unflat_single_fst (n : ℕ) (ha : S.a = n) (hb : S.b = n) {c u w s : ℕ} (hc : c < 2)
    (hu : u < n) (hw : w < n) (hs : s < S.field.deg) (z : ZMod S.field.p) (x : Fin S.a)
    (y : Fin S.b) :
    (S.unflat (Pi.single (⟨fidx n S.field.deg c u w s, fidx_lt hc hu hw hs⟩ :
      Fin (2 * (n * n * S.field.deg))) z) 0).1 x y =
      if c = 0 ∧ (x : ℕ) = u ∧ (y : ℕ) = w then (z : S.L) * θS ^ s else 0 := by
  have hx : (x : ℕ) < n := ha ▸ x.2
  have hy : (y : ℕ) < n := hb ▸ y.2
  have e1 : (x : ℕ) * S.b = (x : ℕ) * n := by rw [hb]
  rw [unflat_fst, e1]
  simp only [vget_single']
  have hfx : ∀ t : Fin S.field.deg, ((x : ℕ) * n + y) * S.field.deg + t =
      fidx n S.field.deg 0 x y t := by
    intro t; simp [fidx]
  by_cases h : c = 0 ∧ (x : ℕ) = u ∧ (y : ℕ) = w
  · rw [ite_eq_left h, Finset.sum_eq_single ⟨s, hs⟩]
    · rw [ite_eq_left (by obtain ⟨rfl, hx, hy⟩ := h; simp [fidx, hx, hy])]
    · intro t _ hts
      rw [ite_eq_right, map_zero, zero_mul]
      intro he
      rw [hfx] at he
      exact hts (Fin.ext (fidx_inj hx hy t.2 hu hw hs he).2.2.2)
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right, map_zero, zero_mul]
    intro he
    rw [hfx] at he
    obtain ⟨h1, h2, h3, -⟩ := fidx_inj hx hy t.2 hu hw hs he
    exact h ⟨h1.symm, h2, h3⟩
where
  vget_single' {N k j : ℕ} (hk : k < N) (z : ZMod S.field.p) :
      vget (Pi.single (⟨k, hk⟩ : Fin N) z) j = if j = k then z else 0 := by
    unfold vget
    split_ifs with h1 h2 h2
    · subst h2; simp
    · rw [Pi.single_apply, ite_eq_right]; intro h; exact absurd (congrArg Fin.val h) h2
    · subst h2; exact absurd hk h1
    · rfl

/-- The image of a unit vector: the second copy. -/
theorem unflat_single_snd (n : ℕ) (ha : S.a = n) (hb : S.b = n) {c u w s : ℕ} (hc : c < 2)
    (hu : u < n) (hw : w < n) (hs : s < S.field.deg) (z : ZMod S.field.p) (x : Fin S.a)
    (y : Fin S.b) :
    (S.unflat (Pi.single (⟨fidx n S.field.deg c u w s, fidx_lt hc hu hw hs⟩ :
      Fin (2 * (n * n * S.field.deg))) z) 0).2 x y =
      if c = 1 ∧ (x : ℕ) = u ∧ (y : ℕ) = w then (z : S.L) * θS ^ s else 0 := by
  have hx : (x : ℕ) < n := ha ▸ x.2
  have hy : (y : ℕ) < n := hb ▸ y.2
  have e2 : (S.a + (x : ℕ)) * S.b = (n + (x : ℕ)) * n := by
    have h1 : S.a * S.b = n * n := by rw [ha, hb]
    have h2 : (x : ℕ) * S.b = (x : ℕ) * n := by rw [hb]
    calc (S.a + (x : ℕ)) * S.b = S.a * S.b + (x : ℕ) * S.b := by ring
      _ = n * n + (x : ℕ) * n := by rw [h1, h2]
      _ = (n + (x : ℕ)) * n := by ring
  rw [unflat_snd, e2]
  simp only [unflat_single_fst.vget_single']
  have hfx : ∀ t : Fin S.field.deg, ((n + (x : ℕ)) * n + y) * S.field.deg + t =
      fidx n S.field.deg 1 x y t := by
    intro t; simp [fidx]
  by_cases h : c = 1 ∧ (x : ℕ) = u ∧ (y : ℕ) = w
  · rw [ite_eq_left h, Finset.sum_eq_single ⟨s, hs⟩]
    · rw [ite_eq_left (by obtain ⟨rfl, hx, hy⟩ := h; simp [fidx, hx, hy])]
    · intro t _ hts
      rw [ite_eq_right, map_zero, zero_mul]
      intro he
      rw [hfx] at he
      exact hts (Fin.ext (fidx_inj hx hy t.2 hu hw hs he).2.2.2)
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right, map_zero, zero_mul]
    intro he
    rw [hfx] at he
    obtain ⟨h1, h2, h3, -⟩ := fidx_inj hx hy t.2 hu hw hs he
    exact h ⟨h1.symm, h2, h3⟩

end Single

/-! ### The action -/

omit [Fact F.p.Prime] in
theorem symActEntry_fidx (n : ℕ) (R : FMat) {c' x y t c u w s : ℕ} (hx : x < n) (hy : y < n)
    (ht : t < F.deg) (hu : u < n) (hw : w < n) (hs : s < F.deg) :
    symActEntry F.p n F.deg R (fidx n F.deg c' x y t) (fidx n F.deg c u w s) =
      if c' = c then symEntry F.p n F.deg R ((x * n + y) * F.deg + t) ((u * n + w) * F.deg + s)
      else 0 := by
  obtain ⟨h1, h2⟩ := fidx_div (c := c') hx hy ht
  obtain ⟨h3, h4⟩ := fidx_div (c := c) hu hw hs
  rw [symActEntry, h1, h2, h3, h4]

/-- **The entries of the action, read in `L`**: `Σ_t (Σ_r R_{(x,t),(u,r)} R_{(y,r),(w,s)}) θ^t =
ρ_{xu} ρ_{yw} θ^s`. -/
theorem sum_symEntry (n : ℕ) {d : ℕ} (hd : d = n * F.deg) (R : FMat)
    (ρ : Matrix (Fin n) (Fin n) F.K)
    (hR : ∀ w, rd n F.deg (decMat (decFp F.p) d d R *ᵥ w) = ρ *ᵥ rd n F.deg w)
    (x y u w : Fin n) (s : Fin F.deg) :
    ∑ t : Fin F.deg, (((symEntry F.p n F.deg R (((x : ℕ) * n + y) * F.deg + t)
      (((u : ℕ) * n + w) * F.deg + s) : ℕ) : ZMod F.p) : F.K) * θ ^ (t : ℕ) =
      ρ x u * (ρ y w * θ ^ (s : ℕ)) := by
  set D := decMat (decFp F.p) d d R with hD
  let A : Fin F.deg → Fin F.deg → F.K := fun t r =>
    ((D (⟨x * F.deg + t, hd ▸ idx_lt x.2 t.2⟩ : Fin d) (⟨u * F.deg + r, hd ▸ idx_lt u.2 r.2⟩ : Fin d) :
      ZMod F.p) : F.K)
  let B : Fin F.deg → F.K := fun r =>
    ((D (⟨y * F.deg + r, hd ▸ idx_lt y.2 r.2⟩ : Fin d) (⟨w * F.deg + s, hd ▸ idx_lt w.2 s.2⟩ : Fin d) :
      ZMod F.p) : F.K)
  have hA : ∀ r, ∑ t : Fin F.deg, A t r * θ ^ (t : ℕ) = ρ x u * θ ^ (r : ℕ) :=
    fun r => sum_col n hd D ρ hR x u r
  have hB : ∑ r : Fin F.deg, B r * θ ^ (r : ℕ) = ρ y w * θ ^ (s : ℕ) := sum_col n hd D ρ hR y w s
  have h1 : ∀ t : Fin F.deg, (((symEntry F.p n F.deg R (((x : ℕ) * n + y) * F.deg + t)
      (((u : ℕ) * n + w) * F.deg + s) : ℕ) : ZMod F.p) : F.K) = ∑ r, A t r * B r := by
    intro t
    rw [symEntry_cast n hd R x.2 y.2 u.2 w.2 t.2 s.2, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul]
  calc ∑ t : Fin F.deg, (((symEntry F.p n F.deg R (((x : ℕ) * n + y) * F.deg + t)
        (((u : ℕ) * n + w) * F.deg + s) : ℕ) : ZMod F.p) : F.K) * θ ^ (t : ℕ)
      = ∑ t : Fin F.deg, (∑ r, A t r * B r) * θ ^ (t : ℕ) :=
        Finset.sum_congr rfl fun t _ => by rw [h1 t]
    _ = ∑ r : Fin F.deg, B r * ∑ t : Fin F.deg, A t r * θ ^ (t : ℕ) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = ∑ r : Fin F.deg, B r * (ρ x u * θ ^ (r : ℕ)) :=
        Finset.sum_congr rfl fun r _ => by rw [hA r]
    _ = ρ x u * ∑ r : Fin F.deg, B r * θ ^ (r : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
    _ = ρ x u * (ρ y w * θ ^ (s : ℕ)) := by rw [hB]

/-- The action `A ↦ ρ A ρᵀ` on both copies, as an additive map. -/
def sqActHom {L : Type*} [CommRing L] {n : ℕ} (ρ : Matrix (Fin n) (Fin n) L) :
    (Matrix (Fin n) (Fin n) L × Matrix (Fin n) (Fin n) L) →+
      (Matrix (Fin n) (Fin n) L × Matrix (Fin n) (Fin n) L) where
  toFun A := (ρ * A.1 * ρᵀ, ρ * A.2 * ρᵀ)
  map_zero' := by simp
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]

/-- `(ρ A ρᵀ)_{xy}` for a matrix with a single nonzero entry `A_{uw} = e`. -/
theorem conj_single {L : Type*} [CommRing L] {n : ℕ} (ρ : Matrix (Fin n) (Fin n) L) (P : Prop)
    [Decidable P] (u w : Fin n) (e : L) (x y : Fin n) :
    (ρ * (Matrix.of fun x' y' : Fin n => if P ∧ x' = u ∧ y' = w then e else 0) * ρᵀ) x y =
      if P then ρ x u * (ρ y w * e) else 0 := by
  by_cases hP : P
  · simp only [hP, true_and, ite_true, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    simp only [mul_ite, mul_zero, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single w]
    · simp only [ite_true]; ring
    · intro j _ hj; simp [hj]
    · simp
  · simp [hP, Matrix.mul_apply]

variable (a : ℕ) (E : FMat) in
theorem unflat_symAct_single (n : ℕ) {d : ℕ} (hd : d = n * F.deg) (R : FMat)
    (ρ : Matrix (Fin n) (Fin n) F.K)
    (hR : ∀ w, rd n F.deg (decMat (decFp F.p) d d R *ᵥ w) = ρ *ᵥ rd n F.deg w)
    {c u w s : ℕ} (hc : c < 2) (hu : u < n) (hw : w < n) (hs : s < F.deg) (z : ZMod F.p) :
    (symSum F.p a F.poly n E).unflat (decMat (decFp F.p) (2 * (n * n * F.deg))
      (2 * (n * n * F.deg)) (symAct F.p n F.deg R) *ᵥ
        Pi.single (⟨fidx n F.deg c u w s, fidx_lt hc hu hw hs⟩ : Fin (2 * (n * n * F.deg))) z) 0 =
      sqActHom ρ ((symSum F.p a F.poly n E).unflat
        (Pi.single (⟨fidx n F.deg c u w s, fidx_lt hc hu hw hs⟩ : Fin (2 * (n * n * F.deg))) z) 0) := by
  rw [symAct_mulVec_single]
  have hk := fidx_lt hc hu hw hs
  -- the column, entry by entry
  have hL : ∀ (c' : ℕ) (hc' : c' < 2) (x y : Fin n) (t : Fin F.deg),
      vget (fun i : Fin (2 * (n * n * F.deg)) =>
        ((symActEntry F.p n F.deg R (i : ℕ) (fidx n F.deg c u w s) : ℕ) : ZMod F.p) * z)
        (fidx n F.deg c' x y t) =
      ((if c' = c then symEntry F.p n F.deg R (((x : ℕ) * n + y) * F.deg + t)
        ((u * n + w) * F.deg + s) else 0 : ℕ) : ZMod F.p) * z := by
    intro c' hc' x y t
    rw [vget_lt (fidx_lt hc' x.2 y.2 t.2)]
    simp only
    rw [symActEntry_fidx n R x.2 y.2 t.2 hu hw hs]
  have hsum : ∀ (c' : ℕ) (hc' : c' < 2) (x y : Fin n),
      ∑ t : Fin F.deg, ((vget (fun i : Fin (2 * (n * n * F.deg)) =>
        ((symActEntry F.p n F.deg R (i : ℕ) (fidx n F.deg c u w s) : ℕ) : ZMod F.p) * z)
        (fidx n F.deg c' x y t) : ZMod F.p) : F.K) * AdjoinRoot.root F.toPoly ^ (t : ℕ) =
      if c = c' then ρ x ⟨u, hu⟩ * (ρ y ⟨w, hw⟩ * ((z : F.K) * AdjoinRoot.root F.toPoly ^ s))
      else 0 := by
    intro c' hc' x y
    simp_rw [hL c' hc' x y]
    by_cases hcc : c' = c
    · simp only [hcc, ite_true]
      have := sum_symEntry n hd R ρ hR x y ⟨u, hu⟩ ⟨w, hw⟩ ⟨s, hs⟩
      simp only at this
      simp only [map_mul]
      rw [show ∑ t : Fin F.deg, AdjoinRoot.of F.toPoly ((symEntry F.p n F.deg R
            (((x : ℕ) * n + y) * F.deg + t) ((u * n + w) * F.deg + s) : ℕ) : ZMod F.p) *
              AdjoinRoot.of F.toPoly z * AdjoinRoot.root F.toPoly ^ (t : ℕ) =
          AdjoinRoot.of F.toPoly z * ∑ t : Fin F.deg, AdjoinRoot.of F.toPoly ((symEntry F.p n F.deg R
            (((x : ℕ) * n + y) * F.deg + t) ((u * n + w) * F.deg + s) : ℕ) : ZMod F.p) *
              AdjoinRoot.root F.toPoly ^ (t : ℕ) by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring]
      calc _ = _ := rfl
        _ = _ := by rw [this]; ring
    · simp only [hcc, ite_false, Nat.cast_zero, zero_mul, map_zero, Finset.sum_const_zero,
        Ne.symm hcc]
  have hsum' : ∀ (c' : ℕ) (hc' : c' < 2) (x y : Fin n) (j : Fin F.deg → ℕ)
      (hj : ∀ t, j t = fidx n F.deg c' x y t),
      ∑ t : Fin F.deg, ((vget (fun i : Fin (2 * (n * n * F.deg)) =>
        ((symActEntry F.p n F.deg R (i : ℕ) (fidx n F.deg c u w s) : ℕ) : ZMod F.p) * z)
        (j t) : ZMod F.p) : F.K) * AdjoinRoot.root F.toPoly ^ (t : ℕ) =
      if c = c' then ρ x ⟨u, hu⟩ * (ρ y ⟨w, hw⟩ * ((z : F.K) * AdjoinRoot.root F.toPoly ^ s))
      else 0 := by
    intro c' hc' x y j hj
    simp_rw [hj]
    exact hsum c' hc' x y
  refine Prod.ext (Matrix.ext fun x y => ?_) (Matrix.ext fun x y => ?_)
  · change ((symSum F.p a F.poly n E).unflat _ 0).1 x y =
      (ρ * ((symSum F.p a F.poly n E).unflat _ 0).1 * ρᵀ) x y
    have hA : ((symSum F.p a F.poly n E).unflat (Pi.single
        (⟨fidx n F.deg c u w s, hk⟩ : Fin (2 * (n * n * F.deg))) z) 0).1 =
        Matrix.of fun x' y' : Fin n => if c = 0 ∧ x' = ⟨u, hu⟩ ∧ y' = ⟨w, hw⟩ then
          (z : F.K) * AdjoinRoot.root F.toPoly ^ s else 0 := by
      ext x' y'
      rw [unflat_single_fst (symSum F.p a F.poly n E) n rfl rfl hc hu hw hs z x' y', Matrix.of_apply]
      simp only [Fin.ext_iff]
    rw [hA, conj_single, unflat_fst]
    exact hsum' 0 (by norm_num) x y (fun t => ((x : ℕ) * n + y) * F.deg + t)
      (fun t => by simp [fidx])
  · change ((symSum F.p a F.poly n E).unflat _ 0).2 x y =
      (ρ * ((symSum F.p a F.poly n E).unflat _ 0).2 * ρᵀ) x y
    have hA : ((symSum F.p a F.poly n E).unflat (Pi.single
        (⟨fidx n F.deg c u w s, hk⟩ : Fin (2 * (n * n * F.deg))) z) 0).2 =
        Matrix.of fun x' y' : Fin n => if c = 1 ∧ x' = ⟨u, hu⟩ ∧ y' = ⟨w, hw⟩ then
          (z : F.K) * AdjoinRoot.root F.toPoly ^ s else 0 := by
      ext x' y'
      rw [unflat_single_snd (symSum F.p a F.poly n E) n rfl rfl hc hu hw hs z x' y', Matrix.of_apply]
      simp only [Fin.ext_iff]
    rw [hA, conj_single, unflat_snd]
    exact hsum' 1 (by norm_num) x y (fun t => ((n + (x : ℕ)) * n + y) * F.deg + t)
      (fun t => by simp [fidx])

variable (a : ℕ) (E : FMat) in
/-- **The action matrices act as `A ↦ ρ A ρᵀ`** on the flattened coordinates of the summand
`symSum p a poly n E`, when `R` represents `ρ` in power-basis coordinates. -/
theorem unflat_symAct (n : ℕ) {d : ℕ} (hd : d = n * F.deg) (R : FMat)
    (ρ : Matrix (Fin n) (Fin n) F.K)
    (hR : ∀ w, rd n F.deg (decMat (decFp F.p) d d R *ᵥ w) = ρ *ᵥ rd n F.deg w)
    (v : Fin (2 * (n * n * F.deg)) → ZMod F.p) :
    (symSum F.p a F.poly n E).unflat (decMat (decFp F.p) (2 * (n * n * F.deg))
      (2 * (n * n * F.deg)) (symAct F.p n F.deg R) *ᵥ v) 0 =
      sqActHom ρ ((symSum F.p a F.poly n E).unflat v 0) := by
  let g : (Fin (2 * (n * n * F.deg)) → ZMod F.p) →+
      (Matrix (Fin n) (Fin n) F.K × Matrix (Fin n) (Fin n) F.K) :=
    AddMonoidHom.mk' (fun v => (symSum F.p a F.poly n E).unflat (decMat (decFp F.p)
      (2 * (n * n * F.deg)) (2 * (n * n * F.deg)) (symAct F.p n F.deg R) *ᵥ v) 0)
      (fun v w => by rw [Matrix.mulVec_add]; exact unflat_add (symSum F.p a F.poly n E) _ _)
  let h : (Fin (2 * (n * n * F.deg)) → ZMod F.p) →+
      (Matrix (Fin n) (Fin n) F.K × Matrix (Fin n) (Fin n) F.K) :=
    (sqActHom ρ).comp (AddMonoidHom.mk' (fun v => (symSum F.p a F.poly n E).unflat v 0)
      (fun v w => unflat_add (symSum F.p a F.poly n E) v w))
  have hgh : g = h := AddMonoidHom.functions_ext _ g h fun k z => by
    obtain ⟨c, u, w, s, hc, hu, hw, hs, hk⟩ := exists_fidx k.2
    obtain rfl : k = ⟨fidx n F.deg c u w s, fidx_lt hc hu hw hs⟩ := Fin.ext hk
    exact unflat_symAct_single a E n hd R ρ hR hc hu hw hs z
  exact DFunLike.congr_fun hgh v


/-! ### Bijectivity of the flattened coordinates -/

section Bij

variable (S : SumPres) [Fact S.field.p.Prime]

omit [Fact S.field.p.Prime] in
theorem natCard_K (hF : S.field.Valid) : Nat.card S.L = S.field.p ^ S.field.deg := by
  rw [Nat.card_congr (FqLA.coord hF).toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **The flattened coordinates are injective.** -/
theorem unflat_injective (hF : S.field.Valid) (n : ℕ) (ha : S.a = n) (hb : S.b = n) :
    Function.Injective (fun v : Fin (2 * (n * n * S.field.deg)) → ZMod S.field.p =>
      S.unflat v 0) := by
  have hli := (FqLA.powBasis hF).linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have key : ∀ v : Fin (2 * (n * n * S.field.deg)) → ZMod S.field.p, S.unflat v 0 = 0 → v = 0 := by
    intro v hv
    funext k
    obtain ⟨c, x, y, t, hc, hx, hy, ht, hk⟩ := exists_fidx k.2
    have hk' : k = ⟨fidx n S.field.deg c x y t, fidx_lt hc hx hy ht⟩ := Fin.ext hk
    rw [hk']
    have hcoef : ∀ (j : Fin S.field.deg → ℕ) (hj : ∀ t, j t < 2 * (n * n * S.field.deg)),
        ∑ t : Fin S.field.deg, ((vget v (j t) : ZMod S.field.p) : S.L) *
          AdjoinRoot.root S.field.toPoly ^ (t : ℕ) = 0 → ∀ t, v ⟨j t, hj t⟩ = 0 := by
      intro j hj h0 t
      have := hli (fun t => vget v (j t)) (by
        rw [← h0]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [FqLA.powBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]) t
      simpa [vget, hj t] using this
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · have h0 := congrFun (congrFun (congrArg Prod.fst hv) ⟨x, ha ▸ hx⟩) ⟨y, hb ▸ hy⟩
      rw [unflat_fst] at h0
      have e1 : (x : ℕ) * S.b = x * n := by rw [hb]
      simp only [e1] at h0
      exact hcoef (fun t => fidx n S.field.deg 0 x y t) (fun t => fidx_lt (by norm_num) hx hy t.2)
        (by simpa [fidx] using h0) ⟨t, ht⟩
    · have h0 := congrFun (congrFun (congrArg Prod.snd hv) ⟨x, ha ▸ hx⟩) ⟨y, hb ▸ hy⟩
      rw [unflat_snd] at h0
      have e2 : (S.a + x) * S.b = (n + x) * n := by rw [ha, hb]
      simp only [e2] at h0
      exact hcoef (fun t => fidx n S.field.deg 1 x y t) (fun t => fidx_lt (by norm_num) hx hy t.2)
        (by simpa [fidx] using h0) ⟨t, ht⟩
  intro v w hvw
  have := key (v - w) (by
    rw [sub_eq_add_neg, unflat_add]
    simp only at hvw
    rw [hvw, ← unflat_add, ← sub_eq_add_neg, sub_self, unflat_zero'])
  exact sub_eq_zero.1 this

/-- **The flattened coordinates are bijective.** -/
theorem unflat_bijective (hF : S.field.Valid) (n : ℕ) (ha : S.a = n) (hb : S.b = n) :
    Function.Bijective (fun v : Fin (2 * (n * n * S.field.deg)) → ZMod S.field.p =>
      S.unflat v 0) := by
  have : Fact (Irreducible S.field.toPoly) := ⟨hF.irreducible⟩
  have : Finite S.L := Classical.W3Cogen.finite_K S.field
  refine (unflat_injective S hF n ha hb).bijective_of_nat_card_le ?_
  rw [Nat.card_prod]
  change Nat.card (Fin S.a → Fin S.b → S.L) * Nat.card (Fin S.a → Fin S.b → S.L) ≤
    Nat.card (Fin (2 * (n * n * S.field.deg)) → ZMod S.field.p)
  simp only [Nat.card_fun, Nat.card_zmod, natCard_K S hF]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [ha, hb, ← pow_mul, ← pow_mul, ← pow_add]
  apply le_of_eq
  congr 1
  ring

end Bij

end GroupIso.W20CogenSpO
