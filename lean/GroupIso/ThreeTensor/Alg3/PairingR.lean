import GroupIso.ThreeTensor.Alg3.PairingDecode

/-!
# Transport modulo pairing insertions: the space `R = φ⁻¹(N)`

`tensor:reduction-pairing-quotients-3-tensor-isomorphism` ("`R = φ⁻¹(N)` is invariant and is computed by linear algebra; it includes
`ker φ`"). The coordinates of `S = ⊕_i Hom(X_{i+1}, B_{i+1})` are those of the blocks
`r_i ∈ Mat_{b_i × d_i}` in order (`sIdxE`); `insOf e` reads the insertion data of a vector.

* `phiLin_insOf`: the matrix `Φ` of `phiL` is the insertion map `φ` in these coordinates;
* `rL_mem`: the vectors of `rL` lie in `R`;
* `R_le_span`: they span `R`.
-/

namespace GroupIso.ThreeTensor.Alg3

open Matrix GroupIso.GroupIsoSec.CohomAlg2

variable {p : ℕ} [Fact p.Prime]

local notation "Fp" => ZMod p

variable (dims : List ℕ) (B₀ B₁ B₂ : List FVec)

/-- The three bases as a list. -/
abbrev bas3 : List (List FVec) := [B₀, B₁, B₂]

/-- The insertion data read from a vector of `S`. -/
def insOf (e : FVec) : Ins Fp (dd dims 0) (dd dims 1) (dd dims 2) B₀.length B₁.length B₂.length :=
  (insBlk (dd dims 0) B₀.length (offR dims (lens (bas3 B₀ B₁ B₂)) 0) e,
    insBlk (dd dims 1) B₁.length (offR dims (lens (bas3 B₀ B₁ B₂)) 1) e,
    insBlk (dd dims 2) B₂.length (offR dims (lens (bas3 B₀ B₁ B₂)) 2) e)

/-- The coordinates of `S`: `r₀[l, x]` at `x + d₀ l`, `r₁[l, x]` at `b₀ d₀ + x + d₁ l`, `r₂[l, x]`
at `b₀ d₀ + b₁ d₁ + x + d₂ l`. -/
def sIdxE : (Fin B₀.length × Fin (dd dims 0)) ⊕ ((Fin B₁.length × Fin (dd dims 1)) ⊕
    (Fin B₂.length × Fin (dd dims 2))) ≃ Fin (dimS dims (lens (bas3 B₀ B₁ B₂))) :=
  ((Equiv.sumCongr finProdFinEquiv ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans
    finSumFinEquiv)).trans finSumFinEquiv)

theorem sIdxE_inl (l : Fin B₀.length) (x : Fin (dd dims 0)) :
    (sIdxE dims B₀ B₁ B₂ (.inl (l, x)) : ℕ) = offR dims (lens (bas3 B₀ B₁ B₂)) 0 + x + dd dims 0 * l := by
  show (x : ℕ) + dd dims 0 * l = _
  simp [offR]

theorem sIdxE_inr_inl (l : Fin B₁.length) (x : Fin (dd dims 1)) :
    (sIdxE dims B₀ B₁ B₂ (.inr (.inl (l, x))) : ℕ) =
      offR dims (lens (bas3 B₀ B₁ B₂)) 1 + x + dd dims 1 * l := by
  show B₀.length * dd dims 0 + ((x : ℕ) + dd dims 1 * l) = _
  simp [offR, lens, dd]
  ring

theorem sIdxE_inr_inr (l : Fin B₂.length) (x : Fin (dd dims 2)) :
    (sIdxE dims B₀ B₁ B₂ (.inr (.inr (l, x))) : ℕ) =
      offR dims (lens (bas3 B₀ B₁ B₂)) 2 + x + dd dims 2 * l := by
  show B₀.length * dd dims 0 + (B₁.length * dd dims 1 + ((x : ℕ) + dd dims 2 * l)) = _
  simp [offR, lens, dd]
  ring

/-! ### The matrix of the insertion map -/

theorem mod_div_add {x d l : ℕ} (hx : x < d) : (x + d * l) % d = x ∧ (x + d * l) / d = l := by
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, zero_add]

theorem tIdxL_coords {a b c : ℕ} (hb : b < dd dims 1) (hc : c < dd dims 2) :
    tA dims (tIdxL dims a b c) = a ∧ tB dims (tIdxL dims a b c) = b ∧
      tC dims (tIdxL dims a b c) = c := by
  have hk : tIdxL dims a b c = (c + dd dims 2 * b) + (dd dims 1 * dd dims 2) * a := by
    simp only [tIdxL]; ring
  have h1 : c + dd dims 2 * b < dd dims 1 * dd dims 2 := by
    calc c + dd dims 2 * b < dd dims 2 + dd dims 2 * b := by omega
      _ = dd dims 2 * (b + 1) := by ring
      _ ≤ dd dims 2 * dd dims 1 := Nat.mul_le_mul_left _ hb
      _ = dd dims 1 * dd dims 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [tA, hk, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1, zero_add]
  · rw [tB, tIdxL, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · rw [tC, tIdxL, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- The basis forms of the three positions. -/
abbrev βs₀ : Fin B₀.length → Matrix (Fin (dd dims 1)) (Fin (dd dims 2)) Fp :=
  basForm (dd dims 1) (dd dims 2) B₀

/-- The basis forms of the second position. -/
abbrev βs₁ : Fin B₁.length → Matrix (Fin (dd dims 0)) (Fin (dd dims 2)) Fp :=
  basForm (dd dims 0) (dd dims 2) B₁

/-- The basis forms of the third position. -/
abbrev βs₂ : Fin B₂.length → Matrix (Fin (dd dims 0)) (Fin (dd dims 1)) Fp :=
  basForm (dd dims 0) (dd dims 1) B₂

theorem basForm_apply {r c : ℕ} (B : List FVec) (l : Fin B.length) (x : Fin r) (y : Fin c) :
    basForm (p := p) r c B l x y = (vel (B.getD l []) (x * c + y) : Fp) := by
  simp only [basForm, unflat, flatE_symm_apply, decVec, finProdFinEquiv_apply_val]
  rw [List.getD_eq_getElem _ _ l.2, show (y : ℕ) + c * x = x * c + y by ring]
  rfl

theorem lt_mul_of_lt {x d l b : ℕ} (hx : x < d) (hl : l < b) : x + d * l < b * d := by
  calc x + d * l < d + d * l := by omega
    _ = d * (l + 1) := by ring
    _ ≤ d * b := Nat.mul_le_mul_left _ hl
    _ = b * d := by ring

theorem phiB_eq {x d l : ℕ} (hx : x < d) (β : List FVec) (sel idx : ℕ) :
    phiB (x + d * l) d β sel idx = if sel = x then vel (β.getD l []) idx else 0 := by
  obtain ⟨h1, h2⟩ := mod_div_add (l := l) hx
  simp only [phiB, h1, h2, beq_iff_eq]

theorem phiEnt_inl (k : ℕ) (l : Fin B₀.length) (x : Fin (dd dims 0)) :
    phiEnt dims (bas3 B₀ B₁ B₂) k (sIdxE dims B₀ B₁ B₂ (.inl (l, x))) =
      if tA dims k = x then vel (B₀.getD l []) (tB dims k * dd dims 2 + tC dims k) else 0 := by
  have hj := sIdxE_inl dims B₀ B₁ B₂ l x
  have h := lt_mul_of_lt x.2 l.2
  have hlt : (sIdxE dims B₀ B₁ B₂ (.inl (l, x)) : ℕ) < offR dims (lens (bas3 B₀ B₁ B₂)) 1 := by
    rw [hj]; simp only [offR, lens, dd] at h ⊢; simp at h ⊢; omega
  have hb : blkS dims (lens (bas3 B₀ B₁ B₂)) (sIdxE dims B₀ B₁ B₂ (.inl (l, x))) = 0 := by
    simp only [blkS, hlt, ite_true]
  rw [phiEnt, hb, ite_eq_left (show (0 == 0) = true from rfl), hj]
  rw [show offR dims (lens (bas3 B₀ B₁ B₂)) 0 = 0 from rfl, zero_add, Nat.sub_zero]
  exact phiB_eq x.2 _ _ _

theorem phiEnt_inr_inl (k : ℕ) (l : Fin B₁.length) (x : Fin (dd dims 1)) :
    phiEnt dims (bas3 B₀ B₁ B₂) k (sIdxE dims B₀ B₁ B₂ (.inr (.inl (l, x)))) =
      if tB dims k = x then vel (B₁.getD l []) (tA dims k * dd dims 2 + tC dims k) else 0 := by
  have hj := sIdxE_inr_inl dims B₀ B₁ B₂ l x
  have h := lt_mul_of_lt x.2 l.2
  have h1 : ¬ (sIdxE dims B₀ B₁ B₂ (.inr (.inl (l, x))) : ℕ) < offR dims (lens (bas3 B₀ B₁ B₂)) 1 := by
    rw [hj]; omega
  have h2 : (sIdxE dims B₀ B₁ B₂ (.inr (.inl (l, x))) : ℕ) < offR dims (lens (bas3 B₀ B₁ B₂)) 2 := by
    rw [hj]; simp only [offR, lens, dd] at h ⊢; simp at h ⊢; omega
  have hb : blkS dims (lens (bas3 B₀ B₁ B₂)) (sIdxE dims B₀ B₁ B₂ (.inr (.inl (l, x)))) = 1 := by
    simp only [blkS, h1, h2, ite_true, ite_false]
  rw [phiEnt, hb, ite_eq_right (show ¬ ((1 == 0) = true) by decide),
    ite_eq_left (show (1 == 1) = true from rfl), hj, add_assoc, Nat.add_sub_cancel_left]
  exact phiB_eq x.2 _ _ _

theorem phiEnt_inr_inr (k : ℕ) (l : Fin B₂.length) (x : Fin (dd dims 2)) :
    phiEnt dims (bas3 B₀ B₁ B₂) k (sIdxE dims B₀ B₁ B₂ (.inr (.inr (l, x)))) =
      if tC dims k = x then vel (B₂.getD l []) (tA dims k * dd dims 1 + tB dims k) else 0 := by
  have hj := sIdxE_inr_inr dims B₀ B₁ B₂ l x
  have h1 : ¬ (sIdxE dims B₀ B₁ B₂ (.inr (.inr (l, x))) : ℕ) < offR dims (lens (bas3 B₀ B₁ B₂)) 1 := by
    rw [hj]; simp only [offR, lens, dd]; simp; omega
  have h2 : ¬ (sIdxE dims B₀ B₁ B₂ (.inr (.inr (l, x))) : ℕ) < offR dims (lens (bas3 B₀ B₁ B₂)) 2 := by
    rw [hj]; omega
  have hb : blkS dims (lens (bas3 B₀ B₁ B₂)) (sIdxE dims B₀ B₁ B₂ (.inr (.inr (l, x)))) = 2 := by
    simp only [blkS, h1, h2, ite_false]
  rw [phiEnt, hb, ite_eq_right (show ¬ ((2 == 0) = true) by decide),
    ite_eq_right (show ¬ ((2 == 1) = true) by decide), hj, add_assoc, Nat.add_sub_cancel_left]
  exact phiB_eq x.2 _ _ _

/-- The insertion data of a vector of `S`, in the coordinates `sIdxE`. -/
def DecS : (Fin (dimS dims (lens (bas3 B₀ B₁ B₂))) → Fp) →ₗ[Fp]
    Ins Fp (dd dims 0) (dd dims 1) (dd dims 2) B₀.length B₁.length B₂.length where
  toFun u := (fun l x => u (sIdxE dims B₀ B₁ B₂ (.inl (l, x))),
    fun l x => u (sIdxE dims B₀ B₁ B₂ (.inr (.inl (l, x)))),
    fun l x => u (sIdxE dims B₀ B₁ B₂ (.inr (.inr (l, x)))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem insOf_eq_DecS (e : FVec) :
    insOf dims B₀ B₁ B₂ e = DecS dims B₀ B₁ B₂ (fun j => (vel e j : Fp)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext l x
  · show (vel e (offR dims (lens (bas3 B₀ B₁ B₂)) 0 + x + dd dims 0 * l) : Fp) = _
    rw [← sIdxE_inl]; rfl
  · show (vel e (offR dims (lens (bas3 B₀ B₁ B₂)) 1 + x + dd dims 1 * l) : Fp) = _
    rw [← sIdxE_inr_inl]; rfl
  · show (vel e (offR dims (lens (bas3 B₀ B₁ B₂)) 2 + x + dd dims 2 * l) : Fp) = _
    rw [← sIdxE_inr_inr]; rfl

/-- **`Φ` is the matrix of `φ`** (`cubic:pairing-transport`, `tensor:reduction-pairing-quotients-3-tensor-isomorphism`): the coordinate
`(a, b, c)` of `φ(DecS u)` is the row `(a, b, c)` of `Φ` applied to `u`. -/
theorem phiLin_DecS (u : Fin (dimS dims (lens (bas3 B₀ B₁ B₂))) → Fp) (a : Fin (dd dims 0))
    (b : Fin (dd dims 1)) (c : Fin (dd dims 2)) :
    phiLin (βs₀ dims B₀) (βs₁ dims B₁) (βs₂ dims B₂) (DecS dims B₀ B₁ B₂ u) a b c =
      ∑ j : Fin (dimS dims (lens (bas3 B₀ B₁ B₂))),
        (phiEnt dims (bas3 B₀ B₁ B₂) (tIdxL dims a b c) j : Fp) * u j := by
  obtain ⟨hA, hB, hC⟩ := tIdxL_coords dims (a := a) b.2 c.2
  rw [← Equiv.sum_comp (sIdxE dims B₀ B₁ B₂)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type,
    phiEnt_inl dims B₀ B₁ B₂ (tIdxL dims a b c), phiEnt_inr_inl dims B₀ B₁ B₂ (tIdxL dims a b c),
    phiEnt_inr_inr dims B₀ B₁ B₂ (tIdxL dims a b c), hA, hB, hC, Fin.val_inj, Nat.cast_ite,
    Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk, insT, DecS, Matrix.transpose_apply,
    basForm_apply]
  rw [add_assoc]
  congr 1
  · apply Finset.sum_congr rfl; intro l _; exact mul_comm _ _
  congr 1
  · apply Finset.sum_congr rfl; intro l _; exact mul_comm _ _
  · apply Finset.sum_congr rfl; intro l _; exact mul_comm _ _

/-! ### `R` from the kernel of `[Φ | P]` -/

variable (P : List FVec)

/-- The subspace `N` in the coordinates `(a, b, c)`. -/
def NA : Submodule Fp (Arr3 Fp (dd dims 0) (dd dims 1) (dd dims 2)) :=
  Submodule.span Fp (Set.range fun q : Fin P.length => tArr dims P[q])

/-- The coordinates of `T` as an equivalence onto `Fin (dimT dims)`. -/
def tIdxT : Fin (dd dims 0) × Fin (dd dims 1) × Fin (dd dims 2) ≃ Fin (dimT dims) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

theorem tIdxT_val (a : Fin (dd dims 0)) (b : Fin (dd dims 1)) (c : Fin (dd dims 2)) :
    (tIdxT dims (a, b, c) : ℕ) = tIdxL dims a b c := by
  show ((c : ℕ) + dd dims 2 * b) + (dd dims 1 * dd dims 2) * a = _
  simp only [tIdxL]; ring

theorem decMat_phiL (k : Fin (dimT dims)) (j : Fin (dimS dims (lens (bas3 B₀ B₁ B₂)) + P.length)) :
    decMat (decFp p) (dimT dims) (dimS dims (lens (bas3 B₀ B₁ B₂)) + P.length)
      (phiL p dims (bas3 B₀ B₁ B₂) P) k j = (phiCol dims (bas3 B₀ B₁ B₂) P k j : Fp) := by
  simp only [decMat, phiL]
  rw [getD_map_range _ _ k.2, getD_map_range _ _ (show (j : ℕ) < phiCols dims (bas3 B₀ B₁ B₂) P
    from j.2), decFp_singleton, cast_md]

/-- **`[Φ | P]` in the coordinates `(a, b, c)`**: `(u, z) ↦ φ(u) + Σ_q z_q P_q`. -/
theorem mulVec_phiL (W : Fin (dimS dims (lens (bas3 B₀ B₁ B₂)) + P.length) → Fp)
    (a : Fin (dd dims 0)) (b : Fin (dd dims 1)) (c : Fin (dd dims 2)) :
    (decMat (decFp p) (dimT dims) (dimS dims (lens (bas3 B₀ B₁ B₂)) + P.length)
      (phiL p dims (bas3 B₀ B₁ B₂) P) *ᵥ W) (tIdxT dims (a, b, c)) =
    ((phiLin (βs₀ dims B₀) (βs₁ dims B₁) (βs₂ dims B₂)
        (DecS dims B₀ B₁ B₂ fun j => W (Fin.castAdd P.length j)) +
      ∑ q : Fin P.length, W (Fin.natAdd _ q) • tArr dims P[q] :
        Arr3 Fp (dd dims 0) (dd dims 1) (dd dims 2)) a b c) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, decMat_phiL]
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, phiLin_DecS, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_apply, tIdxT_val]
  congr 1
  · apply Finset.sum_congr rfl; intro j _
    simp [phiCol, j.2]
  · apply Finset.sum_congr rfl; intro q _
    simp only [phiCol, Fin.val_natAdd, Pi.smul_apply, smul_eq_mul, tArr]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, mul_comm]
    simp [vel, decFp, tIdxL]

/-- **The kernel of `[Φ | P]`** (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`): a kernel vector `(u, z)` satisfies
`φ(u) + Σ_q z_q P_q = 0`. -/
theorem phi_ker (W : Fin (dimS dims (lens (bas3 B₀ B₁ B₂)) + P.length) → Fp)
    (hW : decMat (decFp p) (dimT dims) (dimS dims (lens (bas3 B₀ B₁ B₂)) + P.length)
      (phiL p dims (bas3 B₀ B₁ B₂) P) *ᵥ W = 0) :
    phiLin (βs₀ dims B₀) (βs₁ dims B₁) (βs₂ dims B₂)
        (DecS dims B₀ B₁ B₂ fun j => W (Fin.castAdd P.length j)) +
      ∑ q : Fin P.length, W (Fin.natAdd _ q) • tArr dims P[q] = 0 := by
  funext a b c
  rw [← mulVec_phiL, hW]
  rfl

/-- The insertion data of the first `dim S` coordinates of a vector of `S ⊕ F_p^{|P|}`. -/
def DecW : (Fin (dimS dims (lens (bas3 B₀ B₁ B₂)) + P.length) → Fp) →ₗ[Fp]
    Ins Fp (dd dims 0) (dd dims 1) (dd dims 2) B₀.length B₁.length B₂.length :=
  (DecS dims B₀ B₁ B₂).comp (LinearMap.funLeft Fp Fp (Fin.castAdd P.length))

theorem insOf_take (w : FVec) :
    insOf dims B₀ B₁ B₂ (w.take (dimS dims (lens (bas3 B₀ B₁ B₂)))) =
      DecW dims B₀ B₁ B₂ P (decVec (decFp p) _ w) := by
  rw [insOf_eq_DecS]
  show DecS dims B₀ B₁ B₂ _ = DecS dims B₀ B₁ B₂ _
  refine congrArg (DecS dims B₀ B₁ B₂) (funext fun j => ?_)
  simp only [LinearMap.funLeft_apply, decVec, Fin.val_castAdd, vel, decFp]
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.2, ← List.getD_eq_getElem?_getD]

theorem ker_phiL_mem {w : FVec}
    (hw : w ∈ FpLA.kernel p (dimT dims) (phiCols dims (bas3 B₀ B₁ B₂) P)
      (phiL p dims (bas3 B₀ B₁ B₂) P)) :
    decMat (decFp p) (dimT dims) (dimS dims (lens (bas3 B₀ B₁ B₂)) + P.length)
      (phiL p dims (bas3 B₀ B₁ B₂) P) *ᵥ decVec (decFp p) _ w = 0 := by
  have h := FpLA.kernel_span (p := p) (dimT dims) (phiCols dims (bas3 B₀ B₁ B₂) P)
    (phiL p dims (bas3 B₀ B₁ B₂) P)
  have hm : decVec (decFp p) (phiCols dims (bas3 B₀ B₁ B₂) P) w ∈
      spanVecs (decFp p) (phiCols dims (bas3 B₀ B₁ B₂) P) (FpLA.kernel p (dimT dims)
        (phiCols dims (bas3 B₀ B₁ B₂) P) (phiL p dims (bas3 B₀ B₁ B₂) P)) :=
    Submodule.subset_span ⟨w, hw, rfl⟩
  rw [h] at hm
  exact hm

/-- **The vectors of `rL` lie in `R = φ⁻¹(N)`** (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`). -/
theorem rL_mem {e : FVec} (he : e ∈ rL p dims (bas3 B₀ B₁ B₂) P) :
    phiLin (βs₀ dims B₀) (βs₁ dims B₁) (βs₂ dims B₂) (insOf dims B₀ B₁ B₂ e) ∈ NA (p := p) dims P := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
  rw [insOf_take dims B₀ B₁ B₂ P]
  have h0 := phi_ker dims B₀ B₁ B₂ P _ (ker_phiL_mem dims B₀ B₁ B₂ P hw)
  have e1 : phiLin (βs₀ dims B₀) (βs₁ dims B₁) (βs₂ dims B₂)
      (DecW dims B₀ B₁ B₂ P (decVec (decFp p) _ w)) =
      -∑ q : Fin P.length, decVec (decFp p) _ w (Fin.natAdd _ q) • tArr dims P[q] :=
    eq_neg_of_add_eq_zero_left h0
  rw [e1]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩))

/-- The vector of `S` of insertion data. -/
def packF (r : Ins Fp (dd dims 0) (dd dims 1) (dd dims 2) B₀.length B₁.length B₂.length) :
    Fin (dimS dims (lens (bas3 B₀ B₁ B₂))) → Fp := fun j =>
  Sum.elim (fun lx => r.1 lx.1 lx.2) (Sum.elim (fun lx => r.2.1 lx.1 lx.2)
    (fun lx => r.2.2 lx.1 lx.2)) ((sIdxE dims B₀ B₁ B₂).symm j)

theorem DecS_packF (r : Ins Fp (dd dims 0) (dd dims 1) (dd dims 2) B₀.length B₁.length B₂.length) :
    DecS dims B₀ B₁ B₂ (packF dims B₀ B₁ B₂ r) = r := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext l x
  · show packF dims B₀ B₁ B₂ r (sIdxE dims B₀ B₁ B₂ (.inl (l, x))) = _
    simp [packF]
  · show packF dims B₀ B₁ B₂ r (sIdxE dims B₀ B₁ B₂ (.inr (.inl (l, x)))) = _
    simp [packF]
  · show packF dims B₀ B₁ B₂ r (sIdxE dims B₀ B₁ B₂ (.inr (.inr (l, x)))) = _
    simp [packF]

/-- **The vectors of `rL` span `R = φ⁻¹(N)`** (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`). -/
theorem R_le_span (r : Ins Fp (dd dims 0) (dd dims 1) (dd dims 2) B₀.length B₁.length B₂.length)
    (hr : phiLin (βs₀ dims B₀) (βs₁ dims B₁) (βs₂ dims B₂) r ∈ NA (p := p) dims P) :
    r ∈ Submodule.span Fp (insOf dims B₀ B₁ B₂ '' {e | e ∈ rL p dims (bas3 B₀ B₁ B₂) P}) := by
  rw [NA, Submodule.mem_span_range_iff_exists_fun] at hr
  obtain ⟨z, hz⟩ := hr
  let W : Fin (dimS dims (lens (bas3 B₀ B₁ B₂)) + P.length) → Fp :=
    Fin.append (packF dims B₀ B₁ B₂ r) fun q => -z q
  have hWr : DecW dims B₀ B₁ B₂ P W = r := by
    simp only [DecW, LinearMap.comp_apply, LinearMap.funLeft]
    convert DecS_packF dims B₀ B₁ B₂ r using 2
    funext j
    simp [W, Fin.append_left]
  have hW : decMat (decFp p) (dimT dims) (dimS dims (lens (bas3 B₀ B₁ B₂)) + P.length)
      (phiL p dims (bas3 B₀ B₁ B₂) P) *ᵥ W = 0 := by
    funext k
    obtain ⟨⟨a, b, c⟩, rfl⟩ := (tIdxT dims).surjective k
    rw [mulVec_phiL]
    have e1 : (DecS dims B₀ B₁ B₂ fun j => W (Fin.castAdd P.length j)) = r := hWr
    rw [e1, ← hz]
    simp [W, Fin.append_right, Finset.sum_apply]
  have hker : W ∈ spanVecs (decFp p) (dimS dims (lens (bas3 B₀ B₁ B₂)) + P.length)
      (FpLA.kernel p (dimT dims) (phiCols dims (bas3 B₀ B₁ B₂) P)
        (phiL p dims (bas3 B₀ B₁ B₂) P)) := by
    have h := FpLA.kernel_span (p := p) (dimT dims) (phiCols dims (bas3 B₀ B₁ B₂) P)
      (phiL p dims (bas3 B₀ B₁ B₂) P)
    erw [h]; exact hW
  have hmap := Submodule.mem_map_of_mem (f := DecW dims B₀ B₁ B₂ P) hker
  rw [hWr, spanVecs, Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact ⟨w.take _, List.mem_map.2 ⟨w, hw, rfl⟩, insOf_take dims B₀ B₁ B₂ P w⟩

end GroupIso.ThreeTensor.Alg3
