import GroupIso.Deg2.W9Forms.Alg
import GroupIso.Deg2.W9Forms.Quad
import GroupIso.Deg2.W5Cl.FixedDecode
import GroupIso.Algo.FqLinAlg.Spec

/-!
# The form equations of one characteristic-two branch: decoding the linear systems

The lists of `W9Forms/Alg.lean` decoded against Mathlib matrices over `F_p`:

* `sysQ_ker`: the kernel of `sysQ` consists of the matrices `M` with `G M Gᵀ - M` alternating
  (zero diagonal and `N_rc + N_cr = 0`) for the listed `G`;
* `trP b f`: the transposition of the coordinates of the first copy of a `b × b` summand
  (`trI`); `homKerT_span`: the span of `homKerT` consists of the equivariant maps `Φ` with
  `Φ(y ∘ trP) = Φ(y)ᵀ`;
* `rectVecP_decode`, `ellL_decode`: the `F_p`-matrix of `ℓ`;
* `decVec_flatMap_add`, `decVec_flatMap_eq_iff`: vectors concatenated from blocks are added and
  compared block by block;
* `tupL h`: the list of the matrices of an element of `∏_i GL(V_i)`.
-/

namespace GroupIso.W9Forms

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "M[" n ", " m "] " A => decMat (decFp p) n m A
local notation "V[" n "] " v => decVec (decFp p) n v

/-! ### Appended systems -/

theorem decMat_append_mulVec_eq_zero {n₁ n₂ m : ℕ} {A B : FMat} (hA : A.length = n₁)
    (v : Fin m → ZMod p) :
    (M[n₁ + n₂, m] (A ++ B)) *ᵥ v = 0 ↔ (M[n₁, m] A) *ᵥ v = 0 ∧ (M[n₂, m] B) *ᵥ v = 0 := by
  have h1 : ∀ r : Fin n₁, ((M[n₁ + n₂, m] (A ++ B)) *ᵥ v) (Fin.castAdd n₂ r) =
      ((M[n₁, m] A) *ᵥ v) r := by
    intro r
    simp only [mulVec, dotProduct, decMat, Fin.val_castAdd]
    rw [List.getD_append _ _ _ _ (by rw [hA]; exact r.2)]
  have h2 : ∀ r : Fin n₂, ((M[n₁ + n₂, m] (A ++ B)) *ᵥ v) (Fin.natAdd n₁ r) =
      ((M[n₂, m] B) *ᵥ v) r := by
    intro r
    simp only [mulVec, dotProduct, decMat, Fin.val_natAdd]
    rw [List.getD_append_right _ _ _ _ (by rw [hA]; omega), hA, Nat.add_sub_cancel_left]
  constructor
  · intro h
    refine ⟨funext fun r => ?_, funext fun r => ?_⟩
    · rw [← h1, h, Pi.zero_apply, Pi.zero_apply]
    · rw [← h2, h, Pi.zero_apply, Pi.zero_apply]
  · rintro ⟨hA', hB'⟩
    funext r
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · rw [h1, hA', Pi.zero_apply, Pi.zero_apply]
    · rw [h2, hB', Pi.zero_apply, Pi.zero_apply]

/-! ### The quadratic forms preserved by the generators -/

theorem cast_neqInd (c d v : ℕ) :
    ((neqInd c d v : ℕ) : ZMod p) = if c = d then 0 else (v : ZMod p) := by
  unfold neqInd
  by_cases h : c = d <;> simp [h]

theorem cast_eqInd (c d v : ℕ) :
    ((eqInd c d v : ℕ) : ZMod p) = if c = d then (v : ZMod p) else 0 := by
  unfold eqInd
  by_cases h : c = d <;> simp [h]

theorem qSwap_lt {w n row : ℕ} (h : row < n * (w * w)) : qSwap w row < n * (w * w) := by
  unfold qSwap
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp at h
    · exact h0
  have h1 : row % (w * w) % w < w := Nat.mod_lt _ hw
  have h2 : row % (w * w) / w < w := Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by positivity))
  have h3 : row / (w * w) < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h)
  have h4 : row % (w * w) % w * w + row % (w * w) / w < w * w := by nlinarith
  calc row / (w * w) * (w * w) + row % (w * w) % w * w + row % (w * w) / w
      = row / (w * w) * (w * w) + (row % (w * w) % w * w + row % (w * w) / w) := by ring
    _ < row / (w * w) * (w * w) + w * w := by omega
    _ = (row / (w * w) + 1) * (w * w) := by ring
    _ ≤ n * (w * w) := Nat.mul_le_mul_right _ h3

theorem sysInv_mulVec (w : ℕ) (gams : List FMat) (v : Fin (w * w) → ZMod p)
    (k : Fin gams.length) (r c : Fin w) :
    ((M[gams.length * (w * w), w * w] (sysInv p w gams)) *ᵥ v)
        (finProdFinEquiv (k, finProdFinEquiv (r, c))) =
      ((M[w, w] (gams.getD k [])) * reshapeM v * (M[w, w] (gams.getD k []))ᵀ - reshapeM v) r c := by
  rw [← reshapeM_ggM]
  simp only [mulVec, dotProduct, sysInv_entry, divNat_fpf, modNat_fpf, Matrix.sub_apply,
    sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, reshapeM, of_apply]

theorem sysQ_entry (w : ℕ) (gams : List FMat) (row : Fin (gams.length * (w * w)))
    (u' : Fin (w * w)) :
    (M[gams.length * (w * w), w * w] (sysQ p w gams)) row u' =
      (M[gams.length * (w * w), w * w] (sysInv p w gams)) row u' +
        if (row : ℕ) % (w * w) / w = (row : ℕ) % (w * w) % w then 0 else
          (M[gams.length * (w * w), w * w] (sysInv p w gams)) ⟨qSwap w row, qSwap_lt row.2⟩ u' := by
  simp only [decMat, sysQ, sysQEnt, sysInv]
  rw [getD_map_range _ _ row.2, getD_map_range _ _ u'.2, decFp_singleton, cast_md, Nat.cast_add,
    cast_neqInd, getD_map_range _ _ row.2, getD_map_range _ _ u'.2, decFp_singleton,
    getD_map_range _ _ (qSwap_lt row.2), getD_map_range _ _ u'.2, decFp_singleton]

theorem sysQ_mulVec (w : ℕ) (gams : List FMat) (v : Fin (w * w) → ZMod p)
    (row : Fin (gams.length * (w * w))) :
    ((M[gams.length * (w * w), w * w] (sysQ p w gams)) *ᵥ v) row =
      ((M[gams.length * (w * w), w * w] (sysInv p w gams)) *ᵥ v) row +
        if (row : ℕ) % (w * w) / w = (row : ℕ) % (w * w) % w then 0 else
          ((M[gams.length * (w * w), w * w] (sysInv p w gams)) *ᵥ v)
            ⟨qSwap w row, qSwap_lt row.2⟩ := by
  by_cases hc : (row : ℕ) % (w * w) / w = (row : ℕ) % (w * w) % w
  · simp only [mulVec, dotProduct, sysQ_entry, hc, ite_true, add_zero]
  · simp only [mulVec, dotProduct, sysQ_entry, hc, ite_false, add_mul, Finset.sum_add_distrib]

theorem val_fpf3 {n w : ℕ} (k : Fin n) (r c : Fin w) :
    ((finProdFinEquiv (k, finProdFinEquiv (r, c)) : Fin (n * (w * w))) : ℕ) =
      (c + w * r) + w * w * k := by
  simp [finProdFinEquiv_apply_val]

theorem lt_ww {w : ℕ} (r c : Fin w) : (c : ℕ) + w * r < w * w := by
  have := (finProdFinEquiv (r, c)).2
  simpa [finProdFinEquiv_apply_val] using this

/-- **The quadratic forms preserved by the listed matrices** (`sysQ`): `G M Gᵀ - M` has zero
diagonal and `N_rc + N_cr = 0`. -/
theorem sysQ_ker (w : ℕ) (gams : List FMat) (v : Fin (w * w) → ZMod p) :
    (M[gams.length * (w * w), w * w] (sysQ p w gams)) *ᵥ v = 0 ↔
      ∀ k < gams.length,
        (∀ r, ((M[w, w] (gams.getD k [])) * reshapeM v * (M[w, w] (gams.getD k []))ᵀ -
          reshapeM v) r r = 0) ∧
        ∀ r c, ((M[w, w] (gams.getD k [])) * reshapeM v * (M[w, w] (gams.getD k []))ᵀ -
          reshapeM v) r c + ((M[w, w] (gams.getD k [])) * reshapeM v *
            (M[w, w] (gams.getD k []))ᵀ - reshapeM v) c r = 0 := by
  have hrow : ∀ (k : Fin gams.length) (r c : Fin w),
      ((M[gams.length * (w * w), w * w] (sysQ p w gams)) *ᵥ v)
          (finProdFinEquiv (k, finProdFinEquiv (r, c))) =
        ((M[w, w] (gams.getD k [])) * reshapeM v * (M[w, w] (gams.getD k []))ᵀ -
          reshapeM v) r c + if r = c then 0 else
          ((M[w, w] (gams.getD k [])) * reshapeM v * (M[w, w] (gams.getD k []))ᵀ -
            reshapeM v) c r := by
    intro k r c
    have hw0 : 0 < w := r.pos
    have hlt := lt_ww r c
    have hmod : ((c : ℕ) + w * r + w * w * k) % (w * w) = c + w * r := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : ((c : ℕ) + w * r + w * w * k) / (w * w) = k := by
      rw [Nat.add_mul_div_left _ _ (Nat.mul_pos hw0 hw0), Nat.div_eq_of_lt hlt, zero_add]
    have hr : ((c : ℕ) + w * r) / w = r := by
      rw [Nat.add_mul_div_left _ _ hw0, Nat.div_eq_of_lt c.2, zero_add]
    have hc : ((c : ℕ) + w * r) % w = c := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
    rw [sysQ_mulVec, sysInv_mulVec]
    congr 1
    simp only [val_fpf3, hmod, hr, hc, Fin.val_inj]
    by_cases hrc : r = c
    · simp [hrc]
    · simp only [hrc, ite_false]
      have hsw : ∀ h, (⟨qSwap w ((c : ℕ) + w * r + w * w * k), h⟩ :
          Fin (gams.length * (w * w))) = finProdFinEquiv (k, finProdFinEquiv (c, r)) := by
        intro h
        ext
        simp only [qSwap, val_fpf3, hmod, hdiv, hr, hc]
        ring
      rw [hsw, sysInv_mulVec]
  constructor
  · intro h k hk
    have e : ∀ r c, ((M[w, w] (gams.getD k [])) * reshapeM v * (M[w, w] (gams.getD k []))ᵀ -
        reshapeM v) r c + (if r = c then 0 else
          ((M[w, w] (gams.getD k [])) * reshapeM v * (M[w, w] (gams.getD k []))ᵀ -
            reshapeM v) c r) = 0 := by
      intro r c
      have := hrow ⟨k, hk⟩ r c
      rw [h, Pi.zero_apply] at this
      exact this.symm
    have hd : ∀ r, ((M[w, w] (gams.getD k [])) * reshapeM v * (M[w, w] (gams.getD k []))ᵀ -
        reshapeM v) r r = 0 := fun r => by simpa using e r r
    refine ⟨hd, fun r c => ?_⟩
    by_cases hrc : r = c
    · subst hrc; rw [hd, add_zero]
    · have := e r c
      rwa [ite_eq_right hrc] at this
  · intro h
    funext row
    rw [← fpf_divNat_modNat row, ← fpf_divNat_modNat row.modNat, hrow, Pi.zero_apply]
    obtain ⟨hd, hs⟩ := h _ row.divNat.2
    by_cases hrc : row.modNat.divNat = row.modNat.modNat
    · rw [ite_eq_left hrc, add_zero, hrc]; exact hd _
    · rw [ite_eq_right hrc]; exact hs _ _

/-! ### The transposition of the coordinates of a square summand -/

/-- The transposition `(x, y, t) ↦ (y, x, t)` of the coordinates `(x b + y) f + t` of the first
copy of a `b × b` summand over a field of degree `f`. -/
def trP (b f : ℕ) : Fin (b * b * f) ≃ Fin (b * b * f) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (finProdFinEquiv.symm.trans
    ((Equiv.prodComm _ _).trans finProdFinEquiv)) (Equiv.refl _)).trans finProdFinEquiv)

theorem trP_fpf (b f : ℕ) (x y : Fin b) (t : Fin f) :
    trP b f (finProdFinEquiv (finProdFinEquiv (x, y), t)) =
      finProdFinEquiv (finProdFinEquiv (y, x), t) := by
  simp [trP]

theorem trP_trP (b f : ℕ) (k : Fin (b * b * f)) : trP b f (trP b f k) = k := by
  rw [← fpf_divNat_modNat k, ← fpf_divNat_modNat k.divNat, trP_fpf, trP_fpf]

theorem trP_val (b f : ℕ) (k : Fin (b * b * f)) : (trP b f k : ℕ) = trI b f k := by
  rw [← fpf_divNat_modNat k, ← fpf_divNat_modNat k.divNat, trP_fpf]
  simp only [trI, finProdFinEquiv_apply_val]
  have hf : 0 < f := Nat.pos_of_ne_zero fun h => by subst h; exact absurd k.2 (by simp)
  have ht := k.modNat.2
  have hx := k.divNat.divNat.2
  have hy := k.divNat.modNat.2
  have e1 : ((k.modNat : ℕ) + f * ((k.divNat.modNat : ℕ) + b * k.divNat.divNat)) / f =
      k.divNat.modNat + b * k.divNat.divNat := by
    rw [Nat.add_mul_div_left _ _ hf, Nat.div_eq_of_lt ht, zero_add]
  have e2 : ((k.modNat : ℕ) + f * ((k.divNat.modNat : ℕ) + b * k.divNat.divNat)) % f =
      k.modNat := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  rw [e1, e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy, zero_add]
  ring

theorem sysTr_entry (w m b f : ℕ) (row col : Fin (w * w * m)) :
    (M[w * w * m, w * w * m] (sysTr p w m b f)) row col =
      (if (col : ℕ) = colSrc m b f row then 1 else 0) -
        (if (col : ℕ) = colTr w m row then 1 else 0) := by
  simp only [decMat, sysTr, sysTrEnt]
  rw [getD_map_range _ _ row.2, getD_map_range _ _ col.2, decFp_singleton, cast_md, Nat.cast_add,
    cast_eqInd, cast_eqInd, cast_pred, Nat.cast_one]
  split_ifs <;> ring

theorem colSrc_fpf {w b f : ℕ} (u : Fin (w * w)) (mm : Fin (b * b * f)) :
    colSrc (b * b * f) b f (finProdFinEquiv (u, mm)) =
      finProdFinEquiv (u, trP b f mm) := by
  have hm : 0 < b * b * f := Nat.pos_of_ne_zero fun h => by
    have := mm.2; omega
  simp only [colSrc, finProdFinEquiv_apply_val, trP_val]
  rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt mm.2, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt mm.2]
  ring

/-- The transposed index `c w + r` of `r w + c`. -/
def swapW (w : ℕ) : Fin (w * w) ≃ Fin (w * w) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

theorem swapW_fpf (w : ℕ) (r c : Fin w) :
    swapW w (finProdFinEquiv (r, c)) = finProdFinEquiv (c, r) := by
  simp [swapW]

theorem colTr_fpf {w m : ℕ} (u : Fin (w * w)) (mm : Fin m) :
    colTr w m (finProdFinEquiv (u, mm)) = finProdFinEquiv (swapW w u, mm) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by have := mm.2; omega
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => by have := u.2; subst h; simp at this
  rw [← fpf_divNat_modNat u, swapW_fpf]
  simp only [colTr, finProdFinEquiv_apply_val]
  have hc := u.modNat.2
  have hr := u.divNat.2
  have e1 : ((mm : ℕ) + m * ((u.modNat : ℕ) + w * u.divNat)) / m = u.modNat + w * u.divNat := by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt mm.2, zero_add]
  have e2 : ((mm : ℕ) + m * ((u.modNat : ℕ) + w * u.divNat)) % m = mm := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt mm.2]
  have e3 : ((u.modNat : ℕ) + w * u.divNat) % w = u.modNat := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have e4 : ((u.modNat : ℕ) + w * u.divNat) / w = u.divNat := by
    rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hc, zero_add]
  simp only [e1, e2, e3, e4]
  ring

/-- **The transposition-compatible maps** (`sysTr`). -/
theorem sysTr_ker (w b f : ℕ) (φ : Fin (w * w * (b * b * f)) → ZMod p) :
    (M[w * w * (b * b * f), w * w * (b * b * f)] (sysTr p w (b * b * f) b f)) *ᵥ φ = 0 ↔
      ∀ (u : Fin (w * w)) (mm : Fin (b * b * f)),
        phiM φ u (trP b f mm) = phiM φ (swapW w u) mm := by
  have hrow : ∀ (u : Fin (w * w)) (mm : Fin (b * b * f)),
      ((M[w * w * (b * b * f), w * w * (b * b * f)] (sysTr p w (b * b * f) b f)) *ᵥ φ)
          (finProdFinEquiv (u, mm)) =
        phiM φ u (trP b f mm) - phiM φ (swapW w u) mm := by
    intro u mm
    simp only [mulVec, dotProduct, sysTr_entry, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, colSrc_fpf, colTr_fpf, Fin.val_inj, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, phiM, of_apply]
  constructor
  · intro h u mm
    have := hrow u mm
    rw [h, Pi.zero_apply, eq_comm, sub_eq_zero] at this
    exact this
  · intro h
    funext row
    rw [← fpf_divNat_modNat row, hrow, h, sub_self, Pi.zero_apply]

omit [Fact p.Prime] in
theorem sysHom_length (w m : ℕ) (gams racts : List FMat) :
    (sysHom p w m gams racts).length = gams.length * (w * w) * m := by
  simp [sysHom]

/-- **The span of `homKerT`**: the equivariant maps `Φ` (`sysHom`) with `Φ(y ∘ trP) = Φ(y)ᵀ`
(`sysTr`). -/
theorem homKerT_mem (w b f : ℕ) (gams racts : List FMat)
    (φ : Fin (w * w * (b * b * f)) → ZMod p) :
    φ ∈ spanVecs (decFp p) (w * w * (b * b * f)) (homKerT p w (b * b * f) b f gams racts) ↔
      (∀ k < gams.length, phiM φ * (M[b * b * f, b * b * f] (racts.getD k [])) =
        ggM (M[w, w] (gams.getD k [])) * phiM φ) ∧
      ∀ (u : Fin (w * w)) (mm : Fin (b * b * f)),
        phiM φ u (trP b f mm) = phiM φ (swapW w u) mm := by
  rw [homKerT, FpLA.kernel_span, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    decMat_append_mulVec_eq_zero (sysHom_length w _ gams racts), sysHom_ker, sysTr_ker]

omit [Fact p.Prime] in
/-- `Φ(y ∘ trP) = Φ(y)ᵀ`. -/
theorem phiM_trP {w b f : ℕ} {φ : Fin (w * w * (b * b * f)) → ZMod p}
    (h : ∀ (u : Fin (w * w)) (mm : Fin (b * b * f)), phiM φ u (trP b f mm) = phiM φ (swapW w u) mm)
    (y : Fin (b * b * f) → ZMod p) :
    reshapeM (phiM φ *ᵥ (y ∘ trP b f)) = (reshapeM (phiM φ *ᵥ y))ᵀ := by
  ext r c
  simp only [reshapeM, of_apply, transpose_apply, mulVec, dotProduct, Function.comp_apply]
  rw [← (trP b f).sum_comp]
  refine Finset.sum_congr rfl fun mm _ => ?_
  rw [trP_trP, h, swapW_fpf]

theorem rectVecP_decode (r c : ℕ) (A : FMat) (v : FVec) :
    (V[r] (rectVecP p r c A v)) = (M[r, c] A) *ᵥ (V[c] v) := by
  funext i
  simp only [decVec, rectVecP, Matrix.mulVec, dotProduct]
  rw [getD_map_range _ _ i.2, decFp_singleton, cast_dotP]
  rfl

/-! ### Concatenated blocks -/

omit [Fact p.Prime] in
theorem decVec_append {n₁ n₂ : ℕ} {l₁ l₂ : FVec} (h₁ : l₁.length = n₁) :
    (V[n₁ + n₂] (l₁ ++ l₂)) = Fin.append (V[n₁] l₁) (V[n₂] l₂) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    simp only [decVec, Fin.val_castAdd]
    rw [List.getD_append _ _ _ _ (by rw [h₁]; exact i.2)]
  · rw [Fin.append_right]
    simp only [decVec, Fin.val_natAdd]
    rw [List.getD_append_right _ _ _ _ (by rw [h₁]; omega), h₁, Nat.add_sub_cancel_left]

/-- **Blocks are added block by block.** -/
theorem decVec_flatMap_add (L : List ℕ) (f : ℕ → ℕ) (A B C : ℕ → FVec)
    (hA : ∀ j ∈ L, (A j).length = f j) (hB : ∀ j ∈ L, (B j).length = f j)
    (hC : ∀ j ∈ L, (C j).length = f j)
    (h : ∀ j ∈ L, (V[f j] (C j)) = (V[f j] (A j)) + V[f j] (B j)) :
    (V[(L.map f).sum] (L.flatMap C)) = (V[(L.map f).sum] (L.flatMap A)) +
      V[(L.map f).sum] (L.flatMap B) := by
  induction L with
  | nil => funext i; exact absurd i.2 (by simp)
  | cons j L ih =>
    rw [show ((j :: L).map f).sum = f j + (L.map f).sum by simp]
    simp only [List.flatMap_cons]
    rw [decVec_append (hC j List.mem_cons_self), decVec_append (hA j List.mem_cons_self),
      decVec_append (hB j List.mem_cons_self),
      ih (fun j hj => hA j (List.mem_cons_of_mem _ hj)) (fun j hj => hB j (List.mem_cons_of_mem _
          hj))
        (fun j hj => hC j (List.mem_cons_of_mem _ hj)) (fun j hj => h j (List.mem_cons_of_mem _
            hj)),
      h j List.mem_cons_self]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

omit [Fact p.Prime] in
/-- **Blocks are compared block by block.** -/
theorem decVec_flatMap_eq_iff (L : List ℕ) (f : ℕ → ℕ) (A B : ℕ → FVec)
    (hA : ∀ j ∈ L, (A j).length = f j) (hB : ∀ j ∈ L, (B j).length = f j) :
    (V[(L.map f).sum] (L.flatMap A)) = (V[(L.map f).sum] (L.flatMap B)) ↔
      ∀ j ∈ L, (V[f j] (A j)) = V[f j] (B j) := by
  induction L with
  | nil =>
    simp only [List.flatMap_nil, List.not_mem_nil, false_imp_iff, implies_true]
  | cons j L ih =>
    rw [show ((j :: L).map f).sum = f j + (L.map f).sum by simp]
    simp only [List.flatMap_cons, List.forall_mem_cons]
    rw [decVec_append (hA j List.mem_cons_self), decVec_append (hB j List.mem_cons_self),
      ← ih (fun j hj => hA j (List.mem_cons_of_mem _ hj))
        (fun j hj => hB j (List.mem_cons_of_mem _ hj))]
    refine ⟨fun h => ⟨funext fun i => ?_, funext fun i => ?_⟩, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
    · simpa using congrFun h (Fin.castAdd _ i)
    · simpa using congrFun h (Fin.natAdd _ i)

/-! ### Matrices as lists -/

/-- The list of a square matrix over `F_p`. -/
def matL {d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod p)) : FMat :=
  (List.range d).map fun a => (List.range d).map fun b =>
    [if h : a < d ∧ b < d then (M ⟨a, h.1⟩ ⟨b, h.2⟩).val else 0]

theorem decMat_matL {d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod p)) : (M[d, d] (matL M)) = M := by
  ext a b
  simp only [decMat, matL]
  rw [getD_map_range _ _ a.2, getD_map_range _ _ b.2, decFp_singleton, dite_eq_left ⟨a.2, b.2⟩,
    ZMod.natCast_zmod_val]

/-- The list of the matrices of an element of `∏_i GL(V_i)`. -/
def tupL (R : ReprRedInst) (h : R.Amb) : List FMat :=
  (List.range R.t).map fun i => if hi : i < R.t then
    matL (p := R.p) ((h ⟨i, hi⟩ : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))
    else []

theorem tupRep_tupL (R : ReprRedInst) [Fact R.p.Prime] (h : R.Amb) :
    Deg2.W3Cl.TupRep R (tupL R h) h := by
  intro i
  simp only [tupL]
  rw [getD_map_range _ _ i.2, dite_eq_left i.2, decMat_matL]

end

end GroupIso.W9Forms
