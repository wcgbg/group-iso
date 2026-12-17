import GroupIso.MatrixGroup.AltReal.CRelabel
import GroupIso.MatrixGroup.AltReal.HomLemma
import GroupIso.MatrixGroup.AltReal.CTests

/-!
# `app:matrix-alternating-realization`: the coordinate maps

`app:matrix-alternating-realization` (the Hom-space `M = Hom_S(X, W)` and the evaluation map) and `app:matrix-alternating-realization`. For a
presentation `ε` of `S = ⟨gS⟩ ≅ Alt_a` on `W ≅ U_a ⊗ M` (`GenPres`, `a = b + 1 ≥ 8`) and the letter
permutations `σs` of the generators, the linear system `phiRows` of the algorithm has as solutions
exactly the maps `Φ_z : e_j ↦ ε((e_j - e_{a-1}) ⊗ z)`, `z ∈ M` (`phiVec`):

* `phiVec_mem_ker`: every `Φ_z` solves the system (the equivariance, `Φ_z e_{a-1} = 0`, and
  `Φ_z 1 = 0` when `p ∣ a`);
* `exists_phiVec_of_ker`: every solution is some `Φ_z`, by the Hom-space argument `hom_lemma`;
* `phiBasis_spec`: hence the computed basis has `m` elements, and the matrix `epsMat` of the
  computed coordinates is `ε ∘ (1 ⊗ Z)` on `P_aug ⊗ M` for an invertible `Z`.
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup GroupIso.GroupIsoSec.ModAlg Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n ", " m "] " A => decMat (decFp p) n m A

/-! ### Rows of a linear system -/

theorem rowDot_map {n a : ℕ} (f : ℕ → ℕ) (x : Fin (n * a) → ZMod p) :
    ∑ t : Fin (n * a), (velt ((List.range (n * a)).map fun t => [f t]) t : ZMod p) * x t =
      ∑ i : Fin n, ∑ j : Fin a, (f (j + a * i) : ZMod p) * x (finProdFinEquiv (i, j)) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [velt]
  rw [getD_map_range _ _ _ (finProdFinEquiv (i, j)).2, List.headD_cons, fpe_val]

theorem mulVec_eq_zero_iff (R : List FVec) (k : ℕ) (x : Fin k → ZMod p) :
    (M[R.length, k] R) *ᵥ x = 0 ↔ ∀ row ∈ R, ∑ t : Fin k, (velt row t : ZMod p) * x t = 0 := by
  constructor
  · intro h row hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hrow
    have := congrFun h ⟨i, hi⟩
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [decMat, decFp, velt, List.getD_eq_getElem _ _ hi]
  · intro h
    funext i
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [← h (R.getD i []) (by rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem _)]
    rfl

theorem ind_cast (c : Bool) : ((ind c : ℕ) : ZMod p) = if c then 1 else 0 := by
  cases c <;> simp [ind]

theorem div_mod_aux {a i j : ℕ} (hj : j < a) : (j + a * i) / a = i ∧ (j + a * i) % a = j := by
  constructor
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- The equation row `eqRow` on a vector `x` (`Φ_{i,j}` at `j + a i`). -/
theorem eqRow_dot {n b : ℕ} (g : FMat) (σ : List ℕ) (k : Fin (b + 1)) (i : Fin n)
    {u v : Fin (b + 1)} (hu : σ.getD k 0 = u) (hv : σ.getD (b + 1 - 1) 0 = v)
    (x : Fin (n * (b + 1)) → ZMod p) :
    ∑ t : Fin (n * (b + 1)), (velt (eqRow p n (b + 1) g σ k i) t : ZMod p) * x t =
      ∑ i' : Fin n, (M[n, n] g) i i' *
          (x (finProdFinEquiv (i', k)) - x (finProdFinEquiv (i', Fin.last b))) -
        (x (finProdFinEquiv (i, u)) - x (finProdFinEquiv (i, v))) := by
  rw [eqRow, rowDot_map]
  have hcoef : ∀ (i' : Fin n) (j : Fin (b + 1)),
      ((zsub p (FpLA.entry p g i ((j + (b + 1) * i') / (b + 1)) *
          ind ((j + (b + 1) * i') % (b + 1) == k) +
          ind ((j + (b + 1) * i') / (b + 1) == i && (j + (b + 1) * i') % (b + 1) ==
            σ.getD (b + 1 - 1) 0))
        (FpLA.entry p g i ((j + (b + 1) * i') / (b + 1)) *
          ind ((j + (b + 1) * i') % (b + 1) == b + 1 - 1) +
          ind ((j + (b + 1) * i') / (b + 1) == i && (j + (b + 1) * i') % (b + 1) ==
            σ.getD k 0)) : ℕ) : ZMod p) =
        (M[n, n] g) i i' * ((if j = k then 1 else 0) - (if j = Fin.last b then 1 else 0)) +
          (if i' = i then 1 else 0) * ((if j = v then 1 else 0) - (if j = u then 1 else 0)) := by
    intro i' j
    obtain ⟨h1, h2⟩ := div_mod_aux (a := b + 1) (i := i') j.2
    rw [zsub_cast, h1, h2, hu, hv]
    push_cast
    rw [entry_dec (n := n) (m := n) g i i']
    simp only [ind_cast, beq_iff_eq, Bool.and_eq_true]
    have e1 : ((j : ℕ) = k) ↔ j = k := Fin.val_inj
    have e2 : ((j : ℕ) = b) ↔ j = Fin.last b := by rw [Fin.ext_iff, Fin.val_last]
    have e3 : ((i' : ℕ) = i) ↔ i' = i := Fin.val_inj
    have e4 : ((j : ℕ) = v) ↔ j = v := Fin.val_inj
    have e5 : ((j : ℕ) = u) ↔ j = u := Fin.val_inj
    simp only [e1, e2, e3, e4, e5]
    simp only [ite_and]
    split_ifs <;> ring
  simp only [hcoef]
  have hin : ∀ i' : Fin n, ∑ j : Fin (b + 1), ((M[n, n] g) i i' *
      ((if j = k then 1 else 0) - (if j = Fin.last b then 1 else 0)) +
      (if i' = i then 1 else 0) * ((if j = v then 1 else 0) - (if j = u then 1 else 0))) *
        x (finProdFinEquiv (i', j)) =
      (M[n, n] g) i i' * (x (finProdFinEquiv (i', k)) - x (finProdFinEquiv (i', Fin.last b))) +
        (if i' = i then 1 else 0) *
          (x (finProdFinEquiv (i', v)) - x (finProdFinEquiv (i', u))) := by
    intro i'
    have e : ∀ j : Fin (b + 1), ((M[n, n] g) i i' *
        ((if j = k then 1 else 0) - (if j = Fin.last b then 1 else 0)) +
        (if i' = i then 1 else 0) * ((if j = v then 1 else 0) - (if j = u then 1 else 0))) *
          x (finProdFinEquiv (i', j)) =
        (M[n, n] g) i i' * ((if j = k then x (finProdFinEquiv (i', j)) else 0) -
          (if j = Fin.last b then x (finProdFinEquiv (i', j)) else 0)) +
        (if i' = i then 1 else 0) * ((if j = v then x (finProdFinEquiv (i', j)) else 0) -
          (if j = u then x (finProdFinEquiv (i', j)) else 0)) := fun j => by
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_congr rfl fun i' _ => hin i', Finset.sum_add_distrib]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem lastRow_dot {n b : ℕ} (i : Fin n) (x : Fin (n * (b + 1)) → ZMod p) :
    ∑ t : Fin (n * (b + 1)), (velt (lastRow n (b + 1) i) t : ZMod p) * x t =
      x (finProdFinEquiv (i, Fin.last b)) := by
  rw [lastRow, rowDot_map]
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single (Fin.last b)]
  · have : ((Fin.last b : ℕ) + (b + 1) * i == i * (b + 1) + b) = true := by
      rw [beq_iff_eq, Fin.val_last]; ring
    rw [ind_cast, this]; simp
  · intro j _ hj
    have : ((j : ℕ) + (b + 1) * i == i * (b + 1) + b) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      apply hj; ext; rw [Fin.val_last]; rw [Nat.mul_comm] at e; omega
    rw [ind_cast, this]; simp
  · simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ((j : ℕ) + (b + 1) * i' == i * (b + 1) + b) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      apply hi'
      obtain ⟨h1, -⟩ := div_mod_aux (a := b + 1) (i := (i' : ℕ)) j.2
      obtain ⟨h1', -⟩ := div_mod_aux (a := b + 1) (i := (i : ℕ)) (show b < b + 1 by omega)
      ext; rw [← h1, e, Nat.mul_comm, Nat.add_comm, h1']
    rw [ind_cast, this]; simp
  · simp

theorem sumRow_dot {n b : ℕ} (i : Fin n) (x : Fin (n * (b + 1)) → ZMod p) :
    ∑ t : Fin (n * (b + 1)), (velt (sumRow n (b + 1) i) t : ZMod p) * x t =
      ∑ j : Fin (b + 1), x (finProdFinEquiv (i, j)) := by
  rw [sumRow, rowDot_map, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [ind_cast, (div_mod_aux (a := b + 1) (i := (i : ℕ)) j.2).1]
    simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ind_cast, (div_mod_aux (a := b + 1) (i := (i' : ℕ)) j.2).1]
    have : ¬ ((i' : ℕ) = i) := fun e => hi' (Fin.ext e)
    simp [this]
  · simp

/-! ### The coordinate maps `Φ_z` -/

section Phi

variable {n b m : ℕ}

theorem tp_sub_left (y y' : Fin (b + 1) → ZMod p) (z : Fin m → ZMod p) :
    tp (y - y') z = tp y z - tp y' z := by
  funext j r; simp [tp, sub_mul]

theorem ed_sub_last (u v : Fin (b + 1)) :
    (ed u v : Fin (b + 1) → ZMod p) = ed u (Fin.last b) - ed v (Fin.last b) := by
  funext i; simp only [ed_apply, Pi.sub_apply]; ring

theorem tp_zero_left' (z : Fin m → ZMod p) : tp (0 : Fin (b + 1) → ZMod p) z = 0 := by
  funext j r; simp [tp]

theorem ed_self' (u : Fin (b + 1)) : (ed u u : Fin (b + 1) → ZMod p) = 0 := by
  funext i; simp [ed_apply]

/-- The vector of `Φ_z : e_j ↦ ε((e_j - e_{a-1}) ⊗ z)`, with the entry `(i, j)` at `j + a i`. -/
noncomputable def phiVec (ε : Tens p (b + 1) m →ₗ[ZMod p] Vec p n) :
    (Fin m → ZMod p) →ₗ[ZMod p] (Fin (n * (b + 1)) → ZMod p) where
  toFun z t := ε (tp (ed (finProdFinEquiv.symm t).2 (Fin.last b)) z) (finProdFinEquiv.symm t).1
  map_add' z z' := by funext t; simp [tp_add_right, map_add]
  map_smul' c z := by funext t; simp [tp_smul_right, map_smul]

theorem phiVec_fpe (ε : Tens p (b + 1) m →ₗ[ZMod p] Vec p n) (z : Fin m → ZMod p) (i : Fin n)
    (j : Fin (b + 1)) : phiVec ε z (finProdFinEquiv (i, j)) = ε (tp (ed j (Fin.last b)) z) i := by
  simp only [phiVec, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]

variable {gS : List FMat} {ι : matGroup p n gS ≃* alternatingGroup (Fin (b + 1))}
  {ε : Tens p (b + 1) m →ₗ[ZMod p] Vec p n} {σs : List (List ℕ)}

/-- The hypothesis on the letter permutations `σs` of the generators. -/
def SigOK (gS : List FMat) (ι : matGroup p n gS ≃* alternatingGroup (Fin (b + 1)))
    (σs : List (List ℕ)) : Prop :=
  ∀ q (hq : q < gS.length), ∃ s : matGroup p n gS,
    ((s : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) = matLin p n gS[q] ∧
      PermRep (b + 1) (σs.getD q []) (ι s : Equiv.Perm (Fin (b + 1)))

omit [Fact p.Prime] in
theorem matLin_apply' (M : FMat) (w : Vec p n) : matLin p n M w = (M[n, n] M) *ᵥ w := rfl

/-- **Every `Φ_z` solves the linear system `phiRows`.** -/
theorem phiVec_mem_ker (h : GenPres (matGroup p n gS) ι ε) (hσ : SigOK gS ι σs)
    (z : Fin m → ZMod p) :
    (M[(phiRows p n (b + 1) gS σs).length, n * (b + 1)] (phiRows p n (b + 1) gS σs)) *ᵥ
      phiVec ε z = 0 := by
  rw [mulVec_eq_zero_iff]
  intro row hrow
  simp only [phiRows, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hrow
  rcases hrow with (⟨q, hq, k, hk, i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | hrow
  · -- the equivariance rows
    obtain ⟨s, hs, hperm⟩ := hσ q hq
    set π := (ι s : Equiv.Perm (Fin (b + 1)))
    have hk' : k < b + 1 := by omega
    rw [List.getD_eq_getElem _ _ hq]
    rw [eqRow_dot (u := π ⟨k, hk'⟩) (v := π (Fin.last b)) gS[q] (σs.getD q []) ⟨k, hk'⟩ ⟨i, hi⟩
      (hperm.2 ⟨k, hk'⟩) (by rw [Nat.add_sub_cancel]; exact hperm.2 (Fin.last b))]
    simp only [phiVec_fpe, ed_self', tp_zero_left', map_zero, Pi.zero_apply, sub_zero]
    have heq := h.eqv s (inAug_tp_ed (⟨k, hk'⟩ : Fin (b + 1)) (Fin.last b) z)
    rw [permTens_tp_ed, one_mulVec, hs, matLin_apply'] at heq
    have := congrFun heq ⟨i, hi⟩
    simp only [mulVec, dotProduct] at this
    rw [this, ed_sub_last, tp_sub_left, map_sub, Pi.sub_apply, sub_self]
  · -- `Φ e_{a-1} = 0`
    rw [show lastRow n (b + 1) i = lastRow n (b + 1) (⟨i, hi⟩ : Fin n) from rfl, lastRow_dot,
      phiVec_fpe, ed_self', tp_zero_left', map_zero, Pi.zero_apply]
  · -- `Φ 1 = 0` when `p ∣ a`
    split_ifs at hrow with hpa
    · simp only [List.mem_map, List.mem_range] at hrow
      obtain ⟨i, hi, rfl⟩ := hrow
      rw [show sumRow n (b + 1) i = sumRow n (b + 1) (⟨i, hi⟩ : Fin n) from rfl, sumRow_dot]
      simp only [phiVec_fpe]
      have hpa' : ((b + 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero (by simpa using hpa))
      have hsum : ∑ j : Fin (b + 1), tp (ed j (Fin.last b)) z = tp (fun _ => (1 : ZMod p)) z := by
        rw [← tp_sum_left]
        congr 1
        funext j'
        simp only [Finset.sum_apply, ed_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [hpa', zero_mul, sub_zero]
      rw [← Finset.sum_apply, ← map_sum, hsum]
      have hc : IsConstT (tp (fun _ : Fin (b + 1) => (1 : ZMod p)) z) := fun r j j' => rfl
      have hin : InAug (tp (fun _ : Fin (b + 1) => (1 : ZMod p)) z) := by
        intro r
        simp only [tp, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hpa', zero_mul]
      rw [(h.kerConst _ hin).2 hc]; rfl
    · simp at hrow

/-- The `n × a` matrix of a vector `x` of unknowns: `Φ_x e_j` has the entries `x (i, j)`. -/
def xMat (x : Fin (n * (b + 1)) → ZMod p) : Matrix (Fin n) (Fin (b + 1)) (ZMod p) :=
  Matrix.of fun i j => x (finProdFinEquiv (i, j))

theorem xMat_mulVec_ed (x : Fin (n * (b + 1)) → ZMod p) (u v : Fin (b + 1)) (i : Fin n) :
    (xMat x *ᵥ ed u v) i = x (finProdFinEquiv (i, u)) - x (finProdFinEquiv (i, v)) := by
  simp [xMat, mulVec, dotProduct, ed_apply, mul_sub, Finset.sum_sub_distrib]

omit [Fact p.Prime] in
theorem mem_phiRows_eq {q k i : ℕ} (hq : q < gS.length) (hk : k < b) (hi : i < n) :
    eqRow p n (b + 1) (gS.getD q []) (σs.getD q []) k i ∈ phiRows p n (b + 1) gS σs := by
  simp only [phiRows, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl ⟨q, hq, k, by omega, i, hi, rfl⟩)

omit [Fact p.Prime] in
theorem mem_phiRows_last {i : ℕ} (hi : i < n) :
    lastRow n (b + 1) i ∈ phiRows p n (b + 1) gS σs := by
  simp only [phiRows, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨i, hi, rfl⟩)

/-- **Every solution of `phiRows` is some `Φ_z`**, by the Hom-space argument (`hom_lemma`,
`app:matrix-alternating-realization`). -/
theorem exists_phiVec_of_ker (h : GenPres (matGroup p n gS) ι ε) (hσ : SigOK gS ι σs)
    (ha : 8 ≤ b + 1) {x : Fin (n * (b + 1)) → ZMod p}
    (hx : (M[(phiRows p n (b + 1) gS σs).length, n * (b + 1)] (phiRows p n (b + 1) gS σs)) *ᵥ
      x = 0) :
    ∃ z, x = phiVec ε z := by
  rw [mulVec_eq_zero_iff] at hx
  set X := xMat x with hX
  -- the last column vanishes
  have hlast : ∀ i : Fin n, x (finProdFinEquiv (i, Fin.last b)) = 0 := by
    intro i
    have := hx _ (mem_phiRows_last (gS := gS) (σs := σs) i.2)
    rwa [show lastRow n (b + 1) i = lastRow n (b + 1) (i : Fin n) from rfl, lastRow_dot] at this
  -- the equations of the generators
  have hgen : ∀ q (hq : q < gS.length) (s : matGroup p n gS),
      ((s : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) = matLin p n gS[q] →
      ∀ y : Fin (b + 1) → ZMod p, ∑ j, y j = 0 →
        ((s : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) (X *ᵥ y) =
          X *ᵥ (fun i => y ((ι s : Equiv.Perm (Fin (b + 1))).symm i)) := by
    intro q hq s hs y hy
    obtain ⟨s', hs', hperm⟩ := hσ q hq
    have hss : s = s' := Subtype.ext (Units.ext (hs.trans hs'.symm))
    subst hss
    set π := (ι s : Equiv.Perm (Fin (b + 1)))
    -- on the basis vectors `e_k - e_{a-1}`
    have hbasis : ∀ k : Fin (b + 1), k ≠ Fin.last b →
        (M[n, n] gS[q]) *ᵥ (X *ᵥ ed k (Fin.last b)) = X *ᵥ ed (π k) (π (Fin.last b)) := by
      intro k hk
      have hk' : (k : ℕ) < b := by
        have := k.2
        rcases Nat.lt_succ_iff_lt_or_eq.1 this with h' | h'
        · exact h'
        · exact absurd (Fin.ext (by rw [h', Fin.val_last])) hk
      funext i
      have := hx _ (mem_phiRows_eq (gS := gS) (σs := σs) hq hk' i.2)
      rw [List.getD_eq_getElem _ _ hq, eqRow_dot (u := π k) (v := π (Fin.last b)) gS[q]
        (σs.getD q []) k i (hperm.2 k) (by rw [Nat.add_sub_cancel]; exact hperm.2 (Fin.last b))]
        at this
      have e1 : X *ᵥ ed k (Fin.last b) = fun i' =>
          x (finProdFinEquiv (i', k)) - x (finProdFinEquiv (i', Fin.last b)) :=
        funext fun i' => xMat_mulVec_ed x _ _ i'
      rw [e1, xMat_mulVec_ed, ← sub_eq_zero, ← this]
      rfl
    have hL : lastL (b + 1) (Nat.succ_pos b) = Fin.last b := Fin.ext (by simp [lastL])
    have hy' := vec_decomp (Nat.succ_pos b) hy
    rw [hL] at hy'
    rw [hy', hs, matLin_apply']
    rw [show (fun i => (∑ k : Fin (b + 1), (if k = Fin.last b then 0 else y k) •
        (ed k (Fin.last b) : Fin (b + 1) → ZMod p)) (π.symm i)) =
        ∑ k : Fin (b + 1), (if k = Fin.last b then 0 else y k) • ed (π k) (π (Fin.last b)) by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← ed_comp_symm π k (Fin.last b)]]
    simp only [mulVec_sum, mulVec_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = Fin.last b
    · simp [hk]
    · rw [hbasis k hk]
  -- the equivariance on `S`, and the Hom-space argument
  have hS := pres_of_gens (ι := ι) (Matrix.mulVecLin X) (fun s ⟨M, hM, hsM⟩ y hy => by
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hM
    exact hgen q hq s hsM y hy)
  obtain ⟨z, hz⟩ := hom_lemma h ha (Matrix.mulVecLin X) hS
  refine ⟨z, funext fun t => ?_⟩
  rw [← Equiv.apply_symm_apply finProdFinEquiv t, phiVec_fpe]
  set i := (finProdFinEquiv.symm t).1
  set j := (finProdFinEquiv.symm t).2
  have hsum : ∑ l, (ed j (Fin.last b) : Fin (b + 1) → ZMod p) l = 0 := by
    have := inAug_tp_ed (p := p) (m := 1) j (Fin.last b) (fun _ => 1) 0
    simpa [tp] using this
  have := congrFun (hz _ hsum) i
  rw [Matrix.mulVecLin_apply, xMat_mulVec_ed, hlast, sub_zero] at this
  exact this

/-- **The computed coordinate maps** (`app:matrix-alternating-realization`): the basis `phiBasis` of the solutions
of `phiRows` has `m` elements, and the matrix `epsMat` of the coordinates it defines is
`ε ∘ (1 ⊗ Z)` on `P_aug ⊗ M`, for an invertible `Z`. -/
theorem phiBasis_spec (h : GenPres (matGroup p n gS) ι ε) (hσ : SigOK gS ι σs)
    (ha : 8 ≤ b + 1) :
    (phiBasis p n (b + 1) gS σs).length = m ∧
      ∃ Z : Matrix (Fin m) (Fin m) (ZMod p), IsUnit Z ∧ ∀ Y : Tens p (b + 1) m, InAug Y →
        tensLin p n (b + 1) m (epsMat n (b + 1) (phiBasis p n (b + 1) gS σs)) Y =
          ε (permTens 1 Z Y) := by
  set R := phiRows p n (b + 1) gS σs with hR
  set N := phiBasis p n (b + 1) gS σs with hN
  have hNdef : N = FpLA.kernel p R.length (n * (b + 1)) R := rfl
  set A := (M[R.length, n * (b + 1)] R).mulVecLin with hA
  have hrange : LinearMap.ker A = LinearMap.range (phiVec ε) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range, hA, Matrix.mulVecLin_apply]
    constructor
    · intro hx
      obtain ⟨z, rfl⟩ := exists_phiVec_of_ker h hσ ha hx
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact phiVec_mem_ker h hσ z
  have hinj : Function.Injective (phiVec ε) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    refine eq_zero_of_eps_tp h.kerConst (by omega) (j := ⟨0, by omega⟩) (k := Fin.last b)
      (Fin.ne_of_val_ne (by simp; omega)) ?_
    funext i
    have := congrFun hz (finProdFinEquiv (i, ⟨0, by omega⟩))
    rwa [phiVec_fpe] at this
  have hfin : Module.finrank (ZMod p) (LinearMap.ker A) = m := by
    rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  -- the basis
  have hli : LinearIndependent (ZMod p) (fun i : Fin N.length => (V[n * (b + 1)] N[i])) :=
    FpLA.kernel_linearIndependent (p := p) R.length (n * (b + 1)) R
  have hspan : spanVecs (decFp p) (n * (b + 1)) N = LinearMap.ker A :=
    FpLA.kernel_span (p := p) R.length (n * (b + 1)) R
  have hlen : N.length = m := by
    have := (linearIndependent_iff_card_eq_finrank_span.1 hli)
    rw [Set.finrank, ← GroupIso.FpLA.setOf_mem_eq_range N (decVec (decFp p) (n * (b + 1))),
      Fintype.card_fin] at this
    rw [this, ← hfin]
    change Module.finrank (ZMod p) (spanVecs (decFp p) (n * (b + 1)) N) = _
    rw [hspan]
  refine ⟨hlen, ?_⟩
  -- the coordinates `z_r` of the basis vectors
  have hmemK : ∀ r : Fin m,
      (V[n * (b + 1)] N[Fin.cast hlen.symm r]) ∈ LinearMap.range (phiVec ε) := by
    intro r
    rw [← hrange, ← hspan]
    exact Submodule.subset_span ⟨_, List.getElem_mem _, rfl⟩
  choose zf hzf using fun r => hmemK r
  set Z : Matrix (Fin m) (Fin m) (ZMod p) := Matrix.of fun i r => zf r i with hZ
  have hZcol : ∀ c : Fin m → ZMod p, Z *ᵥ c = ∑ r, c r • zf r := by
    intro c; funext i
    simp [hZ, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hli' : LinearIndependent (ZMod p)
      fun r : Fin m => (V[n * (b + 1)] N[Fin.cast hlen.symm r]) :=
    hli.comp (Fin.cast hlen.symm) (Fin.cast_injective _)
  refine ⟨Z, ?_, fun Y hY => ?_⟩
  · rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin Z)).2 fun c hc => ?_
    have hc' : Z *ᵥ c = 0 := hc
    have h1 : ∑ r, c r • (V[n * (b + 1)] N[Fin.cast hlen.symm r]) = 0 := by
      have := congrArg (phiVec ε) hc'
      rw [hZcol, map_sum, map_zero] at this
      simpa [map_smul, hzf] using this
    funext r
    exact Fintype.linearIndependent_iff.1 hli' c h1 r
  · -- the entries of `epsMat`
    have hent : ∀ (i : Fin n) (j : Fin (b + 1)) (s : Fin m),
        (M[n, (b + 1) * m] (epsMat n (b + 1) N)) i (finProdFinEquiv (j, s)) =
          ε (tp (ed j (Fin.last b)) (zf s)) i := by
      intro i j s
      have hc : ((finProdFinEquiv (j, s) : Fin ((b + 1) * m)) : ℕ) = s + m * j := fpe_val j s
      have hcm : (s + m * j) % N.length = s := by
        rw [hlen, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
      have hcd : (s + m * j) / N.length = j := by
        rw [hlen, Nat.add_mul_div_left _ _ (by have := s.2; omega), Nat.div_eq_of_lt s.2,
          zero_add]
      have hlt : s + m * j < (b + 1) * N.length := by
        rw [← hc, hlen]; exact (finProdFinEquiv (j, s)).2
      simp only [decMat, decFp, epsMat]
      rw [getD_map_range _ _ _ i.2, hc, getD_map_range _ _ _ hlt, List.headD_cons, hcm, hcd]
      rw [← phiVec_fpe, hzf s]
      simp only [decVec, decFp, velt, Fin.getElem_fin, Fin.val_cast]
      rw [List.getD_eq_getElem N [] (show (s : ℕ) < N.length by rw [hlen]; exact s.2), fpe_val,
        show (i : ℕ) * (b + 1) + j = j + (b + 1) * i by ring]
    funext i
    rw [tensLin_apply']
    simp only [hent]
    -- `Σ_{j,s} Y j s ε((e_j - e_{a-1}) ⊗ z_s) = ε((1 ⊗ Z) Y)`
    have hT : permTens 1 Z Y =
        ∑ j : Fin (b + 1), ∑ s : Fin m, Y j s • tp (ed j (Fin.last b)) (zf s) := by
      funext j' r
      simp only [permTens, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tp, ed_apply]
      change (Z *ᵥ Y j') r = _
      rw [hZcol]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, one_mul, zero_mul,
        mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite, mul_zero]
      have h0 : ∑ j : Fin (b + 1), ∑ s : Fin m, (if j' = Fin.last b then Y j s * zf s r else 0) =
          0 := by
        by_cases hj : j' = Fin.last b
        · simp only [hj, ite_true]
          rw [Finset.sum_comm]
          simp only [← Finset.sum_mul]
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [hY s, zero_mul]
        · simp [hj]
      rw [h0, sub_zero, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    rw [hT]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => mul_comm _ _

end Phi

end GroupIso.W4AltDom
