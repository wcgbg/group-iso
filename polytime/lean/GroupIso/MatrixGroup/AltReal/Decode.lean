import GroupIso.MatrixGroup.AltReal.Defs
import GroupIso.MatrixGroup.AltReal.Tens
import GroupIso.Algo.FpLinAlg.Spec

/-!
# `app:matrix-alternating-realization`: what the tests mean

`app:matrix-alternating-realization`. The list-level tests of `GroupIso.MatrixGroup.AltReal.Defs` read against
Mathlib, for `a = b + 1` letters and `ε = tensLin p d a m E`:

* `kCol_dec`, `rhsVec_dec`: the columns `ε((e_k - e_b) ⊗ f_r)` and `ε((e_{ψ k} - e_{ψ b}) ⊗ μ f_r)`;
* `pres_of_chkEq`: a passed `chkEq` gives `h ε = ε (perm(ψ) ⊗ μ)` on `P_aug ⊗ M` (`Pres`);
* `kerConst_of_tests`: the kernel tests (`constPat` on the kernel basis, `constZero`) give that
  the kernel of `ε` on `P_aug ⊗ M` is the constant tensors (`KerConst`);
* `onto_of_rank`: the rank test gives `ε(P_aug ⊗ M) = F_p^d`;
* `permRep_of_isPerm`: a passed `isPerm` lists a permutation.
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup GroupIso.GroupIsoSec.ModAlg Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n ", " m "] " A => decMat (decFp p) n m A

/-! ### Basic decoding -/

theorem zsub_cast (x y : ℕ) : ((zsub p x y : ℕ) : ZMod p) = x - y := by
  have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  have hy : y % p ≤ p := (Nat.mod_lt _ (Fact.out : p.Prime).pos).le
  rw [zsub, hp, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_self, ZMod.natCast_mod]
  ring

theorem entry_dec {n m : ℕ} (A : FMat) (i : Fin n) (j : Fin m) :
    ((FpLA.entry p A i j : ℕ) : ZMod p) = (M[n, m] A) i j := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [entry_cast]; rfl

theorem decVec_map_range (n : ℕ) (f : ℕ → ℕ) :
    (V[n] ((List.range n).map fun i => [f i])) = fun i : Fin n => ((f i : ℕ) : ZMod p) := by
  funext i
  simp only [decVec, decFp]
  rw [getD_map_range n _ _ i.2]
  rfl

theorem vecEq_dec {n : ℕ} {v w : FVec} (h : vecEq p n v w = true) : (V[n] v) = (V[n] w) := by
  funext i
  have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  simp only [vecEq, List.all_eq_true, List.mem_range, beq_iff_eq, hp] at h
  have := congrArg (fun x : ℕ => (x : ZMod p)) (h i i.2)
  simp only [ZMod.natCast_mod] at this
  exact this

/-! ### `ε` on root tensors -/

theorem fpe_val {a m : ℕ} (j : Fin a) (s : Fin m) :
    ((finProdFinEquiv (j, s) : Fin (a * m)) : ℕ) = s + m * j := by
  simp [finProdFinEquiv]

theorem tensLin_apply' (d a m : ℕ) (E : FMat) (Y : Tens p a m) (i : Fin d) :
    tensLin p d a m E Y i = ∑ j : Fin a, ∑ s : Fin m, (M[d, a * m] E) i (finProdFinEquiv (j, s)) * Y j s := by
  change ((M[d, a * m] E) *ᵥ flattenT Y) i = _
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [flattenT]

theorem tensLin_tp (d a m : ℕ) (E : FMat) (y : Fin a → ZMod p) (z : Fin m → ZMod p) (i : Fin d) :
    tensLin p d a m E (tp y z) i =
      ∑ j : Fin a, ∑ s : Fin m, (M[d, a * m] E) i (finProdFinEquiv (j, s)) * (y j * z s) := by
  rw [tensLin_apply']; rfl

theorem tensLin_tp_ed (d a m : ℕ) (E : FMat) (j k : Fin a) (z : Fin m → ZMod p) (i : Fin d) :
    tensLin p d a m E (tp (ed j k) z) i =
      ∑ s : Fin m, z s * ((M[d, a * m] E) i (finProdFinEquiv (j, s)) -
        (M[d, a * m] E) i (finProdFinEquiv (k, s))) := by
  rw [tensLin_tp]
  simp only [ed_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => if x = k then _ else _)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- The entry of `E` at the column `(j, s)`, from the list. -/
theorem entry_fpe {d a m : ℕ} (E : FMat) (i : Fin d) (j : Fin a) (s : Fin m) :
    ((FpLA.entry p E i (s + m * j) : ℕ) : ZMod p) = (M[d, a * m] E) i (finProdFinEquiv (j, s)) := by
  rw [← fpe_val j s, entry_dec]

theorem entry_fpe_last {d b m : ℕ} (E : FMat) (i : Fin d) (s : Fin m) :
    ((FpLA.entry p E i (s + m * b) : ℕ) : ZMod p) =
      (M[d, (b + 1) * m] E) i (finProdFinEquiv (Fin.last b, s)) := by
  have := entry_fpe (p := p) (a := b + 1) E i (Fin.last b) s
  rwa [Fin.val_last] at this

theorem kCol_dec {d b m : ℕ} (E : FMat) (k : Fin (b + 1)) (r : Fin m) :
    (V[d] (kCol p d (b + 1) m E (r + m * k))) =
      tensLin p d (b + 1) m E (tp (ed k (Fin.last b)) (Pi.single r 1)) := by
  funext i
  rw [tensLin_tp_ed, Finset.sum_eq_single r (fun s _ hs => by simp [hs]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  have hmod : (r + m * k) % m = r := by
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt r.2
  simp only [kCol, decVec_map_range]
  show ((zsub p (FpLA.entry p E i (r + m * k))
    (FpLA.entry p E i ((r + m * k) % m + m * (b + 1 - 1))) : ℕ) : ZMod p) = _
  rw [zsub_cast, hmod, Nat.add_sub_cancel, entry_fpe E i k r, entry_fpe_last E i r]

theorem mulVec_single_apply' {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod p)) (r s : Fin m) :
    (A *ᵥ Pi.single r 1) s = A s r := by
  simp [mulVec, dotProduct, Pi.single_apply]

theorem colOf_velt (m : ℕ) (μ : FMat) (r r' : ℕ) (hr' : r' < m) :
    velt (colOf m μ r) r' = velt (μ.getD r' []) r := by
  simp only [colOf, velt]
  rw [getD_map_range m _ _ hr']
  rfl

theorem rhsVec_dec {d b m : ℕ} (E : FMat) {ψl : List ℕ} {σ : Equiv.Perm (Fin (b + 1))}
    (hσ : PermRep (b + 1) ψl σ) (μl : FMat) (k : Fin (b + 1)) (r : Fin m) :
    (V[d] (rhsVec p d (b + 1) m E ψl μl k r)) =
      tensLin p d (b + 1) m E (tp (ed (σ k) (σ (Fin.last b))) ((M[m, m] μl) *ᵥ Pi.single r 1)) := by
  funext i
  rw [tensLin_tp_ed]
  simp only [rhsVec, decVec_map_range]
  rw [dotRow_cast]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ψl.getD k 0 = σ k := hσ.2 k
  have h2 : ψl.getD (b + 1 - 1) 0 = σ (Fin.last b) := by
    rw [Nat.add_sub_cancel]; exact hσ.2 (Fin.last b)
  rw [colOf_velt m μl r s s.2, mulVec_single_apply']
  simp only [rootMat]
  rw [getD_map_range d _ _ i.2, getD_map_range m _ _ s.2, List.headD_cons, zsub_cast, h1, h2,
    entry_fpe, entry_fpe]
  rw [mul_comm]
  rfl

/-! ### The tests -/

theorem permRep_of_isPerm {a : ℕ} {l : List ℕ} (h : isPerm a l = true) :
    ∃ σ : Equiv.Perm (Fin a), PermRep a l σ := by
  simp only [isPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hlen, hlt⟩, hinj⟩ := h
  have hval : ∀ i : Fin a, l.getD i 0 < a := fun i => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hlt _ (List.getElem_mem _)
  let f : Fin a → Fin a := fun i => ⟨l.getD i 0, hval i⟩
  have hf : Function.Injective f := fun i j hij => by
    have := hinj i i.2 j j.2
    rcases this with h | h
    · exact Fin.ext h
    · exfalso
      rw [beq_eq_false_iff_ne] at h
      exact h (congrArg Fin.val hij)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), hlen, fun i => rfl⟩

theorem chkEq_spec {d b m : ℕ} {E h : FMat} {ψl : List ℕ} {μl : FMat}
    {σ : Equiv.Perm (Fin (b + 1))} (hσ : PermRep (b + 1) ψl σ)
    (hchk : chkEq p d (b + 1) m E h ψl μl = true) (k : Fin (b + 1)) (hk : (k : ℕ) < b)
    (r : Fin m) :
    (M[d, d] h) *ᵥ tensLin p d (b + 1) m E (tp (ed k (Fin.last b)) (Pi.single r 1)) =
      tensLin p d (b + 1) m E (tp (ed (σ k) (σ (Fin.last b))) ((M[m, m] μl) *ᵥ Pi.single r 1)) := by
  simp only [chkEq, List.all_eq_true, List.mem_range, Nat.add_sub_cancel] at hchk
  have := vecEq_dec (hchk k hk r r.2)
  rw [mulVecF_dec, kCol_dec E k r, rhsVec_dec E hσ μl k r] at this
  exact this

/-- **A passed `chkEq` is a presentation** of the matrix `h` (`app:matrix-alternating-realization`). -/
theorem pres_of_chkEq {d b m : ℕ} {E h : FMat} {ψl : List ℕ} {μl : FMat}
    {σ : Equiv.Perm (Fin (b + 1))} (hσ : PermRep (b + 1) ψl σ)
    (hchk : chkEq p d (b + 1) m E h ψl μl = true) :
    Pres (tensLin p d (b + 1) m E) (Matrix.toLin' (M[d, d] h)) σ (M[m, m] μl) := by
  intro Y hY
  have hL : lastL (b + 1) (Nat.succ_pos b) = Fin.last b := Fin.ext (by simp [lastL])
  rw [inAug_decomp (Nat.succ_pos b) hY, hL]
  change _ = tensLin p d (b + 1) m E (permTensL σ (M[m, m] μl) _)
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases hk : k = Fin.last b
  · simp [hk]
  · have hk' : (k : ℕ) < b := by
      have := k.2
      rcases Nat.lt_succ_iff_lt_or_eq.1 this with h | h
      · exact h
      · exact absurd (Fin.ext h) hk
    simp only [hk, ↓reduceIte]
    congr 1
    change (M[d, d] h) *ᵥ _ = tensLin p d (b + 1) m E (permTens σ (M[m, m] μl) _)
    rw [chkEq_spec hσ hchk k hk' r, permTens_tp_ed]

/-! ### The kernel and the image -/

/-- The coordinates of a tensor in the basis `(e_k - e_b) ⊗ f_r`, `k < b`. -/
def coordT {b m : ℕ} (Y : Tens p (b + 1) m) : Fin (b * m) → ZMod p :=
  fun t => Y (Fin.castSucc (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2

/-- The tensor with given coordinates. -/
def tensOf {b m : ℕ} (c : Fin (b * m) → ZMod p) : Tens p (b + 1) m :=
  ∑ k : Fin b, ∑ r : Fin m, c (finProdFinEquiv (k, r)) • tp (ed k.castSucc (Fin.last b)) (Pi.single r 1)

theorem inAug_tensOf {b m : ℕ} (c : Fin (b * m) → ZMod p) : InAug (tensOf c) := by
  intro r
  have h : ∀ (S : Finset (Fin b × Fin m)) (f : Fin b × Fin m → Tens p (b + 1) m),
      (∀ x ∈ S, InAug (f x)) → InAug (∑ x ∈ S, f x) := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simpa using inAug_zero
    | insert x S hx ih =>
      rw [Finset.sum_insert hx]
      exact inAug_add (hf x (Finset.mem_insert_self _ _))
        (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
  have := h Finset.univ (fun x => c (finProdFinEquiv (x.1, x.2)) •
    tp (ed x.1.castSucc (Fin.last b)) (Pi.single x.2 1))
    (fun x _ => inAug_smul _ (inAug_tp_ed _ _ _)) r
  rwa [Fintype.sum_prod_type] at this

theorem tensOf_coordT {b m : ℕ} {Y : Tens p (b + 1) m} (hY : InAug Y) : tensOf (coordT Y) = Y := by
  have hL : lastL (b + 1) (Nat.succ_pos b) = Fin.last b := Fin.ext (by simp [lastL])
  conv_rhs => rw [inAug_decomp (Nat.succ_pos b) hY, hL]
  rw [Fin.sum_univ_castSucc]
  have hz : ∑ r : Fin m, (if Fin.last b = Fin.last b then (0 : ZMod p) else Y (Fin.last b) r) •
      tp (ed (Fin.last b) (Fin.last b)) (Pi.single r (1 : ZMod p)) = 0 := by
    simp
  rw [hz, add_zero]
  simp only [tensOf, coordT, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
  simp only [Fin.castSucc_ne_last k, ↓reduceIte]

theorem kMat_dec {d b m : ℕ} (E : FMat) (i : Fin d) (k : Fin b) (r : Fin m) :
    (M[d, b * m] (kMat p d (b + 1) m E)) i (finProdFinEquiv (k, r)) =
      (M[d, (b + 1) * m] E) i (finProdFinEquiv (k.castSucc, r)) -
        (M[d, (b + 1) * m] E) i (finProdFinEquiv (Fin.last b, r)) := by
  have hmod : (r + m * k) % m = r := by
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt r.2
  simp only [decMat, kMat, decFp]
  rw [getD_map_range d _ _ i.2, Nat.add_sub_cancel,
    getD_map_range (b * m) _ _ (finProdFinEquiv (k, r)).2, List.headD_cons, fpe_val]
  show ((zsub p (FpLA.entry p E i (r + m * k))
    (FpLA.entry p E i ((r + m * k) % m + m * b)) : ℕ) : ZMod p) = _
  have := entry_fpe (p := p) (a := b + 1) E i k.castSucc r
  rw [Fin.val_castSucc] at this
  rw [zsub_cast, hmod, this, entry_fpe_last (p := p) (b := b) E i r]
  rfl

/-- `ε` on the tensor with coordinates `c` is `kMat c`. -/
theorem tensLin_tensOf {d b m : ℕ} (E : FMat) (c : Fin (b * m) → ZMod p) :
    tensLin p d (b + 1) m E (tensOf c) = (M[d, b * m] (kMat p d (b + 1) m E)) *ᵥ c := by
  funext i
  simp only [tensOf, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
  rw [tensLin_tp_ed, Finset.sum_eq_single r (fun s _ hs => by simp [hs]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  rw [mul_comm, kMat_dec]

/-- The linear conditions of `constPat`. -/
def cpatSub (b m : ℕ) : Submodule (ZMod p) (Fin (b * m) → ZMod p) where
  carrier := {x | (∀ (t r : ℕ) (ht : t < b * m) (hr : r < b * m), t % m = r →
      x ⟨t, ht⟩ = x ⟨r, hr⟩) ∧
    ∀ (r : ℕ) (hr : r < b * m), r < m → ((b + 1 : ℕ) : ZMod p) * x ⟨r, hr⟩ = 0}
  add_mem' := fun {x y} hx hy => ⟨fun t r ht hr h => by
      change x _ + y _ = x _ + y _; rw [hx.1 t r ht hr h, hy.1 t r ht hr h],
    fun r hr hrm => by change _ * (x _ + y _) = 0; rw [mul_add, hx.2 r hr hrm, hy.2 r hr hrm,
      add_zero]⟩
  zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun r hr _ => by simp⟩
  smul_mem' := fun c x hx => ⟨fun t r ht hr h => by
      change c • x _ = c • x _; rw [hx.1 t r ht hr h],
    fun r hr hrm => by simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_left_comm, hx.2 r hr hrm,
      mul_zero]⟩

theorem mem_cpatSub_of_constPat {b m : ℕ} {v : FVec} (h : constPat p (b + 1) m v = true) :
    (V[b * m] v) ∈ cpatSub (p := p) b m := by
  have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  simp only [constPat, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, hp,
    Nat.add_sub_cancel] at h
  refine ⟨fun t r ht hr htr => ?_, fun r hr hrm => ?_⟩
  · have := congrArg (fun x : ℕ => (x : ZMod p)) (h.1 t ht)
    simp only [ZMod.natCast_mod, htr] at this
    exact this
  · have := congrArg (fun x : ℕ => (x : ZMod p)) (h.2 r hrm)
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_zero] at this
    exact this

theorem const_of_cpat {b m : ℕ} {Y : Tens p (b + 1) m} (hY : InAug Y)
    (hc : coordT Y ∈ cpatSub (p := p) b m) : IsConstT Y := by
  -- the rows `k < b` agree with row `0`
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    intro r j j'
    have : j = j' := Fin.ext (by have := j.2; have := j'.2; omega)
    rw [this]
  have hrow : ∀ (k : Fin b) (r : Fin m), Y k.castSucc r = Y ⟨0, by omega⟩ r := by
    intro k r
    have h2 : ((finProdFinEquiv (k, r) : Fin (b * m)) : ℕ) % m = r := by
      rw [fpe_val, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt r.2
    have hr' : (r : ℕ) < b * m := r.2.trans_le (Nat.le_mul_of_pos_left m hb)
    have := hc.1 _ r (finProdFinEquiv (k, r)).2 hr' h2
    have h3 : (⟨(r : ℕ), hr'⟩ : Fin (b * m)) = finProdFinEquiv ((⟨0, hb⟩ : Fin b), r) :=
      Fin.ext (by rw [fpe_val]; simp)
    rw [h3] at this
    simp only [coordT, Fin.eta, Equiv.symm_apply_apply] at this
    exact this
  -- the last row
  have hlast : ∀ r : Fin m, Y (Fin.last b) r = Y ⟨0, by omega⟩ r := by
    intro r
    have hsum := hY r
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hcr := hc.2 r (r.2.trans_le (Nat.le_mul_of_pos_left m hb)) r.2
    have h3 : (⟨(r : ℕ), r.2.trans_le (Nat.le_mul_of_pos_left m hb)⟩ : Fin (b * m)) =
        finProdFinEquiv ((⟨0, hb⟩ : Fin b), r) := Fin.ext (by rw [fpe_val]; simp)
    rw [h3] at hcr
    simp only [coordT, Equiv.symm_apply_apply] at hcr
    change ((b + 1 : ℕ) : ZMod p) * Y (⟨0, by omega⟩ : Fin (b + 1)) r = 0 at hcr
    push_cast at hcr
    linear_combination hsum - hcr
  have hall : ∀ (j : Fin (b + 1)) (r : Fin m), Y j r = Y ⟨0, by omega⟩ r := by
    intro j r
    rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · exact hrow k r
    · exact hlast r
  intro r j j'
  rw [hall j r, hall j' r]

theorem kerConst_mp {d b m : ℕ} {E : FMat}
    (hker : (FpLA.kernel p d (b * m) (kMat p d (b + 1) m E)).all (constPat p (b + 1) m) = true)
    {Y : Tens p (b + 1) m} (hY : InAug Y) (h0 : tensLin p d (b + 1) m E Y = 0) : IsConstT Y := by
  refine const_of_cpat hY ?_
  have hmem : coordT Y ∈ LinearMap.ker (M[d, b * m] (kMat p d (b + 1) m E)).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, ← tensLin_tensOf, tensOf_coordT hY, h0]
  rw [← FpLA.kernel_span] at hmem
  refine Submodule.span_le.2 ?_ hmem
  rintro x ⟨v, hv, rfl⟩
  exact mem_cpatSub_of_constPat (List.all_eq_true.1 hker v hv)

theorem kerConst_mpr {d b m : ℕ} {E : FMat}
    (hcz : constZero p d (b + 1) m (kMat p d (b + 1) m E) = true)
    {Y : Tens p (b + 1) m} (hY : InAug Y) (hc : IsConstT Y) : tensLin p d (b + 1) m E Y = 0 := by
  set z : Fin m → ZMod p := Y 0 with hz
  have hYz : Y = tp (fun _ => 1) z := by
    funext j r; simp [tp, hz, hc r j 0]
  have haz : ∀ r, ((b + 1 : ℕ) : ZMod p) * z r = 0 := by
    intro r
    have := hY r
    simp only [hYz, tp, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    exact this
  by_cases hpa : (b + 1) % p = 0
  · -- `ε (1 ⊗ f_r) = 0` for every `r`
    have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
    simp only [constZero, hpa, beq_self_eq_true, Bool.not_true, Bool.false_or, List.all_eq_true,
      List.mem_range, beq_iff_eq, Nat.add_sub_cancel] at hcz
    have hone : ∀ r : Fin m, tensLin p d (b + 1) m E (tp (fun _ => 1) (Pi.single r 1)) = 0 := by
      intro r
      have hin : InAug (tp (fun _ : Fin (b + 1) => (1 : ZMod p)) (Pi.single r 1)) := by
        intro s
        simp only [tp, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : ((b + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2
          (Nat.dvd_of_mod_eq_zero hpa)
        rw [this, zero_mul]
      rw [← tensOf_coordT hin, tensLin_tensOf]
      funext i
      have := congrArg (fun x : ℕ => (x : ZMod p)) (hcz r r.2 i i.2)
      rw [dotRow_cast] at this
      simp only [Nat.cast_zero] at this
      rw [Pi.zero_apply, ← this]
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      simp only [indV, velt, coordT, tp, one_mul]
      rw [getD_map_range _ _ _ t.2, List.headD_cons]
      simp only [ind, Pi.single_apply]
      have ht : ((t : ℕ) % m = r) ↔ (finProdFinEquiv.symm t).2 = r := by
        rw [Fin.ext_iff]
        have := fpe_val (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
        rw [Equiv.apply_symm_apply] at this
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (finProdFinEquiv.symm t).2.2]
      have hmn : t.modNat = (finProdFinEquiv.symm t).2 := rfl
      by_cases h' : (t : ℕ) % m = r
      · have h2 := ht.1 h'
        rw [← hmn] at h2
        simp [h', h2]
      · have h2 : ¬ t.modNat = r := fun h'' => h' (ht.2 (by rw [← hmn]; exact h''))
        simp [h', h2]
    have hdec : tp (fun _ : Fin (b + 1) => (1 : ZMod p)) z =
        ∑ r : Fin m, z r • tp (fun _ => 1) (Pi.single r 1) := by
      funext j s; simp [tp, Finset.sum_apply, Pi.single_apply]
    rw [hYz, hdec, map_sum]
    simp [map_smul, hone]
  · -- no constant tensor in `P_aug ⊗ M` but zero
    have hne : ((b + 1 : ℕ) : ZMod p) ≠ 0 := fun h0 =>
      hpa (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 h0))
    have hz0 : z = 0 := funext fun r => (mul_eq_zero.1 (haz r)).resolve_left hne
    rw [hYz, hz0, tp_zero_right, map_zero]

/-- **The kernel tests** give `KerConst`. -/
theorem kerConst_of_tests {d b m : ℕ} {E : FMat}
    (hker : (FpLA.kernel p d (b * m) (kMat p d (b + 1) m E)).all (constPat p (b + 1) m) = true)
    (hcz : constZero p d (b + 1) m (kMat p d (b + 1) m E) = true) :
    KerConst (tensLin p d (b + 1) m E) :=
  fun _ hY => ⟨kerConst_mp hker hY, kerConst_mpr hcz hY⟩

/-- **The rank test** gives that `ε` maps `P_aug ⊗ M` onto `F_p^d`. -/
theorem onto_of_rank {d b m : ℕ} {E : FMat}
    (hr : FpLA.rank p d (b * m) (kMat p d (b + 1) m E) = d) (u : Fin d → ZMod p) :
    ∃ Y, InAug Y ∧ tensLin p d (b + 1) m E Y = u := by
  rw [FpLA.rank_eq, Matrix.rank] at hr
  have hsurj : Function.Surjective (M[d, b * m] (kMat p d (b + 1) m E)).mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hr
  obtain ⟨c, hc⟩ := hsurj u
  exact ⟨tensOf c, inAug_tensOf c, by rw [tensLin_tensOf]; exact hc⟩

end GroupIso.W4AltDom
