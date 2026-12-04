import GroupIso.MatrixGroup.AltReal.Decode
import GroupIso.MatrixGroup.Alg.OrbitSpec

/-!
# `app:matrix-alternating-realization`: the tests pass on a presentation

`app:matrix-alternating-realization` ("The genuine coordinate-difference orbit passes all these tests") and
`app:matrix-alternating-realization`. Conversely to `GroupIso.MatrixGroup.AltReal.Decode`: if `ε = tensLin p d a m E`
(`a = b + 1`) maps `P_aug ⊗ M` onto `F_p^d` with kernel the constant tensors, then

* `rank_kMat`: the rank test passes;
* `kernel_constPat`: the kernel test passes;
* `constZero_of_kerConst`: the test that `ε` kills the constant tensors passes;
* `dim_of_kerConst`: `3 a m ≤ 4 d` for `a ≥ 8` (`app:matrix-alternating-realization`);
* `chkEq_of_pres`: `chkEq` passes on a presentation `h ε = ε (perm(ψ) ⊗ μ)`;
* `isPerm_of_permRep`: `isPerm` passes on a permutation.
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup GroupIso.GroupIsoSec.ModAlg Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n ", " m "] " A => decMat (decFp p) n m A

theorem maxp_eq : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le

/-! ### The tensor with given coordinates -/

theorem tensOf_castSucc {b m : ℕ} (c : Fin (b * m) → ZMod p) (k : Fin b) (r : Fin m) :
    tensOf c k.castSucc r = c (finProdFinEquiv (k, r)) := by
  simp only [tensOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tp, ed_apply,
    Pi.single_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single r]
    · simp [Fin.castSucc_ne_last]
    · intro s _ hs; simp [Ne.symm hs]
    · simp
  · intro k' _ hk'
    have : k.castSucc ≠ k'.castSucc := fun h => hk' (Fin.castSucc_injective _ h).symm
    simp [this, Fin.castSucc_ne_last]
  · simp

theorem tensOf_last {b m : ℕ} (c : Fin (b * m) → ZMod p) (r : Fin m) :
    tensOf c (Fin.last b) r = -∑ k : Fin b, c (finProdFinEquiv (k, r)) := by
  simp only [tensOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tp, ed_apply,
    Pi.single_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single r]
  · simp [(Fin.castSucc_ne_last k).symm]
  · intro s _ hs; simp [Ne.symm hs]
  · simp

theorem coordT_tensOf {b m : ℕ} (c : Fin (b * m) → ZMod p) : coordT (tensOf c) = c := by
  funext t
  simp only [coordT]
  rw [tensOf_castSucc, Prod.mk.eta, Equiv.apply_symm_apply]

/-! ### The kernel test -/

/-- A constant tensor `tensOf c` has coordinates passing `constPat`. -/
theorem constPat_of_const {b m : ℕ} (hb : 0 < b) {v : FVec}
    (hc : IsConstT (tensOf (V[b * m] v))) : constPat p (b + 1) m v = true := by
  set c := (V[b * m] v) with hcdef
  have hrow : ∀ (k : Fin b) (r : Fin m),
      c (finProdFinEquiv (k, r)) = c (finProdFinEquiv ((⟨0, hb⟩ : Fin b), r)) := by
    intro k r
    rw [← tensOf_castSucc c k r, ← tensOf_castSucc c ⟨0, hb⟩ r]
    exact hc r _ _
  have hfpe0 : ∀ r : Fin m, ((finProdFinEquiv ((⟨0, hb⟩ : Fin b), r) : Fin (b * m)) : ℕ) = r :=
    fun r => by rw [fpe_val]; simp
  simp only [constPat, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, maxp_eq,
    Nat.add_sub_cancel]
  refine ⟨fun t ht => ?_, fun r hr => ?_⟩
  · -- the coordinate `t = r + m k` agrees with the coordinate `r`
    have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; simp at ht
    set k : Fin b := ⟨t / m, (Nat.div_lt_iff_lt_mul hm).2 ht⟩
    set r : Fin m := ⟨t % m, Nat.mod_lt _ hm⟩
    have ht' : ((finProdFinEquiv (k, r) : Fin (b * m)) : ℕ) = t := by
      rw [fpe_val]; simp only [k, r]; exact Nat.mod_add_div t m
    have h1 := hrow k r
    have e1 : c (finProdFinEquiv (k, r)) = (velt v t : ZMod p) := by
      rw [hcdef]; simp only [decVec, decFp]; rw [ht']; rfl
    have e2 : c (finProdFinEquiv ((⟨0, hb⟩ : Fin b), r)) = (velt v (t % m) : ZMod p) := by
      rw [hcdef]; simp only [decVec, decFp]; rw [hfpe0]; rfl
    rw [e1, e2] at h1
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  · -- `a c_r = 0`
    set rr : Fin m := ⟨r, hr⟩
    have hl := tensOf_last c rr
    rw [hc rr (Fin.last b) (Fin.castSucc ⟨0, hb⟩), tensOf_castSucc] at hl
    simp only [hrow _ rr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hl
    have e2 : c (finProdFinEquiv ((⟨0, hb⟩ : Fin b), rr)) = (velt v r : ZMod p) := by
      rw [hcdef]; simp only [decVec, decFp]; rw [hfpe0]; rfl
    rw [e2] at hl
    have : (((b + 1) * velt v r : ℕ) : ZMod p) = 0 := by
      push_cast; linear_combination hl
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 this)

theorem mem_ker_of_mem_kernel {n k : ℕ} {A : FMat} {v : FVec} (hv : v ∈ FpLA.kernel p n k A) :
    (M[n, k] A) *ᵥ (V[k] v) = 0 := by
  have : (V[k] v) ∈ spanVecs (decFp p) k (FpLA.kernel p n k A) :=
    Submodule.subset_span ⟨v, hv, rfl⟩
  rw [FpLA.kernel_span] at this
  exact this

/-- **The kernel test passes** when the kernel of `ε` on `P_aug ⊗ M` is the constant tensors. -/
theorem kernel_constPat {d b m : ℕ} (hb : 0 < b) {E : FMat}
    (hε : KerConst (tensLin p d (b + 1) m E)) :
    (FpLA.kernel p d (b * m) (kMat p d (b + 1) m E)).all (constPat p (b + 1) m) = true := by
  refine List.all_eq_true.2 fun v hv => constPat_of_const hb ?_
  refine (hε _ (inAug_tensOf _)).1 ?_
  rw [tensLin_tensOf]
  exact mem_ker_of_mem_kernel hv

/-! ### The rank test and the dimension bound -/

/-- **The rank test passes** when `ε` maps `P_aug ⊗ M` onto `F_p^d`. -/
theorem rank_kMat {d b m : ℕ} {E : FMat}
    (honto : ∀ u : Fin d → ZMod p, ∃ Y, InAug Y ∧ tensLin p d (b + 1) m E Y = u) :
    FpLA.rank p d (b * m) (kMat p d (b + 1) m E) = d := by
  rw [FpLA.rank_eq, Matrix.rank]
  have hsurj : Function.Surjective (M[d, b * m] (kMat p d (b + 1) m E)).mulVecLin := by
    intro u
    obtain ⟨Y, hY, he⟩ := honto u
    refine ⟨coordT Y, ?_⟩
    rw [mulVecLin_apply, ← tensLin_tensOf, tensOf_coordT hY, he]
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun]

/-- **The dimension bound** `3 a m ≤ 4 d` (`app:matrix-alternating-realization`): `ε` maps the `(a-1) m`-dimensional
`P_aug ⊗ M` onto `F_p^d` with a kernel of dimension at most `m`, so `(a - 2) m ≤ d`. -/
theorem dim_of_kerConst {d b m : ℕ} (hb : 7 ≤ b) {E : FMat}
    (hε : KerConst (tensLin p d (b + 1) m E))
    (honto : ∀ u : Fin d → ZMod p, ∃ Y, InAug Y ∧ tensLin p d (b + 1) m E Y = u) :
    3 * ((b + 1) * m) ≤ 4 * d := by
  set A := (M[d, b * m] (kMat p d (b + 1) m E)).mulVecLin with hA
  have hrn := LinearMap.finrank_range_add_finrank_ker A
  have hr : Module.finrank (ZMod p) (LinearMap.range A) = d := by
    have := rank_kMat (p := p) honto
    rw [FpLA.rank_eq, Matrix.rank] at this
    exact this
  -- the kernel embeds in `F_p^m`
  have hk : Module.finrank (ZMod p) (LinearMap.ker A) ≤ m := by
    set f : LinearMap.ker A →ₗ[ZMod p] (Fin m → ZMod p) :=
      (LinearMap.pi fun r : Fin m =>
        LinearMap.proj (R := ZMod p) (φ := fun _ : Fin (b * m) => ZMod p)
          (finProdFinEquiv ((⟨0, by omega⟩ : Fin b), r))) ∘ₗ (LinearMap.ker A).subtype
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hx0 : ∀ r : Fin m, (x : Fin (b * m) → ZMod p)
          (finProdFinEquiv ((⟨0, by omega⟩ : Fin b), r)) = 0 :=
        fun r => congrFun hx r
      have hker : A x = 0 := x.2
      have hc : IsConstT (tensOf (x : Fin (b * m) → ZMod p)) := by
        refine (hε _ (inAug_tensOf _)).1 ?_
        rw [tensLin_tensOf]; exact hker
      have h0 : tensOf (x : Fin (b * m) → ZMod p) = 0 :=
        eq_zero_of_const hc (l := Fin.castSucc ⟨0, by omega⟩) fun r => by
          rw [tensOf_castSucc, hx0]
      apply Subtype.ext
      rw [← coordT_tensOf (x : Fin (b * m) → ZMod p), h0]
      funext t; rfl
    have := LinearMap.finrank_le_finrank_of_injective hf
    rwa [Module.finrank_fin_fun] at this
  rw [Module.finrank_fin_fun] at hrn
  have h1 : b * m ≤ d + m := by omega
  have h2 : (b - 1) * m ≤ d := by
    have : (b - 1) * m + m = b * m := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have h3 : 3 * (b + 1) ≤ 4 * (b - 1) := by omega
  calc 3 * ((b + 1) * m) = (3 * (b + 1)) * m := by ring
    _ ≤ (4 * (b - 1)) * m := Nat.mul_le_mul_right m h3
    _ = 4 * ((b - 1) * m) := by ring
    _ ≤ 4 * d := Nat.mul_le_mul_left 4 h2

/-! ### The test that `ε` kills the constant tensors -/

theorem decVec_indV {b m : ℕ} (r : ℕ) :
    (V[b * m] (indV m (b * m) r)) =
      fun t : Fin (b * m) => if (t : ℕ) % m = r then (1 : ZMod p) else 0 := by
  funext t
  simp only [decVec, decFp, indV]
  rw [getD_map_range _ _ _ t.2, List.headD_cons]
  by_cases h : (t : ℕ) % m = r <;> simp [ind, h]

/-- **The constant-tensor test passes** when the kernel of `ε` on `P_aug ⊗ M` is the constant
tensors. -/
theorem constZero_of_kerConst {d b m : ℕ} {E : FMat}
    (hε : KerConst (tensLin p d (b + 1) m E)) :
    constZero p d (b + 1) m (kMat p d (b + 1) m E) = true := by
  unfold constZero
  by_cases hpa : (b + 1) % p = 0
  · have hpa' : ((b + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero hpa)
    simp only [hpa, beq_self_eq_true, Bool.not_true, Bool.false_or, List.all_eq_true,
      List.mem_range, beq_iff_eq, Nat.add_sub_cancel]
    intro r hr i hi
    set c : Fin (b * m) → ZMod p := V[b * m] (indV m (b * m) r) with hc
    -- `tensOf c = 1 ⊗ f_r` is constant
    have hval : ∀ (k : Fin b) (s : Fin m), c (finProdFinEquiv (k, s)) =
        if (s : ℕ) = r then 1 else 0 := by
      intro k s
      rw [hc, decVec_indV]
      simp only
      rw [fpe_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
    have hconst : IsConstT (tensOf c) := by
      have hall : ∀ (j : Fin (b + 1)) (s : Fin m), tensOf c j s = if (s : ℕ) = r then 1 else 0 := by
        intro j s
        rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
        · rw [tensOf_castSucc, hval]
        · rw [tensOf_last]
          simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hb1 : (b : ZMod p) = -1 := by
            push_cast at hpa'; linear_combination hpa'
          split_ifs <;> simp [hb1]
      intro s j j'
      rw [hall, hall]
    have h0 := (hε _ (inAug_tensOf c)).2 hconst
    rw [tensLin_tensOf] at h0
    have hcast : ((dotRow p (kMat p d (b + 1) m E) i (indV m (b * m) r) (b * m) : ℕ) : ZMod p) =
        ((M[d, b * m] (kMat p d (b + 1) m E)) *ᵥ c) ⟨i, hi⟩ := by
      rw [dotRow_cast]; rfl
    rw [h0, Pi.zero_apply] at hcast
    have hlt := Alg.dotRow_lt (p := p) (kMat p d (b + 1) m E) i (indV m (b * m) r) (b * m)
    have := (ZMod.natCast_eq_zero_iff _ _).1 hcast
    exact Nat.eq_zero_of_dvd_of_lt this hlt
  · simp [hpa]

/-! ### `chkEq` and `isPerm` -/

theorem vecEq_of_dec {n : ℕ} {v w : FVec} (h : (V[n] v) = (V[n] w)) : vecEq p n v w = true := by
  simp only [vecEq, List.all_eq_true, List.mem_range, beq_iff_eq, maxp_eq]
  intro i hi
  have := congrFun h ⟨i, hi⟩
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this

/-- **`chkEq` passes on a presentation** `h ε = ε (perm(ψ) ⊗ μ)`. -/
theorem chkEq_of_pres {d b m : ℕ} {E h : FMat} {ψl : List ℕ} {μl : FMat}
    {σ : Equiv.Perm (Fin (b + 1))} (hσ : PermRep (b + 1) ψl σ)
    (hpres : ∀ (k : Fin (b + 1)), (k : ℕ) < b → ∀ r : Fin m,
      (M[d, d] h) *ᵥ tensLin p d (b + 1) m E (tp (ed k (Fin.last b)) (Pi.single r 1)) =
        tensLin p d (b + 1) m E (tp (ed (σ k) (σ (Fin.last b))) ((M[m, m] μl) *ᵥ Pi.single r 1))) :
    chkEq p d (b + 1) m E h ψl μl = true := by
  simp only [chkEq, List.all_eq_true, List.mem_range, Nat.add_sub_cancel]
  intro k hk r hr
  apply vecEq_of_dec
  have h1 := kCol_dec (p := p) (d := d) E (⟨k, by omega⟩ : Fin (b + 1)) ⟨r, hr⟩
  have h2 := rhsVec_dec (p := p) (d := d) E hσ μl (⟨k, by omega⟩ : Fin (b + 1)) ⟨r, hr⟩
  simp only at h1 h2
  rw [mulVecF_dec, h1, h2]
  exact hpres ⟨k, by omega⟩ hk ⟨r, hr⟩

/-- `chkEq` passes on a presentation in the sense of `Pres`. -/
theorem chkEq_of_Pres {d b m : ℕ} {E h : FMat} {ψl : List ℕ} {μl : FMat}
    {σ : Equiv.Perm (Fin (b + 1))} (hσ : PermRep (b + 1) ψl σ)
    (hP : Pres (tensLin p d (b + 1) m E) (Matrix.toLin' (M[d, d] h)) σ (M[m, m] μl)) :
    chkEq p d (b + 1) m E h ψl μl = true :=
  chkEq_of_pres hσ fun k _ r => by
    have := hP _ (inAug_tp_ed k (Fin.last b) (Pi.single r 1))
    rw [permTens_tp_ed] at this
    exact this

omit [Fact p.Prime] in
/-- **`isPerm` passes on a permutation.** -/
theorem isPerm_of_permRep {a : ℕ} {l : List ℕ} {σ : Equiv.Perm (Fin a)} (h : PermRep a l σ) :
    isPerm a l = true := by
  obtain ⟨hlen, hval⟩ := h
  simp only [isPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hlen, fun x hx => ?_⟩, fun i hi j hj => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have := hval ⟨i, by omega⟩
    rw [List.getD_eq_getElem _ _ hi] at this
    rw [this]; exact (σ _).2
  · by_cases hij : i = j
    · exact Or.inl hij
    · right
      rw [beq_eq_false_iff_ne, hval ⟨i, hi⟩, hval ⟨j, hj⟩]
      intro e
      exact hij (congrArg Fin.val (σ.injective (Fin.ext e)))

end GroupIso.W4AltDom
