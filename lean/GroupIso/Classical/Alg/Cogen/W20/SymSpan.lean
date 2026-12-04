import GroupIso.Classical.Alg.Cogen.W20.SymAct

/-!
# Numerator and denominator of the symmetric-square model

A helper for `W19CogenTy.twoTargetFacts_symOut` (`family:representation-reduction`), namespace
`GroupIso.W20CogenSpO`. For a summand `S` with `a = b = n` over a valid presented field, in the
flattened coordinates `v ↦ S.unflat v 0`:

* `mem_symNum_iff`: the span of `symNum` is the set of vectors whose second copy vanishes;
* `mem_symDen_iff`: the span of `symDen` is the set of vectors whose second copy vanishes and whose
  first copy is alternating (`A = im(1 + τ)`).
-/

namespace GroupIso.W20CogenSpO

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg

theorem decVec_unitVec {p N k : ℕ} (hk : k < N) :
    decVec (decFp p) N (unitVec N k) = Pi.single (⟨k, hk⟩ : Fin N) 1 := by
  funext i
  simp only [decVec, unitVec]
  rw [GroupIso.FqLA.getD_map_range _ _ _ i.2]
  by_cases h : (i : ℕ) = k
  · have hi : i = ⟨k, hk⟩ := Fin.ext h
    subst hi; simp [decFp]
  · rw [ite_eq_right h, Pi.single_apply, ite_eq_right (fun h' => h (congrArg Fin.val h'))]; simp [decFp]

theorem inner_lt {n f x y t : ℕ} (hx : x < n) (hy : y < n) (ht : t < f) :
    (x * n + y) * f + t < n * n * f := by
  have h1 : x * n + y < n * n := by nlinarith
  calc (x * n + y) * f + t < (x * n + y) * f + f := by omega
    _ = (x * n + y + 1) * f := by ring
    _ ≤ n * n * f := Nat.mul_le_mul_right _ h1

theorem symSwap_fidx {n f x y t : ℕ} (hx : x < n) (hy : y < n) (ht : t < f) :
    symSwap n f (fidx n f 0 x y t) = fidx n f 0 y x t := by
  have h := inner_div hx hy ht
  have e : fidx n f 0 x y t = (x * n + y) * f + t := by simp [fidx]
  rw [e, symSwap, h.1, h.2.1, h.2.2]
  simp [fidx]

theorem decVec_symDen {p n f k : ℕ} (hk : k < 2 * (n * n * f)) (hk' : symSwap n f k < 2 * (n * n * f)) :
    decVec (decFp p) (2 * (n * n * f)) ((List.range (2 * (n * n * f))).map fun i =>
      [symDenEntry n f k i]) =
      Pi.single (⟨k, hk⟩ : Fin (2 * (n * n * f))) 1 + Pi.single ⟨symSwap n f k, hk'⟩ 1 := by
  funext i
  simp only [decVec, Pi.add_apply]
  rw [GroupIso.FqLA.getD_map_range _ _ _ i.2]
  simp only [decFp, List.headD_cons, symDenEntry, Nat.cast_add, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> simp

variable (S : SumPres) [Fact S.field.p.Prime]

local notation "θS" => AdjoinRoot.root (FieldPres.toPoly S.field)

/-- `S.unflat · 0` as a linear map over `F_p`. -/
noncomputable def unflatLin (N : ℕ) : (Fin N → ZMod S.field.p) →ₗ[ZMod S.field.p] S.Amb :=
  (unflatHom S N).toZModLinearMap S.field.p

/-- The coefficient of an entry of the second copy vanishes when the entry does. -/
theorem coef_eq_zero_of_snd (hF : S.field.Valid) (n : ℕ) (ha : S.a = n) (hb : S.b = n)
    (v : Fin (2 * (n * n * S.field.deg)) → ZMod S.field.p) (h : (S.unflat v 0).2 = 0) {x y t : ℕ}
    (hx : x < n) (hy : y < n) (ht : t < S.field.deg) :
    v ⟨fidx n S.field.deg 1 x y t, fidx_lt (by norm_num) hx hy ht⟩ = 0 := by
  have hli := (FqLA.powBasis hF).linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have h0 := congrFun (congrFun h ⟨x, ha ▸ hx⟩) ⟨y, hb ▸ hy⟩
  rw [unflat_snd] at h0
  have e2 : (S.a + x) * S.b = (n + x) * n := by rw [ha, hb]
  simp only [e2, Matrix.zero_apply] at h0
  have := hli (fun t : Fin S.field.deg => vget v (((n + x) * n + y) * S.field.deg + t)) (by
    rw [← h0]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [FqLA.powBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]) ⟨t, ht⟩
  rw [vget_lt (by simpa [fidx] using fidx_lt (c := 1) (by norm_num) hx hy ht)] at this
  simpa [fidx] using this

/-- **The span of `symNum`**: the vectors whose second copy vanishes. -/
theorem mem_symNum_iff (hF : S.field.Valid) (n : ℕ) (ha : S.a = n) (hb : S.b = n)
    (v : Fin (2 * (n * n * S.field.deg)) → ZMod S.field.p) :
    v ∈ spanVecs (decFp S.field.p) (2 * (n * n * S.field.deg)) (symNum n S.field.deg) ↔
      (S.unflat v 0).2 = 0 := by
  have hgen : ∀ k (hk : k < n * n * S.field.deg),
      decVec (decFp S.field.p) (2 * (n * n * S.field.deg)) (unitVec (2 * (n * n * S.field.deg)) k) =
        Pi.single (⟨k, by omega⟩ : Fin (2 * (n * n * S.field.deg))) 1 :=
    fun k hk => decVec_unitVec _
  constructor
  · intro hv
    let W : Submodule (ZMod S.field.p) (Fin (2 * (n * n * S.field.deg)) → ZMod S.field.p) :=
      LinearMap.ker ((LinearMap.snd (ZMod S.field.p) S.Mat S.Mat).comp
        (unflatLin S (2 * (n * n * S.field.deg))))
    have hle : spanVecs (decFp S.field.p) (2 * (n * n * S.field.deg))
        (symNum n S.field.deg) ≤ W := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
      rw [List.mem_range] at hk
      rw [hgen k hk]
      obtain ⟨c, x, y, t, hc, hx, hy, ht, hkf⟩ := exists_fidx (n := n) (f := S.field.deg)
        (show k < 2 * (n * n * S.field.deg) by omega)
      have hc0 : c = 0 := by
        have := (fidx_div (c := c) hx hy ht).1
        rw [← hkf, Nat.div_eq_of_lt hk] at this
        exact this.symm
      subst hkf hc0
      show (S.unflat _ 0).2 = 0
      ext x' y'
      rw [unflat_single_snd S n ha hb (by norm_num) hx hy ht]
      simp
    exact hle hv
  · intro hv
    rw [pi_eq_sum_univ v]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : (k : ℕ) < n * n * S.field.deg
    · refine Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨unitVec (2 * (n * n * S.field.deg)) k, ?_, ?_⟩)
      · exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
      · rw [hgen k hk]
        funext i
        simp [Pi.single_apply, eq_comm]
    · obtain ⟨c, x, y, t, hc, hx, hy, ht, hkf⟩ := exists_fidx k.2
      have hc1 : c = 1 := by
        rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
        · exfalso
          apply hk
          rw [hkf, show fidx n S.field.deg 0 x y t = (x * n + y) * S.field.deg + t by simp [fidx]]
          exact inner_lt hx hy ht
        · rfl
      subst hc1
      have hk' : k = ⟨fidx n S.field.deg 1 x y t, fidx_lt (by norm_num) hx hy ht⟩ := Fin.ext hkf
      rw [hk', coef_eq_zero_of_snd S hF n ha hb v hv hx hy ht, zero_smul]
      exact Submodule.zero_mem _

section Den

variable {F : FieldPres} [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] (a : ℕ) (E : FMat)

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

/-- The image of a unit vector of the first copy. -/
theorem unflat_single0 (n : ℕ) (x y : Fin n) (t : Fin F.deg) (z : ZMod F.p) :
    (symSum F.p a F.poly n E).unflat (Pi.single (⟨fidx n F.deg 0 x y t,
      fidx_lt (by norm_num) x.2 y.2 t.2⟩ : Fin (2 * (n * n * F.deg))) z) 0 =
      (Matrix.single x y ((z : F.K) * θ ^ (t : ℕ)), 0) := by
  refine Prod.ext (Matrix.ext fun x' y' => ?_) (Matrix.ext fun x' y' => ?_)
  · show _ = (Matrix.single x y ((z : F.K) * θ ^ (t : ℕ)) : Matrix (Fin n) (Fin n) F.K) x' y'
    rw [unflat_single_fst (symSum F.p a F.poly n E) n rfl rfl (by norm_num) x.2 y.2 t.2 z x' y',
      Matrix.single_apply]
    simp only [true_and, Fin.ext_iff]
    by_cases h : (x' : ℕ) = x ∧ (y' : ℕ) = y
    · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
  · show _ = (0 : Matrix (Fin n) (Fin n) F.K) x' y'
    rw [unflat_single_snd (symSum F.p a F.poly n E) n rfl rfl (by norm_num) x.2 y.2 t.2 z x' y']
    simp

omit [Fact (Irreducible F.toPoly)] in
theorem unflat_smul (n : ℕ) (c : ZMod F.p) (v : Fin (2 * (n * n * F.deg)) → ZMod F.p) :
    (symSum F.p a F.poly n E).unflat (c • v) 0 = c • (symSum F.p a F.poly n E).unflat v 0 :=
  (unflatLin (symSum F.p a F.poly n E) (2 * (n * n * F.deg))).map_smul c v

/-- **The span of `symDen`**: the vectors whose second copy vanishes and whose first copy is
alternating. -/
theorem mem_symDen_iff (hF : F.Valid) (n : ℕ) (v : Fin (2 * (n * n * F.deg)) → ZMod F.p) :
    v ∈ spanVecs (decFp F.p) (2 * (n * n * F.deg)) (symDen n F.deg) ↔
      ((symSum F.p a F.poly n E).unflat v 0).1 ∈ (altSub : Submodule F.K (Matrix (Fin n) (Fin n) F.K)) ∧
        ((symSum F.p a F.poly n E).unflat v 0).2 = 0 := by
  -- the generators
  have hgen : ∀ (x y : Fin n) (t : Fin F.deg),
      (symSum F.p a F.poly n E).unflat ((Pi.single (⟨fidx n F.deg 0 x y t,
        fidx_lt (by norm_num) x.2 y.2 t.2⟩ : Fin (2 * (n * n * F.deg))) (1 : ZMod F.p) +
        Pi.single (⟨fidx n F.deg 0 y x t, fidx_lt (by norm_num) y.2 x.2 t.2⟩ :
          Fin (2 * (n * n * F.deg))) (1 : ZMod F.p) : Fin (2 * (n * n * F.deg)) → ZMod F.p)) 0 =
        (sqX (Matrix.single x y (θ ^ (t : ℕ))), 0) := by
    intro x y t
    rw [unflat_add, unflat_single0, unflat_single0]
    refine Prod.ext ?_ (by simp)
    simp only [Prod.fst_add, map_one, one_mul]
    change _ = Matrix.single x y (θ ^ (t : ℕ)) + (Matrix.single x y (θ ^ (t : ℕ)))ᵀ
    rw [Matrix.transpose_single]
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, rfl⟩ := hw
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
      rw [List.mem_range] at hk
      obtain ⟨c, x, y, t, hc, hx, hy, ht, hkf⟩ := exists_fidx (n := n) (f := F.deg)
        (show k < 2 * (n * n * F.deg) by omega)
      have hc0 : c = 0 := by
        rcases (by omega : c = 0 ∨ c = 1) with h | h
        · exact h
        · exfalso
          have := (fidx_div (c := c) hx hy ht).1
          rw [← hkf, Nat.div_eq_of_lt hk] at this
          omega
      subst hc0 hkf
      have hsw := symSwap_fidx (n := n) hx hy ht
      rw [decVec_symDen (fidx_lt (by norm_num) hx hy ht) (hsw ▸ fidx_lt (by norm_num) hy hx ht)]
      have e := hgen ⟨x, hx⟩ ⟨y, hy⟩ ⟨t, ht⟩
      simp only at e
      rw [show (⟨symSwap n F.deg (fidx n F.deg 0 x y t), _⟩ : Fin (2 * (n * n * F.deg))) =
        ⟨fidx n F.deg 0 y x t, fidx_lt (by norm_num) hy hx ht⟩ from Fin.ext hsw, e]
      exact ⟨LinearMap.mem_range_self _ _, rfl⟩
    | zero => rw [unflat_zero']; exact ⟨zero_mem _, rfl⟩
    | add v w _ _ hv hw =>
      rw [unflat_add]
      exact ⟨add_mem hv.1 hw.1, by rw [Prod.snd_add, hv.2, hw.2, add_zero]⟩
    | smul c v _ hv =>
      rw [unflat_smul]
      refine ⟨Submodule.smul_of_tower_mem _ c hv.1, ?_⟩
      rw [Prod.smul_snd, hv.2, smul_zero]
  · rintro ⟨⟨Z, hZ⟩, h2⟩
    have hco : ∀ z : F.K, ∑ t : Fin F.deg, ((FqLA.coord hF z t : ZMod F.p) : F.K) * θ ^ (t : ℕ) = z := by
      intro z
      conv_rhs => rw [← (FqLA.powBasis hF).sum_equivFun z]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [FqLA.powBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
      rfl
    set w : Fin (2 * (n * n * F.deg)) → ZMod F.p := ∑ x : Fin n, ∑ y : Fin n, ∑ t : Fin F.deg,
      FqLA.coord hF (Z x y) t • ((Pi.single (⟨fidx n F.deg 0 x y t,
        fidx_lt (by norm_num) x.2 y.2 t.2⟩ : Fin (2 * (n * n * F.deg))) (1 : ZMod F.p) +
        Pi.single (⟨fidx n F.deg 0 y x t, fidx_lt (by norm_num) y.2 x.2 t.2⟩ :
          Fin (2 * (n * n * F.deg))) (1 : ZMod F.p) : Fin (2 * (n * n * F.deg)) → ZMod F.p)) with hw
    have hwmem : w ∈ spanVecs (decFp F.p) (2 * (n * n * F.deg)) (symDen n F.deg) := by
      refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
        Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hk := inner_lt x.2 y.2 t.2
      have hsw := symSwap_fidx (n := n) x.2 y.2 t.2
      refine ⟨_, List.mem_map.2 ⟨fidx n F.deg 0 x y t, List.mem_range.2 (by simpa [fidx] using hk),
        rfl⟩, ?_⟩
      rw [decVec_symDen (fidx_lt (by norm_num) x.2 y.2 t.2)
        (hsw ▸ fidx_lt (by norm_num) y.2 x.2 t.2)]
      congr 2
      exact Fin.ext hsw
    have hUw : (symSum F.p a F.poly n E).unflat w 0 = (sqX Z, 0) := by
      have hlin : ∀ u : Fin (2 * (n * n * F.deg)) → ZMod F.p,
          (symSum F.p a F.poly n E).unflat u 0 =
            unflatLin (symSum F.p a F.poly n E) (2 * (n * n * F.deg)) u := fun u => rfl
      rw [hlin, hw]
      simp only [map_sum, map_smul]
      simp only [← hlin, hgen]
      refine Prod.ext ?_ (by simp [Prod.snd_sum])
      simp only [Prod.fst_sum, Prod.smul_fst]
      have hsq : ∀ (x y : Fin n) (t : Fin F.deg), FqLA.coord hF (Z x y) t •
          sqX (Matrix.single x y (θ ^ (t : ℕ))) =
          sqX (Matrix.single x y (((FqLA.coord hF (Z x y) t : ZMod F.p) : F.K) * θ ^ (t : ℕ))) := by
        intro x y t
        rw [← LinearMap.map_smul_of_tower, Matrix.smul_single, Algebra.smul_def,
          AdjoinRoot.algebraMap_eq]
      simp only [hsq, ← map_sum]
      congr 1
      conv_rhs => rw [Matrix.matrix_eq_sum_single Z]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      conv_rhs => rw [← hco (Z x y)]
      exact (map_sum (Matrix.singleAddMonoidHom (α := F.K) x y) _ _).symm
    have hvw : v = w := by
      refine unflat_injective (symSum F.p a F.poly n E) hF n rfl rfl ?_
      simp only
      rw [hUw, hZ, ← h2]
    rw [hvw]
    exact hwmem

end Den

end GroupIso.W20CogenSpO
