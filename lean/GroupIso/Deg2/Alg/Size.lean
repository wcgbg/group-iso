import GroupIso.Deg2.Alg.Steps
import GroupIso.Deg2.Alg.Engine

/-!
# Sizes of call states

`transport:local-size`, `quadratic:running-time` (`transport:local-size`, the size part): the invariants of a
call bound its dimensions by `O(d)`, its number of selected summand indices `b` by `r(κ d + 1)`,
and its encoding by a polynomial in the input length.
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

variable {R : RootPar} {f : CallSt}

theorem vOf_le_d (hf : Pre f R) (hk : 1 ≤ R.kap) : vOf f ≤ R.d := by
  have := hf.dimBudget
  have : R.kap * vOf f ≤ R.kap * R.d := by omega
  exact Nat.le_of_mul_le_mul_left this (by omega)

theorem auxDim_le (hf : Pre f R) : auxDim f ≤ R.kap * R.d := by
  have := hf.dimBudget; omega

theorem d_le_vOf {i : ℕ} (hi : i < nmod f) (hk : kindOf f i = 0) : f.1.d i ≤ vOf f := by
  classical
  unfold vOf
  exact Finset.single_le_sum (f := f.1.d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hk⟩)

theorem d_le_auxDim {i : ℕ} (hi : i < nmod f) (hk : kindOf f i = 1) : f.1.d i ≤ auxDim f := by
  classical
  unfold auxDim
  have h1 : f.1.d i ≤ ((Finset.range (nmod f)).filter fun i' =>
      kindOf f i' = 1 ∧ parentOf f i' = parentOf f i).sup f.1.d :=
    Finset.le_sup (f := f.1.d) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hk, rfl⟩)
  refine h1.trans (Finset.single_le_sum (f := fun ν => ((Finset.range (nmod f)).filter fun i' =>
      kindOf f i' = 1 ∧ parentOf f i' = ν).sup f.1.d) (fun _ _ => Nat.zero_le _) ?_)
  exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩

/-- Every factor module has dimension at most `κ d`. -/
theorem d_le (hf : Pre f R) (hk : 1 ≤ R.kap) {i : ℕ} (hi : i < nmod f) :
    f.1.d i ≤ R.kap * R.d := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hf.book.kind_le i hi) with h | h
  · have := d_le_vOf hi h
    have := vOf_le_d hf hk
    nlinarith
  · exact (d_le_auxDim hi h).trans (auxDim_le hf)

/-- The dimension of the tensor module is at most `|Σ| (κ d + 1)^r`. -/
theorem D_le (hf : Pre f R) (hk : 1 ≤ R.kap) :
    f.1.D ≤ f.1.shape.length * (R.kap * R.d + 1) ^ R.r := by
  have hv := hf.valid
  unfold QTMTInst.D shapeDim
  have hc : ∀ c ∈ f.1.shape, compDim f.1.d c ≤ (R.kap * R.d + 1) ^ R.r := by
    intro c hc
    unfold compDim
    have h1 : (c.map fun x => f.1.d x.idx).prod ≤ (R.kap * R.d + 1) ^ (c.map fun x => f.1.d x.idx).length :=
      List.prod_le_pow_length _ _ fun a ha => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        exact (d_le hf hk (hv.factors c hc x hx)).trans (Nat.le_succ _)
    rw [List.length_map] at h1
    exact h1.trans (Nat.pow_le_pow_right (by omega)
      ((TensorShape.length_le_degree hc).trans hv.degree))
  have := List.sum_le_length_nsmul (f.1.shape.map (compDim f.1.d)) ((R.kap * R.d + 1) ^ R.r)
    fun a ha => by obtain ⟨c, hc', rfl⟩ := List.mem_map.1 ha; exact hc c hc'
  simpa using this

theorem length_le_sum_of_pos {l : List ℕ} (h : ∀ s ∈ l, 0 < s) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.sum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    omega

open Classical in
/-- The selected summands of one position number at most `κ d`: the auxiliary factors used in a
position have distinct parents (`transport:factors-selected-summands-call`). -/
theorem sum_used_le (hf : Pre f R) (j : ℕ) :
    (∑ i ∈ (Finset.range (nmod f)).filter (fun i => kindOf f i = 1 ∧ usedAt f i j),
      (blocksOf f i).length) ≤ R.kap * R.d := by
  classical
  set S := (Finset.range (nmod f)).filter (fun i => kindOf f i = 1 ∧ usedAt f i j)
  have hblk : ∀ i ∈ S, (blocksOf f i).length ≤ f.1.d i := by
    intro i hi
    obtain ⟨hi1, hk, -⟩ := Finset.mem_filter.1 hi
    obtain ⟨hsum, hpos, -⟩ := hf.aux i (Finset.mem_range.1 hi1) hk
    rw [← hsum]; exact length_le_sum_of_pos hpos
  set sup := fun ν => ((Finset.range (nmod f)).filter fun i' =>
      kindOf f i' = 1 ∧ parentOf f i' = ν).sup f.1.d
  have hd : ∀ i ∈ S, f.1.d i ≤ sup (parentOf f i) := by
    intro i hi
    obtain ⟨hi1, hk, -⟩ := Finset.mem_filter.1 hi
    exact Finset.le_sup (f := f.1.d) (Finset.mem_filter.2 ⟨hi1, hk, rfl⟩)
  have hinj : Set.InjOn (parentOf f) S := by
    intro i hi i' hi' he
    obtain ⟨hi1, hk, hu⟩ := Finset.mem_filter.1 hi
    obtain ⟨hi1', hk', hu'⟩ := Finset.mem_filter.1 hi'
    exact hf.book.uniq i (Finset.mem_range.1 hi1) i' (Finset.mem_range.1 hi1') hk hk' he j hu hu'
  calc (∑ i ∈ S, (blocksOf f i).length) ≤ ∑ i ∈ S, sup (parentOf f i) :=
        Finset.sum_le_sum fun i hi => (hblk i hi).trans (hd i hi)
    _ = ∑ ν ∈ S.image (parentOf f), sup ν := (Finset.sum_image hinj).symm
    _ ≤ ∑ ν ∈ (Finset.range (nmod f)).image (parentOf f), sup ν :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_image (Finset.filter_subset _ _))
    _ = auxDim f := rfl
    _ ≤ R.kap * R.d := auxDim_le hf

open Classical in
/-- **The number of selected summand indices** is at most `r (κ d + 1)`. -/
theorem bnum_le (hf : Pre f R) : bnum f ≤ R.r * (R.kap * R.d + 1) := by
  classical
  rw [hf.bnum_eq, bDef]
  calc _ ≤ ∑ j ∈ Finset.range R.r, (R.kap * R.d + 1) := Finset.sum_le_sum fun j _ => by
        have := sum_used_le hf j
        split_ifs <;> omega
    _ = R.r * (R.kap * R.d + 1) := by simp

/-! ### Polynomial bounds -/

/-- The common bound `M = (L + 1)^{rκ + r + κ + 2}` for all sizes of a call. -/
def bigM (R : RootPar) : ℕ := (R.L + 1) ^ (R.r * R.kap + R.r + R.kap + 2)

section Bounds

variable (hB : R.Bounds)
include hB

theorem L_ge_two : 2 ≤ R.L := hB.two_le_p.trans hB.p_le

theorem d_le_L : R.d ≤ R.L := by
  have h1 : R.d < 2 ^ R.d := Nat.lt_two_pow_self
  have h2 : 2 ^ R.d ≤ R.p ^ R.d := Nat.pow_le_pow_left hB.two_le_p _
  have := hB.pd_le
  omega

omit hB in
theorem L_succ_le_M : R.L + 1 ≤ bigM R := by
  unfold bigM
  calc R.L + 1 = (R.L + 1) ^ 1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem three_le_M : 3 ≤ bigM R := by
  have := L_ge_two hB; have := L_succ_le_M (R := R); omega

/-- `κ d + 1 ≤ (L + 1)^κ`. -/
theorem kd_succ_le : R.kap * R.d + 1 ≤ (R.L + 1) ^ R.kap := by
  have h1 := one_add_mul_le_pow (show (-2 : ℤ) ≤ R.L by omega) R.kap
  have h2 : R.kap * R.d ≤ R.kap * R.L := Nat.mul_le_mul_left _ (d_le_L hB)
  have h3 : ((1 + R.kap * R.L : ℕ) : ℤ) ≤ ((R.L + 1) ^ R.kap : ℕ) := by
    push_cast; rw [add_comm (R.L : ℤ)] ; linarith
  have := Int.ofNat_le.1 h3
  omega

theorem kd_le_M : R.kap * R.d + 1 ≤ bigM R := by
  refine (kd_succ_le hB).trans ?_
  unfold bigM
  exact Nat.pow_le_pow_right (by omega) (by nlinarith [hB.one_le_kap])

/-- `r (κ d + 1) ≤ M` and `L + r κ d ≤ M`. -/
theorem rkd_le_M : R.L + R.r * (R.kap * R.d + 1) ≤ bigM R := by
  have h1 : R.r < 2 ^ R.r := Nat.lt_two_pow_self
  have h2 : 2 ^ R.r ≤ (R.L + 1) ^ R.r := Nat.pow_le_pow_left (by have := L_ge_two hB; omega) _
  have h3 := kd_succ_le hB
  have h4 : R.r * (R.kap * R.d + 1) ≤ (R.L + 1) ^ R.r * (R.L + 1) ^ R.kap :=
    Nat.mul_le_mul (by omega) h3
  have h5 : (R.L + 1) * ((R.L + 1) ^ R.r * (R.L + 1) ^ R.kap) ≤ bigM R := by
    unfold bigM
    rw [← pow_add, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by nlinarith [hB.one_le_kap])
  have h6 : 1 ≤ (R.L + 1) ^ R.r * (R.L + 1) ^ R.kap := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith

theorem fb_le_M : R.fb ≤ bigM R := by
  refine hB.fb_le.trans ?_
  unfold bigM
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem D_le_M (hf : Pre f R) : f.1.D + R.L ≤ bigM R ^ 2 := by
  have h1 := D_le hf hB.one_le_kap
  have h2 : (R.kap * R.d + 1) ^ R.r ≤ (R.L + 1) ^ (R.kap * R.r) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (kd_succ_le hB) _
  have h3 : f.1.shape.length ≤ R.L := hf.size.shape
  have h4 : (R.L + 1) * (R.L + 1) ^ (R.kap * R.r) ≤ bigM R := by
    unfold bigM
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h5 := L_succ_le_M (R := R)
  have h6 : f.1.D ≤ (R.L + 1) * (R.L + 1) ^ (R.kap * R.r) :=
    h1.trans (Nat.mul_le_mul (by omega) h2)
  nlinarith

theorem two_pow_bnum_le (hf : Pre f R) : 2 ^ bnum f ≤ bigM R := by
  have h1 := bnum_le hf
  have h2 : 2 ^ bnum f ≤ 2 ^ (R.r + R.r * R.kap * R.d) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h3 : 2 ^ (R.r + R.r * R.kap * R.d) ≤ (R.L + 1) ^ R.r * R.L ^ (R.r * R.kap) := by
    rw [pow_add, mul_comm (R.r * R.kap) R.d, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by have := L_ge_two hB; omega) _)
      (Nat.pow_le_pow_left ((Nat.pow_le_pow_left hB.two_le_p _).trans hB.pd_le) _)
  have h4 : (R.L + 1) ^ R.r * R.L ^ (R.r * R.kap) ≤ bigM R := by
    unfold bigM
    calc (R.L + 1) ^ R.r * R.L ^ (R.r * R.kap) ≤ (R.L + 1) ^ R.r * (R.L + 1) ^ (R.r * R.kap) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (R.L + 1) ^ (R.r + R.r * R.kap) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  omega

end Bounds

/-! ### Encoded lengths -/

section Enc

theorem len_unary (n : ℕ) : (encUnary n).length = n := by simp [encUnary_apply]

theorem len_list {α : Type} {e : α ↪ List Bool} {l : List α} {n c : ℕ} (hl : l.length ≤ n)
    (h : ∀ a ∈ l, (e a).length ≤ c) : (encList e l).length ≤ n * (2 * c + 1) :=
  (length_encList_le_mul (encF := e) h).trans (Nat.mul_le_mul_right _ hl)

theorem len_elt {p M : ℕ} {e : FElt} (he : e.length = 1 ∧ ∀ a ∈ e, a < p) (hp : p ≤ M) :
    (QTMTInst.encElt e).length ≤ 2 * M + 1 :=
  (len_list (n := 1) (c := M) he.1.le fun a ha => by
    rw [len_unary]; have := he.2 a ha; omega).trans (by omega)

theorem len_vec {p M n N : ℕ} {v : FVec} (hv : WellFormedVec p 1 n v) (hp : p ≤ M)
    (hn : n ≤ N) : (QTMTInst.encFVec v).length ≤ N * (4 * M + 3) :=
  (len_list (hv.1 ▸ hn) fun e he => len_elt (hv.2 e he) hp).trans (le_of_eq (by ring))

theorem len_mat {p M n : ℕ} {A : FMat} (hA : WellFormedMat p 1 n n A) (hp : p ≤ M)
    (hn : n ≤ M) : (QTMTInst.encFMat A).length ≤ 15 * M ^ 3 := by
  have h := len_list (e := QTMTInst.encFVec) (hA.1 ▸ hn) fun r hr => len_vec (hA.2 r hr) hp hn
  refine h.trans ?_
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · nlinarith [pow_succ M 2, pow_two M]

theorem len_perm {m M : ℕ} {l : List ℕ} (h : ∃ σ, PermRep m l σ) (hm : m ≤ M) :
    (encList encUnary l).length ≤ M * (2 * M + 1) := by
  obtain ⟨σ, hσ⟩ := h
  refine len_list (hσ.1 ▸ hm) fun a ha => ?_
  rw [len_unary]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  have := hσ.2 ⟨i, hσ.1 ▸ hi⟩
  rw [List.getD_eq_getElem _ _ hi] at this
  rw [this]
  exact (Fin.is_lt _).le.trans hm

end Enc

/-- Powers of `M ≥ 1` are monotone. -/
theorem pow_mono_M {M : ℕ} (hM : 1 ≤ M) {a b : ℕ} (h : a ≤ b) : M ^ a ≤ M ^ b :=
  Nat.pow_le_pow_right hM h

/-- **The encoded instance of a call** has length at most `400 M^7`. -/
theorem len_inst (hf : Pre f R) (hB : R.Bounds) :
    (QTMTInst.enc f.1).length ≤ 400 * bigM R ^ 7 := by
  have hM3 : 3 ≤ bigM R := three_le_M hB
  have hLM : R.L + 1 ≤ bigM R := L_succ_le_M
  have hD := D_le_M hB hf
  have hrk := rkd_le_M hB
  have hkd := kd_le_M hB
  have hfbM := fb_le_M hB
  set M := bigM R with hMdef
  have hv := hf.valid
  have hdeg : f.1.field.deg = 1 := by rw [hf.field]; rfl
  have hpR : f.1.field.p = R.p := by rw [hf.field]; rfl
  have hp : f.1.field.p ≤ M := by rw [hpR]; have := hB.p_le; omega
  have hm : f.1.m ≤ M := by rw [hf.m_eq]; have := hB.m_le; omega
  have hnmod : nmod f ≤ M := by
    have := hf.size.nmod
    have : R.r * R.kap * R.d ≤ R.r * (R.kap * R.d + 1) := by nlinarith
    omega
  have hr : R.r ≤ M := by
    have : R.r ≤ R.r * (R.kap * R.d + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hdi : ∀ i < f.1.dims.length, f.1.d i ≤ M := fun i hi =>
    (d_le hf hB.one_le_kap hi).trans (by omega)
  have hLL : R.L * R.L ≤ M ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hwf : ∀ v ∈ f.1.P ++ f.1.N ++ f.1.c ++ [f.1.x, f.1.y], WellFormedVec R.p 1 f.1.D v := by
    intro v hv'; have := hv.vecs_wf v hv'; rwa [hdeg, hpR] at this
  have hpM : R.p ≤ M := hpR ▸ hp
  -- the components
  have c1 : (encList encUnary f.1.field.poly).length = 4 := by rw [hf.field]; rfl
  have cg : (encList (encList encUnary) f.1.gens).length ≤ M ^ 2 * (2 * (M * (2 * M + 1)) + 1) :=
    len_list (hf.size.gens.trans hLL) fun l hl => len_perm (hv.perms l hl) hm
  have cd : (encList encUnary f.1.dims).length ≤ M * (2 * M + 1) := by
    refine len_list hnmod fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    rw [len_unary]
    have := hdi i hi
    rwa [QTMTInst.d, List.getD_eq_getElem _ _ hi] at this
  have crep : ∀ r ∈ f.1.reps, (encList QTMTInst.encFMat r).length ≤ M * (2 * (15 * M ^ 3) + 1) := by
    intro r hr'
    obtain ⟨hlen, hwfr⟩ := hv.reps_wf r hr'
    refine len_list (hlen ▸ hnmod) fun A hA => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hA
    have hi' : i < f.1.dims.length := hlen ▸ hi
    have := hwfr i hi'
    rw [hdeg, List.getD_eq_getElem _ _ hi] at this
    exact len_mat this hp (hdi i hi')
  have cr : (encList (encList QTMTInst.encFMat) f.1.reps).length ≤
      M ^ 2 * (2 * (M * (2 * (15 * M ^ 3) + 1)) + 1) :=
    len_list (by rw [hv.reps_len]; exact hf.size.gens.trans hLL) crep
  have cs : (encList (encList (encPair encUnary (encPair encBool encUnary)))
      (List.map (List.map fun f => (f.idx, f.dual, f.twist)) f.1.shape)).length ≤
      M * (2 * (M * (2 * (5 * M) + 1)) + 1) := by
    refine len_list (by rw [List.length_map]; have := hf.size.shape; omega) fun cc hcc => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcc
    refine len_list (by
      rw [List.length_map]
      exact ((TensorShape.length_le_degree hc).trans hv.degree).trans hr) fun t ht => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    have h1 := hv.factors c hc x hx
    have h2 := hf.size.twist c hc x hx
    simp only [length_encPair, len_unary]
    have : (encBool x.dual).length = 1 := by cases x.dual <;> rfl
    have : nmod f = f.1.dims.length := rfl
    omega
  have cvec : ∀ v ∈ f.1.P ++ f.1.N ++ f.1.c ++ [f.1.x, f.1.y],
      (QTMTInst.encFVec v).length ≤ M ^ 2 * (4 * M + 3) :=
    fun v hv' => len_vec (hwf v hv') hpM (by omega)
  have cP : (encList QTMTInst.encFVec f.1.P).length ≤ M ^ 2 * (2 * (M ^ 2 * (4 * M + 3)) + 1) :=
    len_list (by have := hf.size.P; omega) fun v hv' => cvec v (by simp [hv'])
  have cN : (encList QTMTInst.encFVec f.1.N).length ≤ M ^ 2 * (2 * (M ^ 2 * (4 * M + 3)) + 1) :=
    len_list (by have := hf.size.N; omega) fun v hv' => cvec v (by simp [hv'])
  have cc : (encList QTMTInst.encFVec f.1.c).length ≤ M ^ 2 * (2 * (M ^ 2 * (4 * M + 3)) + 1) :=
    len_list (hf.size.c_len.trans hLL) fun v hv' => cvec v (by simp [hv'])
  have cx := cvec f.1.x (by simp)
  have cy := cvec f.1.y (by simp)
  have cb : f.1.budget ≤ M := by rw [hf.budget]; exact hfbM
  -- polynomial bounds
  have hM1 : 1 ≤ M := by omega
  have p2 := pow_mono_M hM1 (show 1 ≤ 2 by norm_num)
  have p3 := pow_mono_M hM1 (show 2 ≤ 3 by norm_num)
  have p4 := pow_mono_M hM1 (show 3 ≤ 4 by norm_num)
  have p5 := pow_mono_M hM1 (show 4 ≤ 5 by norm_num)
  have p6 := pow_mono_M hM1 (show 5 ≤ 6 by norm_num)
  have p7 := pow_mono_M hM1 (show 6 ≤ 7 by norm_num)
  have e1 : M ^ 1 = M := pow_one M
  have g' : M ^ 2 * (2 * (M * (2 * M + 1)) + 1) ≤ 7 * M ^ 4 := by
    have : M ^ 2 * (2 * (M * (2 * M + 1)) + 1) = 4 * M ^ 4 + 2 * M ^ 3 + M ^ 2 := by ring
    omega
  have d' : M * (2 * M + 1) ≤ 3 * M ^ 2 := by
    have : M * (2 * M + 1) = 2 * M ^ 2 + M := by ring
    omega
  have r' : M ^ 2 * (2 * (M * (2 * (15 * M ^ 3) + 1)) + 1) ≤ 63 * M ^ 6 := by
    have : M ^ 2 * (2 * (M * (2 * (15 * M ^ 3) + 1)) + 1) = 60 * M ^ 6 + 2 * M ^ 3 + M ^ 2 := by
      ring
    omega
  have s' : M * (2 * (M * (2 * (5 * M) + 1)) + 1) ≤ 23 * M ^ 3 := by
    have : M * (2 * (M * (2 * (5 * M) + 1)) + 1) = 20 * M ^ 3 + 2 * M ^ 2 + M := by ring
    omega
  have v' : M ^ 2 * (2 * (M ^ 2 * (4 * M + 3)) + 1) ≤ 15 * M ^ 5 := by
    have : M ^ 2 * (2 * (M ^ 2 * (4 * M + 3)) + 1) = 8 * M ^ 5 + 6 * M ^ 4 + M ^ 2 := by ring
    omega
  have x' : M ^ 2 * (4 * M + 3) ≤ 7 * M ^ 3 := by
    have : M ^ 2 * (4 * M + 3) = 4 * M ^ 3 + 3 * M ^ 2 := by ring
    omega
  simp only [QTMTInst.enc, encOfEquiv_apply, QTMTInst.equivTuple, Equiv.coe_fn_mk, length_encPair,
    len_unary]
  omega

/-- **The encoded bookkeeping of a call** has length at most `50 M^3`. -/
theorem len_book (hf : Pre f R) (hB : R.Bounds) : (encBook f.2).length ≤ 50 * bigM R ^ 3 := by
  have hM3 : 3 ≤ bigM R := three_le_M hB
  have hLM : R.L + 1 ≤ bigM R := L_succ_le_M
  have hrk := rkd_le_M hB
  have hkd := kd_le_M hB
  have hbn := bnum_le hf
  set M := bigM R
  have hb := hf.book
  have hnmod : nmod f ≤ M := by
    have := hf.size.nmod
    have : R.r * R.kap * R.d ≤ R.r * (R.kap * R.d + 1) := by nlinarith
    omega
  have hr : R.r ≤ M := by
    have : R.r ≤ R.r * (R.kap * R.d + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have ck : (encList encUnary f.2.1).length ≤ M * (2 * 1 + 1) := by
    refine len_list (hb.kind_len ▸ hnmod) fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    have := hb.kind_le i (hb.kind_len ▸ hi)
    rw [len_unary]; rwa [kindOf, List.getD_eq_getElem _ _ hi] at this
  have cbl : (encList (encList encUnary) f.2.2.1).length ≤ M * (2 * (3 * M) + 1) := by
    refine len_list (hb.blocks_len ▸ hnmod) fun bs hbs => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hbs
    have hi' : i < nmod f := hb.blocks_len ▸ hi
    have hbo : blocksOf f i = f.2.2.1[i] := by rw [blocksOf, List.getD_eq_getElem _ _ hi]
    rw [← hbo, length_encList]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hb.kind_le i hi') with hk | hk
    · rw [hb.active_blocks i hi' hk]; simp
    · obtain ⟨hsum, hpos, -⟩ := hf.aux i hi' hk
      have hd : f.1.d i ≤ M := (d_le hf hB.one_le_kap hi').trans (by omega)
      have hl := length_le_sum_of_pos hpos
      have : ((blocksOf f i).map fun a => 2 * (encUnary a).length + 1).sum =
          2 * (blocksOf f i).sum + (blocksOf f i).length := by
        simp only [len_unary]
        induction blocksOf f i with
        | nil => simp
        | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
      omega
  have cpa : (encList encUnary f.2.2.2.1).length ≤ M * (2 * M + 1) := by
    refine len_list (hb.parent_len ▸ hnmod) fun a ha => ?_
    rw [len_unary]
    have := hf.size.parent a ha
    have : R.r * R.kap * R.d ≤ R.r * (R.kap * R.d + 1) := by nlinarith
    omega
  have cpo : (encList (encList encUnary) f.2.2.2.2.1).length ≤ M * (2 * (M * (2 * M + 1)) + 1) := by
    refine len_list (by rw [hb.pos_len]; have := hf.size.shape; omega) fun ps hps => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hps
    have hc' : c < f.1.shape.length := hb.pos_len ▸ hc
    obtain ⟨hlen, -, hlt⟩ := hb.pos_comp c hc'
    rw [List.getD_eq_getElem _ _ hc] at hlen
    have hcl : compLen f c ≤ R.r := by
      unfold compLen
      rw [List.getD_eq_getElem _ _ hc']
      exact (TensorShape.length_le_degree (List.getElem_mem hc')).trans hf.valid.degree
    refine len_list (by rw [hlen]; omega) fun a ha => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 ha
    rw [len_unary]
    have := hlt t (hlen ▸ ht)
    rw [posOf, List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ ht] at this
    omega
  have hbnM : bnum f ≤ M := by omega
  have hdM : origDim f ≤ M := by
    rw [hf.d_eq]; have := d_le_L hB; omega
  have hM1 : 1 ≤ M := by omega
  have p2 := pow_mono_M hM1 (show 1 ≤ 2 by norm_num)
  have p3 := pow_mono_M hM1 (show 2 ≤ 3 by norm_num)
  have e1 : M ^ 1 = M := pow_one M
  have b' : M * (2 * (3 * M) + 1) = 6 * M ^ 2 + M := by ring
  have pa' : M * (2 * M + 1) = 2 * M ^ 2 + M := by ring
  have po' : M * (2 * (M * (2 * M + 1)) + 1) = 4 * M ^ 3 + 2 * M ^ 2 + M := by ring
  simp only [encBook, length_encPair, len_unary]
  change 2 * _ + 1 + (2 * _ + 1 + (2 * _ + 1 + (2 * _ + 1 + (2 * bnum f + 1 + origDim f)))) ≤ _
  omega

/-- **Encoded answers** with at most `L²` generators have length at most `20 M^4`. -/
theorem len_ans {out : TransOut} (h : SmallAns R out) (hB : R.Bounds) :
    (QTMTInst.encOut out).length ≤ 20 * bigM R ^ 4 := by
  have hM3 : 3 ≤ bigM R := three_le_M hB
  have hLM : R.L + 1 ≤ bigM R := L_succ_le_M
  set M := bigM R
  rcases out with _ | ⟨w, gs⟩
  · simp [QTMTInst.encOut, encOption_none]
  · obtain ⟨hperm, hlen⟩ := h w gs rfl
    have hm : R.m ≤ M := by have := hB.m_le; omega
    have hLL : R.L * R.L ≤ M ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    have cw := len_perm (hperm w (List.mem_cons_self ..)) hm
    have cg : (encList (encList encUnary) gs).length ≤ M ^ 2 * (2 * (M * (2 * M + 1)) + 1) :=
      len_list (hlen.trans hLL) fun l hl => len_perm (hperm l (List.mem_cons_of_mem _ hl)) hm
    have hM1 : 1 ≤ M := by omega
    have p2 := pow_mono_M hM1 (show 1 ≤ 2 by norm_num)
    have p3 := pow_mono_M hM1 (show 2 ≤ 3 by norm_num)
    have p4 := pow_mono_M hM1 (show 3 ≤ 4 by norm_num)
    have e1 : M ^ 1 = M := pow_one M
    have w' : M * (2 * M + 1) = 2 * M ^ 2 + M := by ring
    have g' : M ^ 2 * (2 * (M * (2 * M + 1)) + 1) = 4 * M ^ 4 + 2 * M ^ 3 + M ^ 2 := by ring
    simp only [QTMTInst.encOut, encOption_some, List.length_cons, length_encPair]
    omega

theorem pow_K_le (hB : R.Bounds) : 2000 * bigM R ^ 7 ≤ (R.L + 1) ^ (14 * (R.r * R.kap + R.r + R.kap + 2)) := by
  have hM3 : 3 ≤ bigM R := three_le_M hB
  have h1 : 2000 ≤ bigM R ^ 7 :=
    (show (2000 : ℕ) ≤ 3 ^ 7 by norm_num).trans (Nat.pow_le_pow_left hM3 7)
  have h2 : (R.L + 1) ^ (14 * (R.r * R.kap + R.r + R.kap + 2)) = bigM R ^ 7 * bigM R ^ 7 := by
    rw [bigM, ← pow_mul, ← pow_add]; ring_nf
  rw [h2]
  exact Nat.mul_le_mul_right _ h1

/-- **`transport:local-size`, the size part** (`transport:local-size`, `quadratic:running-time`). The encoded
calls satisfying the invariants have size polynomial in the input length `L` (their dimensions
are `O(d)`, `p^d ≤ L`, at most `L²` generators, at most `dim Z + L` spanning vectors of `N` and
`P`, and bounded bookkeeping), and so do the answers and the continuations of the recursion, whose
coset index is at most `2^b ≤ 2^{r(κ d + 1)}`. -/
theorem frame_size (r kap : ℕ) : ∃ K : ℕ, ∀ R : RootPar, R.r = r → R.kap = kap → R.Bounds →
    (∀ f, Pre f R → (encFrame (f, none)).length ≤ (R.L + 1) ^ K) ∧
    (∀ out, SmallAns R out → (QTMTInst.encOut out).length ≤ (R.L + 1) ^ K) ∧
    ∀ f tag j ph acc, Pre f R → tag ≤ 2 → j ≤ 2 ^ bnum f →
      (∀ a, ph = some a → ∃ σ, PermRep R.m a σ) → SmallAns R acc →
      (encFrame (f, some (tag, j, ph, acc))).length ≤ (R.L + 1) ^ K := by
  refine ⟨14 * (r * kap + r + kap + 2), fun R hr hk hB => ?_⟩
  subst hr hk
  have hK := pow_K_le hB
  have hM3 : 3 ≤ bigM R := three_le_M hB
  have hLM : R.L + 1 ≤ bigM R := L_succ_le_M
  have hM1 : 1 ≤ bigM R := by omega
  have p3 := pow_mono_M hM1 (show 3 ≤ 7 by norm_num)
  have p4 := pow_mono_M hM1 (show 4 ≤ 7 by norm_num)
  have p1 := pow_mono_M hM1 (show 1 ≤ 7 by norm_num)
  have p2 := pow_mono_M hM1 (show 2 ≤ 7 by norm_num)
  have e1 : bigM R ^ 1 = bigM R := pow_one _
  refine ⟨fun f hf => ?_, fun out h => (len_ans h hB).trans (by omega), ?_⟩
  · have hi := len_inst hf hB
    have hb := len_book hf hB
    have h1 : (encFrame (f, none)).length = 2 * (encCallSt f).length + 1 +
        (encOption (encPair encUnary (encPair encUnary (encPair (encOption encPermL)
          QTMTInst.encOut))) none).length := length_encPair _
    have h2 : (encCallSt f).length = 2 * (QTMTInst.enc f.1).length + 1 + (encBook f.2).length :=
      length_encPair _
    rw [encOption_none, List.length_nil] at h1
    omega
  · intro f tag j ph acc hf ht hj hph hacc
    have hi := len_inst hf hB
    have hb := len_book hf hB
    have ha := len_ans hacc hB
    have hjM : j ≤ bigM R := hj.trans (two_pow_bnum_le hB hf)
    have hm : R.m ≤ bigM R := by have := hB.m_le; omega
    have hph' : (encOption encPermL ph).length ≤ 1 + bigM R * (2 * bigM R + 1) := by
      rcases ph with _ | a
      · simp [encOption_none]
      · simp only [encOption_some, List.length_cons]
        have : (encPermL a).length ≤ bigM R * (2 * bigM R + 1) := len_perm (hph a rfl) hm
        omega
    have e2 : bigM R * (2 * bigM R + 1) = 2 * bigM R ^ 2 + bigM R := by ring
    have h1 : (encFrame (f, some (tag, j, ph, acc))).length = 2 * (encCallSt f).length + 1 +
        (encOption (encPair encUnary (encPair encUnary (encPair (encOption encPermL)
          QTMTInst.encOut))) (some (tag, j, ph, acc))).length := length_encPair _
    have h2 : (encCallSt f).length = 2 * (QTMTInst.enc f.1).length + 1 + (encBook f.2).length :=
      length_encPair _
    have h3 : (encOption (encPair encUnary (encPair encUnary (encPair (encOption encPermL)
        QTMTInst.encOut))) (some (tag, j, ph, acc))).length =
        1 + (2 * tag + 1 + (2 * j + 1 + (2 * (encOption encPermL ph).length + 1 +
          (QTMTInst.encOut acc).length))) := by
      simp only [encOption_some, List.length_cons, length_encPair, len_unary]; ring
    omega

end GroupIso.Deg2.Alg
