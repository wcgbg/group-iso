import GroupIso.ThreeTensor.TTI2.Defs
import GroupIso.Deg2.Alg.Size

/-!
# The uniform size bound of the calls

`tensor:group-local-bounds` (iv) and `tensor:recursive-call-bounds`: every recursive input has
bit length polynomial in the initial input length, with a fixed polynomial. Here: a call
satisfying `TInv` has encoded length at most `(L + 1)^37`, where `L` is the length of the
initial call.

The bound comes from the size fields of `TInv`: the prime and the permutation degree are at most
`L`, the budget at most `L²`; there are at most `L²` generators and translations; the at most six
listed dimensions satisfy `p^{Σ dims} ≤ budget ≤ L²`, so each is below `L²` and
`dim Z ≤ L⁶`; `N` has at most `dim Z + L` spanning vectors; and the bookkeeping holds three
reference dimensions and `d` with `p^d ≤ L⁴`. With `M = (L + 1)^6` every component has length at
most a constant times `M^5`.
-/

namespace GroupIso.ThreeTensor.TTI2

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt encBook origDim pOf len_unary len_list len_vec len_mat
  len_perm pow_mono_M)
open GroupIso.ThreeTensor.TTI (TRoot rootBook rootShape)

variable {R : TRoot} {f : CallSt}

/-- The bookkeeping of a call satisfying the invariant has length at most `20 (L + 1)^4 + 20`. -/
theorem len_book_tinv (hf : TInv R f) :
    (encBook f.2).length ≤ 20 * (R.L + 1) ^ 4 + 20 := by
  have hp2 : 2 ≤ pOf f := hf.ok.1.1.two_le
  rcases hf.book with h | h
  · rw [h]; simp [rootBook, encBook]
  · obtain ⟨hlen, ⟨h2, h3, h4, h5⟩, -, href, hpd⟩ := h
    have hd : origDim f < R.L * R.L * (R.L * R.L) + 1 :=
      (Nat.lt_pow_self (by omega)).trans_le ((Nat.pow_le_pow_left hp2 _).trans
        (hpd.trans (Nat.le_succ _)))
    have hd' : origDim f < (R.L + 1) ^ 4 := by
      have : R.L * R.L * (R.L * R.L) + 1 ≤ (R.L + 1) ^ 4 := by nlinarith
      omega
    have hl1 : (encList encUnary f.2.1).length ≤ 3 * (2 * (R.L + 1) ^ 4 + 1) := by
      refine len_list hlen.le fun a ha => ?_
      rw [len_unary]
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      have hi3 : i < 3 := hlen ▸ hi
      have : f.2.1[i] = refDim f i := by rw [refDim, List.getD_eq_getElem _ _ hi]
      rw [this]
      interval_cases i <;> omega
    obtain ⟨I, l1, l2, l3, l4, r, d⟩ := f
    dsimp only at h2 h3 h4 h5 hl1 hd' ⊢
    subst h2 h3 h4 h5
    have hdd : origDim (I, l1, [], [], [], 0, d) = d := rfl
    rw [hdd] at hd'
    simp only [encBook, length_encPair, len_unary]
    simp
    omega

/-- An entry of a list of numbers is at most its sum. -/
theorem getD_le_sum (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.sum := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]; exact List.le_sum_of_mem (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

/-- **The uniform size bound** (`tensor:group-local-bounds`): calls satisfying the invariant have encoded
length at most `(L + 1)^37`. -/
theorem tinv_size (hf : TInv R f) : (encCallSt f).length ≤ (R.L + 1) ^ 37 := by
  have hbook := len_book_tinv hf
  obtain ⟨⟨hval, hmR⟩, hmods, hsh, hP, hmL, hpL, hgL, hcL, hNL, -⟩ := hf
  obtain ⟨hp, hfield, hv⟩ := hval
  have hp2 : 2 ≤ f.1.field.p := hp.two_le
  have hpL' : f.1.field.p ≤ R.L := hpL
  set L := R.L with hLdef
  have hL2 : 2 ≤ L := hp2.trans hpL'
  have hbL : f.1.budget ≤ L * L := by
    rcases hmods with ⟨-, h⟩ | ⟨-, h⟩
    · exact h.trans (Nat.le_mul_self _)
    · exact h
  have h3 : f.1.dims.length = 3 ∨ f.1.dims.length = 6 := by
    rcases hmods with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  set M := (L + 1) ^ 6 with hMdef
  have hM3 : 729 ≤ M := (show (729 : ℕ) = 3 ^ 6 by norm_num) ▸ Nat.pow_le_pow_left (by omega) 6
  have hLLM : L * L ≤ M := by
    calc L * L ≤ (L + 1) * (L + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (L + 1) ^ 2 := (sq _).symm
      _ ≤ (L + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hL1M : L + 1 ≤ M := by nlinarith
  -- the dimensions
  have hdeg : f.1.field.deg = 1 := by rw [hfield]; rfl
  have hbud := hv.budget
  rw [hdeg, one_mul] at hbud
  have hsum : f.1.dims.sum < L * L := (Nat.lt_pow_self (by omega)).trans_le (hbud.trans hbL)
  have hdi : ∀ i, f.1.d i ≤ L * L := fun i =>
    ((getD_le_sum f.1.dims i).trans hsum.le)
  have hlen6 : f.1.dims.length ≤ 6 := by omega
  have hD : f.1.D = f.1.d 0 * (f.1.d 1 * f.1.d 2) := by
    simp [QTMTInst.D, hsh, rootShape, shapeDim, compDim]
  have hDL : f.1.D ≤ (L * L) * ((L * L) * (L * L)) := by
    rw [hD]; exact Nat.mul_le_mul (hdi 0) (Nat.mul_le_mul (hdi 1) (hdi 2))
  have hDM : f.1.D + L ≤ M := by
    have : (L * L) * ((L * L) * (L * L)) + L ≤ (L + 1) ^ 6 := by nlinarith
    omega
  have hm : f.1.m ≤ M := by rw [hmR]; omega
  have hpM : f.1.field.p ≤ M := by omega
  have hwf : ∀ v ∈ f.1.P ++ f.1.N ++ f.1.c ++ [f.1.x, f.1.y],
      WellFormedVec f.1.field.p 1 f.1.D v := by
    intro v hv'; have := hv.vecs_wf v hv'; rwa [hdeg] at this
  -- the components
  have c1 : (encList encUnary f.1.field.poly).length = 4 := by rw [hfield]; rfl
  have cg : (encList (encList encUnary) f.1.gens).length ≤ M * (2 * (M * (2 * M + 1)) + 1) :=
    len_list (hgL.trans hLLM) fun l hl => len_perm (hv.perms l hl) hm
  have cd : (encList encUnary f.1.dims).length ≤ M * (2 * M + 1) := by
    refine len_list (by omega) fun x hx => ?_
    rw [len_unary]
    have := List.le_sum_of_mem hx
    omega
  have crep : ∀ r ∈ f.1.reps,
      (encList QTMTInst.encFMat r).length ≤ M * (2 * (15 * M ^ 3) + 1) := by
    intro r hr'
    obtain ⟨hlen, hwfr⟩ := hv.reps_wf r hr'
    refine len_list (by rw [hlen]; omega) fun A hA => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hA
    have hi' : i < f.1.dims.length := hlen ▸ hi
    have := hwfr i hi'
    rw [hdeg, List.getD_eq_getElem _ _ hi] at this
    exact len_mat this hpM ((hdi i).trans hLLM)
  have cr : (encList (encList QTMTInst.encFMat) f.1.reps).length ≤
      M * (2 * (M * (2 * (15 * M ^ 3) + 1)) + 1) :=
    len_list (by rw [hv.reps_len]; exact hgL.trans hLLM) crep
  have cs : (encList (encList (encPair encUnary (encPair encBool encUnary)))
      (List.map (List.map fun f => (f.idx, f.dual, f.twist)) f.1.shape)).length ≤
      M * (2 * (M * (2 * M + 1)) + 1) := by
    rw [hsh]
    refine len_list (by simp [rootShape]; omega) fun cc hcc => ?_
    simp only [rootShape, List.map_cons, List.map_nil, List.mem_singleton] at hcc
    subst hcc
    refine len_list (by simp; omega) fun t ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    have hb : (encBool false).length = 1 := rfl
    rcases ht with rfl | rfl | rfl <;> simp only [length_encPair, len_unary, hb] <;> omega
  have cvec : ∀ v ∈ f.1.P ++ f.1.N ++ f.1.c ++ [f.1.x, f.1.y],
      (QTMTInst.encFVec v).length ≤ M * (4 * M + 3) :=
    fun v hv' => len_vec (hwf v hv') hpM (by omega)
  have cP : (encList QTMTInst.encFVec f.1.P).length ≤ 1 := by rw [hP]; simp
  have cN : (encList QTMTInst.encFVec f.1.N).length ≤ M * (2 * (M * (4 * M + 3)) + 1) :=
    len_list (hNL.trans hDM) fun v hv' => cvec v (by simp [hv'])
  have cc : (encList QTMTInst.encFVec f.1.c).length ≤ M * (2 * (M * (4 * M + 3)) + 1) :=
    len_list (hcL.trans hLLM) fun v hv' => cvec v (by simp [hv'])
  have cx := cvec f.1.x (by simp)
  have cy := cvec f.1.y (by simp)
  have cb : f.1.budget ≤ M := hbL.trans hLLM
  -- polynomial bounds
  have hM1 : 1 ≤ M := by omega
  have p2 := pow_mono_M hM1 (show 1 ≤ 2 by norm_num)
  have p3 := pow_mono_M hM1 (show 2 ≤ 3 by norm_num)
  have p4 := pow_mono_M hM1 (show 3 ≤ 4 by norm_num)
  have p5 := pow_mono_M hM1 (show 4 ≤ 5 by norm_num)
  have e1 : M ^ 1 = M := pow_one M
  have g' : M * (2 * (M * (2 * M + 1)) + 1) ≤ 7 * M ^ 3 := by
    have : M * (2 * (M * (2 * M + 1)) + 1) = 4 * M ^ 3 + 2 * M ^ 2 + M := by ring
    omega
  have d' : M * (2 * M + 1) ≤ 3 * M ^ 2 := by
    have : M * (2 * M + 1) = 2 * M ^ 2 + M := by ring
    omega
  have r' : M * (2 * (M * (2 * (15 * M ^ 3) + 1)) + 1) ≤ 63 * M ^ 5 := by
    have : M * (2 * (M * (2 * (15 * M ^ 3) + 1)) + 1) = 60 * M ^ 5 + 2 * M ^ 2 + M := by ring
    omega
  have v' : M * (2 * (M * (4 * M + 3)) + 1) ≤ 15 * M ^ 3 := by
    have : M * (2 * (M * (4 * M + 3)) + 1) = 8 * M ^ 3 + 6 * M ^ 2 + M := by ring
    omega
  have x' : M * (4 * M + 3) ≤ 7 * M ^ 2 := by
    have : M * (4 * M + 3) = 4 * M ^ 2 + 3 * M := by ring
    omega
  have hinst : (QTMTInst.enc f.1).length ≤ 330 * M ^ 5 := by
    simp only [QTMTInst.enc, encOfEquiv_apply, QTMTInst.equivTuple, Equiv.coe_fn_mk,
      length_encPair, len_unary]
    omega
  have hb2 : 20 * (L + 1) ^ 4 + 20 ≤ 40 * M ^ 5 := by
    have : (L + 1) ^ 4 ≤ M := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hcall : (encCallSt f).length = 2 * (QTMTInst.enc f.1).length + 1 +
      (encBook f.2).length := length_encPair _
  have hfin : 701 * M ^ 5 ≤ (L + 1) ^ 37 := by
    have h7 : 701 ≤ (L + 1) ^ 7 :=
      (show (701 : ℕ) ≤ 3 ^ 7 by norm_num).trans (Nat.pow_le_pow_left (by omega) 7)
    calc 701 * M ^ 5 ≤ (L + 1) ^ 7 * M ^ 5 := Nat.mul_le_mul_right _ h7
      _ = (L + 1) ^ 37 := by rw [hMdef, ← pow_mul, ← pow_add]
  omega

end GroupIso.ThreeTensor.TTI2
