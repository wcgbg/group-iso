import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Tens

/-!
# The listed algebras of Step T3 at a call of the tensor reductions

At an input `g` of the tensor reductions with the same type (Step T0):

* `decMat_opX`: the listed operator `opX C g X v` decodes to `O_X(v) = (Nᵀ)^{-1} C_v(X)ᵀ`
  (`opF C g X`), for either tensor `X`;
* `bX_E`: the closure `bX` spans the algebra `𝓑_S = ⟨𝔽, O_X(u), O_X(w)⟩` of the triple `(u, w, 0)`,
  and `bX_valid`: it is a valid instance of `struct:algebra`;
* `selJ_spec`: the selection of a factor of size one with a large annihilator;
* `coordL_spec`, `piE_spec`: coordinates in a listed basis and the image in a factor.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (contr)
open GroupIso.W12Glue (TIn)
open GroupIso.W13T (sameType)
open GroupIso.W14T23 (endD opO Passes fDeg aDim rDef pairN annKer sqM)
open GroupIso.W15T23 (trL fBL nL quotA needL entL degL annDim decMat_trL exists_mul_eq_one_of_rank
  decMat_sq mem_endD_iff)
open GroupIso.W17FMaps (bAlg CompSys s1 s2)
open GroupIso.ThreeTensor.Alg2 (flatM matOfVec matOfVecL matOfVec_flatM envBasis span_envBasis
  envBasis_wellFormed)
open GroupIso.FqLA (getD_map_range)

/-- **The operators `O_X(v) = (Nᵀ)^{-1} C_v(X)ᵀ`** of a listed tensor `X`. -/
noncomputable def opF (C : ℕ) (g : CallSt) [Fact (pOf g).Prime] (X : FVec) (v : Fin (g.1.d 0) → ZMod (pOf g)) :
    Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g)) :=
  opO (pairN C g) (contr g.1.d v (decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) X))

/-! ### Linearity of the operators -/

section Lin

variable {K : Type*} [Field K] {d1 d2 : ℕ}

theorem opO_add (N A B : Matrix (Fin d1) (Fin d2) K) : opO N (A + B) = opO N A + opO N B := by
  unfold opO
  split_ifs with h
  · rw [show sqM h (A + B) = sqM h A + sqM h B from rfl, Matrix.transpose_add, Matrix.mul_add]
  · simp

theorem opO_smul (N A : Matrix (Fin d1) (Fin d2) K) (c : K) : opO N (c • A) = c • opO N A := by
  unfold opO
  split_ifs with h
  · rw [show sqM h (c • A) = c • sqM h A from rfl, Matrix.transpose_smul, Matrix.mul_smul]
  · simp

end Lin

theorem opF_add (C : ℕ) (g : CallSt) (X : FVec) [Fact (pOf g).Prime]
    (u v : Fin (g.1.d 0) → ZMod (pOf g)) : opF C g X (u + v) = opF C g X u + opF C g X v := by
  rw [opF, opF, opF, GroupIso.W11DeepT.contr_add_left, opO_add]

theorem contr_smul_left' {K : Type*} [Field K] (d : ℕ → ℕ) (c : K) (v : Fin (d 0) → K)
    (T : Fin (shapeDim d rootShape) → K) : contr d (c • v) T = c • contr d v T := by
  ext b e
  simp [contr, Finset.mul_sum, mul_assoc]

theorem opF_smul (C : ℕ) (g : CallSt) (X : FVec) [Fact (pOf g).Prime] (c : ZMod (pOf g))
    (v : Fin (g.1.d 0) → ZMod (pOf g)) : opF C g X (c • v) = c • opF C g X v := by
  rw [opF, opF, contr_smul_left', opO_smul]

theorem decVec_nil (p n : ℕ) [NeZero p] : decVec (decFp p) n ([] : FVec) = 0 := by
  funext i; simp [decVec, decFp]

/-! ### The listed operators and algebras -/

section Call

variable {R : TRoot} {C : ℕ} {g : CallSt} [Fact (pOf g).Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}

/-- **The listed operator decodes to `O_X(v)`.** -/
theorem decMat_opX (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {η : FVec} (hs : sameType C g.1 = some η) (X v : FVec) :
    decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) (opX C g.1 X v) =
      opF C g X (decVec (decFp (pOf g)) (g.1.d 0) v) := by
  obtain ⟨hd, hr, -⟩ := GroupIso.W13T.sameType_some hT.tinv hC hρ hT.irr hs
  have hN : decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) (nL C g.1) = sqM hd (pairN C g) := by
    rw [decMat_sq hd, nL, GroupIso.W13T.decMat_matOfV, pairN, hs]
  have hrk : (sqM hd (pairN C g))ᵀ.rank = g.1.d 1 := by
    rw [Matrix.rank_transpose, sqM, show (Fin.cast hd : Fin (g.1.d 1) → Fin (g.1.d 2)) =
      (finCongr hd : Fin (g.1.d 1) ≃ Fin (g.1.d 2)) from rfl]
    rw [show (pairN C g).submatrix id (finCongr hd) =
      (pairN C g).submatrix (Equiv.refl _) (finCongr hd) from rfl,
      Matrix.rank_submatrix (pairN C g) (Equiv.refl _) (finCongr hd)]
    rw [pairN, hs]
    exact hr
  obtain ⟨B, hB⟩ := exists_mul_eq_one_of_rank _ hrk
  have hB' : decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) (trL (g.1.d 1) (nL C g.1)) * B = 1 := by
    rw [decMat_trL, hN]; exact hB
  rw [opX, GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP,
    GroupIso.GroupIsoSec.CohomAlg2.decMat_matInvP _ _ hB', decMat_trL, decMat_trL, hN,
    opF, W14T23.opO, dite_eq_left hd, decMat_sq hd, GroupIso.W11DeepT.decMat_cM]

/-- The triple `(u, w, 0)` of decoded vectors. -/
noncomputable def trD (g : CallSt) (S : FVec × FVec) : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g) :=
  ![decVec (decFp (pOf g)) (g.1.d 0) S.1, decVec (decFp (pOf g)) (g.1.d 0) S.2, 0]

/-- The listed algebra `𝓑_S` as an instance of `struct:algebra`. -/
noncomputable abbrev bI (C : ℕ) (I : QTMTInst) (X : FVec) (S : FVec × FVec) : AlgInst :=
  ⟨I.field.p, I.d 1, bX C I X S, I.budget⟩

/-- **`bX` spans the algebra of the triple `(u, w, 0)`.** -/
theorem bX_E (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) (hs : sameType C g.1 ≠ none) (X : FVec) (S : FVec × FVec) :
    Subalgebra.toSubmodule (bAlg (endD g ρ C) (opF C g X) (trD g S)) = (bI C g.1 X S).E := by
  obtain ⟨η, hη⟩ := Option.ne_none_iff_exists'.1 hs
  have hE := mem_endD_iff hT.tinv hC hρ (hT.irr 1 (by norm_num))
  have hO := decMat_opX hT hC hρ hη X
  have h0 : decVec (decFp (pOf g)) (g.1.d 0) ([] : FVec) = 0 := decVec_nil _ _
  have heq : bAlg (endD g ρ C) (opF C g X) (trD g S) = Algebra.adjoin (ZMod (pOf g))
      {x | ∃ G ∈ fBL C g.1 ++ [opX C g.1 X S.1, opX C g.1 X S.2, opX C g.1 X []],
        decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) G = x} := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨i, rfl⟩)
      · have hx' := (hE x).1 hx
        refine (Subalgebra.mem_toSubmodule _).1
          ((Submodule.span_le.2 ?_ : _ ≤ Subalgebra.toSubmodule _) hx')
        rintro _ ⟨N, hN, rfl⟩
        exact Algebra.subset_adjoin ⟨N, List.mem_append_left _ hN, rfl⟩
      · refine Algebra.subset_adjoin ?_
        fin_cases i
        · exact ⟨opX C g.1 X S.1, by simp, hO _⟩
        · exact ⟨opX C g.1 X S.2, by simp, hO _⟩
        · exact ⟨opX C g.1 X [], by simp, by rw [hO, h0]; rfl⟩
    · refine Algebra.adjoin_le ?_
      rintro x ⟨G, hG, rfl⟩
      rcases List.mem_append.1 hG with hG | hG
      · exact Algebra.subset_adjoin (Or.inl ((hE _).2 (Submodule.subset_span ⟨G, hG, rfl⟩)))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
        refine Algebra.subset_adjoin (Or.inr ?_)
        rcases hG with rfl | rfl | rfl
        · exact ⟨0, (hO _).symm⟩
        · exact ⟨1, (hO _).symm⟩
        · exact ⟨2, by rw [hO, h0]; rfl⟩
  rw [heq]
  exact (span_envBasis _).symm

/-- **The listed algebra is a valid instance of `struct:algebra`.** -/
theorem bX_valid (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) (hs : sameType C g.1 ≠ none) (X : FVec) (S : FVec × FVec) :
    (bI C g.1 X S).Valid := by
  have hB := bX_E hT hC hρ hs X S
  refine ⟨(Fact.out : (pOf g).Prime), envBasis_wellFormed _, ?_, ?_, ?_⟩
  · rw [← hB]; exact Subalgebra.one_mem _
  · intro x hx y hy
    rw [← hB] at hx hy ⊢
    exact Subalgebra.mul_mem _ hx hy
  · have hb := GroupIso.W4Deep.pd_le_budget hT.tinv (i := 0) (by norm_num)
    have h0 := hT.pos 0 (by norm_num)
    exact le_trans (Nat.le_self_pow (by omega) _) hb

end Call

/-! ### Selecting a factor -/

theorem selJ_spec (need p n : ℕ) (Bs : List FMat) (out : AlgInst.QuotOut) :
    (selJ need p n Bs out < out.1.length →
      out.1.getD (selJ need p n Bs out) 0 = 1 ∧ need ≤ annDim p n Bs out (selJ need p n Bs out)) ∧
    ((∃ j < out.1.length, out.1.getD j 0 = 1 ∧ need ≤ annDim p n Bs out j) →
      selJ need p n Bs out < out.1.length) := by
  unfold selJ
  set L := (List.range out.1.length).filter fun j =>
    (out.1.getD j 0 == 1) && decide (need ≤ annDim p n Bs out j)
  constructor
  · intro h
    cases hL : L with
    | nil => rw [hL] at h; simp at h
    | cons j l =>
      have hj : j ∈ L := by rw [hL]; exact List.mem_cons_self
      simp only [L, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hj
      simpa using hj.2
  · rintro ⟨j, hj, h1, h2⟩
    cases hL : L with
    | nil =>
      have h1' : out.1[j]'hj = 1 := by rw [← List.getD_eq_getElem _ 0 hj]; exact h1
      have : j ∈ L := by simp [L, hj, h1', h2]
      rw [hL] at this; simp at this
    | cons k l =>
      have hk : k ∈ L := by rw [hL]; exact List.mem_cons_self
      simp only [L, List.mem_filter, List.mem_range] at hk
      simpa using hk.1

theorem jF_spec (C : ℕ) (I : QTMTInst) :
    (jF C I < (qF C I).1.length → (qF C I).1.getD (jF C I) 0 = 1) ∧
    ((∃ j < (qF C I).1.length, (qF C I).1.getD j 0 = 1) → jF C I < (qF C I).1.length) := by
  unfold jF
  set L := (List.range (qF C I).1.length).filter fun j => ((qF C I).1.getD j 0 == 1)
  constructor
  · intro h
    cases hL : L with
    | nil => rw [hL] at h; simp at h
    | cons j l =>
      have hj : j ∈ L := by rw [hL]; exact List.mem_cons_self
      simp only [L, List.mem_filter, List.mem_range, beq_iff_eq] at hj
      simpa using hj.2
  · rintro ⟨j, hj, h1⟩
    cases hL : L with
    | nil =>
      have h1' : (qF C I).1[j]'hj = 1 := by rw [← List.getD_eq_getElem _ 0 hj]; exact h1
      have : j ∈ L := by simp [L, hj, h1']
      rw [hL] at this; simp at this
    | cons k l =>
      have hk : k ∈ L := by rw [hL]; exact List.mem_cons_self
      simp only [L, List.mem_filter, List.mem_range] at hk
      simpa using hk.1

/-! ### Coordinates in a listed basis -/

section Coord

variable {p : ℕ} [Fact p.Prime]

/-- **The solved coordinates** of a matrix in the span of a listed basis. -/
theorem coordL_spec (n : ℕ) (Bs : List FMat) (M : FMat)
    (h : ∃ c : Fin Bs.length → ZMod p, ∑ i, c i • decMat (decFp p) n n (Bs.getD i []) =
      decMat (decFp p) n n M) :
    ∑ i : Fin Bs.length, decVec (decFp p) Bs.length (coordL p n Bs M) i •
      decMat (decFp p) n n (Bs.getD i []) = decMat (decFp p) n n M := by
  set A : FMat := (List.range (n * n)).map fun r => Bs.map fun B => [GroupIso.GroupIsoSec.ModAlg.velt
    (flatM p n B) r]
  have hA : ∀ v : Fin Bs.length → ZMod p, decMat (decFp p) (n * n) Bs.length A *ᵥ v =
      ∑ i, v i • decVec (decFp p) (n * n) (flatM p n (Bs.getD i [])) := by
    intro v
    funext r
    simp only [mulVec, dotProduct, decMat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A]
    rw [getD_map_range _ _ _ r.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, mul_comm,
      List.getD_eq_getElem _ _ i.2]
    rfl
  have hmat : ∀ v : Fin Bs.length → ZMod p,
      matOfVec (∑ i, v i • decVec (decFp p) (n * n) (flatM p n (Bs.getD i []))) =
        ∑ i, v i • decMat (decFp p) n n (Bs.getD i []) := by
    intro v
    rw [show matOfVec (∑ i, v i • decVec (decFp p) (n * n) (flatM p n (Bs.getD i []))) =
      matOfVecL (∑ i, v i • decVec (decFp p) (n * n) (flatM p n (Bs.getD i []))) from rfl,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    exact congrArg _ (matOfVec_flatM _)
  obtain ⟨c, hc⟩ := h
  have hex : ∃ x : Fin Bs.length → ZMod p,
      decMat (decFp p) (n * n) Bs.length A *ᵥ x = decVec (decFp p) (n * n) (flatM p n M) := by
    refine ⟨c, ?_⟩
    apply W17FMaps.matOfVecL_injective
    change matOfVec (decMat (decFp p) (n * n) Bs.length A *ᵥ c) =
      matOfVec (decVec (decFp p) (n * n) (flatM p n M))
    rw [hA, hmat, hc, matOfVec_flatM]
  cases hs : FpLA.solve p (n * n) Bs.length A (flatM p n M) with
  | none => exact absurd hs ((FpLA.solve_eq_none_iff _ _ _ _).not.2 (not_not.2 hex))
  | some x =>
    have hx := (FpLA.solve_some hs).1
    have hco : coordL p n Bs M = x := by
      rw [coordL]; simp only [A] at hs; rw [hs]; rfl
    rw [hco, ← hmat, ← hA, hx, matOfVec_flatM]

end Coord

end GroupIso.W18FMaps
