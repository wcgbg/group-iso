import GroupIso.ThreeTensor.F1Tens.CanonAmp
import GroupIso.Cited.Algorithmic.IQS18
import GroupIso.MTC.Alg.Arith

/-!
# Computing the canonical common zero block over `F_q`

The running-time part of `tensor:g7-canonical-boundary` (proof of `tensor:g7-canonical-boundary`), over every finite field `F_q` (a `FieldPres`), for `𝓑 ≤ Hom(F_q^n, F_q^m)`
spanned by listed `m × n` matrices: one call of the maximum-deficiency algorithm of [IQS18,
Theorem 1.5 and Corollary 1.7(2)] (the cited axiom `Cited.iqs18_maxDeficiency`) on the amplified
space of `CanonAmp.lean`.

* `ampM`, `ampAll`: the amplified `N × N` matrices `embB i' ∘ B ∘ projB i`, for `k = n + 1`
  domain blocks, `k + 1` codomain blocks and `N = k n + (k + 1) m` (zero padding).
* `basisQ`: a basis of their span (`FqLA.spanBasis` on flattened matrices), as the cited
  algorithm takes a basis.
* `gensU`: the blocks `projB i t` of the returned vectors `t`, which span `U(T)`; `imgsU`: the
  vectors `B u`, which span `𝓑(U(T))`.
* `canonAlg_spec`: the output is the canonical pair `(U, 𝓑(U))`, `U` the smallest minimizer of
  `codim U + dim 𝓑(U)` (`isSmallestMin_Uof_of_max`).

The polynomial-time certificate is in `CanonPoly.lean`.
-/

namespace GroupIso.ThreeTensor.F1Tens

open GroupIso Matrix Module Turing.MultiTapeTM
open GroupIso.MTC.Alg (entry mulVecR decVec_mulVecR)

/-! ### Instances -/

/-- An instance of the canonical common zero block: the field `F_q`, `n = dim V`, `m = dim W`,
`m × n` matrices spanning `𝓑 ≤ Hom(V, W)`, and a unary budget. -/
structure BoundaryInst where
  /-- The field `F_q`. -/
  field : FieldPres
  /-- `n = dim V`. -/
  n : ℕ
  /-- `m = dim W`. -/
  m : ℕ
  /-- Matrices spanning `𝓑`. -/
  mats : List FMat
  /-- A unary budget of at least `q`. -/
  budget : ℕ

namespace BoundaryInst

/-- Instances as tuples. -/
def equivTuple : BoundaryInst ≃ (ℕ × List ℕ) × ℕ × ℕ × List FMat × ℕ where
  toFun I := ((I.field.p, I.field.poly), I.n, I.m, I.mats, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
noncomputable def enc : BoundaryInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair (encPair encUnary (encList encUnary))
      (encPair encUnary (encPair encUnary (encPair (encList QTMTInst.encFMat) encUnary))))

/-- The encoding of answers: generators of `U` and of `𝓑(U)`. -/
abbrev encOut : List FVec × List FVec ↪ List Bool :=
  encPair (encList QTMTInst.encFVec) (encList QTMTInst.encFVec)

variable (I : BoundaryInst)

/-- The decoded matrices, as linear maps `F_q^n → F_q^m`. -/
noncomputable def maps : Set ((Fin I.n → I.field.K) →ₗ[I.field.K] (Fin I.m → I.field.K)) :=
  {f | ∃ B ∈ I.mats, (decMat I.field.dec I.m I.n B).mulVecLin = f}

/-- The space `𝓑` spanned by the listed matrices. -/
noncomputable def space : Submodule I.field.K ((Fin I.n → I.field.K) →ₗ[I.field.K] (Fin I.m → I.field.K)) :=
  Submodule.span I.field.K I.maps

/-- Validity: a valid field presentation and `q ≤ budget`. -/
def Valid : Prop := I.field.Valid ∧ I.field.q ≤ I.budget

/-- The specification: the first list spans the smallest minimizer `U` of `codim U + dim 𝓑(U)`,
and the second spans `𝓑(U)`. -/
def Spec (out : List FVec × List FVec) : Prop :=
  ∀ [Fact I.field.p.Prime] [Fact (Irreducible I.field.toPoly)], IsSmallestMin I.space (spanVecs I.field.dec I.n out.1) ∧
    spanVecs I.field.dec I.m out.2 = img I.space (spanVecs I.field.dec I.n out.1)

end BoundaryInst

/-! ### The algorithm -/

/-- The amplified `N × N` matrix with `B` in block `(i', i)`: entry `(r, c)` is
`B_{r - i' m, c - i n}` for `r` in row block `i'` and `c` in column block `i`, zero otherwise. -/
def ampM (N n m i i' : ℕ) (B : FMat) : FMat :=
  (List.range N).map fun r => (List.range N).map fun c =>
    if i' * m ≤ r then if r < i' * m + m then if i * n ≤ c then if c < i * n + n then
      entry B (r - i' * m) (c - i * n) else [] else [] else [] else []

/-- All amplified matrices: `B` in every block `(i', i)`, `i < k`, `i' < k + 1`. -/
def ampAll (N n m k : ℕ) (Ms : List FMat) : List FMat :=
  Ms.flatMap fun B => (List.range k).flatMap fun i => (List.range (k + 1)).map fun i' =>
    ampM N n m i i' B

/-- An `N × N` matrix flattened to a vector of length `N²` (index `N r + c` at `s`, read as
`(s / N, s % N)`). -/
def flatQ (N : ℕ) (A : FMat) : FVec := (List.range (N * N)).map fun s => entry A (s / N) (s % N)

/-- A vector of length `N²` as an `N × N` matrix. -/
def unflatQ (N : ℕ) (v : FVec) : FMat :=
  (List.range N).map fun r => (List.range N).map fun c => v.getD (N * r + c) []

/-- A basis of the span of listed `N × N` matrices over `F_q`. -/
def basisQ (F : FieldPres) (N : ℕ) (L : List FMat) : List FMat :=
  (FqLA.spanBasis F (N * N) (L.map (flatQ N))).map (unflatQ N)

/-- The padded size `N = k n + (k + 1) m` with `k = n + 1`. -/
abbrev sizeN (n m : ℕ) : ℕ := (n + 1) * n + (n + 2) * m

/-- The instance of the cited algorithm: the amplified space, by a basis. -/
abbrev ampInst (I : BoundaryInst) : MatSpaceInst :=
  ⟨I.field, sizeN I.n I.m, basisQ I.field (sizeN I.n I.m)
    (ampAll (sizeN I.n I.m) I.n I.m (I.n + 1) I.mats), I.budget⟩

/-- The blocks `projB i t`, `i < k`, of the listed vectors `t`. -/
def gensU (n k : ℕ) (T : List FVec) : List FVec :=
  T.flatMap fun t => (List.range k).map fun i => (List.range n).map fun c => t.getD (i * n + c) []

/-- The vectors `B u` for the listed matrices `B` and vectors `u`. -/
def imgsU (F : FieldPres) (m n : ℕ) (Ms : List FMat) (G : List FVec) : List FVec :=
  Ms.flatMap fun B => G.map fun u => mulVecR F m n B u

/-- **The canonical common zero block**, from one call of the maximum-deficiency algorithm
`iqs`. -/
def canonAlg (iqs : MatSpaceInst → List FVec) (I : BoundaryInst) : List FVec × List FVec :=
  (gensU I.n (I.n + 1) (iqs (ampInst I)),
    imgsU I.field I.m I.n I.mats (gensU I.n (I.n + 1) (iqs (ampInst I))))

/-! ### Decoding -/

section Decode

variable {F : FieldPres}

/-- The decoded entry of `ampM`. -/
theorem dec_ampM_entry (N n m i i' : ℕ) (B : FMat) {r c : ℕ} (hr : r < N) (hc : c < N) :
    F.dec (((ampM N n m i i' B).getD r []).getD c []) =
      if i' * m ≤ r ∧ r < i' * m + m then
        (if i * n ≤ c ∧ c < i * n + n then F.dec (entry B (r - i' * m) (c - i * n)) else 0)
      else 0 := by
  rw [ampM, MTC.Alg.getD_getD_map_range _ _ _ _ hr hc]
  split_ifs <;> first | rfl | simp_all

/-- The coordinates `i n + c'` of block `i`. -/
def blockEmb (N n i : ℕ) (hi : i * n + n ≤ N) : Fin n ↪ Fin N :=
  ⟨fun c' => ⟨i * n + c'.1, by have := c'.2; omega⟩, fun a b h => Fin.ext (by
    have := congrArg Fin.val h
    simp only at this
    omega)⟩

@[simp] theorem blockEmb_val {N n i : ℕ} (hi : i * n + n ≤ N) (c' : Fin n) :
    (blockEmb N n i hi c').1 = i * n + c'.1 := rfl

/-- Reindexing a sum over a block of coordinates. -/
theorem sum_block {K : Type*} [CommRing K] {N n i : ℕ} (hi : i * n + n ≤ N) (g : Fin n → K)
    (y : Fin N → K) :
    (∑ c : Fin N, if h : i * n ≤ c.1 ∧ c.1 < i * n + n then g ⟨c.1 - i * n, by omega⟩ * y c
      else 0) = ∑ c' : Fin n, g c' * y ⟨i * n + c'.1, by have := c'.2; omega⟩ := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (blockEmb N n i hi))),
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun c' _ => ?_
    have h : i * n ≤ (blockEmb N n i hi c').1 ∧ (blockEmb N n i hi c').1 < i * n + n := by
      rw [blockEmb_val]; have := c'.2; omega
    simp only [h]
    exact congrArg₂ (· * ·) (congrArg g (Fin.ext (by simp))) (congrArg y (Fin.ext (by simp)))
  · intro c _ hc
    have h : ¬ (i * n ≤ c.1 ∧ c.1 < i * n + n) := by
      rintro ⟨h1, h2⟩
      exact hc (Finset.mem_map.2 ⟨⟨c.1 - i * n, by omega⟩, Finset.mem_univ _,
        Fin.ext (by rw [blockEmb_val]; show i * n + (c.1 - i * n) = c.1; omega)⟩)
    simp only [h, ↓reduceDIte]

/-- **The amplified matrix acts as `embB i' ∘ B ∘ projB i`.** -/
theorem ampM_mulVec [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] (N n m i i' : ℕ) (B : FMat) (hi : i * n + n ≤ N) (y : Fin N → F.K) :
    decMat F.dec N N (ampM N n m i i' B) *ᵥ y =
      embB N m i' (decMat F.dec m n B *ᵥ projB N n i y) := by
  funext r
  rw [embB_apply]
  simp only [Matrix.mulVec, dotProduct, decMat]
  have hent : ∀ c : Fin N, F.dec (((ampM N n m i i' B).getD r []).getD c []) * y c =
      if i' * m ≤ r.1 ∧ r.1 < i' * m + m then
        (if h : i * n ≤ c.1 ∧ c.1 < i * n + n then
          F.dec (entry B (r.1 - i' * m) (c.1 - i * n)) * y c else 0) else 0 := by
    intro c
    rw [dec_ampM_entry N n m i i' B r.2 c.2]
    split_ifs <;> simp
  simp_rw [hent]
  by_cases hr : i' * m ≤ r.1 ∧ r.1 < i' * m + m
  · simp only [hr, and_self, ↓reduceDIte, ↓reduceIte]
    rw [sum_block hi (fun c' => F.dec (entry B (r.1 - i' * m) c'.1)) y]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have hc' : i * n + c'.1 < N := by have := c'.2; omega
    rw [projB_apply]
    simp only [hc', ↓reduceDIte]
    rfl
  · simp [hr]

/-- Flattening of matrices, `M ↦ (M_{s / N, s % N})_s`. -/
noncomputable def flatL (K : Type*) [CommRing K] (N : ℕ) :
    Matrix (Fin N) (Fin N) K ≃ₗ[K] (Fin (N * N) → K) :=
  (LinearEquiv.curry K K (Fin N) (Fin N)).symm.trans
    (LinearEquiv.funCongrLeft K K finProdFinEquiv.symm)

theorem flatL_apply {K : Type*} [CommRing K] {N : ℕ} (M : Matrix (Fin N) (Fin N) K)
    (s : Fin (N * N)) :
    flatL K N M s = M (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 := rfl

theorem val_symm_fst' {N : ℕ} (s : Fin (N * N)) : ((finProdFinEquiv.symm s).1 : ℕ) = s / N := by
  simp [finProdFinEquiv_symm_apply, Fin.coe_divNat]

theorem val_symm_snd' {N : ℕ} (s : Fin (N * N)) : ((finProdFinEquiv.symm s).2 : ℕ) = s % N := by
  simp [finProdFinEquiv_symm_apply, Fin.coe_modNat]

theorem decVec_flatQ (N : ℕ) (A : FMat) :
    decVec F.dec (N * N) (flatQ N A) = flatL F.K N (decMat F.dec N N A) := by
  funext s
  rw [flatL_apply]
  simp only [decVec, flatQ, decMat]
  rw [FqLA.getD_map_range _ _ _ s.2, val_symm_fst', val_symm_snd']
  rfl

theorem decMat_unflatQ (N : ℕ) (v : FVec) :
    decMat F.dec N N (unflatQ N v) = (flatL F.K N).symm (decVec F.dec (N * N) v) := by
  rw [LinearEquiv.eq_symm_apply]
  funext s
  rw [flatL_apply]
  simp only [decVec, unflatQ, decMat]
  rw [MTC.Alg.getD_getD_map_range _ _ _ _ (finProdFinEquiv.symm s).1.2
    (finProdFinEquiv.symm s).2.2, val_symm_fst', val_symm_snd', Nat.div_add_mod]

/-- The decoded matrices of a list. -/
def decSetQ (F : FieldPres) (N : ℕ) (L : List FMat) : Set (Matrix (Fin N) (Fin N) F.K) :=
  {M | ∃ B ∈ L, decMat F.dec N N B = M}

/-- **The basis spans the same space.** -/
theorem span_basisQ (hF : F.Valid) (N : ℕ) (L : List FMat) :
    Submodule.span F.K (decSetQ F N (basisQ F N L)) = Submodule.span F.K (decSetQ F N L) := by
  have h1 : decSetQ F N (basisQ F N L) = (flatL F.K N).symm ''
      {w | ∃ v ∈ FqLA.spanBasis F (N * N) (L.map (flatQ N)), decVec F.dec (N * N) v = w} := by
    ext M
    simp only [decSetQ, basisQ, List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, (decMat_unflatQ N v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, decMat_unflatQ N v⟩
  have h2 : decSetQ F N L = (flatL F.K N).symm ''
      {w | ∃ v ∈ L.map (flatQ N), decVec F.dec (N * N) v = w} := by
    ext M
    simp only [decSetQ, List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, by rw [decVec_flatQ, LinearEquiv.symm_apply_apply]⟩
    · rintro ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, rfl⟩
      exact ⟨B, hB, by rw [decVec_flatQ, LinearEquiv.symm_apply_apply]⟩
  rw [h1, h2, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span, ← Submodule.map_span]
  congr 1
  exact FqLA.spanBasis_span hF (N * N) (L.map (flatQ N))

/-- **The basis is linearly independent.** -/
theorem linearIndependent_basisQ (hF : F.Valid) (N : ℕ) (L : List FMat) :
    LinearIndependent F.K fun i : Fin (basisQ F N L).length =>
      decMat F.dec N N (basisQ F N L)[i] := by
  have h := (FqLA.spanBasis_linearIndependent hF (N * N) (L.map (flatQ N))).map'
    (flatL F.K N).symm.toLinearMap (LinearEquiv.ker _)
  have hl : (basisQ F N L).length = (FqLA.spanBasis F (N * N) (L.map (flatQ N))).length := by
    simp [basisQ]
  have key : (fun i : Fin (basisQ F N L).length => decMat F.dec N N (basisQ F N L)[i]) =
      (⇑(flatL F.K N).symm.toLinearMap ∘
        fun i => decVec F.dec (N * N) (FqLA.spanBasis F (N * N) (L.map (flatQ N)))[i]) ∘
          Fin.cast hl := by
    funext i
    simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [← decMat_unflatQ]
    simp only [basisQ]
    exact congrArg (decMat F.dec N N) (List.getElem_map _)
  rw [key]
  exact h.comp _ (Fin.cast_injective hl)

theorem wf_unflatQ {p f N : ℕ} {v : FVec} (hv : WellFormedVec p f (N * N) v) :
    WellFormedMat p f N N (unflatQ N v) := by
  refine ⟨by simp [unflatQ], fun r hr => ?_⟩
  simp only [unflatQ, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨j, hj, rfl⟩ := he
  have hk : N * i + j < v.length := by
    rw [hv.1]
    calc N * i + j < N * i + N := by omega
      _ = N * (i + 1) := by ring
      _ ≤ N * N := Nat.mul_le_mul_left _ hi
  rw [List.getD_eq_getElem _ _ hk]
  exact hv.2 _ (List.getElem_mem hk)

end Decode

/-! ### Image spans -/

section Span

variable {K : Type*} [Field K] {n m : ℕ}

/-- `𝓑(span G) = span {B g}` for `𝓑 = span S`. -/
theorem img_span_span (S : Set ((Fin n → K) →ₗ[K] (Fin m → K))) (G : Set (Fin n → K)) :
    img (Submodule.span K S) (Submodule.span K G) =
      Submodule.span K {w | ∃ B ∈ S, ∃ g ∈ G, B g = w} := by
  apply le_antisymm
  · refine iSup_le fun A => ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨A, hA⟩ := A
    simp only
    induction hA using Submodule.span_induction with
    | mem B hB =>
      induction hu using Submodule.span_induction with
      | mem g hg => exact Submodule.subset_span ⟨B, hB, g, hg, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
    | zero => simp
    | add A A' _ _ hA hA' => rw [LinearMap.add_apply]; exact Submodule.add_mem _ hA hA'
    | smul a A _ hA => rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ a hA
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨B, hB, g, hg, rfl⟩
    exact Submodule.mem_iSup_of_mem (p := fun A : Submodule.span K S =>
      (Submodule.span K G).map (A : (Fin n → K) →ₗ[K] (Fin m → K)))
      ⟨B, Submodule.subset_span hB⟩ (Submodule.mem_map_of_mem (Submodule.subset_span hg))

/-- Image spans of two matrix sets with the same span agree. -/
theorem span_mulVec_eq {N : ℕ} {S₁ S₂ : Set (Matrix (Fin N) (Fin N) K)}
    (h : Submodule.span K S₁ = Submodule.span K S₂) (U : Submodule K (Fin N → K)) :
    Submodule.span K {w | ∃ B ∈ S₁, ∃ u ∈ U, B *ᵥ u = w} =
      Submodule.span K {w | ∃ B ∈ S₂, ∃ u ∈ U, B *ᵥ u = w} := by
  have key : ∀ {S S' : Set (Matrix (Fin N) (Fin N) K)}, S ⊆ Submodule.span K S' →
      Submodule.span K {w | ∃ B ∈ S, ∃ u ∈ U, B *ᵥ u = w} ≤
        Submodule.span K {w | ∃ B ∈ S', ∃ u ∈ U, B *ᵥ u = w} := by
    intro S S' hS
    refine Submodule.span_le.2 ?_
    rintro _ ⟨B, hB, u, hu, rfl⟩
    have hB' := hS hB
    clear hB
    induction hB' using Submodule.span_induction with
    | mem B hB => exact Submodule.subset_span ⟨B, hB, u, hu, rfl⟩
    | zero => simp
    | add A A' _ _ hA hA' => rw [Matrix.add_mulVec]; exact Submodule.add_mem _ hA hA'
    | smul a A _ hA => rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ a hA
  exact le_antisymm (key (h ▸ Submodule.subset_span)) (key (h.symm ▸ Submodule.subset_span))

end Span

/-! ### Correctness -/

section Correct

variable {I : BoundaryInst} [Fact I.field.p.Prime] [Fact (Irreducible I.field.toPoly)]

/-- The decoded amplified matrices act as `embB i' ∘ B ∘ projB i`. -/
theorem decSet_ampAll_mulVec (U : Submodule I.field.K (Fin (sizeN I.n I.m) → I.field.K)) :
    {w | ∃ B ∈ decSetQ I.field (sizeN I.n I.m)
        (ampAll (sizeN I.n I.m) I.n I.m (I.n + 1) I.mats), ∃ u ∈ U, B *ᵥ u = w} =
      {x | ∃ B ∈ I.maps, ∃ i : Fin (I.n + 1), ∃ i' : Fin (I.n + 1 + 1), ∃ t ∈ U,
        embB (sizeN I.n I.m) I.m i' (B (projB (sizeN I.n I.m) I.n i t)) = x} := by
  ext x
  simp only [decSetQ, ampAll, List.mem_flatMap, List.mem_map, List.mem_range,
    Set.mem_ofPred_eq, BoundaryInst.maps]
  constructor
  · rintro ⟨_, ⟨A, ⟨B, hB, i, hi, i', hi', rfl⟩, rfl⟩, u, hu, rfl⟩
    have hle : i * I.n + I.n ≤ sizeN I.n I.m := by
      have : (i + 1) * I.n ≤ (I.n + 1) * I.n := Nat.mul_le_mul_right _ hi
      simp only [sizeN]; rw [add_mul, one_mul] at this; omega
    exact ⟨_, ⟨B, hB, rfl⟩, ⟨i, hi⟩, ⟨i', hi'⟩, u, hu, (ampM_mulVec _ _ _ _ _ _ hle u).symm⟩
  · rintro ⟨_, ⟨B, hB, rfl⟩, i, i', t, ht, rfl⟩
    have hle : i.1 * I.n + I.n ≤ sizeN I.n I.m := by
      have : (i.1 + 1) * I.n ≤ (I.n + 1) * I.n := Nat.mul_le_mul_right _ i.2
      simp only [sizeN]; rw [add_mul, one_mul] at this; omega
    exact ⟨_, ⟨_, ⟨B, hB, i, i.2, i', i'.2, rfl⟩, rfl⟩, t, ht, ampM_mulVec _ _ _ _ _ _ hle t⟩

/-- The image span of the cited instance is the amplified image. -/
theorem img_ampInst (hF : I.field.Valid) (U : Submodule I.field.K (Fin (sizeN I.n I.m) → I.field.K)) :
    (ampInst I).img U = ampImg I.maps (sizeN I.n I.m) (I.n + 1) U := by
  have hm : ∀ B, B ∈ (ampInst I).mats ↔
      B ∈ decSetQ I.field (sizeN I.n I.m) (basisQ I.field (sizeN I.n I.m)
        (ampAll (sizeN I.n I.m) I.n I.m (I.n + 1) I.mats)) := fun B => by
    simp [MatSpaceInst.mats, ampInst, decSetQ]
  have e1 : (ampInst I).img U = Submodule.span I.field.K
      {w | ∃ B ∈ decSetQ I.field (sizeN I.n I.m) (basisQ I.field (sizeN I.n I.m)
        (ampAll (sizeN I.n I.m) I.n I.m (I.n + 1) I.mats)), ∃ u ∈ U, B *ᵥ u = w} := by
    simp only [MatSpaceInst.img, hm]
  rw [e1, span_mulVec_eq (span_basisQ hF _ _) U, decSet_ampAll_mulVec]
  rfl

/-- The generators `gensU` span `U(T)`. -/
theorem spanVecs_gensU (N n k : ℕ) (hN : k * n ≤ N) {K : Type*} [Field K] (dec : FElt → K)
    (T : List FVec) :
    spanVecs dec n (gensU n k T) = Uof N n k (spanVecs dec N T) := by
  have hblk : ∀ t (i : Fin k), decVec dec n ((List.range n).map fun c => t.getD (i * n + c) []) =
      projB N n i (decVec dec N t) := by
    intro t i
    funext c
    have hc : (i : ℕ) * n + c < N := by
      have : ((i : ℕ) + 1) * n ≤ k * n := Nat.mul_le_mul_right _ i.2
      rw [add_mul, one_mul] at this; have := c.2; omega
    rw [projB_apply]
    simp only [hc, ↓reduceDIte, decVec]
    rw [FqLA.getD_map_range _ _ _ c.2]
  simp only [Uof, spanVecs, Submodule.map_span, ← Submodule.span_iUnion]
  congr 1
  ext x
  simp only [gensU, List.mem_flatMap, List.mem_map, List.mem_range, Set.mem_ofPred_eq,
    Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, i, hi, rfl⟩, rfl⟩
    exact ⟨⟨i, hi⟩, _, ⟨t, ht, rfl⟩, (hblk t ⟨i, hi⟩).symm⟩
  · rintro ⟨i, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨_, ⟨t, ht, i, i.2, rfl⟩, hblk t i⟩

/-- The vectors `imgsU` span `𝓑(U)`. -/
theorem spanVecs_imgsU (hF : I.field.Valid) (G : List FVec) :
    spanVecs I.field.dec I.m (imgsU I.field I.m I.n I.mats G) =
      img I.space (spanVecs I.field.dec I.n G) := by
  rw [BoundaryInst.space, spanVecs, spanVecs, img_span_span]
  congr 1
  ext x
  simp only [imgsU, List.mem_flatMap, List.mem_map, Set.mem_ofPred_eq, BoundaryInst.maps]
  constructor
  · rintro ⟨_, ⟨B, hB, u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨B, hB, rfl⟩, _, ⟨u, hu, rfl⟩, (decVec_mulVecR hF _ _ _ _).symm⟩
  · rintro ⟨_, ⟨B, hB, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨B, hB, u, hu, rfl⟩, decVec_mulVecR hF _ _ _ _⟩

omit [Fact I.field.p.Prime] [Fact (Irreducible I.field.toPoly)] in
/-- **The cited instance is valid.** -/
theorem ampInst_valid (hI : I.Valid) : (ampInst I).Valid := by
  refine ⟨hI.1, fun B hB => ?_, ?_, hI.2⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hB
    exact wf_unflatQ (FqLA.spanBasis_wellFormed hI.1 _ _ v hv)
  · exact linearIndependent_basisQ hI.1 _ _

omit [Fact I.field.p.Prime] [Fact (Irreducible I.field.toPoly)] in
/-- **Correctness of `canonAlg`** (`tensor:g7-canonical-boundary`), when `iqs` meets the specification of
the cited maximum-deficiency algorithm. -/
theorem canonAlg_spec {iqs : MatSpaceInst → List FVec}
    (hiqs : ∀ J : MatSpaceInst, J.Valid → J.Spec (iqs J)) (I : BoundaryInst) (hI : I.Valid) :
    I.Spec (canonAlg iqs I) := by
  intro _ _
  have hNn : (I.n + 1) * I.n ≤ sizeN I.n I.m := Nat.le_add_right _ _
  have hNm : (I.n + 1 + 1) * I.m ≤ sizeN I.n I.m := Nat.le_add_left _ _
  have hspec := (hiqs _ (ampInst_valid hI)).2
  set T := spanVecs I.field.dec (sizeN I.n I.m) (iqs (ampInst I))
  have hmax : ∀ T' : Submodule I.field.K (Fin (sizeN I.n I.m) → I.field.K),
      (finrank I.field.K T' : ℤ) - finrank I.field.K (ampImg I.maps (sizeN I.n I.m) (I.n + 1) T') ≤
        (finrank I.field.K T : ℤ) -
          finrank I.field.K (ampImg I.maps (sizeN I.n I.m) (I.n + 1) T) := by
    intro T'
    have := hspec T'
    simp only [MatSpaceInst.deficiency] at this
    rw [img_ampInst hI.1, img_ampInst hI.1] at this
    exact this
  have hmin := isSmallestMin_Uof_of_max I.maps (by omega) hNn hNm T hmax
  have hU : spanVecs I.field.dec I.n (canonAlg iqs I).1 = Uof (sizeN I.n I.m) I.n (I.n + 1) T :=
    spanVecs_gensU _ _ _ hNn _ _
  refine ⟨?_, ?_⟩
  · rw [hU]
    exact hmin
  · exact spanVecs_imgsU hI.1 _

end Correct

end GroupIso.ThreeTensor.F1Tens
