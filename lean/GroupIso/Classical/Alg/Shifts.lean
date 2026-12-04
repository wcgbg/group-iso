import GroupIso.Classical.Alg.Defs
import GroupIso.Classical.Alg.Det
import GroupIso.MTC.Alg.Digits
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# Simultaneous scalar ambiguities: the algorithm

The algorithmic part of `family:scalar-shifts` (proof of `family:scalar-shifts`): for
`A_j, B_j ∈ Mat(n, K)`, `j < s`, list every tuple `λ ∈ K^s` whose common scalar eigenspace
`E_λ = {X : X A_j - B_j X = λ_j X for all j}` is nonzero, in `|K| poly(n, s, log |K|)` operations.

The algorithm follows the proof: "successively intersect each current subspace with
`ker(L_j - λ I)` for every `λ ∈ K`, discarding zero intersections", `L_j(X) = X A_j - B_j X`. The
state after `j` steps lists the prefixes `μ ∈ K^j` with `E_μ ≠ 0`, each with a basis of `E_μ`
(`n × n` matrices). One step (`shiftStep`) extends every prefix by every field element `c`
(`fieldElems`, the `q` elements of `F_q` numbered by `MTC.Alg.ptL`) and computes a basis of
`E_μ ∩ ker(L_j - c)` (`isectL`): a basis of the kernel of the `n² × r` matrix of
`y ↦ (L_j - c)(Σ_k y_k X_k)`, mapped through `y ↦ Σ_k y_k X_k`. "Distinct eigenspaces have
independent sum", so at most `n²` prefixes survive each step (`family_scalar_shifts`); the list
is cut to `n²` entries, which changes nothing on valid inputs and bounds the state on all inputs.

**Correctness**: `shiftAlg_spec`, against `ShiftInst.Spec`.
-/

namespace GroupIso.Classical.Alg

open GroupIso.FqLA GroupIso.MTC.Alg Matrix

variable (F : FieldPres)

/-! ### Definitions -/

/-- The unit matrix `E_{ab}` of size `n`, in normal form. -/
def unitMatL (n a b : ℕ) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    rd F (if i = a then (if j = b then [1] else []) else [])

/-- The standard basis `E_{t / n, t % n}`, `t < n²`, of `Mat(n, K)`. -/
def stdBasisL (n : ℕ) : List FMat := (List.range (n * n)).map fun t => unitMatL F n (t / n) (t % n)

/-- `X A - B X - c X` from the products `XA = X A` and `BX = B X`, in normal form. -/
def shiftCore (n : ℕ) (XA BX X : FMat) (c : FElt) : FMat :=
  (List.range n).map fun a => (List.range n).map fun b =>
    subE F (subE F (entry XA a b) (entry BX a b)) (mulE F c (entry X a b))

/-- `(L - c)(X) = X A - B X - c X`. -/
def shiftL (n : ℕ) (A B : FMat) (c : FElt) (X : FMat) : FMat :=
  shiftCore F n (matMul F n X A) (matMul F n B X) X c

/-- The `n² × r` matrix whose column `k` is the row-major vectorization of the `k`-th matrix. -/
def colsToMat (n : ℕ) (Ls : List FMat) : FMat :=
  (List.range (n * n)).map fun t => Ls.map fun Y => entry Y (t / n) (t % n)

/-- The linear combination `Σ_k y_k X_k` of the matrices of `V`, in normal form. -/
def combL (n : ℕ) (V : List FMat) (y : FVec) : FMat :=
  (List.range n).map fun a => (List.range n).map fun b =>
    dotE F V.length y (V.map fun X => entry X a b)

/-- A basis of `span V ∩ ker(L - c)`, for `V` a basis: the images under `y ↦ Σ_k y_k X_k` of a
basis of the kernel of `y ↦ (L - c)(Σ_k y_k X_k)` (at most `n²` of them). -/
def isectL (n : ℕ) (A B : FMat) (c : FElt) (V : List FMat) : List FMat :=
  ((kernel F (n * n) V.length (colsToMat n (V.map (shiftL F n A B c)))).map
    (combL F n V)).take (n * n)

/-- The extensions `(μ c, E_μ ∩ ker(L - c))` of one entry `(μ, basis of E_μ)` with nonzero
intersection. -/
def extendL (n : ℕ) (A B : FMat) (elems : List FElt) (e : FVec × List FMat) :
    List (FVec × List FMat) :=
  (elems.map fun c => (e.1 ++ [c], isectL F n A B c e.2)).filter fun e' => !e'.2.isEmpty

/-- One step of the algorithm, for the pair `(A_j, B_j)`, cut to `n²` entries. -/
def shiftStep (n : ℕ) (A B : List FMat) (elems : List FElt) (st : List (FVec × List FMat))
    (j : ℕ) : List (FVec × List FMat) :=
  (st.flatMap (extendL F n (A.getD j []) (B.getD j []) elems)).take (n * n)

/-- The elements of `F_q`, as the points of `F_q^1` with numbers below `min budget q`. -/
def fieldElems (budget : ℕ) : List FElt :=
  (List.range (capPow F.p F.deg budget)).map fun i => rd F ((ptL F 1 i).getD 0 [])

/-- The initial state: the empty prefix with the standard basis of `Mat(n, K)` (none if `n = 0`). -/
def shiftInit (n : ℕ) : List (FVec × List FMat) :=
  [(([] : FVec), stdBasisL F n)].filter fun e => !e.2.isEmpty

/-- **The algorithm** of `family:scalar-shifts` on the tuple form of an instance. -/
def shiftAlgT (t : ShiftInst.Tuple) : List FVec :=
  ((List.range t.2.2.1.length).foldl
    (shiftStep ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.1 t.2.2.2.1 (fieldElems ⟨t.1.1, t.1.2⟩ t.2.2.2.2))
    (shiftInit ⟨t.1.1, t.1.2⟩ t.2.1)).map Prod.fst

/-- **The algorithm** of `family:scalar-shifts`. -/
def shiftAlg (I : ShiftInst) : List FVec := shiftAlgT (ShiftInst.equivTuple I)

/-- `V` decodes to a basis of `E`. -/
def IsBasisL (n : ℕ) (V : List FMat) (E : Submodule F.K (Matrix (Fin n) (Fin n) F.K)) : Prop :=
  LinearIndependent F.K (fun k : Fin V.length => decMat F.dec n n V[k]) ∧
    Submodule.span F.K (Set.range fun k : Fin V.length => decMat F.dec n n V[k]) = E

/-! ### Families indexed by lists -/

/-- A family indexed by a mapped list is the family of the images, reindexed. -/
theorem family_map {α β M : Type*} (L : List α) (f : α → β) (g : β → M) :
    (fun k : Fin (L.map f).length => g (L.map f)[k]) =
      (fun k : Fin L.length => g (f L[k])) ∘ finCongr (List.length_map f) := by
  funext k
  simp

theorem linearIndependent_map_iff {R M α β : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (L : List α) (f : α → β) (g : β → M) :
    LinearIndependent R (fun k : Fin (L.map f).length => g (L.map f)[k]) ↔
      LinearIndependent R (fun k : Fin L.length => g (f L[k])) := by
  rw [family_map]
  exact linearIndependent_equiv _

theorem range_map_eq {α β M : Type*} (L : List α) (f : α → β) (g : β → M) :
    Set.range (fun k : Fin (L.map f).length => g (L.map f)[k]) =
      Set.range (fun k : Fin L.length => g (f L[k])) := by
  rw [family_map, Set.range_comp, Set.range_eq_univ.2 (finCongr _).surjective, Set.image_univ]

/-! ### Correctness of one intersection -/

section Decode

variable {F}

theorem decMat_combL (hF : F.Valid) (n : ℕ) (V : List FMat) (y : FVec) :
    decMat F.dec n n (combL F n V y) =
      ∑ k : Fin V.length, decVec F.dec V.length y k • decMat F.dec n n V[k] := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [decMat, combL, getD_getD_map_range _ _ _ _ a.2 b.2, dec_dotE hF, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [decVec, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  rfl

theorem decMat_shiftL [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] (hF : F.Valid) (n : ℕ) (A B : FMat) (c : FElt) (X : FMat) :
    decMat F.dec n n (shiftL F n A B c X) =
      shiftOp (decMat F.dec n n A) (decMat F.dec n n B) (decMat F.dec n n X) -
        F.dec c • decMat F.dec n n X := by
  ext a b
  rw [decMat, shiftL, shiftCore, getD_getD_map_range _ _ _ _ a.2 b.2, dec_subE hF, dec_subE hF,
    dec_mulE hF]
  have h1 := congrFun (congrFun (decMat_matMul hF n X A) a) b
  have h2 := congrFun (congrFun (decMat_matMul hF n B X) a) b
  simp only [decMat] at h1 h2
  simp only [entry, h1, h2, shiftOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, decMat]

/-- The matrix of `colsToMat` applied to `y` is the vectorization of `Σ_k y_k Y_k`. -/
theorem mulVec_colsToMat (n r : ℕ) (Ls : List FMat) (y : Fin r → F.K) (t : Fin (n * n)) :
    (decMat F.dec (n * n) r (colsToMat n Ls) *ᵥ y) t =
      (∑ k : Fin r, y k • decMat F.dec n n (Ls.getD k [])) t.divNat t.modNat := by
  rw [Matrix.sum_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  simp only [decMat, colsToMat]
  rw [getD_map_range _ _ _ t.2]
  have h := List.getD_map (l := Ls) (d := ([] : FMat)) (n := k)
    (fun Y => entry Y (t / n) (t % n))
  have h0 : entry ([] : FMat) (t / n) (t % n) = [] := rfl
  rw [h0] at h
  rw [h]
  rfl

theorem colsToMat_ker (n r : ℕ) (Ls : List FMat) (y : Fin r → F.K) :
    decMat F.dec (n * n) r (colsToMat n Ls) *ᵥ y = 0 ↔
      ∑ k : Fin r, y k • decMat F.dec n n (Ls.getD k []) = 0 := by
  constructor
  · intro h
    ext a b
    have := congrFun h (finProdFinEquiv (a, b))
    rw [mulVec_colsToMat, divNat_finProdFinEquiv, modNat_finProdFinEquiv] at this
    simpa using this
  · intro h
    funext t
    rw [mulVec_colsToMat, h]
    rfl

/-- **One intersection.** If `V` decodes to a basis of `E`, then `isectL c V` decodes to a basis
of `E ∩ ker(L - c)`. -/
theorem isectL_spec [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] (hF : F.Valid) {n : ℕ}
    {V : List FMat} {E : Submodule F.K (Matrix (Fin n) (Fin n) F.K)} (hV : IsBasisL F n V E)
    (A B : FMat) (c : FElt) :
    IsBasisL F n (isectL F n A B c V) (E ⊓ LinearMap.ker
      (shiftOp (decMat F.dec n n A) (decMat F.dec n n B) - F.dec c • LinearMap.id)) := by
  set X : Fin V.length → Matrix (Fin n) (Fin n) F.K := fun k => decMat F.dec n n V[k]
  set φ := Fintype.linearCombination F.K X
  set S := shiftOp (decMat F.dec n n A) (decMat F.dec n n B) - F.dec c • LinearMap.id
  set T := colsToMat n (V.map (shiftL F n A B c))
  set Y := kernel F (n * n) V.length T
  have hφinj : LinearMap.ker φ = ⊥ :=
    LinearMap.ker_eq_bot.2 ((linearIndependent_iff_injective_fintypeLinearCombination).1 hV.1)
  have hφrange : LinearMap.range φ = E := by
    rw [Fintype.range_linearCombination]; exact hV.2
  -- `y ↦ T y` is `S ∘ φ` in coordinates
  have hker : ∀ y : Fin V.length → F.K, decMat F.dec (n * n) V.length T *ᵥ y = 0 ↔
      S (φ y) = 0 := by
    intro y
    rw [colsToMat_ker]
    have hsum : ∑ k : Fin V.length, y k • decMat F.dec n n
        ((V.map (shiftL F n A B c)).getD k []) = S (φ y) := by
      rw [Fintype.linearCombination_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, decMat_shiftL hF, map_smul]
      rfl
    rw [hsum]
  have hspanY : spanVecs F.dec V.length Y = (LinearMap.ker S).comap φ := by
    rw [kernel_span hF]
    ext y
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_comap]
    exact hker y
  have hliY : LinearIndependent F.K fun i : Fin Y.length => decVec F.dec V.length Y[i] :=
    kernel_linearIndependent hF (n * n) V.length T
  have hYlen : Y.length ≤ V.length := by
    have := hliY.fintype_card_le_finrank
    simpa using this
  have hrn : V.length ≤ n * n := by
    have := hV.1.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have htake : isectL F n A B c V = Y.map (combL F n V) := by
    rw [isectL]
    exact List.take_of_length_le (by rw [List.length_map]; exact hYlen.trans hrn)
  have hcomb : ∀ y : FVec, decMat F.dec n n (combL F n V y) = φ (decVec F.dec V.length y) := by
    intro y
    rw [decMat_combL hF, Fintype.linearCombination_apply]
  have hlen : (isectL F n A B c V).length = Y.length := by rw [htake]; simp
  have hfam : (fun k : Fin (isectL F n A B c V).length =>
      decMat F.dec n n (isectL F n A B c V)[k]) =
      (φ ∘ fun k : Fin Y.length => decVec F.dec V.length Y[k]) ∘ finCongr hlen := by
    funext k
    simp only [Function.comp_apply, finCongr_apply]
    rw [← hcomb]
    congr 1
    simp [htake]
  refine ⟨?_, ?_⟩
  · rw [hfam, linearIndependent_equiv]
    exact hliY.map' φ hφinj
  · rw [hfam, Set.range_comp, Set.range_eq_univ.2 (finCongr _).surjective, Set.image_univ,
      Set.range_comp, Submodule.span_image, span_range_eq_spanVecs, hspanY, Submodule.map_comap_eq,
      hφrange]

theorem decMat_unitMatL (hF : F.Valid) (n : ℕ) (a b : Fin n) :
    decMat F.dec n n (unitMatL F n a b) = Matrix.single a b 1 := by
  ext i j
  rw [decMat, unitMatL, getD_getD_map_range _ _ _ _ i.2 j.2, dec_rd hF, Matrix.single_apply]
  by_cases hi : i = a
  · by_cases hj : j = b
    · simp [hi, hj, dec_one]
    · simp [hi, Ne.symm hj, Fin.val_ne_of_ne hj]
  · simp [Ne.symm hi, Fin.val_ne_of_ne hi]

/-- The standard basis. -/
theorem stdBasisL_spec (hF : F.Valid) (n : ℕ) : IsBasisL F n (stdBasisL F n) ⊤ := by
  classical
  set b := (Matrix.stdBasis F.K (Fin n) (Fin n)).reindex finProdFinEquiv
  have hlen : (stdBasisL F n).length = n * n := by simp [stdBasisL]
  have hfam : (fun k : Fin (stdBasisL F n).length => decMat F.dec n n (stdBasisL F n)[k]) =
      b ∘ finCongr hlen := by
    funext k
    have hk : (k : ℕ) < n * n := hlen ▸ k.2
    simp only [Function.comp_apply, b, Module.Basis.reindex_apply, finCongr_apply]
    have hsymm : finProdFinEquiv.symm (Fin.cast hlen k) =
        (⟨k / n, Nat.div_lt_of_lt_mul hk⟩, ⟨k % n, Nat.mod_lt _ (Nat.pos_of_mul_pos_left
          (by omega : 0 < n * n))⟩) := by
      ext <;> simp [finProdFinEquiv]
    rw [hsymm, Matrix.stdBasis_eq_single, ← decMat_unitMatL hF]
    congr 1
    show ((List.range (n * n)).map fun t => unitMatL F n (t / n) (t % n))[(k : ℕ)] = _
    rw [List.getElem_map, List.getElem_range]
  refine ⟨?_, ?_⟩
  · rw [hfam, linearIndependent_equiv]
    exact b.linearIndependent
  · rw [hfam, Set.range_comp, Set.range_eq_univ.2 (finCongr _).surjective, Set.image_univ]
    exact b.span_eq

/-- A basis list is nonempty iff the space is nonzero. -/
theorem IsBasisL.ne_nil_iff [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] {n : ℕ} {V : List FMat}
    {E : Submodule F.K (Matrix (Fin n) (Fin n) F.K)} (hV : IsBasisL F n V E) :
    V ≠ [] ↔ E ≠ ⊥ := by
  constructor
  · intro hne hE
    have h0 : 0 < V.length := List.length_pos_iff.2 hne
    have h1 := hV.1.ne_zero ⟨0, h0⟩
    apply h1
    have hmem : (fun k : Fin V.length => decMat F.dec n n V[k]) ⟨0, h0⟩ ∈ E := by
      rw [← hV.2]
      exact Submodule.subset_span (Set.mem_range_self _)
    rw [hE] at hmem
    exact (Submodule.mem_bot F.K).1 hmem
  · intro hE hV0
    subst hV0
    apply hE
    rw [← hV.2]
    simp

end Decode

/-! ### The invariant of the algorithm -/

/-- The first `j` matrices of a list, decoded. -/
noncomputable def famL (n : ℕ) (A : List FMat) (j : ℕ) : Fin j → Matrix (Fin n) (Fin n) F.K :=
  fun i => decMat F.dec n n (A.getD i [])

section Invariant

variable {F} [Fact F.p.Prime] [Fact (Irreducible F.toPoly)]

variable (F) in
/-- The invariant after `j` steps: the prefixes are distinct, have length `j`, and come with bases
of their (nonzero) common eigenspaces; every prefix with a nonzero eigenspace occurs. -/
def ShiftInv (n : ℕ) (A B : List FMat) (j : ℕ) (st : List (FVec × List FMat)) : Prop :=
  (st.map fun e => decVec F.dec j e.1).Nodup ∧
    (∀ e ∈ st, e.1.length = j ∧ e.2 ≠ [] ∧
      IsBasisL F n e.2 (jointEig (famL F n A j) (famL F n B j) (decVec F.dec j e.1))) ∧
    ∀ μ : Fin j → F.K, jointEig (famL F n A j) (famL F n B j) μ ≠ ⊥ →
      ∃ e ∈ st, decVec F.dec j e.1 = μ

theorem jointEig_succ (n : ℕ) (A B : List FMat) (j : ℕ) (μ : Fin (j + 1) → F.K) :
    jointEig (famL F n A (j + 1)) (famL F n B (j + 1)) μ =
      jointEig (famL F n A j) (famL F n B j) (Fin.init μ) ⊓ LinearMap.ker
        (shiftOp (decMat F.dec n n (A.getD j [])) (decMat F.dec n n (B.getD j [])) -
          μ (Fin.last j) • LinearMap.id) := by
  ext X
  rw [Submodule.mem_inf, mem_jointEig, mem_jointEig, Fin.forall_fin_succ', LinearMap.mem_ker]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, shiftOp,
    LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
  rfl

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem decVec_snoc {j : ℕ} {pre : FVec} (hpre : pre.length = j) (c : FElt) :
    decVec F.dec (j + 1) (pre ++ [c]) = Fin.snoc (decVec F.dec j pre) (F.dec c) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last, decVec, Fin.val_last, List.getD_eq_getElem _ _ (by simp [hpre]),
      List.getElem_append_right (by omega)]
    simp [hpre]
  · rw [Fin.snoc_castSucc, decVec, decVec, Fin.val_castSucc,
      List.getD_eq_getElem _ _ (by simp [hpre]), List.getD_eq_getElem _ _ (by simp [hpre]),
      List.getElem_append_left]

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem dec_fieldElems (hF : F.Valid) {budget : ℕ} (hq : F.q ≤ budget) :
    ((fieldElems F budget).map F.dec).Nodup ∧ ∀ x : F.K, ∃ c ∈ fieldElems F budget, F.dec c = x := by
  have hcap : capPow F.p F.deg budget = F.p ^ (1 * F.deg) := by
    rw [capPow_eq, one_mul, min_eq_right (show F.p ^ F.deg ≤ budget from hq)]
  have hval : ∀ i (hi : i < F.p ^ (1 * F.deg)),
      F.dec (rd F ((ptL F 1 i).getD 0 [])) = theta hF 1 ⟨i, hi⟩ 0 := by
    intro i hi
    rw [dec_rd hF, ← decVec_ptL hF 1 ⟨i, hi⟩]
    rfl
  refine ⟨?_, fun x => ?_⟩
  · rw [fieldElems, hcap, List.map_map]
    refine List.Nodup.map_on (fun i hi i' hi' h => ?_) List.nodup_range
    rw [List.mem_range] at hi hi'
    simp only [Function.comp_apply, hval i hi, hval i' hi'] at h
    have : theta hF 1 ⟨i, hi⟩ = theta hF 1 ⟨i', hi'⟩ := by
      funext k; rw [Fin.fin_one_eq_zero k]; exact h
    exact congrArg Fin.val ((theta hF 1).injective this)
  · set i := (theta hF 1).symm fun _ => x
    refine ⟨rd F ((ptL F 1 i).getD 0 []), ?_, ?_⟩
    · rw [fieldElems, hcap]
      exact List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩
    · rw [hval i i.2]
      simp [i]

/-- The base of the invariant. -/
theorem shiftInit_inv (hF : F.Valid) (n : ℕ) (A B : List FMat) :
    ShiftInv F n A B 0 (shiftInit F n) := by
  have htop : ∀ μ : Fin 0 → F.K, jointEig (famL F n A 0) (famL F n B 0) μ = ⊤ := by
    intro μ; ext X; simp [mem_jointEig]
  have hstd := stdBasisL_spec hF n
  refine ⟨?_, fun e he => ?_, fun μ hμ => ?_⟩
  · unfold shiftInit
    rw [List.filter_cons, List.filter_nil]
    split <;> simp
  · rw [shiftInit, List.mem_filter, List.mem_singleton] at he
    obtain ⟨rfl, hne⟩ := he
    refine ⟨rfl, by simpa using hne, ?_⟩
    rw [htop]; exact hstd
  · rw [htop] at hμ
    refine ⟨(([] : FVec), stdBasisL F n), ?_, Subsingleton.elim _ _⟩
    rw [shiftInit, List.mem_filter, List.mem_singleton]
    exact ⟨rfl, by simpa using (hstd.ne_nil_iff).2 hμ⟩

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem bnot_isEmpty_iff {α : Type*} (l : List α) : (!l.isEmpty) = true ↔ l ≠ [] := by
  cases l <;> simp

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem mem_extendL {n : ℕ} {A B : FMat} {elems : List FElt} {e e' : FVec × List FMat} :
    e' ∈ extendL F n A B elems e ↔
      ∃ c ∈ elems, e' = (e.1 ++ [c], isectL F n A B c e.2) ∧ isectL F n A B c e.2 ≠ [] := by
  rw [extendL, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hne⟩
    exact ⟨c, hc, rfl, (bnot_isEmpty_iff _).1 hne⟩
  · rintro ⟨c, hc, rfl, hne⟩
    exact ⟨⟨c, hc, rfl⟩, (bnot_isEmpty_iff _).2 hne⟩

/-- **One step preserves the invariant.** -/
theorem shiftStep_inv (hF : F.Valid) {budget : ℕ} (hq : F.q ≤ budget) {n : ℕ}
    {A B : List FMat} {j : ℕ} {st : List (FVec × List FMat)} (h : ShiftInv F n A B j st) :
    ShiftInv F n A B (j + 1) (shiftStep F n A B (fieldElems F budget) st j) := by
  obtain ⟨hnd, hbas, hcpl⟩ := h
  obtain ⟨helnd, helsurj⟩ := dec_fieldElems hF hq
  set elems := fieldElems F budget
  set L := st.flatMap (extendL F n (A.getD j []) (B.getD j []) elems) with hL
  have hmemL : ∀ e', e' ∈ L ↔ ∃ e ∈ st, ∃ c ∈ elems,
      e' = (e.1 ++ [c], isectL F n (A.getD j []) (B.getD j []) c e.2) ∧
        isectL F n (A.getD j []) (B.getD j []) c e.2 ≠ [] := by
    intro e'
    rw [hL, List.mem_flatMap]
    simp only [mem_extendL]
  have hprop : ∀ e ∈ st, ∀ c, IsBasisL F n (isectL F n (A.getD j []) (B.getD j []) c e.2)
      (jointEig (famL F n A (j + 1)) (famL F n B (j + 1)) (decVec F.dec (j + 1) (e.1 ++ [c]))) := by
    intro e he c
    obtain ⟨hlen, -, hb⟩ := hbas e he
    rw [jointEig_succ, decVec_snoc hlen, Fin.init_snoc, Fin.snoc_last]
    exact isectL_spec hF hb _ _ c
  have hd : ∀ e ∈ st, ∀ c, decVec F.dec (j + 1) (e.1 ++ [c]) =
      Fin.snoc (decVec F.dec j e.1) (F.dec c) := fun e he c => decVec_snoc (hbas e he).1 c
  -- distinct prefixes
  have hndL : (L.map fun e' => decVec F.dec (j + 1) e'.1).Nodup := by
    rw [hL, List.map_flatMap]
    refine List.nodup_flatMap.2 ⟨fun e he => ?_, ?_⟩
    · have hsub : ((extendL F n (A.getD j []) (B.getD j []) elems e).map
          fun e' => decVec F.dec (j + 1) e'.1).Sublist
          ((elems.map F.dec).map fun x => Fin.snoc (decVec F.dec j e.1) x) := by
        rw [extendL, List.map_map]
        refine (List.filter_sublist.map _).trans ?_
        rw [List.map_map]
        have heq : ((fun e' : FVec × List FMat => decVec F.dec (j + 1) e'.1) ∘
            fun c => (e.1 ++ [c], isectL F n (A.getD j []) (B.getD j []) c e.2)) =
            (fun x => Fin.snoc (decVec F.dec j e.1) x) ∘ F.dec := by
          funext c; exact hd e he c
        rw [heq]
      refine (helnd.map fun x y hxy => ?_).sublist hsub
      simpa using congrFun hxy (Fin.last j)
    · refine (List.pairwise_map.1 hnd).imp_of_mem fun {a b} ha hb hab => ?_
      rw [Function.onFun, List.disjoint_left]
      intro x hxa hxb
      obtain ⟨ea, hea, rfl⟩ := List.mem_map.1 hxa
      obtain ⟨eb, heb, heq⟩ := List.mem_map.1 hxb
      obtain ⟨ca, -, rfl, -⟩ := mem_extendL.1 hea
      obtain ⟨cb, -, rfl, -⟩ := mem_extendL.1 heb
      apply hab
      have := congrArg Fin.init heq
      simp only [hd a ha, hd b hb, Fin.init_snoc] at this
      exact this.symm
  -- at most `n²` prefixes survive
  have hfin : Finite F.K := Finite.of_equiv _ (powBasis hF).equivFun.toEquiv.symm
  have hlenL : L.length ≤ n * n := by
    have hsub : ∀ μ ∈ L.map (fun e' => decVec F.dec (j + 1) e'.1),
        μ ∈ {μ | jointEig (famL F n A (j + 1)) (famL F n B (j + 1)) μ ≠ ⊥} := by
      intro μ hμ
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hμ
      obtain ⟨e, he, c, -, rfl, hne⟩ := (hmemL e').1 he'
      exact ((hprop e he c).ne_nil_iff).1 hne
    have hcard := (family_scalar_shifts (famL F n A (j + 1)) (famL F n B (j + 1))).2.1
    calc L.length = (L.map fun e' => decVec F.dec (j + 1) e'.1).length := (List.length_map _).symm
      _ = (L.map fun e' => decVec F.dec (j + 1) e'.1).toFinset.card :=
          (List.toFinset_card_of_nodup hndL).symm
      _ = Set.ncard (↑(L.map fun e' => decVec F.dec (j + 1) e'.1).toFinset : Set (Fin (j + 1) → F.K)) :=
          (Set.ncard_coe_finset _).symm
      _ ≤ Set.ncard {μ | jointEig (famL F n A (j + 1)) (famL F n B (j + 1)) μ ≠ ⊥} :=
          Set.ncard_le_ncard (fun μ hμ => hsub μ (List.mem_toFinset.1 hμ)) (Set.toFinite _)
      _ ≤ n ^ 2 := hcard
      _ = n * n := sq n
  have htake : shiftStep F n A B elems st j = L := List.take_of_length_le hlenL
  rw [htake]
  refine ⟨hndL, fun e' he' => ?_, fun μ hμ => ?_⟩
  · obtain ⟨e, he, c, -, rfl, hne⟩ := (hmemL e').1 he'
    exact ⟨by simp [(hbas e he).1], hne, hprop e he c⟩
  · have hμ' : jointEig (famL F n A j) (famL F n B j) (Fin.init μ) ≠ ⊥ := by
      intro h0
      apply hμ
      rw [jointEig_succ, h0, bot_inf_eq]
    obtain ⟨e, he, hed⟩ := hcpl _ hμ'
    obtain ⟨c, hc, hcd⟩ := helsurj (μ (Fin.last j))
    have hdμ : decVec F.dec (j + 1) (e.1 ++ [c]) = μ := by
      rw [hd e he, hed, hcd, Fin.snoc_init_self]
    refine ⟨(e.1 ++ [c], isectL F n (A.getD j []) (B.getD j []) c e.2), ?_, hdμ⟩
    rw [hmemL]
    refine ⟨e, he, c, hc, rfl, ?_⟩
    rw [(hprop e he c).ne_nil_iff, hdμ]
    exact hμ

/-- The invariant after `k` steps. -/
theorem shiftFold_inv (hF : F.Valid) {budget : ℕ} (hq : F.q ≤ budget) (n : ℕ)
    (A B : List FMat) (k : ℕ) :
    ShiftInv F n A B k
      ((List.range k).foldl (shiftStep F n A B (fieldElems F budget)) (shiftInit F n)) := by
  induction k with
  | zero => exact shiftInit_inv hF n A B
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact shiftStep_inv hF hq ih

end Invariant

/-- **Correctness of `shiftAlg`** against `ShiftInst.Spec`. -/
theorem shiftAlg_spec (I : ShiftInst) (hI : I.Valid) [Fact I.field.p.Prime]
    [Fact (Irreducible I.field.toPoly)] : I.Spec (shiftAlg I) := by
  obtain ⟨hF, -, -, hq⟩ := hI
  have hinv := shiftFold_inv hF hq I.n I.A I.B I.A.length
  change ((((List.range I.A.length).foldl (shiftStep I.field I.n I.A I.B
      (fieldElems I.field I.budget)) (shiftInit I.field I.n)).map Prod.fst).map
        fun v => decVec I.field.dec I.A.length v).Nodup ∧ ∀ lam,
      lam ∈ (((List.range I.A.length).foldl (shiftStep I.field I.n I.A I.B
        (fieldElems I.field I.budget)) (shiftInit I.field I.n)).map Prod.fst).map
          (fun v => decVec I.field.dec I.A.length v) ↔
        jointEig (famL I.field I.n I.A I.A.length) (famL I.field I.n I.B I.A.length) lam ≠ ⊥
  rw [List.map_map]
  refine ⟨hinv.1, fun lam => ⟨fun hmem => ?_, fun h => ?_⟩⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
    exact ((hinv.2.1 e he).2.2.ne_nil_iff).1 (hinv.2.1 e he).2.1
  · obtain ⟨e, he, rfl⟩ := hinv.2.2 lam h
    exact List.mem_map.2 ⟨e, he, rfl⟩

end GroupIso.Classical.Alg
