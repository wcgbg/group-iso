import GroupIso.Classical.Alg.Defs
import GroupIso.Classical.Alg.Det
import GroupIso.Classical.Alg.Wall

/-!
# The characters of the classical groups: the algorithm

The algorithmic part of `family:classical-characters` (proof of `family:classical-characters`):
the determinant, the spinor norm (odd `p`) and the Dickson parity (`p = 2`) of a matrix `g` of
the full group are computed in polynomial time. The algorithm `charAlg` follows the proof.

* **Determinant**: `detL`, Gaussian elimination over `F_q` (`Det.lean`).
* **Dickson parity** `Δ(g) = rank(I - g) mod 2` (`family:classical-characters`): the rank over `F_q` of
  `I - g` (`FqLA.rank`).
* **Spinor norm** (`family:classical-characters`): the determinant of the Wall form on `im(I - g)` modulo
  squares. A basis of `im(I - g)` is a set `J` of columns of `I - g` (`colIdx`, the column indices
  kept by `FqLA.spanBasis`); with the preimages `e_j`, `j ∈ J`, the Gram matrix of the Wall form
  is the submatrix `(B (I - g))_{J × J}`, `B = M + Mᵀ` the Gram matrix of the polar form of
  `Q(v) = vᵀ M v` (`wallL`, justified by `isSquare_wallDet_iff`). The square test is Euler's
  criterion `a^{(q-1)/2} = 1` (`isSqE`), with the power computed as
  `(a^{(p-1)/2})^{1 + p + … + p^{f-1}}` by `O(p f)` multiplications (`p` is unary).

**Correctness**: `charAlg_spec`, against `CharInst.Spec`.
-/

namespace GroupIso.Classical.Alg

open GroupIso.FqLA GroupIso.MTC.Alg Matrix

variable (F : FieldPres)

/-! ### Powers and the square test -/

/-- `a^k`, by `k` multiplications. -/
def powE (a : FElt) (k : ℕ) : FElt := (List.range k).foldl (fun acc _ => mulE F acc a) (rd F [1])

/-- One step of `frobProdE`: `(acc, y) ↦ (acc y, y^p)`. -/
def frobStep (st : FElt × FElt) (_ : ℕ) : FElt × FElt := (mulE F st.1 st.2, powE F st.2 F.p)

/-- `∏_{k < f} w^{p^k} = w^{1 + p + … + p^{f-1}}`, `f = deg`. -/
def frobProdE (w : FElt) : FElt := ((List.range F.deg).foldl (frobStep F) (rd F [1], rd F w)).1

/-- `a^{(q-1)/2} = (a^{(p-1)/2})^{1 + p + … + p^{f-1}}` for odd `q`. -/
def eulerE (a : FElt) : FElt := frobProdE F (powE F a (F.p / 2))

/-- The square test in `F_q`, `q` odd: `a = 0` or `a^{(q-1)/2} = 1`. -/
def isSqE (a : FElt) : Bool := isZeroE F a || isZeroE F (subE F (eulerE F a) [1])

/-! ### The matrices -/

/-- The matrix `I - G`. -/
def oneSubL (n : ℕ) (G : FMat) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    subE F (if i = j then [1] else []) (entry G i j)

/-- The matrix `M + Mᵀ`. -/
def symL (n : ℕ) (M : FMat) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j => rd F (addE (entry M i j) (entry M j i))

/-- The indices of the columns of `C` kept by `FqLA.spanBasis`: those not in the span of the later
columns. -/
def colIdx (n : ℕ) (C : FMat) : List ℕ :=
  (List.range (cols n n C).length).filter fun i =>
    !memSpan F n ((cols n n C).drop (i + 1)) ((cols n n C).getD i [])

/-- The Gram matrix `(B (I - G))_{J × J}` of the Wall form in the basis of the columns `J` of
`I - G`, `B = M + Mᵀ`. -/
def wallL (n : ℕ) (M G : FMat) : FMat :=
  (List.range (colIdx F n (oneSubL F n G)).length).map fun k =>
    (List.range (colIdx F n (oneSubL F n G)).length).map fun l =>
      entry (matMul F n (symL F n M) (oneSubL F n G))
        ((colIdx F n (oneSubL F n G)).getD k 0) ((colIdx F n (oneSubL F n G)).getD l 0)

/-- The spinor-norm bit: whether the Wall determinant is a square. -/
def spinBit (n : ℕ) (M G : FMat) : Bool :=
  isSqE F (detL F (colIdx F n (oneSubL F n G)).length (wallL F n M G))

/-- The Dickson bit: whether `rank(I - G)` is even. -/
def dicksonBit (n : ℕ) (G : FMat) : Bool := rank F n n (oneSubL F n G) % 2 == 0

/-- **The algorithm** of `family:classical-characters` on the tuple form of an instance. -/
def charAlgT (t : CharInst.Tuple) : FElt × Bool :=
  (detL ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.2.2,
    if t.1.1 = 2 then dicksonBit ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.2.2
    else spinBit ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.2.1 t.2.2.2.2)

/-- **The algorithm** of `family:classical-characters`. -/
def charAlg (I : CharInst) : FElt × Bool := charAlgT (CharInst.equivTuple I)

/-! ### Correctness of the square test -/

section Decode

variable {F}

theorem dec_powE (hF : F.Valid) (a : FElt) (k : ℕ) : F.dec (powE F a k) = F.dec a ^ k := by
  induction k with
  | zero => simp [powE, dec_rd hF, dec_one]
  | succ k ih =>
    rw [powE, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← powE,
      dec_mulE hF, ih, pow_succ]

theorem dec_frobProdE (hF : F.Valid) (w : FElt) :
    F.dec (frobProdE F w) = F.dec w ^ ∑ k ∈ Finset.range F.deg, F.p ^ k := by
  have key : ∀ f, F.dec ((List.range f).foldl (frobStep F) (rd F [1], rd F w)).1 =
        F.dec w ^ ∑ k ∈ Finset.range f, F.p ^ k ∧
      F.dec ((List.range f).foldl (frobStep F) (rd F [1], rd F w)).2 = F.dec w ^ F.p ^ f := by
    intro f
    induction f with
    | zero => simp [dec_rd hF, dec_one]
    | succ f ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, frobStep,
        dec_mulE hF, dec_powE hF, ih.1, ih.2, Finset.sum_range_succ, pow_add, ← pow_mul,
        pow_succ]
      exact ⟨rfl, rfl⟩
  exact (key F.deg).1

/-- The number of elements of the presented field. -/
theorem card_K [Fact F.p.Prime] [Fintype F.K] (hF : F.Valid) : Fintype.card F.K = F.p ^ F.deg := by
  rw [Module.card_fintype (powBasis hF), ZMod.card, Fintype.card_fin]

theorem dec_eulerE [Fact F.p.Prime] [Fintype F.K] (hF : F.Valid) (hp : F.p ≠ 2) (a : FElt) :
    F.dec (eulerE F a) = F.dec a ^ (Fintype.card F.K / 2) := by
  rw [eulerE, dec_frobProdE hF, dec_powE hF, ← pow_mul, card_K hF,
    card_div_two_eq (hF.prime.odd_of_ne_two hp)]

/-- **The square test**: for odd `q`, `isSqE a` holds iff `a` is a square in `F_q`. -/
theorem isSqE_iff [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] [CharP F.K F.p] [Fintype F.K]
    (hF : F.Valid) (hp : F.p ≠ 2) (a : FElt) : isSqE F a = true ↔ IsSquare (F.dec a) := by
  rw [isSqE, Bool.or_eq_true, isZeroE_iff hF, isZeroE_iff hF, dec_subE hF, dec_one, sub_eq_zero]
  by_cases ha : F.dec a = 0
  · simp [ha]
  · rw [FiniteField.isSquare_iff (by rwa [ringChar.eq F.K F.p]) ha, dec_eulerE hF hp]
    simp [ha]

/-! ### Correctness of the matrices -/

theorem decMat_oneSubL (hF : F.Valid) (n : ℕ) (G : FMat) :
    decMat F.dec n n (oneSubL F n G) = 1 - decMat F.dec n n G := by
  ext i j
  rw [decMat, oneSubL, getD_getD_map_range _ _ _ _ i.2 j.2, dec_subE hF, Matrix.sub_apply,
    Matrix.one_apply]
  by_cases h : i = j
  · simp [h, dec_one, decMat, entry]
  · simp [h, Fin.val_ne_of_ne h, decMat, entry]

theorem decMat_symL (hF : F.Valid) (n : ℕ) (M : FMat) :
    decMat F.dec n n (symL F n M) = decMat F.dec n n M + (decMat F.dec n n M)ᵀ := by
  ext i j
  rw [decMat, symL, getD_getD_map_range _ _ _ _ i.2 j.2, dec_rd hF, dec_addE]
  rfl

theorem decVec_cols_getD (n m : ℕ) (A : FMat) (j : Fin m) :
    decVec F.dec n ((cols n m A).getD j []) = (decMat F.dec n m A).col j := by
  funext i
  rw [Matrix.col_apply, cols, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_range, decVec, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_range, decMat]

theorem colIdx_lt (n : ℕ) (C : FMat) {k : ℕ} (hk : k ∈ colIdx F n C) : k < n := by
  have := List.mem_range.1 (List.mem_filter.1 hk).1
  simpa [cols] using this

/-- The column indices `colIdx`, as a map into `Fin n`. -/
def colIdxFin (F : FieldPres) (n : ℕ) (C : FMat) (k : Fin (colIdx F n C).length) : Fin n :=
  ⟨(colIdx F n C)[k], colIdx_lt n C (List.getElem_mem _)⟩

theorem spanBasis_cols_eq (n : ℕ) (C : FMat) :
    spanBasis F n (cols n n C) =
      (colIdx F n C).map fun i => normVec F n ((cols n n C).getD i []) := rfl

/-- **The kept columns form a basis of the column space.** -/
theorem colIdx_basis [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] (hF : F.Valid) (n : ℕ)
    (C : FMat) :
    LinearIndependent F.K (fun k => (decMat F.dec n n C).col (colIdxFin F n C k)) ∧
      Submodule.span F.K (Set.range fun k => (decMat F.dec n n C).col (colIdxFin F n C k)) =
        Submodule.span F.K (Set.range (decMat F.dec n n C).col) := by
  have hlen : (spanBasis F n (cols n n C)).length = (colIdx F n C).length := by
    rw [spanBasis_cols_eq, List.length_map]
  have hval : ∀ k : Fin (colIdx F n C).length,
      decVec F.dec n (spanBasis F n (cols n n C))[Fin.cast hlen.symm k] =
        (decMat F.dec n n C).col (colIdxFin F n C k) := by
    intro k
    have : (spanBasis F n (cols n n C))[Fin.cast hlen.symm k] =
        normVec F n ((cols n n C).getD (colIdx F n C)[k] []) := by
      show ((colIdx F n C).map fun i => normVec F n ((cols n n C).getD i []))[(k : ℕ)] = _
      rw [List.getElem_map]
      rfl
    rw [this, decVec_normVec hF, ← decVec_cols_getD n n C (colIdxFin F n C k)]
    rfl
  have hfun : (fun k => (decMat F.dec n n C).col (colIdxFin F n C k)) =
      (fun i : Fin (spanBasis F n (cols n n C)).length =>
        decVec F.dec n (spanBasis F n (cols n n C))[i]) ∘ Fin.cast hlen.symm := by
    funext k
    exact (hval k).symm
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (spanBasis_linearIndependent hF n _).comp _ (Fin.cast_injective _)
  · rw [hfun, Set.range_comp, Set.range_eq_univ.2 fun i => ⟨Fin.cast hlen i, Fin.ext rfl⟩, Set.image_univ,
      span_range_eq_spanVecs, spanBasis_span hF, span_cols]

theorem decMat_wallL (hF : F.Valid) (n : ℕ) (M G : FMat) :
    decMat F.dec (colIdx F n (oneSubL F n G)).length (colIdx F n (oneSubL F n G)).length
        (wallL F n M G) = Matrix.of fun k l =>
      ((decMat F.dec n n M + (decMat F.dec n n M)ᵀ) * (1 - decMat F.dec n n G))
        (colIdxFin F n (oneSubL F n G) k) (colIdxFin F n (oneSubL F n G) l) := by
  ext k l
  rw [decMat, wallL, getD_getD_map_range _ _ _ _ k.2 l.2, of_apply, ← decMat_symL hF,
    ← decMat_oneSubL hF, ← decMat_matMul hF]
  simp only [decMat, entry, colIdxFin, List.getD_eq_getElem _ _ k.2, List.getD_eq_getElem _ _ l.2]
  rfl

/-! ### Correctness -/

/-- The orthogonal form of a `CharInst` of kind `3`. -/
theorem charInst_form'_three (I : CharInst) [Fact I.field.p.Prime]
    [Fact (Irreducible I.field.toPoly)] [CharP I.field.K I.field.p] (h3 : I.kind = 3) :
    I.form' = .orthogonal (LinearMap.BilinMap.toQuadraticMap
      (Matrix.toLinearMap₂' I.field.K (decMat I.field.dec I.n I.n I.form))) := by
  simp only [CharInst.form', h3]

/-- **Correctness of `charAlg`** against `CharInst.Spec`. -/
theorem charAlg_spec (I : CharInst) (hI : I.Valid) [Fact I.field.p.Prime]
    [Fact (Irreducible I.field.toPoly)] [CharP I.field.K I.field.p] [Fintype I.field.K] :
    I.Spec (charAlg I) := by
  obtain ⟨hF, hkind, -, -, hrest⟩ := hI
  intro g hg
  refine ⟨?_, fun h3 Q hQ => ?_⟩
  · change I.field.dec (detL I.field I.n I.g) = _
    rw [dec_detL hF, hg]
  have h3' : I.kind = 3 := by omega
  obtain ⟨-, g', hg'full, hg'mat⟩ := hrest
  have hgg : g' = g := Units.ext (hg'mat.trans hg.symm)
  subst hgg
  set Mq := decMat I.field.dec I.n I.n I.form
  have hQ' : Q = LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' I.field.K Mq) := by
    rw [charInst_form'_three I h3'] at hQ
    exact (ClForm.orthogonal.inj hQ).symm
  rw [hQ] at hg'full
  change g' ∈ oG Q at hg'full
  change (if I.field.p = 2 then dicksonBit I.field I.n I.g else spinBit I.field I.n I.form I.g) =
    true ↔ _
  by_cases hp : I.field.p = 2
  · simp only [hp, ↓reduceIte, ne_eq, not_true_eq_false, IsEmpty.forall_iff, forall_const,
      true_and]
    rw [dicksonBit, beq_iff_eq, rank_eq hF, decMat_oneSubL hF, ← hg, dicksonEven,
      Nat.even_iff]
  · simp only [hp, ↓reduceIte, ne_eq, not_false_eq_true, forall_const, IsEmpty.forall_iff,
      and_true]
    rw [spinBit, isSqE_iff hF hp, dec_detL hF, decMat_wallL hF, ← hg]
    obtain ⟨hli, hsp⟩ := colIdx_basis hF I.n (oneSubL I.field I.n I.g)
    rw [decMat_oneSubL hF, ← hg] at hli hsp
    have hB : ∀ x y, QuadraticMap.polar Q x y = x ⬝ᵥ ((Mq + Mqᵀ) *ᵥ y) := by
      intro x y; rw [hQ']; exact polar_toQuadraticMap_matrix Mq x y
    refine (isSquare_wallDet_iff hg'full (Mq + Mqᵀ) hB _ hli ?_).symm
    rw [hsp, wallSpace, Matrix.toLin'_apply', Matrix.range_mulVecLin]

end Decode

end GroupIso.Classical.Alg
