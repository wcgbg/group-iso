import GroupIso.MTC.Alg.Layer

/-!
# Coordinates on one layer, on lists

The list-level construction of the coordinates of `Layer.lean` (`prop:affine-transporter-flag`: "Each
quotient has at most `q^d` points"). For the layer `W < U` of the flag with `U` spanned by `vs`
and `W` by `ws`:

* `cplL F D vs ws`: the vectors of `vs` kept by `FqLA.spanBasis (vs ++ ws)`, in reduced form;
  `spanBasis_append` shows `spanBasis (vs ++ ws) = cplL vs ws ++ spanBasis ws`. These are `b1`, and
  `spanBasis ws` is `b2` (`lb1`, `lb2`), with `Indep` (`indep_lb`), `Ulay = span vs + span ws`
  and `Wlay = span ws`.
* `colsToMat D bs`: the `D × |bs|` matrix with columns `bs`.
* `lamL`: the `b1`-coordinates, the first `e` coordinates of a solution of
  `[b1 | b2] z = y` (`FqLA.solve`); `decVec_lamL` identifies it with `lam`.
* `decVec_vecL`: `colsToMat cplL · a` decodes to `vec b1 a`.
-/

namespace GroupIso.MTC.Alg

open Matrix GroupIso.FqLA

variable (F : FieldPres)

/-! ### Definitions -/

/-- The vectors of `vs` outside the span of the later vectors of `vs ++ ws`, in reduced form. -/
def cplL (D : ℕ) (vs ws : List FVec) : List FVec :=
  ((List.range vs.length).filter fun i => !memSpan F D ((vs ++ ws).drop (i + 1)) (vs.getD i [])).map
    fun i => normVec F D (vs.getD i [])

/-- The `D × |bs|` matrix whose columns are the vectors `bs`. -/
def colsToMat (D : ℕ) (bs : List FVec) : FMat :=
  (List.range D).map fun i => (List.range bs.length).map fun l => entry bs l i

/-- The first `e` coordinates of a solution of `Mx z = y`, `Mx` of size `D × nb`. -/
def lamL (D nb e : ℕ) (Mx : FMat) (y : FVec) : FVec := ((solve F D nb Mx y).getD []).take e

/-! ### `spanBasis` of a concatenation -/

theorem filter_map_congr {α β : Type*} (l : List α) {p p' : α → Bool} {f f' : α → β}
    (h : ∀ x ∈ l, p x = p' x ∧ f x = f' x) : (l.filter p).map f = (l.filter p').map f' := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.filter_cons, hx.1]
    split <;> simp [ih', hx.2]

theorem spanBasis_append (D : ℕ) (vs ws : List FVec) :
    spanBasis F D (vs ++ ws) = cplL F D vs ws ++ spanBasis F D ws := by
  unfold spanBasis cplL
  rw [List.length_append, List.range_add, List.filter_append, List.map_append]
  congr 1
  · refine filter_map_congr _ fun i hi => ?_
    rw [List.getD_append _ _ _ _ (List.mem_range.1 hi)]
    exact ⟨rfl, rfl⟩
  · rw [List.filter_map, List.map_map]
    refine filter_map_congr _ fun k _ => ?_
    simp only [Function.comp_apply]
    rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      show vs.length + k + 1 = vs.length + (k + 1) by omega, List.drop_length_add_append]
    exact ⟨rfl, rfl⟩

/-! ### The two families -/

section Families

variable {F} (D : ℕ)

theorem spanVecs_append {K : Type*} [Semiring K] (dec : FElt → K) (n : ℕ) (L L' : List FVec) :
    spanVecs dec n (L ++ L') = spanVecs dec n L ⊔ spanVecs dec n L' := by
  unfold spanVecs
  rw [← Submodule.span_union]
  congr 1
  ext w
  simp only [List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨v, hv | hv, rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, Or.inl hv, rfl⟩
    · exact ⟨v, Or.inr hv, rfl⟩

variable (F) in
/-- The decoded vectors of a list, as a family. -/
noncomputable def lbOf (L : List FVec) : Fin L.length → Fin D → F.K :=
  fun i => decVec F.dec D L[i]

theorem span_lbOf (L : List FVec) :
    Submodule.span F.K (Set.range (lbOf F D L)) = spanVecs F.dec D L :=
  span_range_eq_spanVecs _ _ _

theorem Ulay_lbOf (L L' : List FVec) :
    Ulay (lbOf F D L) (lbOf F D L') = spanVecs F.dec D (L ++ L') := by
  rw [Ulay, span_lbOf, span_lbOf, spanVecs_append]

theorem sum_fin_length_append {V : Type*} [AddCommMonoid V] {α : Type*} (L L' : List α)
    (g : ℕ → V) :
    ∑ l : Fin (L ++ L').length, g l =
      ∑ i : Fin L.length, g i + ∑ k : Fin L'.length, g (L.length + k) := by
  rw [Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g,
    Fin.sum_univ_eq_sum_range (fun k => g (L.length + k)), List.length_append,
    Finset.sum_range_add]

theorem getD_append_eq {α : Type*} (L L' : List α) (d : α) (i : ℕ) :
    (L ++ L').getD i d = if i < L.length then L.getD i d else L'.getD (i - L.length) d := by
  split_ifs with h
  · exact List.getD_append _ _ _ _ h
  · exact List.getD_append_right _ _ _ _ (Nat.le_of_not_lt h)

theorem decMat_colsToMat_mulVec (bs : List FVec) (x : Fin bs.length → F.K) :
    decMat F.dec D bs.length (colsToMat D bs) *ᵥ x =
      ∑ l : Fin bs.length, x l • decVec F.dec D bs[l] := by
  funext i
  simp only [Matrix.mulVec, dotProduct, decMat, colsToMat, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [getD_getD_map_range _ _ _ _ i.2 l.2, entry, mul_comm, List.getD_eq_getElem _ _ l.isLt]
  rfl

/-- A combination of the columns of `colsToMat (L ++ L')`, split into the two families. -/
theorem colsToMat_append_mulVec (L L' : List FVec) (x : Fin (L ++ L').length → F.K) :
    decMat F.dec D (L ++ L').length (colsToMat D (L ++ L')) *ᵥ x =
      comb (lbOf F D L) (lbOf F D L') (fun i => x ⟨i, by simp; omega⟩)
        (fun k => x ⟨L.length + k, by simp⟩) := by
  rw [decMat_colsToMat_mulVec]
  let g : ℕ → Fin D → F.K := fun n => (if h : n < (L ++ L').length then x ⟨n, h⟩ else 0) •
    decVec F.dec D ((L ++ L').getD n [])
  have h1 : ∀ l : Fin (L ++ L').length, x l • decVec F.dec D (L ++ L')[l] = g l := fun l => by
    simp only [g, l.isLt, ↓reduceDIte, List.getD_eq_getElem _ _ l.isLt, Fin.eta]
    rfl
  rw [Finset.sum_congr rfl fun l _ => h1 l, sum_fin_length_append L L' g, comb]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) < (L ++ L').length := by simp; omega
    simp only [g, hi, ↓reduceDIte, getD_append_eq, i.isLt, ↓reduceIte,
      List.getD_eq_getElem _ _ i.isLt, lbOf, Fin.getElem_fin]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (L.length + k : ℕ) < (L ++ L').length := by simp
    have hk' : ¬ L.length + (k : ℕ) < L.length := by omega
    simp only [g, hk, ↓reduceDIte, getD_append_eq, hk', ↓reduceIte, Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ k.isLt, lbOf, Fin.getElem_fin]

theorem indep_of_append (L L' : List FVec)
    (hli : LinearIndependent F.K fun i : Fin (L ++ L').length => decVec F.dec D (L ++ L')[i]) :
    Indep (lbOf F D L) (lbOf F D L') := by
  intro a b hab
  let x : Fin (L ++ L').length → F.K := fun l => if h : (l : ℕ) < L.length then a ⟨l, h⟩ else
    if h' : (l : ℕ) - L.length < L'.length then b ⟨l - L.length, h'⟩ else 0
  have hx : ∑ l : Fin (L ++ L').length, x l • decVec F.dec D (L ++ L')[l] =
      ∑ l : Fin (L ++ L').length, (0 : F.K) • decVec F.dec D (L ++ L')[l] := by
    simp only [zero_smul, Finset.sum_const_zero]
    rw [← decMat_colsToMat_mulVec, colsToMat_append_mulVec, ← hab]
    congr 1
    · funext i; simp [x, i.isLt]
    · funext k
      have hk' : ¬ L.length + (k : ℕ) < L.length := by omega
      simp [x, hk', k.isLt]
  have hf := Fintype.linearIndependent_iffₛ.1 hli _ _ hx
  constructor
  · funext i
    have := hf ⟨i, by simp; omega⟩
    simpa [x, i.isLt] using this
  · funext k
    have := hf ⟨L.length + k, by simp⟩
    have hk : ¬ L.length + (k : ℕ) < L.length := by omega
    simpa [x, hk, k.isLt] using this

/-- **The coordinates.** For `y` decoding into `U`, `lamL` decodes to the coordinates `lam` of
`y`, and is in reduced form. -/
theorem decVec_lamL (hF : F.Valid) (L L' : List FVec) (hI : Indep (lbOf F D L) (lbOf F D L'))
    {y : FVec} (hy : decVec F.dec D y ∈ Ulay (lbOf F D L) (lbOf F D L')) :
    decVec F.dec L.length (lamL F D (L ++ L').length L.length (colsToMat D (L ++ L')) y) =
      lam (lbOf F D L) (lbOf F D L') (decVec F.dec D y) ∧
    Reduced F L.length (lamL F D (L ++ L').length L.length (colsToMat D (L ++ L')) y) := by
  have hex : ∃ x : Fin (L ++ L').length → F.K,
      decMat F.dec D (L ++ L').length (colsToMat D (L ++ L')) *ᵥ x = decVec F.dec D y := by
    rw [Ulay_lbOf, ← span_lbOf, Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, by rw [decMat_colsToMat_mulVec]; exact hx⟩
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1
    (mt (solve_eq_none_iff hF D (L ++ L').length _ y).1 (not_not.2 hex))
  obtain ⟨hsol, hwf⟩ := solve_some hF hz
  have hlen : L.length ≤ (L ++ L').length := by simp
  refine ⟨?_, ?_⟩
  · rw [colsToMat_append_mulVec] at hsol
    rw [lamL, hz, Option.getD_some, lam_eq_of_comb hI hsol]
    funext i
    simp only [decVec]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.2, ← List.getD_eq_getElem?_getD]
  · rw [lamL, hz, Option.getD_some]
    refine ⟨?_, fun v hv => hwf.2 v (List.mem_of_mem_take hv)⟩
    rw [List.length_take, hwf.1]
    exact min_eq_left hlen

/-- **The points.** `colsToMat L · a` decodes to `vec (lbOf L) a`. -/
theorem decVec_vecL (hF : F.Valid) (L : List FVec) (a : FVec) :
    decVec F.dec D (mulVecR F D L.length (colsToMat D L) a) =
      vec (lbOf F D L) (decVec F.dec L.length a) := by
  rw [decVec_mulVecR hF, decMat_colsToMat_mulVec, vec]
  rfl

variable (vs ws : List FVec)

/-- The basis of `U` modulo `W` and the basis of `W`, for `U = span vs + span ws`, `W = span ws`,
are independent. -/
theorem indep_cplL (hF : F.Valid) :
    Indep (lbOf F D (cplL F D vs ws)) (lbOf F D (spanBasis F D ws)) := by
  have key : ∀ M : List FVec, M = spanBasis F D (vs ++ ws) →
      LinearIndependent F.K fun i : Fin M.length => decVec F.dec D M[i] := by
    rintro M rfl
    exact spanBasis_linearIndependent hF D _
  exact indep_of_append D _ _ (key _ (spanBasis_append F D vs ws).symm)

theorem Ulay_cplL (hF : F.Valid) :
    Ulay (lbOf F D (cplL F D vs ws)) (lbOf F D (spanBasis F D ws)) =
      spanVecs F.dec D vs ⊔ spanVecs F.dec D ws := by
  rw [Ulay_lbOf, ← spanBasis_append, spanBasis_span hF, spanVecs_append]

theorem Wlay_cplL (hF : F.Valid) :
    Wlay (lbOf F D (spanBasis F D ws)) = spanVecs F.dec D ws := by
  rw [Wlay, span_lbOf, spanBasis_span hF]

end Families

end GroupIso.MTC.Alg
