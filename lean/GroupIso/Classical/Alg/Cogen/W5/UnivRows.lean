import GroupIso.Classical.Alg.Cogen.W5.UnivGlue
import GroupIso.Classical.Alg.Cogen.PowModelPres

/-!
# The odd-characteristic cogenerator: the rows of `toModel`

Helpers for `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`), namespace
`GroupIso.Classical.W5Cogen`: the summands and blocks of the universal model by index
(`sumsL_getElem_shape`, `sumsL_getElem_chain`, `tblksL_getD_shape`, `tblksL_getD_chain`), and the
block structure of `toModel` (`univ_hT`: the summand `j` of `unflat (toModel v)` is the block map of
the coordinates of the component `j` of `v`).
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2

/-! ### Sums over placed rows -/

theorem sum_placeL {p : ℕ} (N n off : ℕ) (hle : off + n ≤ N) (row : FVec) (hrow : row.length ≤ n)
    (v : Fin N → ZMod p) :
    ∑ k : Fin N, decFp p ((placeL off row).getD k []) * v k =
      ∑ c : Fin n, decFp p (row.getD c []) * vget v (off + c) := by
  symm
  refine Fintype.sum_of_injective (fun c : Fin n => (⟨off + c, by omega⟩ : Fin N))
    (fun c c' h => Fin.ext (by simpa using congrArg Fin.val h)) _ _ (fun k hk => ?_) (fun c => ?_)
  · have : decFp p ((placeL off row).getD k []) = 0 := by
      have h := decVec_placeL (p := p) N off row k
      simp only [decVec] at h
      rw [h]
      split_ifs with h1
      · refine decFp_getD_of_length_le ?_
        by_contra h2
        exact hk ⟨⟨k - off, by omega⟩, Fin.ext (by simp; omega)⟩
      · rfl
    rw [this, zero_mul]
  · have h := decVec_placeL (p := p) N off row ⟨off + c, by omega⟩
    simp only [decVec] at h
    rw [h, ite_eq_left (by simp), vget_of_lt _ (by omega)]
    simp

/-! ### Summands and blocks by index -/

section Index

variable (p : ℕ) (dims : List ℕ) (sh : List (List (ℕ × Bool × ℕ))) (fd : W4Cogen.FieldData)

theorem sumsL_length : (sumsL p dims sh fd).length = sh.length + 2 * dims.length := by
  simp [sumsL]

theorem sumsL_getElem_shape {j : ℕ} (hj : j < sh.length) :
    (sumsL p dims sh fd)[j]'(by rw [sumsL_length]; omega) = shapeSumL p dims sh[j] := by
  simp only [sumsL]
  rw [List.getElem_append_left (by simpa using hj), List.getElem_map]

theorem sumsL_getElem_chain {m : ℕ} (hm : m < 2 * dims.length) :
    (sumsL p dims sh fd)[sh.length + m]'(by rw [sumsL_length]; omega) =
      chainSumL p fd (m % dims.length) := by
  simp [sumsL]

theorem tblksL_getD_shape {j : ℕ} (hj : j < sh.length) :
    (tblksL p dims sh fd).getD j [] = shapeTL dims sh[j] := by
  rw [tblksL, List.getD_append _ _ _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

theorem tblksL_getD_chain {m : ℕ} (hm : m < 2 * dims.length) :
    (tblksL p dims sh fd).getD (sh.length + m) [] = chainTL p dims fd (m % dims.length) := by
  rw [tblksL, List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hm)]
  simp

theorem length_shapeTL (c : List (ℕ × Bool × ℕ)) :
    (shapeTL dims c).length = (shapeSumL p dims c).size := by
  simp [shapeTL, idMatL, SumPres.size, shapeSumL, compDimL, deg_prime]; ring

theorem length_chainTL (i : ℕ) : (chainTL p dims fd i).length = (chainSumL p fd i).size := by
  simp [chainTL, SumPres.size, chainSumL, FieldPres.deg]; ring

theorem length_tblksL {j : ℕ} (hj : j < (sumsL p dims sh fd).length) :
    ((tblksL p dims sh fd).getD j []).length = ((sumsL p dims sh fd)[j]).size := by
  rw [sumsL_length] at hj
  by_cases h : j < sh.length
  · rw [tblksL_getD_shape p dims sh fd h, sumsL_getElem_shape p dims sh fd h, length_shapeTL]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [tblksL_getD_chain p dims sh fd (by omega), sumsL_getElem_chain p dims sh fd (by omega),
      length_chainTL]

theorem rowLength_tblksL {j : ℕ} (hj : j < (sumsL p dims sh fd).length) :
    ∀ row ∈ (tblksL p dims sh fd).getD j [], row.length ≤ compDimL dims ((extShape dims.length sh).getD j []) := by
  rw [sumsL_length] at hj
  by_cases h : j < sh.length
  · rw [tblksL_getD_shape p dims sh fd h, extShape, List.getD_append _ _ _ _ h,
      List.getD_eq_getElem _ _ h]
    intro row hrow
    rcases List.mem_append.1 hrow with hr | hr
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr; simp [compDimL]
    · rw [List.eq_of_mem_replicate hr]; simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [tblksL_getD_chain p dims sh fd (by omega), extShape, List.getD_append_right _ _ _ _ (by omega),
      Nat.add_sub_cancel_left, chainT, List.getD_eq_getElem _ _ (by simp; omega)]
    intro row hrow
    rcases List.mem_append.1 hrow with hr | hr
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
      simp [chainRow, compDimL, cAL, cBL, idxL]
    · rw [List.eq_of_mem_replicate hr]; simp

end Index

/-! ### Offsets -/

theorem sum_take_map_eq {α : Type*} (l : List α) (f : α → ℕ) (dflt : α) :
    ∀ j ≤ l.length, ((l.take j).map f).sum = ((List.range j).map fun k => f (l.getD k dflt)).sum
  | 0, _ => by simp
  | j + 1, hj => by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.map_append, List.sum_append,
      sum_take_map_eq l f dflt j (by omega), List.sum_range_succ, List.getD_eq_getElem _ _ (by omega)]
    simp

/-! ### `unflat` reads only the coordinates of the summand -/

theorem SumPres.unflat_congr (S : SumPres) {P N N' : ℕ} (w : Fin N → ZMod P)
    (w' : Fin N' → ZMod P) (off off' : ℕ)
    (h : ∀ r < S.size, vget w (off + r) = vget w' (off' + r)) :
    S.unflat w off = S.unflat w' off' := by
  have hs : S.size = 2 * (S.a * S.b * S.field.deg) := rfl
  refine Prod.ext (funext fun x => funext fun y => ?_) (funext fun x => funext fun y => ?_) <;>
    simp only [SumPres.unflat] <;> refine Finset.sum_congr rfl fun t _ => ?_ <;> congr 4
  · have hx := x.2; have hy := y.2; have ht := t.2
    have h1 : ((x : ℕ) * S.b + y) * S.field.deg + t < S.size := by
      rw [hs]
      have := lt_mul_deg (n := S.a * S.b) (f := S.field.deg) (x := (x : ℕ) * S.b + y)
        (lt_mul_deg (n := S.a) (f := S.b) hx hy) ht
      nlinarith
    have := h _ h1
    simpa only [Nat.add_assoc] using this
  · have hx := x.2; have hy := y.2; have ht := t.2
    have h1 : ((S.a + (x : ℕ)) * S.b + y) * S.field.deg + t < S.size := by
      rw [hs]
      have := lt_mul_deg (n := S.a + S.a) (f := S.b) (x := S.a + (x : ℕ)) (by omega) hy
      have := lt_mul_deg (n := (S.a + S.a) * S.b) (f := S.field.deg)
        (x := (S.a + (x : ℕ)) * S.b + y) this ht
      nlinarith
    have := h _ h1
    simpa only [Nat.add_assoc] using this

/-! ### The block structure of `toModel` -/

section Univ

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The model of the universal model. -/
abbrev univM : ModelPres :=
  modelL I.p I.dims I.gens (shapeT I.shape) I.budget (W4Cogen.fieldData I)

omit [Fact I.p.Prime] in
theorem univM_s : (univM I).s = (extZ I).length := by
  rw [length_extZ]
  change (sumsL _ _ _ _).length = _
  rw [sumsL_length, shapeT, List.length_map]

/-- The block of `toModel` of the summand `j`. -/
abbrev univTb (j : Fin (univM I).s) : FMat :=
  (tblksL I.p I.dims (shapeT I.shape) (W4Cogen.fieldData I)).getD j []

omit [Fact I.p.Prime] in
theorem univM_off (j : Fin (univM I).s) : (univM I).off j =
    ((List.range j).map fun k =>
      ((tblksL I.p I.dims (shapeT I.shape) (W4Cogen.fieldData I)).getD k []).length).sum := by
  rw [ModelPres.off]
  change ((((sumsL _ _ _ _)).take j).map SumPres.size).sum = _
  rw [sum_take_map_eq _ SumPres.size ⟨⟨0, []⟩, 0, 0, none, [], none, [], 0, []⟩ j (by
    have := j.2; change _ < (sumsL _ _ _ _).length at this; omega)]
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  have hk' : k < (sumsL I.p I.dims (shapeT I.shape) (W4Cogen.fieldData I)).length := by
    have := j.2; change _ < (sumsL _ _ _ _).length at this; simp at hk; omega
  rw [length_tblksL _ _ _ _ hk', List.getD_eq_getElem _ _ hk']

omit [Fact I.p.Prime] in
theorem toModelL_row (hI : I.Valid) (j : Fin (univM I).s) (r : ℕ)
    (hr : r < ((univM I).S j).size) :
    (toModelL I.p I.dims (shapeT I.shape) (W4Cogen.fieldData I)).getD ((univM I).off j + r) [] =
      placeL (compOff I.d (extZ I) j) ((univTb I j).getD r []) := by
  have hj : (j : ℕ) < (sumsL I.p I.dims (shapeT I.shape) (W4Cogen.fieldData I)).length := j.2
  have hlen := length_tblksL I.p I.dims (shapeT I.shape) (W4Cogen.fieldData I) hj
  have hr' : r < ((tblksL I.p I.dims (shapeT I.shape) (W4Cogen.fieldData I)).getD j []).length := by
    rw [hlen]; exact hr
  rw [univM_off, toModelL]
  have hZ : (j : ℕ) < (extShape I.dims.length (shapeT I.shape)).length := by
    rw [extShape_eq, shapeT, List.length_map, ← univM_s]; exact j.2
  have := getD_flatMap_range (fun k => placeRowsL (colOffL I.dims (extShape I.dims.length
    (shapeT I.shape)) k) ((tblksL I.p I.dims (shapeT I.shape) (W4Cogen.fieldData I)).getD k []))
    [] _ j r hZ (by simpa [placeRowsL] using hr')
  simp only [placeRowsL, List.length_map] at this ⊢
  rw [this, List.getD_eq_getElem _ _ (by simpa using hr'), List.getElem_map, extShape_eq,
    colOffL_eq I hI, List.getD_eq_getElem _ _ hr']

omit [Fact I.p.Prime] in
/-- **The block structure of `toModel`** of the universal model. -/
theorem univ_hT (hI : I.Valid) (v : Fin (shapeDim I.d (extZ I)) → ZMod I.p) (j : Fin (univM I).s) :
    (univM I).unflat (decMat (decFp I.p) (univM I).dim (shapeDim I.d (extZ I))
        (toModelL I.p I.dims (shapeT I.shape) (W4Cogen.fieldData I)) *ᵥ v) j =
      psiS I ((univM I).S j) _ (univTb I j) (blkV (extZ I) j ((univM_s I) ▸ j.2) v) := by
  have hjZ : (j : ℕ) < (extZ I).length := (univM_s I) ▸ j.2
  refine SumPres.unflat_congr _ _ _ _ _ fun r hr => ?_
  have hrow := toModelL_row I hI j r hr
  have hdim := W3Cogen.off_add_size_le (univM I) j
  rw [vget_decMat_mulVec _ _ _ _ (by omega), Nat.zero_add, vget_decMat_mulVec _ _ _ _ hr, hrow]
  have hle : compOff I.d (extZ I) j + compDim I.d (extZ I)[(j : ℕ)] ≤ shapeDim I.d (extZ I) := by
    rw [← compOff_succ _ _ hjZ, ← compOff_length]; exact compOff_mono _ (by omega)
  have hrl : ((univTb I j).getD r []).length ≤ compDim I.d (extZ I)[(j : ℕ)] := by
    by_cases hr' : r < (univTb I j).length
    · have hmem : (univTb I j).getD r [] ∈ univTb I j := by
        rw [List.getD_eq_getElem _ _ hr']; exact List.getElem_mem hr'
      have := rowLength_tblksL I.p I.dims (shapeT I.shape) (W4Cogen.fieldData I)
        (j := j) j.2 _ hmem
      have e : (shapeT (extZ I)).getD j [] = (extZ I)[(j : ℕ)].map toT := by
        rw [List.getD_eq_getElem _ _ (by simpa [shapeT] using hjZ)]; simp [shapeT]
      rwa [extShape_eq, e, compDimL_toT I _ (length_le_two_extZ I hI (List.getElem_mem hjZ))]
        at this
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hr')]; simp
  rw [sum_placeL _ _ _ hle _ hrl]
  rfl

end Univ

end GroupIso.Classical.W5Cogen
