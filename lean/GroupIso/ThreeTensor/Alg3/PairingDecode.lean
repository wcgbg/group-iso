import GroupIso.ThreeTensor.Alg3.PairingCoord

/-!
# Transport modulo pairing insertions: decoding the constructed lists

The lists of `PairingDefs.lean` decode to the matrices of `PairingAbs.lean` (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`):

* `decVec_congrL`: `congrL` computes `Aᵀ β B` on flattened forms;
* `coordsL_spec`: `coordsL` computes coordinates in a linearly independent family;
* `decMat_codeDL`: the code of `δ(s)` decodes to the block-diagonal matrix of `(ρ_i(s)⁻¹)ᵀ` and
  the listed coordinates;
* `decMat_codeSL`: the code of a shear decodes to `[[1, Z], [0, 1]]`.
-/

namespace GroupIso.ThreeTensor.Alg3

open Matrix GroupIso.GroupIsoSec.CohomAlg2

variable {p : ℕ} [Fact p.Prime]

local notation "Fp" => ZMod p

/-! ### Blocks on `Fin (d + b)` -/

section Blocks

variable {K : Type*} {d b : ℕ}

theorem blk_castAdd_castAdd (A : Matrix (Fin d ⊕ Fin b) (Fin d ⊕ Fin b) K) (x y : Fin d) :
    blk A (Fin.castAdd b x) (Fin.castAdd b y) = A (.inl x) (.inl y) := by
  simp [blk, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd]

theorem blk_castAdd_natAdd (A : Matrix (Fin d ⊕ Fin b) (Fin d ⊕ Fin b) K) (x : Fin d)
    (y : Fin b) : blk A (Fin.castAdd b x) (Fin.natAdd d y) = A (.inl x) (.inr y) := by
  simp [blk, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

theorem blk_natAdd_castAdd (A : Matrix (Fin d ⊕ Fin b) (Fin d ⊕ Fin b) K) (x : Fin b)
    (y : Fin d) : blk A (Fin.natAdd d x) (Fin.castAdd b y) = A (.inr x) (.inl y) := by
  simp [blk, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

theorem blk_natAdd_natAdd (A : Matrix (Fin d ⊕ Fin b) (Fin d ⊕ Fin b) K) (x y : Fin b) :
    blk A (Fin.natAdd d x) (Fin.natAdd d y) = A (.inr x) (.inr y) := by
  simp [blk, Matrix.reindex_apply, finSumFinEquiv_symm_apply_natAdd]

/-- Two matrices on `Fin (d + b)` agree when they agree on the four kinds of index pairs. -/
theorem matrix_ext_add {A B : Matrix (Fin (d + b)) (Fin (d + b)) K}
    (h1 : ∀ x y : Fin d, A (Fin.castAdd b x) (Fin.castAdd b y) = B (Fin.castAdd b x) (Fin.castAdd b y))
    (h2 : ∀ (x : Fin d) (y : Fin b), A (Fin.castAdd b x) (Fin.natAdd d y) =
      B (Fin.castAdd b x) (Fin.natAdd d y))
    (h3 : ∀ (x : Fin b) (y : Fin d), A (Fin.natAdd d x) (Fin.castAdd b y) =
      B (Fin.natAdd d x) (Fin.castAdd b y))
    (h4 : ∀ x y : Fin b, A (Fin.natAdd d x) (Fin.natAdd d y) = B (Fin.natAdd d x) (Fin.natAdd d y)) :
    A = B := by
  ext x y
  refine Fin.addCases (fun x => ?_) (fun x => ?_) x <;>
    refine Fin.addCases (fun y => ?_) (fun y => ?_) y
  · exact h1 x y
  · exact h2 x y
  · exact h3 x y
  · exact h4 x y

end Blocks

/-! ### Forms -/

theorem vel_colL {n l : ℕ} (hl : l < n) (j : ℕ) (A : FMat) : vel (colL n j A) l = elt A l j := by
  simp only [vel, colL]
  rw [getD_map_range _ _ hl]
  rfl

theorem vel_rowL {c m : ℕ} (hm : m < c) (x : ℕ) (β : FVec) :
    vel (rowL c x β) m = vel β (x * c + m) := by
  simp only [vel, rowL]
  rw [getD_map_range _ _ hm]

omit [Fact p.Prime] in
theorem vel_formColL {r x : ℕ} (hx : x < r) (c y : ℕ) (B : FMat) (β : FVec) :
    vel (formColL p r c y B β) x = dotP p c (rowL c x β) (colL c y B) := by
  simp only [vel, formColL]
  rw [getD_map_range _ _ hx]
  rfl

/-- **`congrL` computes `Aᵀ β B`.** -/
theorem decVec_congrL (r c : ℕ) (A B : FMat) (β : FVec) :
    decVec (decFp p) (r * c) (congrL p r c A B β) =
      flatE r c ((decMat (decFp p) r r A)ᵀ * unflat r c β * decMat (decFp p) c c B) := by
  funext k
  simp only [decVec, congrL, flatE_apply]
  rw [getD_map_range _ _ k.2, decFp_singleton, cast_dotP]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, decMat, unflat, flatE_symm_apply]
  have h1 : (finProdFinEquiv.symm k).1.val = k / c := by
    simp [finProdFinEquiv_symm_apply, Fin.divNat]
  have h2 : (finProdFinEquiv.symm k).2.val = k % c := by
    simp [finProdFinEquiv_symm_apply, Fin.modNat]
  rw [h1, h2]
  simp only [decVec, decFp_eq_vel, finProdFinEquiv_apply_val]
  have e : ∀ l : Fin r, ((vel (colL r (k / c) A) l : ℕ) : Fp) *
      (vel (formColL p r c (k % c) B β) l : ℕ) =
      ∑ m : Fin c, (elt A l (k / c) : Fp) * ((vel β (l * c + m) : Fp) * (elt B m (k % c) : Fp)) := by
    intro l
    rw [vel_colL l.2, vel_formColL l.2, cast_dotP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [vel_rowL m.2, vel_colL m.2]
  simp only [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show (m : ℕ) + c * l = l * c + m by ring]
  simp only [elt, vel]
  ring

/-- The set of decoded listed vectors is the range of the decoding. -/
theorem setOf_decVec_eq_range {K : Type*} [Zero K] (dec : FElt → K) (n : ℕ) (vs : List FVec) :
    {w | ∃ v ∈ vs, decVec dec n v = w} = Set.range fun l : Fin vs.length => decVec dec n vs[l] := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hv
    exact ⟨⟨l, hl⟩, rfl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨_, List.getElem_mem l.2, rfl⟩

omit [Fact p.Prime] in
theorem decMat_colsM (n : ℕ) (bs : List FVec) (k : Fin n) (l : Fin bs.length) :
    decMat (decFp p) n bs.length (colsM n bs) k l = decVec (decFp p) n bs[l] k := by
  simp only [decMat, colsM, decVec]
  rw [getD_map_range _ _ k.2, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  rfl

/-- **`coordsL` computes coordinates**: for `w` in the span of the listed vectors, the computed
coordinates combine the listed vectors to `w`. -/
theorem coordsL_spec (n : ℕ) (bs : List FVec) (w : FVec)
    (hw : decVec (decFp p) n w ∈ spanVecs (decFp p) n bs) :
    ∑ l : Fin bs.length, decFp p ((coordsL p n bs w).getD l []) • decVec (decFp p) n bs[l] =
      decVec (decFp p) n w := by
  rw [spanVecs, setOf_decVec_eq_range, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨cf, hcf⟩ := hw
  have hsol : ∃ x, FpLA.solve p n bs.length (colsM n bs) w = some x := by
    rcases hs : FpLA.solve p n bs.length (colsM n bs) w with _ | x
    · refine absurd ⟨cf, ?_⟩ ((FpLA.solve_eq_none_iff n bs.length (colsM n bs) w).1 hs)
      rw [← hcf]
      funext k
      simp only [Matrix.mulVec, dotProduct, decMat_colsM, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    · exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := hsol
  have hAx := (FpLA.solve_some hx).1
  rw [← hAx]
  funext k
  simp only [coordsL, hx, Option.getD_some, Matrix.mulVec, dotProduct, decMat_colsM,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-! ### The generator codes -/

theorem decMat_grid (n : ℕ) (f : ℕ → ℕ → ℕ) (x y : Fin n) :
    decMat (decFp p) n n ((List.range n).map fun x => (List.range n).map fun y => [md p (f x y)])
      x y = (f x y : Fp) := by
  simp only [decMat]
  rw [getD_map_range _ _ x.2, getD_map_range _ _ y.2, decFp_singleton, cast_md]

/-- **The code of `δ(s)` at position `i`**: the block-diagonal matrix of the transpose of the
decoded `matInvP` block and of the listed coordinates. -/
theorem decMat_codeDL (dims : List ℕ) (bas : List FVec) (R : List FMat) (i : ℕ) :
    decMat (decFp p) (dd dims i + bas.length) (dd dims i + bas.length) (codeDL p dims bas R i) =
      blockSum (decMat (decFp p) (dd dims i) (dd dims i) (matInvP p (dd dims i) (R.getD i [])))ᵀ
        (fun l m : Fin bas.length => decFp p (((coordLs p dims bas R i).getD l []).getD m [])) := by
  have hd : ∀ x : Fin (dd dims i), (x : ℕ) < dims[i]?.getD 0 := fun x => by
    have := x.2; simpa [dd] using this
  apply matrix_ext_add
  · intro x y
    erw [blockSum_eq_blk, blk_castAdd_castAdd, Matrix.fromBlocks_apply₁₁, decMat_grid]
    simp [entD, decMat, decFp, elt, hd x, hd y]
  · intro x y
    erw [blockSum_eq_blk, blk_castAdd_natAdd, Matrix.fromBlocks_apply₁₂, decMat_grid]
    simp [entD, hd x]
  · intro x y
    erw [blockSum_eq_blk, blk_natAdd_castAdd, Matrix.fromBlocks_apply₂₁, decMat_grid]
    simp [entD, hd y]
  · intro x y
    erw [blockSum_eq_blk, blk_natAdd_natAdd, Matrix.fromBlocks_apply₂₂, decMat_grid]
    simp [entD, vel, decFp]

/-- The block `r_i` (`b × d`) read from a vector of `S` at offset `o`: `r_i[l, x] = e[o + x + d l]`. -/
def insBlk (d b o : ℕ) (e : FVec) : Matrix (Fin b) (Fin d) Fp :=
  fun l x => (vel e (o + x + d * l) : Fp)

/-- **The code of a shear at position `i`** decodes to `[[1, r_iᵀ], [0, 1]]`. -/
theorem decMat_codeSL (dims bs : List ℕ) (e : FVec) (i : ℕ) :
    decMat (decFp p) (dd dims i + dd bs i) (dd dims i + dd bs i) (codeSL p dims bs e i) =
      blk (fromBlocks 1 (insBlk (dd dims i) (dd bs i) (offR dims bs i) e)ᵀ 0 1) := by
  have hd : ∀ x : Fin (dd dims i), (x : ℕ) < dims[i]?.getD 0 := fun x => by
    have := x.2; simpa [dd] using this
  apply matrix_ext_add
  · intro x y
    erw [blk_castAdd_castAdd, Matrix.fromBlocks_apply₁₁, decMat_grid]
    simp [entS, hd x, hd y, Matrix.one_apply, Fin.ext_iff]
  · intro x y
    erw [blk_castAdd_natAdd, Matrix.fromBlocks_apply₁₂, decMat_grid]
    simp [entS, hd x, insBlk, dd]
  · intro x y
    erw [blk_natAdd_castAdd, Matrix.fromBlocks_apply₂₁, decMat_grid]
    simp [entS, hd y]
  · intro x y
    erw [blk_natAdd_natAdd, Matrix.fromBlocks_apply₂₂, decMat_grid]
    simp [entS, Matrix.one_apply, Fin.ext_iff]

/-- **The listed coordinates of the transformed basis forms** (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`): if the
columns of `M` are the coordinates of `Aᵀ β_l B` in a linearly independent family `β` (`A`, `B`
the decoded matrices of the positions `j`, `k`), `coordLs` lists the rows of `Mᵀ`. -/
theorem coordLs_eq (dims : List ℕ) (bas : List FVec) (R : List FMat) (i : ℕ)
    (hli : LinearIndependent Fp (basForm (p := p) (dd dims (fj i)) (dd dims (fk i)) bas))
    (M : Matrix (Fin bas.length) (Fin bas.length) Fp)
    (hM : ∀ l, ∑ m, M m l • basForm (dd dims (fj i)) (dd dims (fk i)) bas m =
      (decMat (decFp p) (dd dims (fj i)) (dd dims (fj i)) (R.getD (fj i) []))ᵀ *
        basForm (dd dims (fj i)) (dd dims (fk i)) bas l *
        decMat (decFp p) (dd dims (fk i)) (dd dims (fk i)) (R.getD (fk i) [])) :
    (fun l m : Fin bas.length => decFp p (((coordLs p dims bas R i).getD l []).getD m [])) = Mᵀ := by
  funext l m
  set r := dd dims (fj i)
  set c := dd dims (fk i)
  have hco : (coordLs p dims bas R i).getD l [] =
      coordsL p (r * c) bas (congrL p r c (R.getD (fj i) []) (R.getD (fk i) []) bas[l]) := by
    rw [coordLs, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    rfl
  have hfl : ∀ m' : Fin bas.length, flatE r c (basForm (p := p) r c bas m') =
      decVec (decFp p) (r * c) bas[m'] := fun m' => by
    simp [basForm, unflat]
  have hw : decVec (decFp p) (r * c) (congrL p r c (R.getD (fj i) []) (R.getD (fk i) []) bas[l]) =
      ∑ m', M m' l • decVec (decFp p) (r * c) bas[m'] := by
    rw [decVec_congrL]
    have h1 := congrArg (flatE (K := Fp) r c) (hM l)
    rw [map_sum] at h1
    simp only [map_smul, hfl] at h1
    exact h1.symm
  have hmem : decVec (decFp p) (r * c) (congrL p r c (R.getD (fj i) []) (R.getD (fk i) []) bas[l]) ∈
      spanVecs (decFp p) (r * c) bas := by
    rw [hw, spanVecs, setOf_decVec_eq_range]
    exact Submodule.sum_mem _ fun m' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m', rfl⟩)
  have hs := coordsL_spec (r * c) bas _ hmem
  rw [hw] at hs
  have hli' : LinearIndependent Fp fun m' : Fin bas.length => decVec (decFp p) (r * c) bas[m'] := by
    have := hli.map' (flatE (K := Fp) r c).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    funext m'
    exact (hfl m').symm
  have e : ∑ m' : Fin bas.length, (decFp p (((coordsL p (r * c) bas
      (congrL p r c (R.getD (fj i) []) (R.getD (fk i) []) bas[l])).getD m' [])) - M m' l) •
        decVec (decFp p) (r * c) bas[m'] = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hs, sub_self]
  have := sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli' _ e m)
  rw [hco, Matrix.transpose_apply]
  exact this

/-! ### The augmented tensor -/

theorem decArr3_grid (n₀ n₁ n₂ : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (i : Fin n₀) (j : Fin n₁) (k : Fin n₂) :
    decArr3 (decFp p) n₀ n₁ n₂ ((List.range n₀).map fun i => (List.range n₁).map fun j =>
      (List.range n₂).map fun k => [md p (f i j k)]) i j k = (f i j k : Fp) := by
  simp only [decArr3]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2, getD_map_range _ _ k.2, decFp_singleton,
    cast_md]

/-- The array of a point of `T` (coordinates `c + d₂ (b + d₁ a)`). -/
def tArr (dims : List ℕ) (t : FVec) : Arr3 Fp (dd dims 0) (dd dims 1) (dd dims 2) :=
  fun a b c => decFp p (t.getD (c + dd dims 2 * (b + dd dims 1 * a)) [])

/-- **The augmented tensor decodes to `t̃`** (`cubic:pairing-transport`). -/
theorem decArr3_augL (dims : List ℕ) (B₀ B₁ B₂ : List FVec) (t : FVec) :
    decArr3 (decFp p) (dd dims 0 + B₀.length) (dd dims 1 + B₁.length) (dd dims 2 + B₂.length)
        (augL p dims [B₀, B₁, B₂] t) =
      arrF (augS (tArr dims t) (basForm (dd dims 1) (dd dims 2) B₀) (basForm (dd dims 0) (dd dims 2) B₁)
        (basForm (dd dims 0) (dd dims 1) B₂)) := by
  have hd : ∀ (l : ℕ) (x : Fin (dd dims l)), (x : ℕ) < dims[l]?.getD 0 := fun l x => by
    have := x.2; simpa [dd] using this
  funext i j k
  simp only [arrF]
  erw [decArr3_grid]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
    simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, augS,
      Fin.val_castAdd, Fin.val_natAdd] <;>
    simp [entA, hd, tArr, basForm, unflat, flatE_symm_apply, decVec, vel, decFp,
      finProdFinEquiv_apply_val, tIdxL] <;>
    ring_nf

end GroupIso.ThreeTensor.Alg3
