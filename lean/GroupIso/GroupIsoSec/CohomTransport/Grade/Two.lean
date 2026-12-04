import GroupIso.GroupIsoSec.CohomTransport.Grade.One

/-!
# The grade instance in degree two

`group:reduction-to-trivial-coefficients`, `group:degree-two` ("Here `D` is a single `K`-module of dimension at most `d`"). For
`j = 2` the coefficients of an instance are the single argument space `V_1 = B`
(`CohomTransInst.Valid.single`), so the grade `D_i = B_i / B_{i-1}` is given in coordinates: a basis
`E` of `B_i` extending a basis of `B_{i-1}` (`spanBasis` of `B_{i-1} ++ B_i`, whose first vectors
are the basis of `B_{i-1}`, `spanBasis_append`), and the coordinates of the last `s` vectors,
`s = dim D_i`.

* `coordV`: the coordinates in `D_i` of a vector of `B_i`, by solving in the basis `E`.
* `αmat`: the matrix of the action of an element of `Γ` on `D_i`.
* `gradeTwo`: the instance, with the single argument `D_i`, the trivial action of `Q`, and the
  induced action of `⟨hs⟩`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable Matrix
open GroupIso.GroupIsoSec.CohomAlg2.Filt

/-! ### Definitions -/

/-- The coordinates, from position `a0` on and normalized to length `s`, of the solution of
`E x = v`. -/
def coordV (p D : ℕ) (E : List FVec) (a0 s : ℕ) (v : FVec) : FVec :=
  normVecP p s (((FpLA.solve p D E.length (repMat D E.length E) v).getD []).drop a0)

/-- The basis `E` of `B_i` extending a basis of `B_{i-1}`. -/
def gE (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (i : ℕ) : List FVec :=
  FpLA.spanBasis I.base.p (gD I) (gBi memb I (i - 1) ++ gBi memb I i)

/-- The number of basis vectors of `B_{i-1}`. -/
def gA0 (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (i : ℕ) : ℕ :=
  (FpLA.spanBasis I.base.p (gD I) (gBi memb I (i - 1))).length

/-- The dimension `s` of `D_i`. -/
def gS (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (i : ℕ) : ℕ :=
  (gE memb I i).length - gA0 memb I i

/-- The coordinates in `D_i`. -/
def gCoord (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (i : ℕ) (v : FVec) :
    FVec :=
  coordV I.base.p (gD I) (gE memb I i) (gA0 memb I i) (gS memb I i) v

/-- The coordinate vectors of `g E_{a0 + b}`, for an element with data `e`. -/
def αcols (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (i : ℕ) (e : EData) :
    List FVec :=
  (List.range (gS memb I i)).map fun b => gCoord memb I i (matVecP I.base.p (gD I)
    (tensorMatP I.base.p (gD I) I.dims e.2.2.1 e.2.2.2.1 (shapeT I.shape))
    ((gE memb I i).getD (gA0 memb I i + b) []))

/-- The matrix of the action of an element with data `e` on `D_i`: column `b` is the coordinate
vector of `g E_{a0 + b}`. -/
def αmat (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (i : ℕ) (e : EData) :
    FMat :=
  (List.range (gS memb I i)).map fun r => (List.range (gS memb I i)).map fun b =>
    [vel ((αcols memb I i e).getD b []) r]

/-- **The grade instance in degree two.** -/
abbrev gradeTwo (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (i : ℕ) (a : List ℕ)
    (hs : List (List ℕ)) : CohomTransInst :=
  gradeJ memb I i a hs [gS memb I i]
    ((List.range I.base.qgens.length).map fun _ => [idMatP I.base.p (gS memb I i)])
    (fun e => [αmat memb I i e]) I.PB ((List.range (gS memb I i)).map (unitV (gS memb I i)))
    (gCoord memb I i) (cochZeroP I.base.p (gS memb I i) (gL I))

/-! ### Bases extending a basis -/

theorem elim_append (p k : ℕ) (vs ws : List (List ℕ)) :
    ∃ X, (FpLA.elim p k (vs ++ ws)).1 = (FpLA.elim p k vs).1 ++ X := by
  rw [FpLA.elim, List.foldl_append]
  have key : ∀ (st : FpLA.Basis × List (List ℕ)) (ws : List (List ℕ)),
      ∃ X, (ws.foldl (FpLA.elimStep p k) st).1 = st.1 ++ X := by
    intro st ws
    induction ws generalizing st with
    | nil => exact ⟨[], by simp⟩
    | cons w ws ih =>
      obtain ⟨X, hX⟩ := ih (FpLA.elimStep p k st w)
      rw [List.foldl_cons, hX]
      unfold FpLA.elimStep
      dsimp only
      split_ifs
      · exact ⟨_ :: X, by rw [List.append_assoc, List.singleton_append]⟩
      · exact ⟨X, rfl⟩
  exact key _ ws

/-- The basis of a concatenation extends the basis of the first part. -/
theorem spanBasis_append (p n : ℕ) (vs ws : List FVec) :
    ∃ X, FpLA.spanBasis p n (vs ++ ws) = FpLA.spanBasis p n vs ++ X := by
  obtain ⟨X, hX⟩ := elim_append p n (vs.map (FpLA.vecN p n)) (ws.map (FpLA.vecN p n))
  refine ⟨X.map fun b => FpLA.toFVec b.2, ?_⟩
  rw [FpLA.spanBasis, FpLA.spanBasis, List.map_append, hX, List.map_append]

/-! ### Coordinates -/

section Coord

variable {p : ℕ} [Fact p.Prime] {D : ℕ} {E : List FVec}
  (hli : LinearIndependent (ZMod p) fun c : Fin E.length => decVec (decFp p) D E[c])

local notation "V[" n "] " v => decVec (decFp p) n v

/-- The map `x ↦ Σ_c x_c E_c`. -/
noncomputable abbrev Em (D : ℕ) (E : List FVec) :
    (Fin E.length → ZMod p) →ₗ[ZMod p] (Fin D → ZMod p) :=
  (colMat (p := p) D E).mulVecLin

include hli in
theorem Em_injective : Function.Injective (Em (p := p) D E) := by
  have : LinearIndependent (ZMod p) (colMat (p := p) D E).col := by
    convert hli using 1
    funext c
    funext r
    simp [colMat, Matrix.col]
  exact Matrix.mulVec_injective_iff.2 this

include hli in
theorem Em_ker : LinearMap.ker (Em (p := p) D E) = ⊥ :=
  LinearMap.ker_eq_bot.2 (Em_injective hli)

/-- A left inverse of `Em`. -/
noncomputable def lft : (Fin D → ZMod p) →ₗ[ZMod p] (Fin E.length → ZMod p) :=
  (LinearMap.exists_leftInverse_of_injective (Em (p := p) D E) (Em_ker hli)).choose

theorem lft_Em (y : Fin E.length → ZMod p) : lft hli (Em (p := p) D E y) = y :=
  LinearMap.congr_fun
    (LinearMap.exists_leftInverse_of_injective (Em (p := p) D E) (Em_ker hli)).choose_spec y

/-- The last `E.length - a0` coordinates. -/
def projHi (n a0 : ℕ) : (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n - a0) → ZMod p) where
  toFun x r := x ⟨a0 + r, by have := r.2; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The coordinate map** on `span E`: the coordinates from position `a0` on. -/
noncomputable def piC (a0 : ℕ) : (Fin D → ZMod p) →ₗ[ZMod p] (Fin (E.length - a0) → ZMod p) :=
  projHi E.length a0 ∘ₗ lft hli

theorem piC_Em (a0 : ℕ) (y : Fin E.length → ZMod p) :
    piC hli a0 (Em (p := p) D E y) =
      fun r : Fin (E.length - a0) => y ⟨a0 + r, by have := r.2; omega⟩ := by
  simp only [piC, LinearMap.coe_comp, Function.comp_apply, lft_Em]
  rfl

omit [Fact p.Prime] in
theorem decMat_repMat : decMat (decFp p) D E.length (repMat D E.length E) = colMat (p := p) D E := by
  ext r c
  simp only [decMat, repMat, colMat, Matrix.of_apply, decVec]
  rw [getD_map_range _ _ r.2, getD_map_range _ _ c.2]
  rfl

include hli in
/-- **`coordV` computes the coordinate map** on `span E`. -/
theorem decVec_coordV (a0 : ℕ) {w : FVec} (hw : (V[D] w) ∈ LinearMap.range (Em (p := p) D E)) :
    (V[E.length - a0] (coordV p D E a0 (E.length - a0) w)) = piC hli a0 (V[D] w) := by
  obtain ⟨y, hy⟩ := hw
  rcases hs : FpLA.solve p D E.length (repMat D E.length E) w with _ | x
  · refine absurd ⟨y, ?_⟩ ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
    rw [decMat_repMat]
    exact hy
  · have hx := (FpLA.solve_some hs).1
    rw [decMat_repMat] at hx
    have hxy : (V[E.length] x) = y := Em_injective hli (hx.trans hy.symm)
    rw [← hy, piC_Em, coordV, hs, Option.getD_some, decVec_normVecP (p := p)]
    funext r
    simp only [decVec, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [← hxy]
    rfl

theorem Em_single (c : Fin E.length) :
    Em (p := p) D E (Pi.single c 1) = V[D] (E[c]) := by
  funext r
  simp only [Em, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, colMat, Matrix.of_apply]
  rw [List.getD_eq_getElem _ _ c.2]
  rfl

theorem piC_E (a0 : ℕ) (c : Fin E.length) :
    piC hli a0 (V[D] (E[c])) = fun r : Fin (E.length - a0) => if a0 + r = c then 1 else 0 := by
  rw [← Em_single, piC_Em]
  funext r
  simp only [Pi.single_apply, Fin.ext_iff]

theorem range_Em : LinearMap.range (Em (p := p) D E) = spanVecs (decFp p) D E :=
  (spanVecs_eq_range D E).symm

/-- The vectors of `E` before position `a0` are killed by the coordinate map. -/
theorem piC_take (a0 : ℕ) : spanVecs (decFp p) D (E.take a0) ≤ LinearMap.ker (piC hli a0) := by
  rw [spanVecs, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hw
  have hc' : c < E.length := by have := hc; simp at this; omega
  have hca : c < a0 := by have := hc; simp at this; omega
  simp only [SetLike.mem_coe, LinearMap.mem_ker]
  rw [List.getElem_take]
  have := piC_E hli a0 ⟨c, hc'⟩
  show piC hli a0 (V[D] (E[(⟨c, hc'⟩ : Fin E.length)])) = 0
  rw [this]
  funext r
  simp only [Pi.zero_apply]
  rw [ite_eq_right (fun h => by have : a0 + (r : ℕ) = c := h; omega)]

/-- The kernel of the coordinate map on `span E` is spanned by the vectors before `a0`. -/
theorem mem_take_of_piC {a0 : ℕ} {v : Fin D → ZMod p}
    (hv : v ∈ LinearMap.range (Em (p := p) D E)) (h0 : piC hli a0 v = 0) :
    v ∈ spanVecs (decFp p) D (E.take a0) := by
  obtain ⟨y, rfl⟩ := hv
  have hy : ∀ c : Fin E.length, a0 ≤ c → y c = 0 := by
    intro c hc
    have := congrFun h0 ⟨c - a0, by have := c.2; omega⟩
    rw [piC_Em] at this
    simpa [show a0 + (c - a0) = c by omega] using this
  have hsum : Em (p := p) D E y = ∑ c : Fin E.length, y c • V[D] (E[c]) := by
    funext r
    simp only [Em, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, colMat, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [List.getD_eq_getElem _ _ c.2, mul_comm]
    rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun c _ => ?_
  by_cases hc : (c : ℕ) < a0
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨E[c], ?_, rfl⟩)
    rw [List.mem_iff_getElem]
    exact ⟨c, by simp; omega, by rw [List.getElem_take]; rfl⟩
  · rw [hy c (by omega), zero_smul]
    exact zero_mem _

/-- The coordinate map is onto. -/
theorem map_piC_range (a0 : ℕ) :
    (LinearMap.range (Em (p := p) D E)).map (piC hli a0) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  refine ⟨Em (p := p) D E fun c => if h : a0 ≤ (c : ℕ) then z ⟨c - a0, by have := c.2; omega⟩
    else 0, ⟨_, rfl⟩, ?_⟩
  rw [piC_Em]
  funext r
  simp

end Coord

/-! ### Tensor modules with a single factor -/

section Single

variable {K : Type*} [Field K] {p : ℕ} {d : ℕ → ℕ}

theorem blockSum_zero {a : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin 0) (Fin 0) K) :
    blockSum A B = A.submatrix (Fin.cast (add_zero a)) (Fin.cast (add_zero a)) := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]
      rfl
    | right j => exact j.elim0
  | right i => exact i.elim0

theorem kron_one_one {a : ℕ} (A : Matrix (Fin a) (Fin a) K) :
    kron A (1 : Matrix (Fin 1) (Fin 1) K) =
      A.submatrix (Fin.cast (mul_one a)) (Fin.cast (mul_one a)) := by
  ext i j
  simp only [kron, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  have hi : finProdFinEquiv.symm i = (Fin.cast (mul_one a) i, 0) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext
    simp [finProdFinEquiv_apply_val]
  have hj : finProdFinEquiv.symm j = (Fin.cast (mul_one a) j, 0) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext
    simp [finProdFinEquiv_apply_val]
  rw [hi, hj]
  simp

theorem factorMat_zero (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) :
    factorMat p d M ⟨0, false, 0⟩ = M 0 := by
  simp [factorMat]

theorem shapeDim_single {Z : TensorShape} (hZ : Z = [[(⟨0, false, 0⟩ : Factor)]]) :
    shapeDim d Z = d 0 := by
  subst hZ
  simp [shapeDim, compDim]

/-- The tensor module of a single factor `V_0`: its matrix is that of `V_0`. -/
theorem shapeMat_single {Z : TensorShape} (hZ : Z = [[(⟨0, false, 0⟩ : Factor)]])
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) :
    shapeMat p d M Z = (M 0).submatrix (Fin.cast (shapeDim_single hZ))
      (Fin.cast (shapeDim_single hZ)) := by
  subst hZ
  have h1 : blockSum (kron (factorMat p d M ⟨0, false, 0⟩) (1 : Matrix (Fin 1) (Fin 1) K))
      (1 : Matrix (Fin 0) (Fin 0) K) =
      (M 0).submatrix (Fin.cast (by simp : d 0 * 1 + 0 = d 0))
        (Fin.cast (by simp : d 0 * 1 + 0 = d 0)) := by
    rw [blockSum_zero, kron_one_one, factorMat_zero, Matrix.submatrix_submatrix]
    rfl
  exact h1

/-- The cast of vectors along an equality of lengths. -/
def castL {n m : ℕ} (h : n = m) : (Fin n → K) →ₗ[K] (Fin m → K) where
  toFun v t := v (Fin.cast h.symm t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem castL_apply {n m : ℕ} (h : n = m) (v : Fin n → K) (t : Fin m) :
    castL h v t = v (Fin.cast h.symm t) := rfl

theorem castL_injective {n m : ℕ} (h : n = m) : Function.Injective (castL (K := K) h) := by
  subst h
  intro v w hvw
  funext t
  exact congrFun hvw t

theorem castL_surjective {n m : ℕ} (h : n = m) : Function.Surjective (castL (K := K) h) := by
  subst h
  intro v
  exact ⟨v, rfl⟩

theorem decVec_castL {n m : ℕ} (h : n = m) (dec : FElt → K) (w : FVec) :
    decVec dec m w = castL h (decVec dec n w) := by
  subst h
  rfl

theorem shapeMat_single_mulVec {Z : TensorShape} (hZ : Z = [[(⟨0, false, 0⟩ : Factor)]])
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (v : Fin (d 0) → K) :
    shapeMat p d M Z *ᵥ castL (shapeDim_single hZ).symm v =
      castL (shapeDim_single hZ).symm (M 0 *ᵥ v) := by
  rw [shapeMat_single hZ]
  funext t
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, castL_apply]
  rw [← Equiv.sum_comp (finCongr (shapeDim_single hZ)).symm]
  rfl

end Single

/-! ### The basis of `B_i` in degree two -/

section Basis

variable (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (i : ℕ)

/-- The basis `E` of `B_i`, with `D = dim Z_B`. -/
def E2 : List FVec := FpLA.spanBasis I.base.p I.D (gBi memb I (i - 1) ++ gBi memb I i)

/-- The number of basis vectors of `B_{i-1}`. -/
def a02 : ℕ := (FpLA.spanBasis I.base.p I.D (gBi memb I (i - 1))).length

variable {memb I i}

theorem gE_eq (hI : I.Valid) : gE memb I i = E2 memb I i := by rw [gE, E2, gD_eq hI]

theorem gA0_eq (hI : I.Valid) : gA0 memb I i = a02 memb I i := by rw [gA0, a02, gD_eq hI]

theorem gS_eq (hI : I.Valid) : gS memb I i = (E2 memb I i).length - a02 memb I i := by
  rw [gS, gE_eq hI, gA0_eq hI]

theorem hli2 (hp : I.base.p.Prime) : LinearIndependent (ZMod I.base.p)
    fun c : Fin (E2 memb I i).length => decVec (decFp I.base.p) I.D (E2 memb I i)[c] := by
  have : Fact I.base.p.Prime := ⟨hp⟩
  exact FpLA.spanBasis_linearIndependent I.D _

theorem E2_append : ∃ X, E2 memb I i =
    FpLA.spanBasis I.base.p I.D (gBi memb I (i - 1)) ++ X :=
  spanBasis_append _ _ _ _

theorem a02_le : a02 memb I i ≤ (E2 memb I i).length := by
  obtain ⟨X, hX⟩ := E2_append (memb := memb) (I := I) (i := i)
  rw [hX, a02, List.length_append]
  omega

theorem take_E2 : (E2 memb I i).take (a02 memb I i) =
    FpLA.spanBasis I.base.p I.D (gBi memb I (i - 1)) := by
  obtain ⟨X, hX⟩ := E2_append (memb := memb) (I := I) (i := i)
  rw [hX, a02, List.take_left]

theorem spanVecs_append {p n : ℕ} (l₁ l₂ : List FVec) :
    spanVecs (decFp p) n (l₁ ++ l₂) = spanVecs (decFp p) n l₁ ⊔ spanVecs (decFp p) n l₂ := by
  rw [spanVecs, spanVecs, spanVecs, ← Submodule.span_union]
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

variable (hmemb : MembOK memb) (hI : I.Valid) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β)
include hmemb hI hA

theorem span_E2 (hi : 0 < i) : spanVecs (decFp I.base.p) I.D (E2 memb I i) = NBi I hQ ρ i := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [E2, FpLA.spanBasis_span, spanVecs_append, span_gBi hmemb hI hA, span_gBi hmemb hI hA]
  exact sup_eq_right.2 (NBi_pred_succ hI hA hi)

theorem span_take_E2 : spanVecs (decFp I.base.p) I.D ((E2 memb I i).take (a02 memb I i)) =
    NBi I hQ ρ (i - 1) := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [take_E2, FpLA.spanBasis_span, span_gBi hmemb hI hA]

theorem range_Em2 [Fact I.base.p.Prime] (hi : 0 < i) :
    LinearMap.range (Em (p := I.base.p) I.D (E2 memb I i)) = NBi I hQ ρ i := by
  rw [range_Em, span_E2 hmemb hI hA hi]

end Basis

/-! ### The coordinate map and the action on `D_i` -/

section Action

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {I : CohomTransInst}
  (hI : I.Valid) {i : ℕ} (hi : 0 < i) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β)

theorem hS2 (hI : I.Valid) : (E2 memb I i).length - a02 memb I i = gS memb I i :=
  (gS_eq hI).symm

/-- The coordinate map `B_i → F_p^s` with kernel `B_{i-1}`. -/
noncomputable def piS (memb : PermGrp × List ℕ → Option SLP) (i : ℕ) (hI : I.Valid)
    [Fact I.base.p.Prime] :
    I.Vec →ₗ[ZMod I.base.p] (Fin (gS memb I i) → ZMod I.base.p) :=
  castL (hS2 hI) ∘ₗ piC (hli2 hI.base.prime) (a02 memb I i)

/-- The basis vector `E_{a0 + b}` of `B_i`. -/
def eB (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (i b : ℕ) : I.Vec :=
  decVec (decFp I.base.p) I.D ((E2 memb I i).getD (a02 memb I i + b) [])

variable [Fact I.base.p.Prime]

omit [Fact I.base.p.Prime] in
theorem eB_eq (b : Fin (gS memb I i)) (hb : a02 memb I i + b < (E2 memb I i).length) :
    eB memb I i b = decVec (decFp I.base.p) I.D ((E2 memb I i)[(⟨a02 memb I i + b, hb⟩ :
      Fin (E2 memb I i).length)]) := by
  rw [eB, List.getD_eq_getElem _ _ hb]
  rfl

omit [Fact I.base.p.Prime] in
theorem lt_of_gS (hI : I.Valid) (b : Fin (gS memb I i)) :
    a02 memb I i + b < (E2 memb I i).length := by
  have h1 := b.2
  have h2 := gS_eq (memb := memb) (i := i) hI
  have h3 := a02_le (memb := memb) (I := I) (i := i)
  omega

omit [Fact I.base.p.Prime] in
include hmemb hI hA hi in
theorem eB_mem (b : Fin (gS memb I i)) : eB memb I i b ∈ NBi I hQ ρ i := by
  rw [eB_eq b (lt_of_gS hI b), ← span_E2 hmemb hI hA hi]
  exact Submodule.subset_span ⟨_, List.getElem_mem _, rfl⟩

theorem piS_eB (hI : I.Valid) (b : Fin (gS memb I i)) :
    piS memb i hI (eB memb I i b) = Pi.single b 1 := by
  rw [eB_eq b (lt_of_gS hI b), piS, LinearMap.coe_comp, Function.comp_apply, piC_E]
  funext r
  rw [castL_apply, Pi.single_apply]
  simp only [Fin.ext_iff, Fin.val_cast]
  split_ifs <;> simp_all

include hmemb hA in
theorem piS_ker {v : I.Vec} (hv : v ∈ NBi I hQ ρ (i - 1)) : piS memb i hI v = 0 := by
  rw [← span_take_E2 hmemb hI hA] at hv
  have := piC_take (hli2 hI.base.prime) (a02 memb I i) hv
  rw [LinearMap.mem_ker] at this
  rw [piS, LinearMap.coe_comp, Function.comp_apply, this, map_zero]

include hmemb hA hi in
theorem piS_kerInv {v : I.Vec} (hv : v ∈ NBi I hQ ρ i) (h0 : piS memb i hI v = 0) :
    v ∈ NBi I hQ ρ (i - 1) := by
  rw [← span_take_E2 hmemb hI hA]
  rw [← range_Em2 hmemb hI hA hi] at hv
  refine mem_take_of_piC (hli2 hI.base.prime) hv ?_
  apply castL_injective (hS2 hI)
  rw [map_zero]
  exact h0

include hmemb hA hi in
theorem map_piS : (NBi I hQ ρ i).map (piS memb i hI) = ⊤ := by
  rw [← range_Em2 hmemb hI hA hi, piS, Submodule.map_comp, map_piC_range, Submodule.map_top,
    LinearMap.range_eq_top]
  exact castL_surjective _

include hmemb hA hi in
/-- Every vector of `B_i` is congruent modulo `B_{i-1}` to the combination of the `E_{a0+b}` given
by its coordinates. -/
theorem sub_sum_mem {v : I.Vec} (hv : v ∈ NBi I hQ ρ i) :
    v - ∑ b : Fin (gS memb I i), piS memb i hI v b • eB memb I i b ∈ NBi I hQ ρ (i - 1) := by
  refine piS_kerInv hmemb hI hi hA (sub_mem hv (Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (eB_mem hmemb hI hi hA b))) ?_
  rw [map_sub, map_sum]
  simp only [map_smul, piS_eB hI]
  rw [sub_eq_zero]
  funext r
  simp [Finset.sum_apply, Pi.single_apply]

/-- The matrix of `g ∈ Γ` on `D_i`: column `b` holds the coordinates of `g E_{a0+b}`. -/
noncomputable def αM (memb : PermGrp × List ℕ → Option SLP) (i : ℕ) (hI : I.Valid) (α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k))
    (ZMod I.base.p)) (g : I.base.Γ) : Matrix (Fin (gS memb I i)) (Fin (gS memb I i)) (ZMod I.base.p) :=
  Matrix.of fun r b => piS memb i hI (I.LΓ α g *ᵥ eB memb I i b) r

include hmemb hA hi in
/-- **The coordinate map is equivariant.** -/
theorem piS_LΓ (g : I.base.Γ) {v : I.Vec} (hv : v ∈ NBi I hQ ρ i) :
    piS memb i hI (I.LΓ α g *ᵥ v) = αM memb i hI α g *ᵥ piS memb i hI v := by
  have hd := sub_sum_mem hmemb hI hi hA hv
  have h0 := piS_ker hmemb hI hA (NBi_LΓ hI hA g _ hd)
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero, Matrix.mulVec_sum, map_sum] at h0
  rw [h0]
  funext r
  simp only [Matrix.mulVec_smul, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, αM, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem αM_one : αM memb i hI α (1 : I.base.Γ) =
    (1 : Matrix (Fin (gS memb I i)) (Fin (gS memb I i)) _) := by
  ext r b
  simp only [αM, Matrix.of_apply, LΓ_one hI, Matrix.one_mulVec, piS_eB hI, Pi.single_apply,
    Matrix.one_apply]

include hmemb hA hi in
theorem αM_mul (g h : I.base.Γ) : αM memb i hI α (g * h) = αM memb i hI α g * αM memb i hI α h := by
  ext r b
  simp only [αM, Matrix.of_apply, LΓ_mul hI, ← Matrix.mulVec_mulVec]
  rw [piS_LΓ hmemb hI hi hA g (NBi_LΓ hI hA h _ (eB_mem hmemb hI hi hA b))]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply]
  rfl

include hmemb hi hA in
/-- The action of `Γ` on `D_i`. -/
noncomputable def αHom :
    I.base.Γ →* Matrix (Fin (gS memb I i)) (Fin (gS memb I i)) (ZMod I.base.p) where
  toFun := αM memb i hI α
  map_one' := αM_one hI
  map_mul' := αM_mul hmemb hI hi hA

end Action

/-! ### The grade instance in degree two -/

theorem decVec_cochZeroP_getD (p n s L t : ℕ) :
    decVec (decFp p) n ((cochZeroP p s L).getD t []) = 0 := by
  funext r
  show decFp p (((cochZeroP p s L).getD t []).getD r []) = 0
  by_cases ht : t < L
  · rw [cochZeroP, getD_map_range _ _ ht, normVecP]
    by_cases hr : (r : ℕ) < s
    · rw [getD_map_range _ _ hr]
      simp [vel, decFp, md]
    · rw [List.getD_eq_default _ _ (by simpa using hr)]
      simp [decFp]
  · have h0 : (cochZeroP p s L).getD t [] = [] :=
      List.getD_eq_default _ _ (by simp [cochZeroP]; omega)
    rw [h0]
    simp [decFp]

section Inst

theorem decVec_coordV' {p : ℕ} [Fact p.Prime] {D : ℕ} {E : List FVec}
    (hli : LinearIndependent (ZMod p) fun c : Fin E.length => decVec (decFp p) D E[c])
    (a0 s : ℕ) (hs : E.length - a0 = s) {w : FVec}
    (hw : decVec (decFp p) D w ∈ LinearMap.range (Em (p := p) D E)) :
    decVec (decFp p) s (coordV p D E a0 s w) = castL hs (piC hli a0 (decVec (decFp p) D w)) := by
  subst hs
  exact decVec_coordV hli a0 hw

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {I : CohomTransInst}
  (hI : I.Valid) {i : ℕ} (hi : 0 < i) {a : List ℕ} {hs : List (List ℕ)} (hD : Desc I i a hs)
  (hj : I.j = 2)

set_option quotPrecheck false in
local notation "J" => gradeTwo memb I i a hs

include hI hj in
theorem hsh2 : I.shape = [[(⟨0, false, 0⟩ : Factor)]] := (hI.single hj).1

include hI hj in
theorem hJD : (J).D = gS memb I i := shapeDim_single (hsh2 (I := I) hI hj)

/-- The coordinate map `B_i → D_i`, into the vectors of the grade instance. -/
noncomputable def π2 [Fact I.base.p.Prime] :
    I.Vec →ₗ[ZMod I.base.p] (gradeTwo memb I i a hs).Vec :=
  castL (hJD hI hj).symm ∘ₗ piS memb i hI

variable [Fact I.base.p.Prime] {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β)

omit [Fact I.base.p.Prime] in
include hI in
theorem gCoord_eq (w : FVec) :
    gCoord memb I i w = coordV I.base.p I.D (E2 memb I i) (a02 memb I i) (gS memb I i) w := by
  rw [gCoord, gD_eq hI, gE_eq hI, gA0_eq hI]

include hmemb hi hA in
theorem decVec_gCoord {w : FVec} (hw : decVec (decFp I.base.p) I.D w ∈ NBi I hQ ρ i) :
    decVec (decFp I.base.p) (gS memb I i) (gCoord memb I i w) =
      piS memb i hI (decVec (decFp I.base.p) I.D w) := by
  rw [gCoord_eq hI]
  rw [← range_Em2 hmemb hI hA hi] at hw
  exact decVec_coordV' (hli2 hI.base.prime) _ _ (hS2 hI) hw

include hmemb hi hA in
/-- **The coordinates computed by the algorithm** are those of `π2`. -/
theorem convOK2 :
    ConvOK I hQ ρ i (gCoord memb I i) (π2 hI hj (memb := memb) (i := i) (a := a) (hs := hs)) := by
  intro w hw
  rw [decVec_castL (hJD hI hj).symm, decVec_gCoord hmemb hI hi hA hw]
  rfl

include hmemb hi hA in
/-- The listed matrices of the action on `D_i` decode to `αM`. -/
theorem decMat_αmat {ch : I.base.Γ → I.Cochain hQ} {e : EData} {g : I.base.Γ}
    (he : ERel I hQ ρ α β ch e g) :
    decMat (decFp I.base.p) (gS memb I i) (gS memb I i) (αmat memb I i e) =
      αM memb i hI α g := by
  ext r b
  have hw : decVec (decFp I.base.p) I.D (matVecP I.base.p I.D
      (tensorMatP I.base.p I.D I.dims e.2.2.1 e.2.2.2.1 (shapeT I.shape))
      ((E2 memb I i).getD (a02 memb I i + b) [])) = I.LΓ α g *ᵥ eB memb I i b := by
    rw [decVec_matVecP, decMat_tensorMat hI he.2.2.1]
    rfl
  have hmem : I.LΓ α g *ᵥ eB memb I i b ∈ NBi I hQ ρ i :=
    NBi_LΓ hI hA g i (eB_mem hmemb hI hi hA b)
  have h := congrFun (decVec_gCoord hmemb hI hi hA (hw ▸ hmem)) r
  rw [hw] at h
  simp only [decMat, αmat, Matrix.of_apply, αM]
  rw [getD_map_range _ _ r.2, getD_map_range _ _ b.2, decFp_singleton, αcols,
    getD_map_range _ _ b.2, ← h]
  simp only [decVec, gD_eq hI, gE_eq hI, gA0_eq hI]
  rfl

/-- The trivial action of `Q` on `D_i`. -/
noncomputable def ρJ2 (J' : CohomTransInst) (hQ' : IsGroupTable J'.base.Q) (k : ℕ) :
    (letI := hQ'.group; TableGroup J'.base.Q →*
      Matrix (Fin (J'.d k)) (Fin (J'.d k)) (ZMod J'.base.p)) :=
  letI := hQ'.group; 1

omit [Fact I.base.p.Prime] in
include hmemb hI hD in
theorem gradeTwo_Γ : (J).base.Γ = genGroup I.base.m hs :=
  restrictTo_Γ hmemb hI (hhs_of hD)

omit [Fact I.base.p.Prime] in
include hmemb hI hD in
theorem gradeTwo_le : (J).base.Γ ≤ I.base.Γ := by
  rw [gradeTwo_Γ hmemb hI hD]
  exact hD.2.1

/-- The action of `⟨hs⟩` on `D_i`, as the action data of the grade instance. -/
noncomputable def αJ2 (hle : (J).base.Γ ≤ I.base.Γ) :
    (k : ℕ) → (J).base.Γ →* Matrix (Fin ((J).d k)) (Fin ((J).d k)) (ZMod I.base.p)
  | 0 => (αHom hmemb hI hi hA).comp (Subgroup.inclusion hle)
  | _ + 1 => 1

theorem shapeMat_ρJ2 (q : TableGroup I.base.Q) :
    (J).LQ hQ (ρJ2 J hQ) q = 1 := by
  have : CharP (ZMod I.base.p) I.base.p := ZMod.charP _
  exact shapeMat_one _

include hI hj in
/-- The coefficients of the grade instance are all of `F_p^s`. -/
theorem NBsp_two : spanVecs (decFp I.base.p) (J).D
    ((List.range (gS memb I i)).map (unitV (gS memb I i))) = ⊤ := by
  have hD' := hJD (memb := memb) (i := i) (a := a) (hs := hs) hI hj
  refine eq_top_iff.2 fun v _ => ?_
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨unitV (gS memb I i) t, List.mem_map.2 ⟨t, List.mem_range.2 (hD' ▸ t.2), rfl⟩, ?_⟩
  funext r
  simp only [decVec, unitV]
  rw [getD_map_range _ _ (hD' ▸ r.2), decFp_singleton]
  by_cases h : (r : ℕ) = t
  · rw [ite_eq_left h, ite_eq_left (Fin.ext h).symm]; simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h']))]; simp

include hmemb hI hi hD hj hA in
/-- The semantic data of the grade instance in degree two. -/
theorem gradeTwo_sem :
    GradeSem I hI hQ ρ α β (dataOf memb I hs) [gS memb I i]
      ((List.range I.base.qgens.length).map fun _ => [idMatP I.base.p (gS memb I i)])
      ((dataOf memb I hs).map fun e => [αmat memb I i e]) I.shape I.PB
      ((List.range (gS memb I i)).map (unitV (gS memb I i)))
      ((gZN memb I i).map (convC I.base.p (gD I) (gL I) (gCoord memb I i)))
      ((gZP memb I i).map (convC I.base.p (gD I) (gL I) (gCoord memb I i)))
      ((dataOf memb I hs).map fun e =>
        convC I.base.p (gD I) (gL I) (gCoord memb I i) (gTr memb I i e I.x))
      (cochZeroP I.base.p (gS memb I i) (gL I))
      (convC I.base.p (gD I) (gL I) (gCoord memb I i)
        (gTr memb I i (edInv (parOf I) (elemD memb I a)) I.y)) i
      (π2 hI hj) (ρJ2 J hQ) (αJ2 hmemb hI hi hA (gradeTwo_le hmemb hI hD))
      (gradeTwo_le hmemb hI hD) := by
  have hconv := convOK2 hmemb hI hi hj hA (a := a) (hs := hs)
  obtain ⟨ch₀, hch₀⟩ := (hI.subquotient ρ α β hA).2.2.2.2.1
  obtain ⟨gs, hgs, -⟩ := dataOf_rel hmemb hI (hhs_of hD) hA hch₀
  have hπ0 : ∀ v ∈ NBi I hQ ρ (i - 1), π2 hI hj (memb := memb) (i := i) (a := a) (hs := hs) v = 0 :=
    fun v hv => by
      rw [π2, LinearMap.coe_comp, Function.comp_apply, piS_ker hmemb hI hA hv, map_zero]
  have hmap0 : (NBi I hQ ρ (i - 1)).map (π2 hI hj (memb := memb) (i := i) (a := a) (hs := hs)) =
      ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨v, hv, rfl⟩
    exact (Submodule.mem_bot _).2 (hπ0 v hv)
  refine
    { hπN := ?_
      hπP := ?_
      hπker := fun v hv hπv => ?_
      hρJ := fun q v hv => ?_
      hαJ := fun g v hv => ?_
      hN := gradeJ_hN hmemb hI hA _ hconv
      hP := gradeJ_hP hmemb hI hA _ hconv
      hJA := ⟨fun k hk r hr h => ?_, fun k hk r hr σ hσ => ?_,
        (restrict_actionsOK hA hgs).2.2.1, fun k g q => ?_⟩ }
  · show spanVecs (decFp I.base.p) (J).D ((List.range (gS memb I i)).map (unitV (gS memb I i))) = _
    rw [NBsp_two (memb := memb) (i := i) (a := a) (hs := hs) hI hj, eq_comm, eq_top_iff]
    intro v _
    obtain ⟨z, rfl⟩ := castL_surjective (K := ZMod I.base.p) (hJD (memb := memb) (i := i)
      (a := a) (hs := hs) hI hj).symm v
    have hz : z ∈ (NBi I hQ ρ i).map (piS memb i hI) := by
      rw [map_piS hmemb hI hi hA]; exact Submodule.mem_top
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, hw, rfl⟩
  · show spanVecs (decFp I.base.p) (J).D I.PB = _
    rw [hmap0, (hI.single hj).2.2.1, spanVecs]
    simp
  · obtain ⟨w, hw, he⟩ := hπv
    refine piS_kerInv hmemb hI hi hA hv ?_
    have h1 : π2 hI hj (memb := memb) (i := i) (a := a) (hs := hs) v = 0 := by
      rw [← he]; exact hπ0 w hw
    exact castL_injective (K := ZMod I.base.p)
      (hJD (memb := memb) (i := i) (a := a) (hs := hs) hI hj).symm (by rw [map_zero]; exact h1)
  · rw [shapeMat_ρJ2 (memb := memb) (i := i) (a := a) (hs := hs), Matrix.one_mulVec]
    have := hπ0 _ (mem_NBi_succ hi hv q)
    rw [map_sub, sub_eq_zero] at this
    exact this
  · have hsh := hsh2 (I := I) hI hj
    have e := shapeMat_single_mulVec (p := I.base.p) (d := (J).d) hsh
      (fun k => αJ2 hmemb hI hi hA (gradeTwo_le hmemb hI hD) k g) (piS memb i hI v)
    show castL (hJD (memb := memb) (i := i) (a := a) (hs := hs) hI hj).symm
        (piS memb i hI (I.LΓ α (Subgroup.inclusion (gradeTwo_le hmemb hI hD) g) *ᵥ v)) =
      shapeMat I.base.p (J).d (fun k => αJ2 hmemb hI hi hA (gradeTwo_le hmemb hI hD) k g) I.shape *ᵥ
        castL (hJD (memb := memb) (i := i) (a := a) (hs := hs) hI hj).symm (piS memb i hI v)
    rw [piS_LΓ hmemb hI hi hA _ hv]
    exact e.symm
  · obtain rfl : k = 0 := by simpa using hk
    show (1 : Matrix (Fin (gS memb I i)) (Fin (gS memb I i)) (ZMod I.base.p)) = _
    rw [List.getD_eq_getElem _ _ (by simpa using hr)]
    simp only [List.getElem_map, List.getD_cons_zero]
    exact (decMat_idMatP _).symm
  · obtain rfl : k = 0 := by simpa using hk
    have hr' : r < (dataOf memb I hs).length := by simpa using hr
    have hrel := forall₂_getElem hgs r hr'
    have hσ' : PermRep I.base.m (dataOf memb I hs)[r].1 σ := by
      simpa using hσ
    have hrg : r < gs.length := hgs.length_eq ▸ hr'
    have hg : Subgroup.inclusion (gradeTwo_le hmemb hI hD)
        (⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr) hσ⟩ : (J).base.Γ) = gs[r]'hrg :=
      Subtype.ext (hσ'.unique hrel.1)
    show αM memb i hI α (Subgroup.inclusion (gradeTwo_le hmemb hI hD) ⟨σ, _⟩) = _
    rw [hg, List.getD_eq_getElem _ _ (by simpa using hr)]
    simp only [List.getElem_map, List.getD_cons_zero]
    exact (decMat_αmat hmemb hI hi hA hrel).symm
  · simp [ρJ2]

include hmemb hI hi hD hj hA in
/-- The translations and points of the grade instance in degree two. -/
theorem gradeTwo_ch {ch : I.base.Γ → I.Cochain hQ} (hch : I.CocycleOK hQ ρ α β ch)
    {a' : Equiv.Perm (Fin I.base.m)} (ha' : PermRep I.base.m a a')
    (ha'T : a' ∈ TransLevel I hQ ρ α β ch i)
    (hcos : ∀ h ∈ I.base.Γ, (h ∈ genGroup I.base.m hs ↔ a' * h ∈ TransLevel I hQ ρ α β ch i)) :
    GradeCh I hQ ρ α β (dataOf memb I hs) [gS memb I i]
      ((List.range I.base.qgens.length).map fun _ => [idMatP I.base.p (gS memb I i)])
      ((dataOf memb I hs).map fun e => [αmat memb I i e]) I.shape I.PB
      ((List.range (gS memb I i)).map (unitV (gS memb I i)))
      ((gZN memb I i).map (convC I.base.p (gD I) (gL I) (gCoord memb I i)))
      ((gZP memb I i).map (convC I.base.p (gD I) (gL I) (gCoord memb I i)))
      ((dataOf memb I hs).map fun e =>
        convC I.base.p (gD I) (gL I) (gCoord memb I i) (gTr memb I i e I.x))
      (cochZeroP I.base.p (gS memb I i) (gL I))
      (convC I.base.p (gD I) (gL I) (gCoord memb I i)
        (gTr memb I i (edInv (parOf I) (elemD memb I a)) I.y)) i
      (π2 hI hj) (gradeTwo_le hmemb hI hD) ch ⟨a', transLevel_subset i ha'T⟩ := by
  have hconv := convOK2 hmemb hI hi hj hA (a := a) (hs := hs)
  refine
    { hc := gradeJ_hc hmemb hI hA _ hconv hch (hhs_of hD)
        (g₀ := ⟨a', transLevel_subset i ha'T⟩) ha'T (fun h hh => (hcos h.1 h.2).1 hh)
      hx := funext fun q => decVec_cochZeroP_getD _ _ _ _ _
      hy := gradeJ_hy hmemb hI hA _ hconv hch ha' _ ha'T
      ha := ha'T
      hcos := fun g => (hcos _ (gradeTwo_le hmemb hI hD g.2)).1
        ((gradeTwo_Γ hmemb hI hD) ▸ g.2) }

omit [Fact I.base.p.Prime] in
include hI hj in
/-- The dimension of `D_i` is at most `d = dim B`. -/
theorem gS_le_sum : gS memb I i ≤ I.dims.sum := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  have h1 := (hli2 (memb := memb) (i := i) hI.base.prime).fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at h1
  have h2 : I.D = I.dims.getD 0 0 := shapeDim_single (hsh2 hI hj)
  obtain ⟨x, hx⟩ : ∃ x, I.dims = [x] := List.length_eq_one_iff.1 (hI.single hj).2.1
  rw [gS_eq hI]
  rw [h2, hx] at h1
  rw [hx]
  simp only [List.getD_cons_zero] at h1
  simp only [List.sum_cons, List.sum_nil, add_zero]
  omega

omit [Fact I.base.p.Prime] in
include hmemb hI hi hD hj in
/-- **The grade instance in degree two** (`group:reduction-to-trivial-coefficients`): valid, of degree two, over the same
table group, with trivial coefficients; its complete answers describe
`{h ∈ ⟨hs⟩ : a h ∈ T_{i-1}}`. -/
theorem gradeTwo_spec :
    (J).Valid ∧ (J).j = I.j ∧ ((J).IsPGroup ↔ I.IsPGroup) ∧ (J).TrivialCoeff ∧
      ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch,
        I.CocycleOK hQ ρ α β ch → ∀ a', PermRep I.base.m a a' → ∀ out, (J).Spec out →
          TransOutSpec (genGroup I.base.m hs)
            {h | a' * h ∈ TransLevel I hQ ρ α β ch (i - 1)} out := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  have hsh := hsh2 (I := I) hI hj
  have hJD' := hJD (memb := memb) (i := i) (a := a) (hs := hs) hI hj
  have hsem : ∀ ρ α β, I.ActionsOK hI.base.table ρ α β → ∃ π ρJ αJ hle,
      GradeSem I hI hI.base.table ρ α β (dataOf memb I hs) [gS memb I i]
        ((List.range I.base.qgens.length).map fun _ => [idMatP I.base.p (gS memb I i)])
        ((dataOf memb I hs).map fun e => [αmat memb I i e]) I.shape I.PB
        ((List.range (gS memb I i)).map (unitV (gS memb I i)))
        ((gZN memb I i).map (convC I.base.p (gD I) (gL I) (gCoord memb I i)))
        ((gZP memb I i).map (convC I.base.p (gD I) (gL I) (gCoord memb I i)))
        ((dataOf memb I hs).map fun e =>
          convC I.base.p (gD I) (gL I) (gCoord memb I i) (gTr memb I i e I.x))
        (cochZeroP I.base.p (gS memb I i) (gL I))
        (convC I.base.p (gD I) (gL I) (gCoord memb I i)
          (gTr memb I i (edInv (parOf I) (elemD memb I a)) I.y)) i π ρJ αJ hle :=
    fun ρ α β hA => ⟨_, _, _, _, gradeTwo_sem hmemb hI hi hD hj hA⟩
  have hwfC : ∀ w, WellFormedVec I.base.p 1 (gD I) w →
      WellFormedVec I.base.p 1 (J).D (gCoord memb I i w) := fun w _ => by
    rw [hJD']
    exact wellFormed_normVecP _ _
  refine ⟨?_, rfl, Iff.rfl, mkJ_trivialCoeff hI hi hsem, ?_⟩
  · refine mkJ_valid hI hi (dataOf_ok hmemb hI (hhs_of hD)) (by simp) ?_
      (fun h => absurd (hj.symm.trans h) (by norm_num)) ?_ ?_ ?_ ?_
      (fun ρ α β hA => ⟨_, _, _, _, gradeTwo_sem hmemb hI hi hD hj hA, fun ch hch => ?_⟩)
    · intro c hc f hf
      rw [hsh] at hc
      rw [List.mem_singleton.1 hc] at hf
      rw [List.mem_singleton.1 hf]
      exact ⟨by simp, rfl⟩
    · exact fun _ => ⟨hsh, rfl, (hI.single hj).2.2.1,
        NBsp_two (memb := memb) (i := i) (a := a) (hs := hs) hI hj⟩
    · intro v hv
      rw [(hI.single hj).2.2.1, List.nil_append] at hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
      have ht' := List.mem_range.1 ht
      refine ⟨by rw [hJD']; simp [unitV], fun e he => ?_⟩
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 he
      refine ⟨rfl, fun x hx => ?_⟩
      rw [List.mem_singleton.1 hx]
      have := hI.base.prime.two_le
      split_ifs <;> omega
    · intro f hf
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with ((hfN | hfP) | hfc) | hfx | hfy
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hfN
        rw [← gL_eq hI]
        exact wf_convC hwfC v
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hfP
        rw [← gL_eq hI]
        exact wf_convC hwfC v
      · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hfc
        rw [← gL_eq hI]
        exact wf_convC hwfC _
      · subst hfx
        refine ⟨by rw [← gL_eq hI]; simp [cochZeroP], fun v hv => ?_⟩
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hv
        rw [hJD']
        exact wellFormed_normVecP _ _
      · subst hfy
        rw [← gL_eq hI]
        exact wf_convC hwfC _
    · refine le_trans ?_ hI.budget
      simp only [List.sum_cons, List.sum_nil, add_zero]
      exact Nat.pow_le_pow_right hI.base.prime.pos (gS_le_sum hI hj)
    · obtain ⟨a', ha', haT, hcos⟩ := hD.2.2 hI.base.table ρ α β hA ch hch
      exact ⟨_, gradeTwo_ch hmemb hI hi hD hj hA hch ha' haT hcos⟩
  · intro hQ ρ α β hA ch hch a' ha' out hout
    obtain ⟨a'', ha'', haT, hcos⟩ := hD.2.2 hQ ρ α β hA ch hch
    obtain rfl := ha'.unique ha''
    have h := mkJ_spec hI hi hA hch (gradeTwo_sem hmemb hI hi hD hj hA)
      (gradeTwo_ch hmemb hI hi hD hj hA hch ha' haT hcos) out hout
    rwa [gradeTwo_Γ hmemb hI hD] at h

end Inst

end GroupIso.GroupIsoSec.CohomAlg3
