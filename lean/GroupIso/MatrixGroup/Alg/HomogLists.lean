import GroupIso.MatrixGroup.Alg.HomogDefs
import GroupIso.MatrixGroup.Alg.OrbitSpec

/-!
# Homogeneous coordinates: the list-level facts

`app:matrix-homogeneous`: decoding lemmas for the pieces of
`HomogDefs.lean`, over `F_p`, `p` prime.

* `matOn_spec`: `matOn b s` is the matrix of `s` on `span b` in the basis `b`, when `b` is
  independent and `span b` is invariant under `s`.
* `interRow_dot`, `mem_interBasis_span`: the kernel of the system `A Y = Y B`.
* `vecToMatR_dec`, `colOfR_dec`: reshaping and columns.
-/

namespace GroupIso.MatrixGroup.Alg

open GroupIso.GroupIsoSec.ModAlg Matrix Module

variable {p : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v

/-- An `m n`-vector as an `m × n` matrix, in the order of `finProdFinEquiv`. -/
def unvecR {K : Type*} {m n : ℕ} (y : Fin (m * n) → K) : Matrix (Fin m) (Fin n) K :=
  fun u w => y (finProdFinEquiv (u, w))

/-- An `m × n` matrix as an `m n`-vector. -/
def vecR {K : Type*} {m n : ℕ} (Y : Matrix (Fin m) (Fin n) K) : Fin (m * n) → K :=
  fun t => Y (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

theorem unvecR_vecR {K : Type*} {m n : ℕ} (Y : Matrix (Fin m) (Fin n) K) : unvecR (vecR Y) = Y := by
  ext u w; simp [unvecR, vecR]

theorem vecR_unvecR {K : Type*} {m n : ℕ} (y : Fin (m * n) → K) : vecR (unvecR y) = y := by
  funext t
  show y (finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2)) = y t
  rw [Prod.mk.eta, Equiv.apply_symm_apply]

/-- `unvecR` as a linear equivalence. -/
def unvecRLin (K : Type*) [CommRing K] (m n : ℕ) :
    (Fin (m * n) → K) ≃ₗ[K] Matrix (Fin m) (Fin n) K where
  toFun := unvecR
  invFun := vecR
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := vecR_unvecR
  right_inv := unvecR_vecR

theorem fpeR_div {m n : ℕ} (u : Fin m) (w : Fin n) :
    ((finProdFinEquiv (u, w) : Fin (m * n)) : ℕ) / n = u := by
  rw [finProdFinEquiv_apply_val]
  have hw := w.2
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hw, zero_add]

theorem fpeR_mod {m n : ℕ} (u : Fin m) (w : Fin n) :
    ((finProdFinEquiv (u, w) : Fin (m * n)) : ℕ) % n = w := by
  rw [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.2]

theorem sum_fpeR {M : Type*} [AddCommMonoid M] {m n : ℕ} (g : Fin (m * n) → M) :
    ∑ t, g t = ∑ u : Fin m, ∑ w : Fin n, g (finProdFinEquiv (u, w)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv g).symm

theorem vecToMatR_dec (m n : ℕ) (v : FVec) :
    decMat (decFp p) m n (vecToMatR m n v) = unvecR (V[m * n] v) := by
  ext u w
  simp only [decMat, vecToMatR, unvecR, decVec]
  rw [getD_map_range _ _ _ u.2, getD_map_range _ _ _ w.2, finProdFinEquiv_apply_val, add_comm,
    mul_comm]

variable [Fact p.Prime]

theorem cast_subModR (x y : ℕ) : (((x + (p - y % p)) % max p 1 : ℕ) : ZMod p) = x - y := by
  have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  have hy : y % p ≤ p := (Nat.mod_lt _ (Fact.out : p.Prime).pos).le
  rw [hp, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_self, ZMod.natCast_mod]
  ring

theorem interRow_dot (m n : ℕ) (A B : FMat) (k : Fin m) (l : Fin n) (y : Fin (m * n) → ZMod p) :
    ∑ t : Fin (m * n), decFp p ((interRow p m n A B k l).getD t []) * y t =
      (decMat (decFp p) m m A * unvecR y - unvecR y * decMat (decFp p) n n B) k l := by
  rw [sum_fpeR]
  have h1 : ∀ (u : Fin m) (w : Fin n),
      decFp p ((interRow p m n A B k l).getD (finProdFinEquiv (u, w)) []) =
      (if w = l then decMat (decFp p) m m A k u else 0) -
        (if u = k then decMat (decFp p) n n B w l else 0) := by
    intro u w
    rw [interRow, getD_map_range _ _ _ (finProdFinEquiv (u, w)).2]
    simp only [decFp, List.headD_cons, fpeR_div, fpeR_mod, cast_subModR]
    congr 1
    · by_cases h : w = l
      · simp [h, entry_cast, decMat_apply]
      · have : ((w : ℕ) == l) = false := by simp; exact fun h' => h (Fin.ext h')
        simp [h, this]
    · by_cases h : u = k
      · simp [h, entry_cast, decMat_apply]
      · have : ((u : ℕ) == k) = false := by simp; exact fun h' => h (Fin.ext h')
        simp [h, this]
  have hA : ∑ u : Fin m, ∑ w : Fin n, (if w = l then decMat (decFp p) m m A k u else 0) *
      y (finProdFinEquiv (u, w)) = ∑ u, decMat (decFp p) m m A k u * y (finProdFinEquiv (u, l)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single l]
    · simp
    · intro w _ hw; simp [hw]
    · simp
  have hB : ∑ u : Fin m, ∑ w : Fin n, (if u = k then decMat (decFp p) n n B w l else 0) *
      y (finProdFinEquiv (u, w)) = ∑ w, y (finProdFinEquiv (k, w)) * decMat (decFp p) n n B w l := by
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro u _ hu; simp [hu]
    · simp
  calc ∑ u : Fin m, ∑ w : Fin n, decFp p ((interRow p m n A B k l).getD (finProdFinEquiv (u, w)) []) *
        y (finProdFinEquiv (u, w))
      = ∑ u : Fin m, ∑ w : Fin n, ((if w = l then decMat (decFp p) m m A k u else 0) *
          y (finProdFinEquiv (u, w)) - (if u = k then decMat (decFp p) n n B w l else 0) *
            y (finProdFinEquiv (u, w))) := by simp only [h1, sub_mul]
    _ = _ := by simp only [Finset.sum_sub_distrib]; rw [hA, hB]
    _ = _ := by simp [Matrix.sub_apply, Matrix.mul_apply, unvecR]

omit [Fact p.Prime] in
theorem mem_interRows_iff (m n : ℕ) (pairs : List (FMat × FMat)) (R : FVec) :
    R ∈ interRows p m n pairs ↔ ∃ AB ∈ pairs, ∃ k < m, ∃ l < n, R = interRow p m n AB.1 AB.2 k l := by
  simp only [interRows, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨AB, hAB, k, hk, l, hl, rfl⟩; exact ⟨AB, hAB, k, hk, l, hl, rfl⟩
  · rintro ⟨AB, hAB, k, hk, l, hl, rfl⟩; exact ⟨AB, hAB, k, hk, l, hl, rfl⟩

/-- **The kernel of the system `A Y = Y B`.** -/
theorem mem_interBasis_span (m n : ℕ) (pairs : List (FMat × FMat)) (y : Fin (m * n) → ZMod p) :
    y ∈ spanVecs (decFp p) (m * n) (interBasis p m n pairs) ↔
      ∀ AB ∈ pairs, decMat (decFp p) m m AB.1 * unvecR y = unvecR y * decMat (decFp p) n n AB.2 := by
  rw [interBasis, FpLA.kernel_span, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hrow : (decMat (decFp p) (interRows p m n pairs).length (m * n) (interRows p m n pairs) *ᵥ y
      = 0) ↔ ∀ R ∈ interRows p m n pairs, ∑ t : Fin (m * n), decFp p (R.getD t []) * y t = 0 := by
    constructor
    · intro h R hR
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
      have := congrFun h ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, decMat, Pi.zero_apply] at this
      rwa [List.getD_eq_getElem _ _ hi] at this
    · intro h
      funext i
      have := h _ (List.getElem_mem i.2)
      simpa [Matrix.mulVec, dotProduct, decMat, List.getD_eq_getElem _ _ i.2] using this
  rw [hrow]
  constructor
  · intro h AB hAB
    ext k l
    have := h _ ((mem_interRows_iff m n pairs _).2 ⟨AB, hAB, k, k.2, l, l.2, rfl⟩)
    rw [interRow_dot] at this
    exact sub_eq_zero.1 (by simpa using this)
  · rintro h R hR
    obtain ⟨AB, hAB, k, hk, l, hl, rfl⟩ := (mem_interRows_iff m n pairs R).1 hR
    have := interRow_dot m n AB.1 AB.2 ⟨k, hk⟩ ⟨l, hl⟩ y
    rw [h AB hAB, sub_self] at this
    exact this

/-- The span of the decoded solutions is the space of solutions. -/
theorem span_interBasis_mats (m n : ℕ) (pairs : List (FMat × FMat)) :
    (Submodule.span (ZMod p) {M | ∃ N ∈ (interBasis p m n pairs).map (vecToMatR m n),
      decMat (decFp p) m n N = M} : Set (Matrix (Fin m) (Fin n) (ZMod p))) =
      {M | ∀ AB ∈ pairs, decMat (decFp p) m m AB.1 * M = M * decMat (decFp p) n n AB.2} := by
  have hset : {M | ∃ N ∈ (interBasis p m n pairs).map (vecToMatR m n),
      decMat (decFp p) m n N = M} =
        ((unvecRLin (ZMod p) m n : (Fin (m * n) → ZMod p) →ₗ[ZMod p] _)) ''
        {w | ∃ v ∈ interBasis p m n pairs, (V[m * n] v) = w} := by
    ext M
    simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, (vecToMatR_dec m n v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, vecToMatR_dec m n v⟩
  rw [hset, ← Submodule.map_span]
  ext M
  simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_interBasis_span m n pairs y).1 hy
  · intro hM
    refine ⟨vecR M, (mem_interBasis_span m n pairs _).2 ?_, unvecR_vecR M⟩
    rw [show unvecR (vecR M) = M from unvecR_vecR M]
    exact hM

theorem colOfR_dec (d : ℕ) {n : ℕ} (F : FMat) (k : Fin n) :
    (V[d] (colOfR d F k)) = decMat (decFp p) d n F *ᵥ Pi.single k 1 := by
  funext i
  simp only [colOfR, decVec, Matrix.mulVec_single]
  rw [getD_map_range _ _ _ i.2]
  simp [decMat, decFp, velt]

/-! ### The matrix of a generator on `span b` -/

/-- The coordinate map of the basis `b`. -/
theorem basisMap_eq (d : ℕ) (b : List FVec) (y : Fin b.length → ZMod p) :
    basisMap (d := d) b y = decMat (decFp p) d b.length (colsMatR d b) *ᵥ y := by
  rw [decMat_colsMatR]; rfl

theorem basisMap_injective {d : ℕ} {b : List FVec}
    (hb : LinearIndependent (ZMod p) fun i : Fin b.length => V[d] b[i]) :
    Function.Injective (basisMap (p := p) (d := d) b) := by
  intro y y' h
  have := (Fintype.linearIndependent_iff.1 hb) (y - y') (by
    simp only [basisMap] at h
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  funext i
  exact sub_eq_zero.1 (this i)

theorem range_basisMap (d : ℕ) (b : List FVec) :
    Set.range (basisMap (p := p) (d := d) b) = (vecSpan p d b : Set (Vec p d)) := by
  ext x
  rw [vecSpan, spanVecs_eq_span_range, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  rfl

/-- **The matrix of `s` on `span b`.** -/
theorem matOn_spec {d : ℕ} {b : List FVec}
    (s : FMat) (hs : ∀ x ∈ vecSpan p d b, decMat (decFp p) d d s *ᵥ x ∈ vecSpan p d b)
    (y : Fin b.length → ZMod p) :
    basisMap (d := d) b (decMat (decFp p) b.length b.length (matOn p d b s) *ᵥ y) =
      decMat (decFp p) d d s *ᵥ basisMap (d := d) b y := by
  -- the columns
  have hcol : ∀ k : Fin b.length, basisMap (d := d) b
      (V[b.length] ((FpLA.solve p d b.length (colsMatR d b) (mulVecF p d s (b.getD k []))).getD []))
        = decMat (decFp p) d d s *ᵥ V[d] b[k] := by
    intro k
    have hmem : (V[d] (mulVecF p d s (b.getD k []))) ∈ vecSpan p d b := by
      rw [mulVecF_dec, List.getD_eq_getElem _ _ k.2]
      exact hs _ (mem_vecSpan_of_mem (List.getElem_mem _))
    obtain ⟨c, hc⟩ : ∃ c, FpLA.solve p d b.length (colsMatR d b) (mulVecF p d s (b.getD k [])) =
        some c := by
      cases h : FpLA.solve p d b.length (colsMatR d b) (mulVecF p d s (b.getD k [])) with
      | none =>
        exfalso
        apply (FpLA.solve_eq_none_iff _ _ _ _).1 h
        rw [← SetLike.mem_coe, ← range_basisMap] at hmem
        obtain ⟨y, hy⟩ := hmem
        exact ⟨y, by rw [← basisMap_eq, hy]⟩
      | some c => exact ⟨c, rfl⟩
    rw [hc, Option.getD_some, basisMap_eq, (FpLA.solve_some hc).1, mulVecF_dec,
      List.getD_eq_getElem _ _ k.2]
    rfl
  set C := decMat (decFp p) d b.length (colsMatR d b)
  set R := decMat (decFp p) b.length b.length (matOn p d b s)
  set Sm := decMat (decFp p) d d s
  have hCR : C * R = Sm * C := by
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : R *ᵥ Pi.single k 1 = V[b.length] ((FpLA.solve p d b.length (colsMatR d b)
        (mulVecF p d s (b.getD k []))).getD []) := by
      funext i
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      simp only [R]
      rw [matOn, decMat_colsToMat, getD_map_range _ _ _ k.2]
    have h2 : C *ᵥ Pi.single k 1 = V[d] b[k] := by
      simp only [C]
      rw [decMat_colsMatR, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [h1, ← basisMap_eq, hcol k, h2]
  rw [basisMap_eq, basisMap_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hCR]

end GroupIso.MatrixGroup.Alg
