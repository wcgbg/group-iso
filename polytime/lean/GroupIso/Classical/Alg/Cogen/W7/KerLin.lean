import GroupIso.Classical.Alg.Cogen.W7.KerDefs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The kernel presentation: the linear systems

Decoding lemmas for the linear algebra of `KerDefs.lean` (`family:representation-reduction`, "solve
intertwining equations for a basis of `Hom_D(U, ker π)`"), over `F_p`, `p` prime.

* `rmulW_dec`, `trL_dec`: products and transposes.
* `mem_spanVecs_iff_annL`: the rows of `annL S` cut out the span of `S` (double annihilator);
  `annL_mul_eq_iff`: `N_S M₁ = N_S M₂` iff the columns of `M₁ - M₂` lie in the span of `S`.
* `pqRow_dot`, `mem_pqRows_ker`: the kernel of the system `P X Q = P' X Q'`;
  `solMats_sol`, `mem_span_solMats`: its listed solutions span the solutions.
* `condsOf_iff`: the decoded conditions on a map `X : U → ker π`.
-/

namespace GroupIso.W7Cogen

open GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" r ", " n "] " A => decMat (decFp p) r n A

/-! ### Products, transposes, empty matrices -/

theorem rmulW_dec (n m k : ℕ) (A B : FMat) :
    (M[n, k] (rmulW p n m k A B)) = (M[n, m] A) * (M[m, k] B) := by
  ext i j
  simp only [Matrix.mul_apply, rmulW]
  show (((((List.range n).map fun i => (List.range k).map fun j =>
    ([dotRow p A i (colOf m B j) m] : FElt)).getD i []).getD j []).headD 0 : ZMod p) = _
  rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2, List.headD_cons, dotRow_cast]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [colOf, velt]
  rw [getD_map_range _ _ _ l.2, List.headD_cons]
  rfl

omit [Fact p.Prime] in
theorem length_rmulW (n m k : ℕ) (A B : FMat) : (rmulW p n m k A B).length = n := by
  simp [rmulW]

theorem trL_dec (u : ℕ) (M : FMat) : (M[u, u] (trL u M)) = (M[u, u] M)ᵀ := by
  ext i j
  show (((((List.range u).map fun i => (List.range u).map fun j =>
    ([velt (M.getD j []) i] : FElt)).getD i []).getD j []).headD 0 : ZMod p) = _
  rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2, List.headD_cons]
  rfl

theorem decMat_nil (r n : ℕ) : (M[r, n] ([] : FMat)) = 0 := by
  ext i j
  simp [decMat, decFp]

/-! ### Annihilators -/

theorem decMat_mulVec_apply {r n : ℕ} (N : FMat) (v : Fin n → ZMod p) (k : Fin r) :
    ((M[r, n] N) *ᵥ v) k = (V[n] (N.getD k [])) ⬝ᵥ v := rfl

/-- The rows of `annL S` cut out the span of `S`. -/
theorem mem_spanVecs_iff_annL (n : ℕ) (S : List FVec) (v : Fin n → ZMod p) :
    v ∈ spanVecs (decFp p) n S ↔ (M[(annL p n S).length, n] (annL p n S)) *ᵥ v = 0 := by
  set N := annL p n S
  have hker : spanVecs (decFp p) n N = LinearMap.ker (M[S.length, n] S).mulVecLin :=
    FpLA.kernel_span S.length n S
  -- `w ∈ ker` iff `w` is orthogonal to the listed vectors
  have hkerS : ∀ w : Fin n → ZMod p, (M[S.length, n] S) *ᵥ w = 0 ↔
      ∀ s ∈ S, (V[n] s) ⬝ᵥ w = 0 := by
    intro w
    constructor
    · intro h s hs
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      have := congrFun h ⟨i, hi⟩
      rw [decMat_mulVec_apply, List.getD_eq_getElem _ _ hi] at this
      exact this
    · intro h
      funext i
      rw [decMat_mulVec_apply, List.getD_eq_getElem _ _ i.2]
      exact h _ (List.getElem_mem i.2)
  -- the rows of `N` lie in the kernel
  have hrow : ∀ k : Fin N.length, (M[S.length, n] S) *ᵥ (V[n] (N.getD k [])) = 0 := by
    intro k
    have hmem : (V[n] (N.getD k [])) ∈ spanVecs (decFp p) n N := by
      rw [List.getD_eq_getElem _ _ k.2]
      exact Submodule.subset_span ⟨_, List.getElem_mem k.2, rfl⟩
    rw [hker] at hmem
    exact hmem
  constructor
  · intro hv
    funext k
    rw [decMat_mulVec_apply, Pi.zero_apply]
    have hw := (hkerS _).1 (hrow k)
    refine Submodule.span_induction (p := fun v _ => (V[n] (N.getD k [])) ⬝ᵥ v = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨s, hs, rfl⟩
      rw [dotProduct_comm]
      exact hw s hs
    · simp
    · intro x y _ _ hx hy
      rw [dotProduct_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [dotProduct_smul, hx, smul_zero]
  · intro hv
    -- every kernel vector is orthogonal to `v`
    have horth : ∀ w : Fin n → ZMod p, (M[S.length, n] S) *ᵥ w = 0 → w ⬝ᵥ v = 0 := by
      intro w hw
      have hmem : w ∈ spanVecs (decFp p) n N := by rw [hker]; exact hw
      refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ v = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨r, hr, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
        have := congrFun hv ⟨k, hk⟩
        rw [decMat_mulVec_apply, List.getD_eq_getElem _ _ hk] at this
        exact this
      · simp
      · intro x y _ _ hx hy
        rw [add_dotProduct, hx, hy, add_zero]
      · intro c x _ hx
        rw [smul_dotProduct, hx, smul_zero]
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    set w : Fin n → ZMod p := fun j => φ (Pi.single j 1)
    have hφw : ∀ x, φ x = w ⬝ᵥ x := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ φ x, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, mul_comm]
      congr 2
      funext i
      simp only [Pi.single_apply, eq_comm]
    rw [hφw]
    refine horth w ((hkerS w).2 fun s hs => ?_)
    rw [dotProduct_comm, ← hφw]
    exact hφ _ (Submodule.subset_span ⟨s, hs, rfl⟩)

/-- `N_S M₁ = N_S M₂` iff every column of `M₁ - M₂` lies in the span of `S`. -/
theorem annL_mul_eq_iff {n u : ℕ} (S : List FVec) (M₁ M₂ : Matrix (Fin n) (Fin u) (ZMod p)) :
    (M[(annL p n S).length, n] (annL p n S)) * M₁ = (M[(annL p n S).length, n] (annL p n S)) * M₂ ↔
      ∀ x, M₁ *ᵥ x - M₂ *ᵥ x ∈ spanVecs (decFp p) n S := by
  constructor
  · intro h x
    rw [mem_spanVecs_iff_annL, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h,
      sub_self]
  · intro h
    refine Matrix.ext_of_mulVec_single fun c => ?_
    have := (mem_spanVecs_iff_annL n S _).1 (h (Pi.single c 1))
    rw [Matrix.mulVec_sub, sub_eq_zero] at this
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact this

/-! ### The system `P X Q = P' X Q'` -/

theorem pqRow_dot (n u r : ℕ) (P Q P' Q' : FMat) (k : Fin r) (l : Fin u)
    (z : Fin (n * u) → ZMod p) :
    ∑ t : Fin (n * u), decFp p ((pqRow p n u P Q P' Q' k l).getD t []) * z t =
      ((M[r, n] P) * unvecR z * (M[u, u] Q) - (M[r, n] P') * unvecR z * (M[u, u] Q')) k l := by
  rw [sum_fpeR]
  have h1 : ∀ (s : Fin n) (c : Fin u),
      decFp p ((pqRow p n u P Q P' Q' k l).getD (finProdFinEquiv (s, c)) []) =
        (M[r, n] P) k s * (M[u, u] Q) c l - (M[r, n] P') k s * (M[u, u] Q') c l := by
    intro s c
    rw [pqRow, getD_map_range _ _ _ (finProdFinEquiv (s, c)).2]
    simp only [decFp, List.headD_cons, fpeR_div, fpeR_mod, pqCoef, cast_subModR, Nat.cast_mul,
      entry_cast]
    rfl
  simp only [h1, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_mul, unvecR]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

omit [Fact p.Prime] in
theorem mem_pqRows_iff (n u : ℕ) (cs : List (ℕ × FMat × FMat × FMat × FMat)) (R : FVec) :
    R ∈ pqRows p n u cs ↔ ∃ c ∈ cs, ∃ k < c.1, ∃ l < u,
      R = pqRow p n u c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 k l := by
  simp only [pqRows, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨c, hc, k, hk, l, hl, rfl⟩; exact ⟨c, hc, k, hk, l, hl, rfl⟩
  · rintro ⟨c, hc, k, hk, l, hl, rfl⟩; exact ⟨c, hc, k, hk, l, hl, rfl⟩

/-- The condition `P X Q = P' X Q'` of `(r, P, Q, P', Q')`, for an `n × u` matrix `X`. -/
def CondHolds (n u : ℕ) (c : ℕ × FMat × FMat × FMat × FMat) (X : Matrix (Fin n) (Fin u) (ZMod p)) :
    Prop :=
  (M[c.1, n] c.2.1) * X * (M[u, u] c.2.2.1) = (M[c.1, n] c.2.2.2.1) * X * (M[u, u] c.2.2.2.2)

/-- **The kernel of the system `P X Q = P' X Q'`.** -/
theorem mem_pqRows_ker (n u : ℕ) (cs : List (ℕ × FMat × FMat × FMat × FMat))
    (z : Fin (n * u) → ZMod p) :
    z ∈ spanVecs (decFp p) (n * u)
      (FpLA.kernel p (pqRows p n u cs).length (n * u) (pqRows p n u cs))
      ↔ ∀ c ∈ cs, CondHolds n u c (unvecR z) := by
  rw [FpLA.kernel_span, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hrow : ((M[(pqRows p n u cs).length, n * u] (pqRows p n u cs)) *ᵥ z = 0) ↔
      ∀ R ∈ pqRows p n u cs, ∑ t : Fin (n * u), decFp p (R.getD t []) * z t = 0 := by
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
  · intro h c hc
    ext k l
    have := h _ ((mem_pqRows_iff n u cs _).2 ⟨c, hc, k, k.2, l, l.2, rfl⟩)
    rw [pqRow_dot] at this
    exact sub_eq_zero.1 (by simpa using this)
  · rintro h R hR
    obtain ⟨c, hc, k, hk, l, hl, rfl⟩ := (mem_pqRows_iff n u cs R).1 hR
    have := pqRow_dot n u c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 ⟨k, hk⟩ ⟨l, hl⟩ z
    rw [h c hc, sub_self] at this
    exact this

/-- The listed solutions are solutions. -/
theorem solMats_sol {n u : ℕ} {cs : List (ℕ × FMat × FMat × FMat × FMat)} {X : FMat}
    (hX : X ∈ solMats p n u cs) : ∀ c ∈ cs, CondHolds n u c (M[n, u] X) := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hX
  rw [vecToMatR_dec]
  exact (mem_pqRows_ker n u cs _).1 (Submodule.subset_span ⟨v, hv, rfl⟩)

/-- Every solution is a linear combination of the listed solutions. -/
theorem mem_span_solMats {n u : ℕ} {cs : List (ℕ × FMat × FMat × FMat × FMat)}
    {X : Matrix (Fin n) (Fin u) (ZMod p)} (hX : ∀ c ∈ cs, CondHolds n u c X) :
    X ∈ Submodule.span (ZMod p) {M | ∃ Y ∈ solMats p n u cs, (M[n, u] Y) = M} := by
  have hmem : vecR X ∈ spanVecs (decFp p) (n * u)
      (FpLA.kernel p (pqRows p n u cs).length (n * u) (pqRows p n u cs)) :=
    (mem_pqRows_ker n u cs _).2 (by rw [unvecR_vecR]; exact hX)
  have hX' : X = unvecRLin (ZMod p) n u (vecR X) := (unvecR_vecR X).symm
  rw [hX', spanVecs, Submodule.mem_span] at *
  intro S hS
  have := hmem (S.comap (unvecRLin (ZMod p) n u : (Fin (n * u) → ZMod p) →ₗ[ZMod p] _)) ?_
  · exact this
  · rintro _ ⟨v, hv, rfl⟩
    show unvecR (V[n * u] v) ∈ S
    apply hS
    refine ⟨vecToMatR n u v, List.mem_map.2 ⟨v, hv, rfl⟩, ?_⟩
    rw [vecToMatR_dec]

/-! ### The decoded conditions -/

/-- The first two conditions of `condsOf`: the columns of `X` lie in `num(I)` and are mapped by
`π` into `den(E)`; the rest as listed. -/
theorem condsOf_iff {n nE u : ℕ} (A BE : List FVec) (pi : FMat)
    (rest : List (ℕ × FMat × FMat × FMat × FMat)) (X : Matrix (Fin n) (Fin u) (ZMod p)) :
    (∀ c ∈ condsOf u (annL p n A).length (annL p n A) (annL p nE BE).length
        (rmulW p (annL p nE BE).length nE n (annL p nE BE) pi) rest, CondHolds n u c X) ↔
      (∀ x, X *ᵥ x ∈ spanVecs (decFp p) n A) ∧
        (∀ x, (M[nE, n] pi) *ᵥ (X *ᵥ x) ∈ spanVecs (decFp p) nE BE) ∧
        ∀ c ∈ rest, CondHolds n u c X := by
  simp only [condsOf, List.mem_cons, forall_eq_or_imp]
  have h1 : CondHolds n u ((annL p n A).length, annL p n A, idMatL u, [], []) X ↔
      ∀ x, X *ᵥ x ∈ spanVecs (decFp p) n A := by
    simp only [CondHolds, idMatL_dec, Matrix.mul_one, decMat_nil, Matrix.zero_mul]
    rw [show (0 : Matrix (Fin (annL p n A).length) (Fin u) (ZMod p)) =
      (M[(annL p n A).length, n] (annL p n A)) * (0 : Matrix (Fin n) (Fin u) (ZMod p)) from
        (Matrix.mul_zero _).symm, annL_mul_eq_iff]
    simp
  have h2 : CondHolds n u ((annL p nE BE).length,
      rmulW p (annL p nE BE).length nE n (annL p nE BE) pi, idMatL u, [], []) X ↔
      ∀ x, (M[nE, n] pi) *ᵥ (X *ᵥ x) ∈ spanVecs (decFp p) nE BE := by
    simp only [CondHolds, idMatL_dec, Matrix.mul_one, decMat_nil, Matrix.zero_mul]
    rw [rmulW_dec, Matrix.mul_assoc,
      show (0 : Matrix (Fin (annL p nE BE).length) (Fin u) (ZMod p)) =
      (M[(annL p nE BE).length, nE] (annL p nE BE)) * (0 : Matrix (Fin nE) (Fin u) (ZMod p)) from
        (Matrix.mul_zero _).symm, annL_mul_eq_iff]
    simp [Matrix.mulVec_mulVec]
  rw [h1, h2]

/-- A generator condition `N_I X Q = (N_I A) X Q'` decoded: every column of `X Q - A X Q'` lies
in `den(I)`. -/
theorem genCond_iff {n u : ℕ} (BI : List FVec) (Aj Q Q' : FMat)
    (X : Matrix (Fin n) (Fin u) (ZMod p)) :
    CondHolds n u ((annL p n BI).length, annL p n BI, Q,
      rmulW p (annL p n BI).length n n (annL p n BI) Aj, Q') X ↔
      ∀ x, X *ᵥ ((M[u, u] Q) *ᵥ x) - (M[n, n] Aj) *ᵥ (X *ᵥ ((M[u, u] Q') *ᵥ x)) ∈
        spanVecs (decFp p) n BI := by
  simp only [CondHolds]
  rw [rmulW_dec, Matrix.mul_assoc, Matrix.mul_assoc (M[_, n] annL p n BI), Matrix.mul_assoc,
    Matrix.mul_assoc, annL_mul_eq_iff]
  simp [Matrix.mulVec_mulVec]

end GroupIso.W7Cogen
