import GroupIso.Algo.FqLinAlg.Spec
import GroupIso.Deg2.Ctrl.Expand
import Mathlib.FieldTheory.Finite.Basic

/-!
# Restriction of scalars of a degree-one tensor module: the mathematics

Supporting mathematics for `thm:deg1` (`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`) over `F_q`, `q = p^f`, in the original
group encoding with an additive kernel (`prelim:group-encoding`). A degree-one quotient tensor module
transporter instance over `F_q` (`def:QTMT-deg1`) is turned into one over
`F_p` with the same group, the same transporter and the same budget `p^{f Σ dim V_i} = q^d`
(`thm:deg1` views `Q` as an `F_p`-space in the same way for `d = 0`).

Each argument space `V_i = F_q^{d_i}` becomes `F_p^{f d_i}` through the power basis
`1, θ, …, θ^{f-1}` (`FqLA.flat`), and `ρ_i(h)` becomes its matrix `Rm (ρ_i h)` over `F_p`. A summand
of `Z` of degree one, `V_i^{[t]}` or `(V_i^*)^{[t]}`, is identified with `V_i` resp. `V_i^*` over
`F_p` by the injective `F_p`-linear map (entrywise)

* `x ↦ coord(σ^{-t} x)` for `V_i^{[t]}`, where `σ^{-t} x = x^{p^{(f-1)t}}` inverts the twist;
* `x ↦ (λ(θ^k σ^{-t} x))_{k < f}` for `(V_i^*)^{[t]}`, where `λ` is the constant coefficient
  (any nonzero `F_p`-linear form on `F_q` would do: this is the trace-form duality of
  restriction of scalars, with `λ` in place of the trace);

a summand of degree zero (`F_q` with trivial action) becomes `f` copies of `F_p`.

* `phi`: the map on one entry; `phi_inj`: it is injective.
* `Rm`: the matrix over `F_p` of a matrix over `F_q`; `RmHom`: it is multiplicative.
* `actN_shape`: **the intertwining** of the actions on the two tensor modules, at the level of
  natural-number indices (`mv`, `vv`).
-/

namespace GroupIso.F3Enc

open GroupIso.FqLA GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.W3Eval Matrix Finset

variable {F : FieldPres}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

/-! ### The field -/

section Field

variable (hF : F.Valid)
include hF

theorem fact_prime : Fact F.p.Prime := ⟨hF.prime⟩

theorem fact_irr : Fact (Irreducible F.toPoly) := ⟨hF.irreducible⟩

theorem charP_K : CharP F.K F.p := by
  have := fact_prime hF
  have := fact_irr hF
  exact charP_of_injective_algebraMap (algebraMap (ZMod F.p) F.K).injective F.p

theorem finite_K : Finite F.K := by
  have := fact_prime hF
  exact Finite.of_equiv _ (coord hF).toEquiv.symm

theorem card_K : Nat.card F.K = F.p ^ F.deg := by
  have := fact_prime hF
  rw [Nat.card_congr (coord hF).toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

end Field

/-! ### The inverse twist -/

/-- `σ^{-t} x = x^{p^{(f-1) t}}`, the inverse of the twist `x ↦ x^{p^t}` on `F_q`. -/
noncomputable def sinv (t : ℕ) (x : F.K) : F.K := x ^ (F.p ^ ((F.deg - 1) * t))

section Sinv

variable (hF : F.Valid)
include hF

/-- The ring endomorphism `x ↦ x^{p^m}` of `F_q`. -/
noncomputable def frobR (m : ℕ) : F.K →+* F.K :=
  @iterateFrobenius F.K _ F.p m (@expChar_prime F.K _ F.p (charP_K hF) (fact_prime hF))

theorem frobR_apply (m : ℕ) (x : F.K) : frobR hF m x = x ^ (F.p ^ m) := by
  unfold frobR; rw [iterateFrobenius_def]

theorem sinv_eq (t : ℕ) (x : F.K) : sinv t x = frobR hF ((F.deg - 1) * t) x := by
  rw [frobR_apply]; rfl

theorem sinv_add (t : ℕ) (x y : F.K) : sinv t (x + y) = sinv t x + sinv t y := by
  rw [sinv_eq hF, sinv_eq hF, sinv_eq hF, map_add]

omit hF in
theorem sinv_mul (t : ℕ) (x y : F.K) : sinv t (x * y) = sinv t x * sinv t y := by
  simp only [sinv, mul_pow]

theorem sinv_zero (t : ℕ) : sinv t (0 : F.K) = 0 := by
  simp only [sinv]; exact zero_pow (by have := hF.prime.pos; positivity)

theorem sinv_sum {ι : Type*} (s : Finset ι) (t : ℕ) (g : ι → F.K) :
    sinv t (∑ i ∈ s, g i) = ∑ i ∈ s, sinv t (g i) := by
  simp only [sinv_eq hF, map_sum]

theorem sinv_smul (t : ℕ) (c : ZMod F.p) (x : F.K) : sinv t (c • x) = c • sinv t x := by
  have := fact_prime hF
  rw [Algebra.smul_def, Algebra.smul_def, sinv_mul]
  congr 1
  rw [sinv, ← map_pow, ZMod.pow_card_pow]

/-- `σ^{-t}` inverts the twist. -/
theorem sinv_pow (t : ℕ) (x : F.K) : sinv t (x ^ (F.p ^ t)) = x := by
  have := fact_prime hF
  have := fact_irr hF
  have := finite_K hF
  have : Fintype F.K := Fintype.ofFinite _
  have hd := hF.deg_pos
  have h := Nat.le_mul_of_pos_left t hd
  rw [sinv, ← pow_mul, ← pow_add, show t + (F.deg - 1) * t = F.deg * t by
    rw [Nat.sub_mul, one_mul]; omega, pow_mul, ← Nat.card_eq_fintype_card.symm.trans (card_K hF)]
  exact FiniteField.pow_card_pow t x

theorem sinv_eq_zero {t : ℕ} {x : F.K} (h : sinv t x = 0) : x = 0 := by
  have := fact_prime hF
  have := fact_irr hF
  exact pow_eq_zero_iff (by have := hF.prime.pos; positivity) |>.mp h

end Sinv

/-! ### Coordinates and the entry map -/

/-- The coordinate `k` in the power basis (`0` for `k ≥ f`), as an `F_p`-linear form. -/
noncomputable def crd (hF : F.Valid) (k : ℕ) : F.K →ₗ[ZMod F.p] ZMod F.p :=
  if h : k < F.deg then (LinearMap.proj (⟨k, h⟩ : Fin F.deg)).comp (coord hF).toLinearMap else 0

theorem crd_apply (hF : F.Valid) {k : ℕ} (h : k < F.deg) (x : F.K) :
    crd hF k x = coord hF x ⟨k, h⟩ := by
  simp [crd, h]

/-- **The coordinate expansion against a linear form**: `Σ_b coord_b(y) λ(θ^b z) = λ(y z)`. -/
theorem sum_crd_mul (hF : F.Valid) (ℓ : F.K →ₗ[ZMod F.p] ZMod F.p) (y z : F.K) :
    ∑ b ∈ range F.deg, crd hF b y * ℓ (θ ^ b * z) = ℓ (y * z) := by
  have hy : y = ∑ b : Fin F.deg, coord hF y b • θ ^ (b : ℕ) := by
    conv_lhs => rw [← (powBasis hF).sum_equivFun y]
    simp only [powBasis_apply]; rfl
  conv_rhs => rw [hy, Finset.sum_mul, map_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [crd_apply hF b.isLt, smul_mul_assoc, map_smul, smul_eq_mul]

/-- **The map on one entry** of a summand with factor `t`: `coord_k(σ^{-t} x)` for a natural
factor, `λ(θ^k σ^{-t} x)` for a dual factor (`λ` the constant coefficient). -/
noncomputable def phi (hF : F.Valid) (t : Factor) (x : F.K) (k : ℕ) : ZMod F.p :=
  if t.dual then crd hF 0 (θ ^ k * sinv t.twist x) else crd hF k (sinv t.twist x)

section Phi

variable (hF : F.Valid)
include hF

theorem phi_zero (t : Factor) (k : ℕ) : phi hF t 0 k = 0 := by
  simp only [phi, sinv_zero hF, mul_zero, map_zero, ite_self]

theorem phi_add (t : Factor) (x y : F.K) (k : ℕ) :
    phi hF t (x + y) k = phi hF t x k + phi hF t y k := by
  simp only [phi, sinv_add hF, mul_add, map_add]
  split <;> rfl

theorem phi_smul (t : Factor) (c : ZMod F.p) (x : F.K) (k : ℕ) :
    phi hF t (c • x) k = c * phi hF t x k := by
  simp only [phi, sinv_smul hF, mul_smul_comm, map_smul, smul_eq_mul]
  split <;> rfl

/-- **The entry map is injective.** -/
theorem phi_inj (t : Factor) {x : F.K} (h : ∀ k < F.deg, phi hF t x k = 0) : x = 0 := by
  have := fact_prime hF
  have := fact_irr hF
  have hd := hF.deg_pos
  refine sinv_eq_zero hF (t := t.twist) ?_
  set y := sinv t.twist x
  cases hdual : t.dual
  · -- natural: all coordinates vanish
    have hc : coord hF y = 0 := funext fun k => by
      have := h k k.isLt
      simp only [phi, hdual, Bool.false_eq_true, ↓reduceIte, crd_apply hF k.isLt] at this
      exact this
    exact (coord hF).map_eq_zero_iff.mp hc
  · -- dual: `λ(θ^k y) = 0` for all `k`, so `λ(z y) = 0` for all `z`, and `λ(1) = 1`
    by_contra hy
    have h0 : ∀ k < F.deg, crd hF 0 (θ ^ k * y) = 0 := fun k hk => by
      have := h k hk
      simp only [phi, hdual, ↓reduceIte] at this
      exact this
    have hall := sum_crd_mul hF (crd hF 0) y⁻¹ y
    rw [inv_mul_cancel₀ hy, Finset.sum_eq_zero fun b hb => by
      rw [h0 b (Finset.mem_range.mp hb), mul_zero]] at hall
    have h1 : crd hF 0 (1 : F.K) = 1 := by
      rw [crd_apply hF hd, show (1 : F.K) = F.dec [1] by simp [FieldPres.dec],
        coord_dec_of_length_le hF (by simpa using hd)]
      simp
    rw [h1] at hall
    exact zero_ne_one hall

end Phi

/-! ### Matrices over `F_p` of matrices over `F_q` -/

/-- The matrix over `F_p` of an `n × n` matrix over `F_q`, in the flattened coordinates: entry
`(s, t)` is the coordinate `s mod f` of `θ^{t mod f} A_{s/f, t/f}` (as `FqLA.expandMat`). -/
noncomputable def Rm (hF : F.Valid) {n : ℕ} (A : Matrix (Fin n) (Fin n) F.K) :
    Matrix (Fin (n * F.deg)) (Fin (n * F.deg)) (ZMod F.p) :=
  fun s t => coord hF (θ ^ (t.modNat : ℕ) * A s.divNat t.divNat) s.modNat

section Rm

variable (hF : F.Valid)
include hF

theorem Rm_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) F.K) (y : Fin (n * F.deg) → ZMod F.p) :
    Rm hF A *ᵥ y = flat hF n (A *ᵥ (flat hF n).symm y) := by
  funext s
  simp only [mulVec, dotProduct, Rm, flat_apply, flat_symm_apply, Finset.mul_sum,
    map_sum, Finset.sum_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [divNat_finProdFinEquiv, modNat_finProdFinEquiv, mul_smul_comm, map_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm (A s.divNat j)]
  exact mul_comm _ _

omit hF in
theorem matrix_ext_mulVec {R : Type*} [CommRing R] {N : ℕ} {A B : Matrix (Fin N) (Fin N) R}
    (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem Rm_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) F.K) : Rm hF (A * B) = Rm hF A * Rm hF B := by
  refine matrix_ext_mulVec fun y => ?_
  rw [← Matrix.mulVec_mulVec, Rm_mulVec hF, Rm_mulVec hF, Rm_mulVec hF,
    LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec]

theorem Rm_one (n : ℕ) : Rm hF (1 : Matrix (Fin n) (Fin n) F.K) = 1 := by
  refine matrix_ext_mulVec fun y => ?_
  rw [Rm_mulVec hF, Matrix.one_mulVec, Matrix.one_mulVec, LinearEquiv.apply_symm_apply]

/-- `Rm` as a monoid homomorphism. -/
noncomputable def RmHom (n : ℕ) :
    Matrix (Fin n) (Fin n) F.K →* Matrix (Fin (n * F.deg)) (Fin (n * F.deg)) (ZMod F.p) where
  toFun := Rm hF
  map_one' := Rm_one hF n
  map_mul' := Rm_mul hF

theorem Rm_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) F.K} (hA : IsUnit A) :
    Rm hF A⁻¹ = (Rm hF A)⁻¹ := by
  have h1 : Rm hF A * Rm hF A⁻¹ = 1 := by
    rw [← Rm_mul hF, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA), Rm_one hF]
  exact (Matrix.inv_eq_right_inv h1).symm

/-- The entries of `Rm A` at natural-number indices. -/
theorem mv_Rm {n : ℕ} (A : Matrix (Fin n) (Fin n) F.K) {u u' : ℕ} (hu : u < n * F.deg)
    (hu' : u' < n * F.deg) :
    mv (Rm hF A) u u' = crd hF (u % F.deg) (θ ^ (u' % F.deg) * mv A (u / F.deg) (u' / F.deg)) := by
  have hd := hF.deg_pos
  have h1 : u / F.deg < n := (Nat.div_lt_iff_lt_mul hd).2 hu
  have h2 : u' / F.deg < n := (Nat.div_lt_iff_lt_mul hd).2 hu'
  rw [mv, dite_eq_left (And.intro hu hu'), mv, dite_eq_left (And.intro h1 h2),
    crd_apply hF (Nat.mod_lt _ hd)]
  rfl

end Rm

/-! ### Actions at natural-number indices -/

/-- The action of a square matrix on a vector indexed by `ℕ`. -/
def actN {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (w : ℕ → R) (s : ℕ) : R :=
  ∑ s' ∈ range n, mv A s s' * w s'

section ActN

variable {R : Type*} [CommRing R]

theorem vv_mulVec' {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (s : ℕ) :
    vv (A *ᵥ v) s = actN A (vv v) s := by
  rw [vv_mulVec, actN, ← Fin.sum_univ_eq_sum_range]
  simp only [vv_fin]

theorem actN_eq_range {n N : ℕ} (hN : n ≤ N) (A : Matrix (Fin n) (Fin n) R) (w : ℕ → R) (s : ℕ) :
    actN A w s = ∑ s' ∈ range N, mv A s s' * w s' := by
  rw [actN, ← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_eq_zero (s := Ico n N)
    fun k hk => by rw [mv_of_le_right _ _ (Finset.mem_Ico.mp hk).1, zero_mul], add_zero]

/-- The action of a block-diagonal matrix, given by its entries. -/
theorem actN_block {N a b : ℕ} (hN : N = a + b) (C : Matrix (Fin N) (Fin N) R)
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R)
    (hC : ∀ i j, mv C i j = if i < a then (if j < a then mv A i j else 0) else
      (if j < a then 0 else mv B (i - a) (j - a))) (w : ℕ → R) (s : ℕ) :
    actN C w s = if s < a then actN A w s else actN B (fun j => w (a + j)) (s - a) := by
  subst hN
  rw [actN, Finset.sum_range_add]
  split_ifs with hs
  · rw [Finset.sum_eq_zero (s := range b) fun j _ => by rw [hC, ite_eq_left hs, ite_eq_right (by omega),
      zero_mul], add_zero, actN]
    exact Finset.sum_congr rfl fun j hj => by rw [hC, ite_eq_left hs, ite_eq_left (Finset.mem_range.mp hj)]
  · rw [Finset.sum_eq_zero (s := range a) fun j hj => by
      rw [hC, ite_eq_right hs, ite_eq_left (Finset.mem_range.mp hj), zero_mul], zero_add, actN]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hC, ite_eq_right hs, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem sum_range_mul {M : Type*} [AddCommMonoid M] (n m : ℕ) (g : ℕ → M) :
    ∑ u ∈ range (n * m), g u = ∑ s ∈ range n, ∑ b ∈ range m, g (s * m + b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

end ActN

/-! ### The intertwining -/

/-- The factor read by a coordinate of a tensor module of degree at most one (the default factor
`(0, false, 0)` on a summand of degree zero, where it acts as `coord`). -/
def kindAt (d : ℕ → ℕ) : TensorShape → ℕ → Factor
  | [], _ => ⟨0, false, 0⟩
  | c :: Z, s => if s < compDim d c then c.headD ⟨0, false, 0⟩ else kindAt d Z (s - compDim d c)

/-- The summands over `F_p` replacing one summand over `F_q` (`f` the degree): `f` copies of the
trivial summand, or the untwisted factor. -/
def rc (f : ℕ) : Component → TensorShape
  | [] => List.replicate f []
  | t :: _ => [[⟨t.idx, t.dual, 0⟩]]

/-- The tensor module over `F_p` of a degree-one tensor module over `F_q`. -/
def resShape (f : ℕ) (Z : TensorShape) : TensorShape := Z.flatMap (rc f)

/-- The coordinate map at natural-number indices: coordinate `s f + k` is `phi` of entry `s`. -/
noncomputable def PhiN (hF : F.Valid) (d : ℕ → ℕ) (Z : TensorShape) (w : ℕ → F.K) (u : ℕ) :
    ZMod F.p :=
  phi hF (kindAt d Z (u / F.deg)) (w (u / F.deg)) (u % F.deg)

theorem compDim_single (d : ℕ → ℕ) (t : Factor) : compDim d [t] = d t.idx := by
  simp [compDim]

theorem shapeDim_rc {d d' : ℕ → ℕ} {f : ℕ} (hd : ∀ i, d' i = d i * f) {c : Component}
    (hc : c.length ≤ 1) : shapeDim d' (rc f c) = compDim d c * f := by
  match c, hc with
  | [], _ => simp [rc, shapeDim_replicate, compDim]
  | [t], _ => simp [rc, shapeDim, compDim, hd]

theorem shapeDim_resShape {d d' : ℕ → ℕ} {f : ℕ} (hd : ∀ i, d' i = d i * f) {Z : TensorShape}
    (hZ : ∀ c ∈ Z, c.length ≤ 1) : shapeDim d' (resShape f Z) = shapeDim d Z * f := by
  induction Z with
  | nil => simp [resShape, shapeDim]
  | cons c Z ih =>
    rw [resShape, List.flatMap_cons, Deg2.W3Eval.shapeDim_append, ← resShape,
      shapeDim_rc hd (hZ c (List.mem_cons_self ..)), ih fun c' hc' => hZ c' (List.mem_cons_of_mem _ hc'),
      Deg2.W3Eval.shapeDim_cons, Nat.add_mul]


section Intertwine

variable {R : Type*} [CommRing R]

theorem actN_congr {n : ℕ} (A : Matrix (Fin n) (Fin n) R) {w1 w2 : ℕ → R}
    (h : ∀ s < n, w1 s = w2 s) (s : ℕ) : actN A w1 s = actN A w2 s :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]

theorem mv_map {S : Type*} [Zero S] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (g : R → S) {i j : ℕ}
    (hi : i < n) (hj : j < n) : mv (A.map g) i j = g (mv A i j) := by
  simp [mv, hi, hj]

variable (hF : F.Valid)
include hF

theorem map_inv_frob (t : ℕ) {n : ℕ} {A : Matrix (Fin n) (Fin n) F.K} (hA : IsUnit A) :
    (A.map fun x => x ^ (F.p ^ t))⁻¹ = A⁻¹.map fun x => x ^ (F.p ^ t) := by
  have e : (fun x : F.K => x ^ (F.p ^ t)) = ⇑(frobR hF t) := funext fun x => (frobR_apply hF t x).symm
  rw [e]
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.map_one _ (map_zero _) (map_one _)]

omit hF in
theorem map_pow_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod F.p)) :
    (A.map fun x => x ^ (F.p ^ 0)) = A := by
  ext i j; simp

variable {d d' : ℕ → ℕ} (hd : ∀ i, d i * F.deg = d' i)
  (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) F.K)
  (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) (ZMod F.p))

/-- **The intertwining on one summand of degree one.** -/
theorem factor_intertwine (hM : ∀ i, IsUnit (M i))
    (hM' : ∀ i, M' i = reindex (finCongr (hd i)) (finCongr (hd i)) (Rm hF (M i)))
    (t : Factor) (w : ℕ → F.K) {u : ℕ} (hu : u < d t.idx * F.deg) :
    ∑ u' ∈ range (d t.idx * F.deg),
        mv (factorMat F.p d' M' ⟨t.idx, t.dual, 0⟩) u u' * phi hF t (w (u' / F.deg)) (u' % F.deg) =
      phi hF t (∑ s' ∈ range (d t.idx), mv (factorMat F.p d M t) (u / F.deg) s' * w s')
        (u % F.deg) := by
  obtain ⟨i, dual, tw⟩ := t
  have hdeg := hF.deg_pos
  have ha : u / F.deg < d i := (Nat.div_lt_iff_lt_mul hdeg).2 hu
  rw [sum_range_mul]
  have hdiv : ∀ s' b, b < F.deg → (s' * F.deg + b) / F.deg = s' := fun s' b hb => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hdeg, Nat.div_eq_of_lt hb, zero_add]
  have hmod : ∀ s' b, b < F.deg → (s' * F.deg + b) % F.deg = b := fun s' b hb => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have hlt : ∀ s' b, s' < d i → b < F.deg → s' * F.deg + b < d i * F.deg := fun s' b hs hb => by
    calc s' * F.deg + b < s' * F.deg + F.deg := by omega
      _ = (s' + 1) * F.deg := by ring
      _ ≤ d i * F.deg := Nat.mul_le_mul_right _ hs
  cases dual
  · -- natural factor
    simp only [phi, Bool.false_eq_true, ↓reduceIte]
    have hfac : ∀ u', mv (factorMat F.p d' M' ⟨i, false, 0⟩) u u' = mv (Rm hF (M i)) u u' := by
      intro u'
      simp only [factorMat, Bool.false_eq_true, ↓reduceIte]
      rw [map_pow_zero, hM', mv_reindex]
    rw [Finset.sum_congr rfl fun s' hs' => Finset.sum_congr rfl fun b hb => by
      rw [hfac, mv_Rm hF _ hu (hlt s' b (Finset.mem_range.mp hs') (Finset.mem_range.mp hb)),
        hdiv s' b (Finset.mem_range.mp hb), hmod s' b (Finset.mem_range.mp hb)]]
    rw [Finset.sum_congr rfl fun s' _ => by
      rw [Finset.sum_congr rfl fun b _ => mul_comm _ _, sum_crd_mul hF (crd hF (u % F.deg))]]
    rw [← map_sum, sinv_sum hF]
    congr 1
    refine Finset.sum_congr rfl fun s' hs' => ?_
    simp only [factorMat, Bool.false_eq_true, ↓reduceIte]
    rw [mv_map _ _ ha (Finset.mem_range.mp hs'), sinv_mul, sinv_pow hF, mul_comm]
  · -- dual factor
    simp only [phi, ↓reduceIte]
    have hfac : ∀ u', mv (factorMat F.p d' M' ⟨i, true, 0⟩) u u' =
        mv (Rm hF (M i)⁻¹) u' u := by
      intro u'
      rw [mv_factorMat_dual, hM', mv_inv_reindex, Rm_inv hF (hM i)]
    rw [Finset.sum_congr rfl fun s' hs' => Finset.sum_congr rfl fun b hb => by
      rw [hfac, mv_Rm hF _ (hlt s' b (Finset.mem_range.mp hs') (Finset.mem_range.mp hb)) hu,
        hdiv s' b (Finset.mem_range.mp hb), hmod s' b (Finset.mem_range.mp hb)]]
    rw [Finset.sum_congr rfl fun s' _ => sum_crd_mul hF (crd hF 0) _ _]
    rw [← map_sum, sinv_sum hF, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s' hs' => ?_
    simp only [factorMat, ↓reduceIte]
    rw [mv_transpose, map_inv_frob hF tw (hM i), mv_map _ _ (Finset.mem_range.mp hs') ha,
      sinv_mul, sinv_pow hF, mul_assoc]


omit hF in
theorem actN_of_mv_eq {n m : ℕ} (C : Matrix (Fin n) (Fin n) R) (X : Matrix (Fin m) (Fin m) R)
    {u : ℕ} (h : ∀ u', mv C u u' = mv X u u') (g : ℕ → R) : actN C g u = actN X g u := by
  rw [actN_eq_range (le_max_left n m), actN_eq_range (le_max_right n m)]
  exact Finset.sum_congr rfl fun u' _ => by rw [h]

omit hF in
theorem mv_blockSum_zero {R : Type*} [CommRing R] {a b : ℕ} (X : Matrix (Fin a) (Fin a) R)
    (Y : Matrix (Fin b) (Fin b) R) (hb : b = 0) (u u' : ℕ) : mv (blockSum X Y) u u' = mv X u u' := by
  rw [mv_blockSum]
  split_ifs with h1 h2 h2
  · rfl
  · exact (mv_of_le_right _ _ (not_lt.mp h2)).symm
  · exact (mv_of_le_left _ _ (not_lt.mp h1)).symm
  · rw [mv_of_le_left _ _ (by omega), mv_of_le_left _ _ (not_lt.mp h1)]

omit hF in
theorem mv_kron_one {R : Type*} [CommRing R] {a : ℕ} (X : Matrix (Fin a) (Fin a) R) (u u' : ℕ) :
    mv (kron X (1 : Matrix (Fin 1) (Fin 1) R)) u u' = mv X u u' := by
  rw [mv_kron, Nat.div_one, Nat.div_one, Nat.mod_one, Nat.mod_one, mv_one_one, ite_eq_left ⟨rfl, rfl⟩,
    mul_one]

/-- **The intertwining on one summand** (of degree at most one). -/
theorem comp_intertwine (hM : ∀ i, IsUnit (M i))
    (hM' : ∀ i, M' i = reindex (finCongr (hd i)) (finCongr (hd i)) (Rm hF (M i)))
    {c : Component} (hc : c.length ≤ 1) (w : ℕ → F.K) {u : ℕ} (hu : u < compDim d c * F.deg) :
    actN (shapeMat F.p d' M' (rc F.deg c))
        (fun u' => phi hF (c.headD ⟨0, false, 0⟩) (w (u' / F.deg)) (u' % F.deg)) u =
      phi hF (c.headD ⟨0, false, 0⟩) (actN (compMat F.p d M c) w (u / F.deg)) (u % F.deg) := by
  have hdeg := hF.deg_pos
  match c, hc with
  | [], _ =>
    have hu' : u < F.deg := by simpa [compDim] using hu
    have h1 : shapeMat F.p d' M' (rc F.deg []) = 1 :=
      shapeMat_eq_one F.p M' _ fun c hc f hf => by
        rw [rc, List.mem_replicate] at hc; rw [hc.2] at hf; simp at hf
    have hN : shapeDim d' (rc F.deg []) = F.deg := by simp [rc, shapeDim_replicate, compDim]
    rw [h1, actN, Finset.sum_eq_single u (fun u' hu'r hne => by
        rw [mv_one' (by rw [hN]; exact hu') (Finset.mem_range.mp hu'r), ite_eq_right (Ne.symm hne),
          zero_mul])
      (fun h => absurd (Finset.mem_range.mpr (by rw [hN]; exact hu')) h)]
    rw [mv_one' (by rw [hN]; exact hu') (by rw [hN]; exact hu'), ite_eq_left rfl, one_mul,
      Nat.div_eq_of_lt hu', Nat.mod_eq_of_lt hu']
    simp only [actN, compMat]
    rw [show compDim d [] = 1 from rfl, Finset.sum_range_one, mv_one' (by omega) (by omega),
      ite_eq_left rfl, one_mul]
  | [t], _ =>
    have hu1 : u < d t.idx * F.deg := by simpa [compDim] using hu
    have hL : ∀ u', mv (shapeMat F.p d' M' (rc F.deg [t])) u u' =
        mv (factorMat F.p d' M' ⟨t.idx, t.dual, 0⟩) u u' := by
      intro u'
      show mv (blockSum (kron (factorMat F.p d' M' ⟨t.idx, t.dual, 0⟩)
        (1 : Matrix (Fin 1) (Fin 1) (ZMod F.p))) (shapeMat F.p d' M' [])) u u' = _
      exact (mv_blockSum_zero _ _ rfl u u').trans (mv_kron_one _ u u')
    simp only [List.headD_cons]
    rw [actN_of_mv_eq _ _ hL, actN_eq_range (le_of_eq (hd t.idx).symm)]
    rw [factor_intertwine hF hd M M' hM hM' t w hu1]
    congr 1
    have hR : ∀ s', mv (compMat F.p d M [t]) (u / F.deg) s' =
        mv (factorMat F.p d M t) (u / F.deg) s' := fun s' =>
      mv_kron_one (factorMat F.p d M t) _ _
    rw [actN_of_mv_eq _ _ hR]
    rfl

/-- **The intertwining** of the actions on a tensor module `Z` of degree at most one over `F_q`
and on its restriction `resShape f Z` over `F_p`, through `PhiN`. -/
theorem actN_shape (hM : ∀ i, IsUnit (M i))
    (hM' : ∀ i, M' i = reindex (finCongr (hd i)) (finCongr (hd i)) (Rm hF (M i)))
    (Z : TensorShape) (hZ : ∀ c ∈ Z, c.length ≤ 1) (w : ℕ → F.K) (u : ℕ) :
    actN (shapeMat F.p d' M' (resShape F.deg Z)) (PhiN hF d Z w) u =
      PhiN hF d Z (actN (shapeMat F.p d M Z) w) u := by
  have hdeg := hF.deg_pos
  have hd' : ∀ i, d' i = d i * F.deg := fun i => (hd i).symm
  induction Z generalizing w u with
  | nil =>
    have e1 : resShape F.deg [] = [] := rfl
    rw [e1]
    simp [actN, PhiN, kindAt, shapeDim, phi_zero hF]
  | cons c Z ih =>
    have hc := hZ c (List.mem_cons_self ..)
    have hZ' : ∀ c' ∈ Z, c'.length ≤ 1 := fun c' hc' => hZ c' (List.mem_cons_of_mem _ hc')
    set n := compDim d c with hn
    have hrc := shapeDim_rc hd' hc
    rw [← hn] at hrc
    set a := shapeDim d' (rc F.deg c) with ha
    have hres : resShape F.deg (c :: Z) = rc F.deg c ++ resShape F.deg Z := by
      simp [resShape]
    rw [hres, actN_block (Deg2.W3Eval.shapeDim_append _ _) _ (shapeMat F.p d' M' (rc F.deg c))
      (shapeMat F.p d' M' (resShape F.deg Z)) (mv_shapeMat_append' F.p M' _ _ rfl)]
    have hblk : actN (shapeMat F.p d M (c :: Z)) w (u / F.deg) =
        if u / F.deg < n then actN (compMat F.p d M c) w (u / F.deg)
        else actN (shapeMat F.p d M Z) (fun j => w (n + j)) (u / F.deg - n) :=
      actN_block (Deg2.W3Eval.shapeDim_cons c Z) _ _ _ (mv_blockSum _ _) w _
    simp only [PhiN] at ih ⊢
    rw [hblk]
    by_cases hu : u < n * F.deg
    · have hu' : u / F.deg < n := (Nat.div_lt_iff_lt_mul hdeg).2 hu
      rw [ite_eq_left (show u < a by rw [hrc]; exact hu), ite_eq_left hu', kindAt,
        ite_eq_left hu']
      rw [actN_congr _ (w2 := fun u' => phi hF (c.headD ⟨0, false, 0⟩) (w (u' / F.deg))
        (u' % F.deg)) (fun s hs => by
          have : s / F.deg < n := (Nat.div_lt_iff_lt_mul hdeg).2 (hrc ▸ hs)
          rw [PhiN, kindAt, ite_eq_left this])]
      exact comp_intertwine hF hd M M' hM hM' hc w hu
    · have hu' : ¬ u / F.deg < n := fun h => hu ((Nat.div_lt_iff_lt_mul hdeg).1 h)
      rw [ite_eq_right (show ¬ u < a by rw [hrc]; exact hu), ite_eq_right hu', kindAt,
        ite_eq_right hu']
      have e1 : u / F.deg - n = (u - a) / F.deg := by
        rw [hrc, mul_comm n, Nat.sub_mul_div]
      have e2 : u % F.deg = (u - a) % F.deg := by
        rw [hrc]
        conv_lhs => rw [show u = (u - n * F.deg) + n * F.deg by omega]
        exact Nat.add_mul_mod_self_right _ _ _
      rw [e1, e2, ← ih hZ' (fun j => w (n + j)) (u - a)]
      refine actN_congr _ (fun j _ => ?_) _
      have e3 : (a + j) / F.deg = n + j / F.deg := by
        rw [hrc, Nat.add_comm, Nat.add_mul_div_right _ _ hdeg, Nat.add_comm]
      have e4 : (a + j) % F.deg = j % F.deg := by
        rw [hrc, Nat.add_comm, Nat.add_mul_mod_self_right]
      show phi hF (kindAt d (c :: Z) ((a + j) / F.deg)) (w ((a + j) / F.deg)) ((a + j) % F.deg) =
        phi hF (kindAt d Z (j / F.deg)) (w (n + j / F.deg)) (j % F.deg)
      have hlt : ¬ (n + j / F.deg < compDim d c) := not_lt.mpr (hn ▸ Nat.le_add_right _ _)
      rw [e3, e4, kindAt, ite_eq_right hlt, ← hn, Nat.add_sub_cancel_left]

end Intertwine

end GroupIso.F3Enc
