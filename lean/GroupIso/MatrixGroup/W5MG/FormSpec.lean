import GroupIso.MatrixGroup.W5MG.FormAlg
import GroupIso.MatrixGroup.LC.LinkDec

/-!
# The classical type and form: decoding the algorithm

Decoding lemmas for the pieces of `FormAlg.lean` (`matrix:local-structural-input-its-construction`), over a valid presented
field `F`:

* `kernel_head`, `kernel_nil`: the first vector of a nonempty kernel basis is a nonzero solution;
  an empty basis means that only `0` solves the system.
* `qSys_zero_iff`: the solutions of the quadratic system are the upper triangular `X` with
  `Q(g x) = Q(x)` for every listed `g`, `Q(x) = xᵀ X x`.
* `bSys_zero_iff`, `hSys_zero_iff`: the solutions of the bilinear and sesquilinear systems are the
  `X` with `gᵀ X g = X`, resp. `gᵀ X σ(g) = X`, `σ(x) = x^{p^{f/2}}`.
* `dec_frobE`, `decMat_hermL`, `decMat_thetaL`, `decMat_zeroL`, and well-formedness of the
  outputs.

All proved.
-/

namespace GroupIso.W5MG

open Matrix GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
open GroupIso.MTC.Alg (rd addE mulE entry getD_getD_map_range)
open GroupIso.MatrixGroup.LCLink (transposeL sysL vecToMat subE)
open GroupIso.Classical.Alg (detL symL powE isZeroE)

variable {F : FieldPres} (hF : F.Valid)
include hF

/-! ### Field elements and matrices -/

theorem rd_wf (e : FElt) : (rd F e).length = F.deg ∧ ∀ c ∈ rd F e, c < F.p := by
  rw [MTC.Alg.rd_eq_red hF]
  exact ⟨FqLA.length_red e, fun c hc => FqLA.lt_of_mem_red hF hc⟩

theorem dec_foldl_powE (l : List ℕ) (e : FElt) :
    F.dec (l.foldl (fun acc _ => powE F acc F.p) e) = F.dec e ^ (F.p ^ l.length) := by
  induction l generalizing e with
  | nil => simp
  | cons c l ih =>
    rw [List.foldl_cons, ih, Classical.Alg.dec_powE hF, List.length_cons, ← pow_mul, pow_succ']

theorem dec_frobE (e : FElt) : F.dec (frobE F e) = F.dec e ^ (F.p ^ (F.deg / 2)) := by
  rw [frobE, dec_foldl_powE hF, MTC.Alg.dec_rd hF, List.length_range]

omit hF in
/-- `[0, 1]` decodes to the root `θ`. -/
theorem dec_root : F.dec [0, 1] = AdjoinRoot.root F.toPoly := by
  rw [FqLA.dec_cons, FqLA.dec_cons, FqLA.dec_nil]; simp

omit hF in
/-- Well-formed matrices built entrywise from well-formed elements. -/
theorem wf_map_range (a : ℕ) (g : ℕ → ℕ → FElt)
    (hg : ∀ i j, (g i j).length = F.deg ∧ ∀ c ∈ g i j, c < F.p) :
    WellFormedMat F.p F.deg a a
      ((List.range a).map fun i => (List.range a).map fun j => g i j) := by
  refine ⟨by simp, fun r hr => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  exact hg i j

theorem wf_hermL (a : ℕ) (J : FMat) : WellFormedMat F.p F.deg a a (hermL F a J) :=
  wf_map_range a _ fun _ _ => rd_wf hF _

theorem wf_zeroL (a : ℕ) : WellFormedMat F.p F.deg a a (zeroL F a) :=
  wf_map_range a _ fun _ _ => rd_wf hF _

omit hF in
theorem wf_vecToMat {a : ℕ} {v : FVec} (hv : WellFormedVec F.p F.deg (a * a) v) :
    WellFormedMat F.p F.deg a a (vecToMat a a v) := by
  refine ⟨by simp [vecToMat], fun r hr => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
  have hlt : u * a + w < v.length := by
    rw [hv.1]
    have hu' := List.mem_range.1 hu
    have hw' := List.mem_range.1 hw
    nlinarith
  rw [List.getD_eq_getElem _ _ hlt]
  exact hv.2 _ (List.getElem_mem _)

/-- The entrywise image of a matrix under `x ↦ x^{p^{f/2}}`. -/
noncomputable def frobM (a : ℕ) (M : Matrix (Fin a) (Fin a) F.K) : Matrix (Fin a) (Fin a) F.K :=
  M.map fun x => x ^ (F.p ^ (F.deg / 2))

theorem decMat_sigL (a : ℕ) (G : FMat) :
    decMat F.dec a a (sigL F a G) = frobM a (decMat F.dec a a G) := by
  ext i j
  rw [decMat, sigL, getD_getD_map_range _ _ _ _ i.2 j.2, dec_frobE hF]
  rfl

theorem decMat_hermL (a : ℕ) (J : FMat) :
    decMat F.dec a a (hermL F a J) = decMat F.dec a a J + (frobM a (decMat F.dec a a J))ᵀ := by
  ext i j
  rw [decMat, hermL, getD_getD_map_range _ _ _ _ i.2 j.2, MTC.Alg.dec_rd hF, MTC.Alg.dec_addE,
    dec_frobE hF]
  rfl

theorem decMat_thetaL (a : ℕ) (J : FMat) :
    decMat F.dec a a (thetaL F a J) = AdjoinRoot.root F.toPoly • decMat F.dec a a J := by
  ext i j
  rw [decMat, thetaL, getD_getD_map_range _ _ _ _ i.2 j.2, MTC.Alg.dec_mulE hF, dec_root]
  rfl

theorem decMat_zeroL (a : ℕ) : decMat F.dec a a (zeroL F a) = 0 := by
  ext i j
  rw [decMat, zeroL, getD_getD_map_range _ _ _ _ i.2 j.2, MTC.Alg.dec_rd hF, FqLA.dec_nil]
  rfl

/-! ### Kernels -/

/-- The first vector of a nonempty kernel basis is a nonzero, well-formed solution. -/
theorem kernel_head {n m : ℕ} {A : FMat} (hne : FqLA.kernel F n m A ≠ []) :
    decMat F.dec n m A *ᵥ decVec F.dec m ((FqLA.kernel F n m A).headD []) = 0 ∧
      decVec F.dec m ((FqLA.kernel F n m A).headD []) ≠ 0 ∧
      WellFormedVec F.p F.deg m ((FqLA.kernel F n m A).headD []) := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  have hspan := FqLA.kernel_span hF n m A
  have hli := FqLA.kernel_linearIndependent hF n m A
  have hwf := FqLA.kernel_wellFormed hF n m A
  obtain ⟨v, l, hvl⟩ := List.exists_cons_of_ne_nil hne
  have hmem : v ∈ FqLA.kernel F n m A := by rw [hvl]; exact List.mem_cons_self
  obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.1 hmem
  have hv0 := hli.ne_zero ⟨i, hi⟩
  simp only [Fin.getElem_fin, hiv] at hv0
  have hhead : (FqLA.kernel F n m A).headD [] = v := by rw [hvl]; rfl
  rw [hhead]
  refine ⟨?_, hv0, hwf v hmem⟩
  have h1 : decVec F.dec m v ∈ spanVecs F.dec m (FqLA.kernel F n m A) :=
    Submodule.subset_span ⟨v, hmem, rfl⟩
  rw [hspan] at h1
  exact h1

/-- An empty kernel basis: only `0` solves the system. -/
theorem kernel_nil {n m : ℕ} {A : FMat} (h : FqLA.kernel F n m A = [])
    {t : Fin m → F.K} (ht : decMat F.dec n m A *ᵥ t = 0) : t = 0 := by
  have hmem : t ∈ LinearMap.ker (decMat F.dec n m A).mulVecLin := ht
  rw [← FqLA.kernel_span hF, h] at hmem
  have : spanVecs F.dec m ([] : List FVec) = ⊥ := by
    rw [spanVecs, Submodule.span_eq_bot]
    rintro _ ⟨v, hv, -⟩
    simp at hv
  rw [this] at hmem
  exact (Submodule.mem_bot _).1 hmem

/-! ### The bilinear and sesquilinear systems -/

omit hF in
theorem getD_map_lt {β : Type*} (f : FMat → β) (l : List FMat) (d : β) {j : ℕ}
    (hj : j < l.length) : (l.map f).getD j d = f (l.getD j []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
    List.getElem_map]

/-- **The bilinear system**: its solutions are the `X` with `gᵀ X g = X` for the listed `g`. -/
theorem bSys_zero_iff (a : ℕ) (Gs : List FMat) (t : Fin (a * a) → F.K) :
    decMat F.dec (Gs.length * (a * a)) (a * a)
        (sysL F a a true (Gs.map (transposeL a a)) (Gs.map (transposeL a a))) *ᵥ t = 0 ↔
      ∀ j : Fin Gs.length, (decMat F.dec a a (Gs.getD j []))ᵀ * unvecR t *
        decMat F.dec a a (Gs.getD j []) = unvecR t := by
  rw [LCLink.sysL_eq_zero_iff' hF a a true _ _ (List.length_map _) t]
  refine forall_congr' fun j => ?_
  simp only [↓reduceIte, getD_map_lt _ _ _ j.2]
  rw [LCLink.decMat_transposeL, transpose_transpose]

/-- **The sesquilinear system**: its solutions are the `X` with `gᵀ X σ(g) = X`. -/
theorem hSys_zero_iff (a : ℕ) (Gs : List FMat) (t : Fin (a * a) → F.K) :
    decMat F.dec (Gs.length * (a * a)) (a * a)
        (sysL F a a true (Gs.map fun G => transposeL a a (sigL F a G))
          (Gs.map (transposeL a a))) *ᵥ t = 0 ↔
      ∀ j : Fin Gs.length, (decMat F.dec a a (Gs.getD j []))ᵀ * unvecR t *
        frobM a (decMat F.dec a a (Gs.getD j [])) = unvecR t := by
  rw [LCLink.sysL_eq_zero_iff' hF a a true _ _ (List.length_map _) t]
  refine forall_congr' fun j => ?_
  simp only [↓reduceIte, getD_map_lt _ _ _ j.2]
  rw [LCLink.decMat_transposeL, LCLink.decMat_transposeL, transpose_transpose,
    show decMat (coordField F.p F.poly).dec a a (sigL F a (Gs.getD j [])) =
      frobM a (decMat F.dec a a (Gs.getD j [])) from decMat_sigL hF a _]

/-! ### The quadratic system -/

omit hF in
theorem sum_coef_mat {a : ℕ} (g X : Matrix (Fin a) (Fin a) F.K) (u v : Fin a) :
    ∑ w, ∑ z, g w u * g z v * X w z = (gᵀ * X * g) u v := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
  ring

omit hF in
theorem sum_delta {a : ℕ} (X : Matrix (Fin a) (Fin a) F.K) (u v : Fin a) :
    ∑ w, ∑ z, (if w = u ∧ z = v then (1 : F.K) else 0) * X w z = X u v := by
  rw [Fintype.sum_eq_single u (fun w hw => by simp [hw]),
    Fintype.sum_eq_single v (fun z hz => by simp [hz])]
  simp

omit hF in
theorem dec_oneIf (b : Bool) : F.dec (oneIf b) = if b then 1 else 0 := by
  cases b
  · simp [oneIf]
  · simp [oneIf, MTC.Alg.dec_one]

/-- **The rows of the quadratic system**: the row `(j, u, v)` of `qSys t` is `X_{uv}` for `v < u`,
`M_{uu}` for `u = v`, and `M_{uv} + M_{vu}` for `u < v`, where `X = unvec t`, `g = Gs[j]` and
`M = gᵀ X g - X`. -/
theorem qSys_mulVec (a : ℕ) (Gs : List FMat) (t : Fin (a * a) → F.K) (j : Fin Gs.length)
    (u v : Fin a) :
    (decMat F.dec (Gs.length * (a * a)) (a * a) (qSys F a Gs) *ᵥ t)
        (finProdFinEquiv (j, finProdFinEquiv (u, v))) =
      if v < u then unvecR t u v
      else if u = v then
        ((decMat F.dec a a (Gs.getD j []))ᵀ * unvecR t * decMat F.dec a a (Gs.getD j []) -
          unvecR t) u u
      else ((decMat F.dec a a (Gs.getD j []))ᵀ * unvecR t * decMat F.dec a a (Gs.getD j []) -
          unvecR t) u v +
        ((decMat F.dec a a (Gs.getD j []))ᵀ * unvecR t * decMat F.dec a a (Gs.getD j []) -
          unvecR t) v u := by
  have ha : 0 < a := Nat.zero_lt_of_lt v.2
  have hm : 0 < a * a := Nat.mul_pos ha ha
  set g := decMat F.dec a a (Gs.getD j []) with hg
  set X : Matrix (Fin a) (Fin a) F.K := unvecR t with hX
  set r := finProdFinEquiv (u, v) with hr
  have hrv : (r : ℕ) = v + a * u := finProdFinEquiv_apply_val _
  have hiv : ((finProdFinEquiv (j, r) : Fin (Gs.length * (a * a))) : ℕ) = r + a * a * j :=
    finProdFinEquiv_apply_val _
  have hi1 : ((finProdFinEquiv (j, r) : Fin (Gs.length * (a * a))) : ℕ) / (a * a) = j := by
    rw [hiv, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.2, zero_add]
  have hi2 : ((finProdFinEquiv (j, r) : Fin (Gs.length * (a * a))) : ℕ) % (a * a) = r := by
    rw [hiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
  have hr1 : (r : ℕ) / a = u := by
    rw [hrv, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt v.2, zero_add]
  have hr2 : (r : ℕ) % a = v := by rw [hrv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2]
  have hentry : ∀ (w z : Fin a), F.dec (entry (Gs.getD j []) w z) = g w z := fun w z => rfl
  -- the coefficients
  have hcoef : ∀ (w z : Fin a),
      decMat F.dec (Gs.length * (a * a)) (a * a) (qSys F a Gs)
          (finProdFinEquiv (j, r)) (finProdFinEquiv (w, z)) =
        if v < u then (if w = u ∧ z = v then 1 else 0)
        else if u = v then g w u * g z u - (if w = u ∧ z = v then 1 else 0)
        else (g w u * g z v + g w v * g z u) -
          ((if w = u ∧ z = v then 1 else 0) + (if w = v ∧ z = u then 1 else 0)) := by
    intro w z
    have hc : ((finProdFinEquiv (w, z) : Fin (a * a)) : ℕ) = z + a * w :=
      finProdFinEquiv_apply_val _
    have hc1 : ((finProdFinEquiv (w, z) : Fin (a * a)) : ℕ) / a = w := by
      rw [hc, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt z.2, zero_add]
    have hc2 : ((finProdFinEquiv (w, z) : Fin (a * a)) : ℕ) % a = z := by
      rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.2]
    have hcr : (((finProdFinEquiv (w, z) : Fin (a * a)) : ℕ) == (r : ℕ)) =
        decide (w = u ∧ z = v) := by
      rw [hc, hrv]
      by_cases h : w = u ∧ z = v
      · obtain ⟨rfl, rfl⟩ := h; simp
      · have : z.1 + a * w.1 ≠ v.1 + a * u.1 := by
          intro h'
          apply h
          have h1 : (z.1 + a * w.1) / a = (v.1 + a * u.1) / a := by rw [h']
          have h2 : (z.1 + a * w.1) % a = (v.1 + a * u.1) % a := by rw [h']
          rw [Nat.add_mul_div_left _ _ ha, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt z.2,
            Nat.div_eq_of_lt v.2] at h1
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.2,
            Nat.mod_eq_of_lt v.2] at h2
          exact ⟨Fin.ext (by omega), Fin.ext h2⟩
        simp [this, h]
    have hcr' : (((finProdFinEquiv (w, z) : Fin (a * a)) : ℕ) == (v : ℕ) * a + (u : ℕ)) =
        decide (w = v ∧ z = u) := by
      rw [hc]
      by_cases h : w = v ∧ z = u
      · obtain ⟨rfl, rfl⟩ := h; simp [mul_comm, add_comm]
      · have : z.1 + a * w.1 ≠ v.1 * a + u.1 := by
          intro h'
          apply h
          have h1 : (z.1 + a * w.1) / a = (u.1 + a * v.1) / a := by rw [h']; ring_nf
          have h2 : (z.1 + a * w.1) % a = (u.1 + a * v.1) % a := by rw [h']; ring_nf
          rw [Nat.add_mul_div_left _ _ ha, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt z.2,
            Nat.div_eq_of_lt u.2] at h1
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.2,
            Nat.mod_eq_of_lt u.2] at h2
          exact ⟨Fin.ext (by omega), Fin.ext h2⟩
        simp [this, h]
    simp only [decMat, qSys]
    rw [getD_getD_map_range _ _ _ _ (finProdFinEquiv (j, r)).2 (finProdFinEquiv (w, z)).2, hi1,
      hi2, qCoef, hc1, hc2, hr1, hr2, hcr, hcr']
    have hvu : (v : ℕ) < u ↔ v < u := Iff.rfl
    by_cases h1 : v < u
    · simp only [show (v : ℕ) < u from h1, h1, ↓reduceIte, dec_oneIf, decide_eq_true_eq]
    · simp only [show ¬ (v : ℕ) < u from h1, h1, ↓reduceIte]
      by_cases h2 : u = v
      · subst h2
        simp only [beq_self_eq_true, ↓reduceIte, LCLink.dec_subE hF, MTC.Alg.dec_mulE hF,
          hentry, dec_oneIf, decide_eq_true_eq]
      · have h2' : ((u : ℕ) == (v : ℕ)) = false := by simp [Fin.val_inj, h2]
        simp only [h2', h2, Bool.false_eq_true, ↓reduceIte, LCLink.dec_subE hF,
          MTC.Alg.dec_rd hF, MTC.Alg.dec_addE, MTC.Alg.dec_mulE hF, hentry, dec_oneIf,
          decide_eq_true_eq]
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [hcoef]
  have hXwz : ∀ w z, t (finProdFinEquiv (w, z)) = X w z := fun w z => rfl
  simp_rw [hXwz]
  by_cases h1 : v < u
  · simp only [h1, ↓reduceIte]
    exact sum_delta X u v
  · by_cases h2 : u = v
    · subst h2
      simp only [h1, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, sum_coef_mat, sum_delta,
        Matrix.sub_apply]
    · simp only [h1, h2, ↓reduceIte, sub_mul, add_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, sum_coef_mat, sum_delta, Matrix.sub_apply]
      ring

omit hF in
/-- `quadForm (gᵀ X g - X) x = Q(g x) - Q(x)`. -/
theorem quadForm_conj_sub {K : Type*} [Field K] {a : ℕ} (g X : Matrix (Fin a) (Fin a) K)
    (x : Fin a → K) :
    quadForm (gᵀ * X * g - X) x = quadForm X (g *ᵥ x) - quadForm X x := by
  simp only [quadForm, sub_mulVec, dotProduct_sub]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x gᵀ, vecMul_transpose]

omit hF in
theorem quadForm_single {K : Type*} [Field K] {a : ℕ} (M : Matrix (Fin a) (Fin a) K) (u : Fin a) :
    quadForm M (Pi.single u 1) = M u u := by
  simp [quadForm, single_dotProduct]

omit hF in
theorem quadForm_single_add {K : Type*} [Field K] {a : ℕ} (M : Matrix (Fin a) (Fin a) K)
    (u v : Fin a) :
    quadForm M (Pi.single u 1 + Pi.single v 1) = M u u + M v v + M u v + M v u := by
  simp only [quadForm, mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct,
    mulVec_single_one, one_mul]
  simp only [col_apply]
  ring

omit hF in
/-- A matrix whose quadratic form vanishes on `e_u` and `e_u + e_v` has vanishing quadratic form:
it is alternating. -/
theorem quadForm_zero_iff {K : Type*} [Field K] {a : ℕ} (M : Matrix (Fin a) (Fin a) K) :
    (∀ x, quadForm M x = 0) ↔ (∀ u, M u u = 0) ∧ ∀ u v, u < v → M u v + M v u = 0 := by
  constructor
  · intro h
    refine ⟨fun u => by rw [← quadForm_single M u]; exact h _, fun u v _ => ?_⟩
    have h1 := h (Pi.single u 1 + Pi.single v 1)
    rw [quadForm_single_add, ← quadForm_single M u, ← quadForm_single M v, h, h] at h1
    linear_combination h1
  · rintro ⟨hd, ho⟩ x
    have hskew : Mᵀ = -M := by
      ext u v
      simp only [transpose_apply, Matrix.neg_apply]
      rcases lt_trichotomy u v with h | rfl | h
      · linear_combination ho u v h
      · rw [hd, neg_zero]
      · linear_combination ho v u h
    have := LCCent.dot_self_alt hskew hd x
    exact this

/-- **The quadratic system**: its solutions are the upper triangular `X` with `Q(g x) = Q(x)` for
every listed `g`, `Q(x) = xᵀ X x` (for a nonempty list). -/
theorem qSys_zero_iff (a : ℕ) (Gs : List FMat) (hG : 0 < Gs.length) (t : Fin (a * a) → F.K) :
    decMat F.dec (Gs.length * (a * a)) (a * a) (qSys F a Gs) *ᵥ t = 0 ↔
      (∀ u v : Fin a, v < u → unvecR t u v = 0) ∧
        ∀ j : Fin Gs.length, ∀ x, quadForm (unvecR t) (decMat F.dec a a (Gs.getD j []) *ᵥ x) =
          quadForm (unvecR t) x := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  constructor
  · intro h
    have hrow : ∀ (j : Fin Gs.length) (u v : Fin a), _ := fun j u v => by
      have := congrFun h (finProdFinEquiv (j, finProdFinEquiv (u, v)))
      rw [qSys_mulVec hF] at this
      exact this
    refine ⟨fun u v hvu => ?_, fun j x => ?_⟩
    · have := hrow ⟨0, hG⟩ u v
      simpa [hvu] using this
    · rw [← sub_eq_zero, ← quadForm_conj_sub]
      revert x
      refine (quadForm_zero_iff _).2 ⟨fun u => ?_, fun u v huv => ?_⟩
      · have := hrow j u u
        simpa using this
      · have := hrow j u v
        simpa [huv.not_gt, huv.ne] using this
  · rintro ⟨hup, hinv⟩
    funext i
    obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective r
    rw [qSys_mulVec hF]
    have hq := (quadForm_zero_iff ((decMat F.dec a a (Gs.getD j []))ᵀ * unvecR t *
      decMat F.dec a a (Gs.getD j []) - unvecR t)).1 fun x => by
        rw [quadForm_conj_sub, hinv j x, sub_self]
    by_cases h1 : v < u
    · simp only [h1, ↓reduceIte, hup u v h1]; rfl
    · by_cases h2 : u = v
      · subst h2; simp only [h1, ↓reduceIte, hq.1 u]; rfl
      · have h3 : u < v := lt_of_le_of_ne (not_lt.1 h1) h2
        simp only [h1, h2, ↓reduceIte, hq.2 u v h3]; rfl

end GroupIso.W5MG
