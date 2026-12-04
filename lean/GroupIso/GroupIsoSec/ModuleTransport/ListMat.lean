import GroupIso.GroupIsoSec.ModuleTransport.SocleCorrect

/-!
# Matrices over `F_p` as lists: products, sums, inverses, reshaping

Not a numbered environment: list-level matrix arithmetic over `F_p` used by the computations of
`group:matching-sums-simple-modules` (intertwiners and generators of `Aut_Q(M)`), with decoding lemmas against
Mathlib matrices and polynomial-time certificates.

* `matMulF`, `matAddF`, `idMatL`: product, sum and identity of `n × n` matrices;
* `invL`: the inverse of an invertible matrix, column by column with `FpLA.solve`;
* `vecToMat`: an `n²`-vector as an `n × n` matrix, `Y u w = y (u n + w)`;
* `combo`: the linear combination `Σ_t c_t v_t` of listed vectors.
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Turing.MultiTapeTM

/-! ### Definitions -/

/-- The `j`-th column of an `n × n` matrix, as a vector. -/
def colOf (n : ℕ) (B : FMat) (j : ℕ) : FVec := (List.range n).map fun k => [velt (B.getD k []) j]

/-- The product of `n × n` matrices over `F_p`. -/
def matMulF (p n : ℕ) (A B : FMat) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j => [dotRow p A i (colOf n B j) n]

/-- The sum of `n × n` matrices over `F_p`. -/
def matAddF (p n : ℕ) (A B : FMat) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    [(FpLA.entry p A i j + FpLA.entry p B i j) % max p 1]

/-- The `n × n` identity matrix. -/
def idMatL (n : ℕ) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then [1] else [0]

/-- The `l`-th unit vector of length `n`. -/
def unitVec (n l : ℕ) : FVec := (List.range n).map fun i => if i = l then [1] else [0]

/-- The solution of `P x = e_l`. -/
def solveUnit (p n : ℕ) (P : FMat) (l : ℕ) : FVec := (FpLA.solve p n n P (unitVec n l)).getD []

/-- The inverse of an invertible `n × n` matrix, column by column. -/
def invL (p n : ℕ) (P : FMat) : FMat :=
  colsToMat n ((List.range n).map (solveUnit p n P))

/-- An `n²`-vector as an `n × n` matrix. -/
def vecToMat (n : ℕ) (v : FVec) : FMat :=
  (List.range n).map fun u => (List.range n).map fun w => v.getD (u * n + w) []

/-- The matrix with the listed vectors as columns, `N × k`. -/
def colsMatR (N : ℕ) (vs : List FVec) : FMat := (List.range N).map fun k => vs.map fun v => [velt v k]

/-- The linear combination `Σ_t c_t v_t` of vectors of length `N`. -/
def combo (p N : ℕ) (c : FVec) (vs : List FVec) : FVec :=
  (List.range N).map fun k => [dotRow p (colsMatR N vs) k c vs.length]

/-! ### Decoding -/

variable {p : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

theorem decMat_apply (n : ℕ) (A : FMat) (i j : Fin n) :
    (M[n] A) i j = (velt (A.getD i []) j : ZMod p) := rfl

theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem velt_mat (n : ℕ) (f : ℕ → ℕ → FElt) {i j : ℕ} (hi : i < n) (hj : j < n) :
    velt ((((List.range n).map fun i => (List.range n).map fun j => f i j)).getD i []) j =
      (f i j).headD 0 := by
  simp only [velt]
  rw [getD_map_range n _ _ hi, getD_map_range n _ _ hj]

theorem entry_cast [NeZero p] (A : FMat) (i j : ℕ) :
    ((FpLA.entry p A i j : ℕ) : ZMod p) = (velt (A.getD i []) j : ZMod p) := by
  simp [FpLA.entry, velt, ZMod.natCast_mod]

theorem matMulF_dec [Fact p.Prime] (n : ℕ) (A B : FMat) :
    (M[n] (matMulF p n A B)) = (M[n] A) * (M[n] B) := by
  ext i j
  simp only [decMat_apply, Matrix.mul_apply, matMulF]
  rw [velt_mat n _ i.2 j.2, List.headD_cons, dotRow_cast]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [colOf, velt]
  rw [getD_map_range n _ _ k.2, List.headD_cons]

theorem matAddF_dec [Fact p.Prime] (n : ℕ) (A B : FMat) :
    (M[n] (matAddF p n A B)) = (M[n] A) + (M[n] B) := by
  have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  ext i j
  simp only [decMat_apply, Matrix.add_apply, matAddF, hp]
  rw [velt_mat n _ i.2 j.2, List.headD_cons, ZMod.natCast_mod, Nat.cast_add]
  simp only [entry_cast]

theorem idMatL_dec [Fact p.Prime] (n : ℕ) : (M[n] (idMatL n)) = 1 := by
  ext i j
  simp only [decMat_apply, Matrix.one_apply, idMatL]
  rw [velt_mat n _ i.2 j.2]
  by_cases h : (i : ℕ) = j
  · rw [ite_eq_left h, ite_eq_left (Fin.ext h)]; simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (congrArg Fin.val h'))]; simp

theorem invL_dec [Fact p.Prime] (n : ℕ) (P : FMat) (hP : IsUnit (M[n] P)) :
    (M[n] (invL p n P)) = (M[n] P)⁻¹ ∧ WellFormedMat p 1 n n (invL p n P) := by
  have hdet : IsUnit (M[n] P).det := (Matrix.isUnit_iff_isUnit_det _).1 hP
  -- each column is the solution of `P x = e_l`
  have hcol : ∀ l : Fin n, ∃ x, solveUnit p n P l = x ∧
      (M[n] P) *ᵥ (V[n] x) = Pi.single l 1 ∧ WellFormedVec p 1 n x := by
    intro l
    have hu : (V[n] (unitVec n l)) = Pi.single l 1 := by
      funext i
      simp only [decVec, unitVec]
      rw [getD_map_range n _ _ i.2]
      by_cases h : (i : ℕ) = l
      · rw [ite_eq_left h, Pi.single_apply, ite_eq_left (Fin.ext h)]; simp [decFp]
      · rw [ite_eq_right h, Pi.single_apply, ite_eq_right (fun h' => h (congrArg Fin.val h'))]; simp [decFp]
    have hex : ∃ x : Fin n → ZMod p, (M[n] P) *ᵥ x = V[n] (unitVec n l) :=
      ⟨(M[n] P)⁻¹ *ᵥ (V[n] (unitVec n l)), by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
      (fun h => ((FpLA.solve_eq_none_iff n n P _).1 h) hex)
    obtain ⟨h1, h2⟩ := FpLA.solve_some hx
    exact ⟨x, by rw [solveUnit, hx]; rfl, by rw [h1, hu], h2⟩
  set cols := (List.range n).map (solveUnit p n P)
  have hcols : ∀ l : Fin n, cols.getD l [] = solveUnit p n P l :=
    fun l => getD_map_range n _ _ l.2
  refine ⟨?_, ⟨by simp [invL, colsToMat], fun r hr => ?_⟩⟩
  · have hmul : (M[n] P) * (M[n] (invL p n P)) = 1 := by
      ext i l
      obtain ⟨x, hx, hPx, -⟩ := hcol l
      have := congrFun hPx i
      simp only [Matrix.mul_apply, decMat_colsToMat, invL] at this ⊢
      rw [hcols l, hx]
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using this
    calc (M[n] (invL p n P)) = (M[n] P)⁻¹ * ((M[n] P) * (M[n] (invL p n P))) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (M[n] P)⁻¹ := by rw [hmul, Matrix.mul_one]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
    refine ⟨rfl, fun y hy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    have hl' : l < n := by simpa using hl
    obtain ⟨x, hx, -, hwf⟩ := hcol ⟨l, hl'⟩
    have : cols.getD l [] = x := (hcols ⟨l, hl'⟩).trans hx
    rw [this]
    exact velt_lt_of_wf hwf (by simpa using hi)

/-- `vecToMat` reads the vector in the order of `finProdFinEquiv`. -/
theorem vecToMat_dec (n : ℕ) (v : FVec) (u w : Fin n) :
    (M[n] (vecToMat n v)) u w = (V[n * n] v) (finProdFinEquiv (u, w)) := by
  simp only [decMat_apply, vecToMat, decVec, decFp]
  rw [velt_mat n _ u.2 w.2]
  congr 3
  simp [finProdFinEquiv_apply_val, mul_comm, add_comm]

theorem combo_dec [Fact p.Prime] (N : ℕ) (c : FVec) (vs : List FVec) :
    (V[N] (combo p N c vs)) = ∑ t : Fin vs.length, (V[vs.length] c) t • (V[N] vs[t]) := by
  funext k
  simp only [decVec, combo, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [getD_map_range N _ _ k.2]
  simp only [decFp, List.headD_cons]
  rw [dotRow_cast]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [colsMatR, velt]
  rw [getD_map_range N _ _ k.2, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.headD_cons, mul_comm]
  rfl

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem colOf_polyTime : ComputableInPolyTime (fun x : ℕ × FMat × ℕ => colOf x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encFMat encUnary)) encFVec := by
  unfold colOf
  polytime

@[fun_prop]
theorem colOf_polyTime' {n j : γ → ℕ} {B : γ → FMat} (hn : ComputableInPolyTime n enc encUnary)
    (hB : ComputableInPolyTime B enc encFMat) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => colOf (n x) (B x) (j x)) enc encFVec :=
  colOf_polyTime.comp (g := fun x => (n x, B x, j x)) (hn.prod (hB.prod hj))

theorem matMulF_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × FMat => matMulF x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encFMat))) encFMat := by
  unfold matMulF
  polytime

@[fun_prop]
theorem matMulF_polyTime' {p n : γ → ℕ} {A B : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hB : ComputableInPolyTime B enc encFMat) :
    ComputableInPolyTime (fun x => matMulF (p x) (n x) (A x) (B x)) enc encFMat :=
  matMulF_polyTime.comp (g := fun x => (p x, n x, A x, B x)) (hp.prod (hn.prod (hA.prod hB)))

theorem matAddF_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × FMat => matAddF x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encFMat))) encFMat := by
  unfold matAddF
  polytime

@[fun_prop]
theorem matAddF_polyTime' {p n : γ → ℕ} {A B : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hB : ComputableInPolyTime B enc encFMat) :
    ComputableInPolyTime (fun x => matAddF (p x) (n x) (A x) (B x)) enc encFMat :=
  matAddF_polyTime.comp (g := fun x => (p x, n x, A x, B x)) (hp.prod (hn.prod (hA.prod hB)))

theorem idMatL_polyTime : ComputableInPolyTime idMatL encUnary encFMat := by
  unfold idMatL
  polytime

@[fun_prop]
theorem idMatL_polyTime' {n : γ → ℕ} (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => idMatL (n x)) enc encFMat := idMatL_polyTime.comp hn

theorem unitVec_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => unitVec x.1 x.2)
    (encPair encUnary encUnary) encFVec := by
  unfold unitVec
  polytime

theorem solveUnit_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × FMat) × ℕ => solveUnit x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encFMat)) encUnary) encFVec := by
  have := unitVec_polyTime
  have h : ComputableInPolyTime (fun x : (ℕ × ℕ × FMat) × ℕ =>
      ((x.1.1, x.1.2.1, x.1.2.1, x.1.2.2), unitVec x.1.2.1 x.2))
      (encPair (encPair encUnary (encPair encUnary encFMat)) encUnary)
      (encPair FpLA.encMatIn encFVec) := by
    polytime
  have h2 : ComputableInPolyTime (fun o : Option FVec => o.getD []) (encOption encFVec)
      encFVec := by
    polytime
  exact h2.comp (FpLA.solve_polyTime.comp h)

theorem invL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => invL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) encFMat := by
  unfold invL
  have hlist : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => List.range x.2.1)
      (encPair encUnary (encPair encUnary encFMat)) (encList encUnary) := by
    polytime
  have hcols := ComputableInPolyTime.mapWith (encA := encUnary) (encB := encFVec)
    (encP := encPair encUnary (encPair encUnary encFMat))
    (f := fun q : (ℕ × ℕ × FMat) × ℕ => solveUnit q.1.1 q.1.2.1 q.1.2.2 q.2)
    solveUnit_polyTime (par := fun x : ℕ × ℕ × FMat => x) ComputableInPolyTime.id' hlist
  have hn : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => x.2.1)
      (encPair encUnary (encPair encUnary encFMat)) encUnary := by
    polytime
  exact colsToMat_polyTime.comp (g := fun x : ℕ × ℕ × FMat => (x.2.1, (List.range x.2.1).map
    fun l => solveUnit x.1 x.2.1 x.2.2 l)) (hn.prod hcols)

@[fun_prop]
theorem invL_polyTime' {p n : γ → ℕ} {P : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hP : ComputableInPolyTime P enc encFMat) :
    ComputableInPolyTime (fun x => invL (p x) (n x) (P x)) enc encFMat :=
  invL_polyTime.comp (g := fun x => (p x, n x, P x)) (hp.prod (hn.prod hP))

theorem vecToMat_polyTime : ComputableInPolyTime (fun x : ℕ × FVec => vecToMat x.1 x.2)
    (encPair encUnary encFVec) encFMat := by
  unfold vecToMat
  polytime

@[fun_prop]
theorem vecToMat_polyTime' {n : γ → ℕ} {v : γ → FVec} (hn : ComputableInPolyTime n enc encUnary)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => vecToMat (n x) (v x)) enc encFMat :=
  vecToMat_polyTime.comp (g := fun x => (n x, v x)) (hn.prod hv)

theorem combo_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec × List FVec => combo x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFVec (encList encFVec)))) encFVec := by
  unfold combo colsMatR
  polytime

@[fun_prop]
theorem combo_polyTime' {p N : γ → ℕ} {c : γ → FVec} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hN : ComputableInPolyTime N enc encUnary)
    (hc : ComputableInPolyTime c enc encFVec) (hvs : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun x => combo (p x) (N x) (c x) (vs x)) enc encFVec :=
  combo_polyTime.comp (g := fun x => (p x, N x, c x, vs x)) (hp.prod (hN.prod (hc.prod hvs)))

end PolyTime

end GroupIso.GroupIsoSec.ModAlg
