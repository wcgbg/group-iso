import GroupIso.MTC.Leaves.W8.NFSteps
import GroupIso.MTC.Leaves.W8.FormGlue
import GroupIso.MTC.Leaves.W8.ListForm
import GroupIso.Algo.Budget

/-!
# Normal forms of `σt`-symmetric matrices: the algorithm

For `GroupIso.W8MTC.form_normal` (`lem:semisimple-quotient`). The state is `(k, P)`: the Gram matrix
`gramL x P = P^{σt} B P` has the rows of the normal form below `k`. Each step multiplies `P` by
elementary matrices (`swL`, `dgL`, `elL`, decoded to `swM`, `dgM`, `elM` of `NFMath.lean`), whose
parameters are read off the current Gram matrix:

* alternating `B` (`altL`): split off a hyperbolic pair (`pairL`, `lem:semisimple-quotient`);
* a basis vector `e_i`, `i ≥ k`, of nonzero norm (`hasDiag`): `caseD`, with the square root by
  inverse Frobenius `isqE a = a^{2^{f-1} - 1} = 1/√a` (`lem:semisimple-quotient`);
* otherwise, `σ = 1`: a hyperbolic pair absorbed by `e_{k-1}` (`pairL`, then `absorbL`, `lem:semisimple-quotient`);
* otherwise, `σ ≠ 1`: `e_k + t e_j` with `t = θ^l` of nonzero norm (`caseH`, `lem:semisimple-quotient`),
  then `caseD`.

`nfAlg x` runs `r` steps of `loopFuel` from `(0, I)` and returns `P`. This file: the definitions
and their decoding.
-/

namespace GroupIso.W8MTC

open GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.FqLA Matrix

/-! ### Definitions -/

/-- The values `σ(θ^l)` in normal form. -/
def sigN (x : HermInst) : FVec := x.sig.map (rd x.F)

/-- The Gram matrix `P^{σt} B P`. -/
def gramL (x : HermInst) (P : FMat) : FMat :=
  matMul x.F x.r (matMul x.F x.r (conjTL x.F x.r (sigN x) P) x.B) P

/-- The transposition `(a b)` of natural numbers. -/
def swapN (a b j : ℕ) : ℕ := if j = a then b else if j = b then a else j

/-- The permutation matrix of `(a b)`. -/
def swL (r a b : ℕ) : FMat :=
  (List.range r).map fun i => (List.range r).map fun j => if i = swapN a b j then [1] else []

/-- The scaling of the basis vector `a` by `c`. -/
def dgL (r a : ℕ) (c : FElt) : FMat :=
  (List.range r).map fun i => (List.range r).map fun j =>
    if i = j then (if i = a then c else [1]) else []

/-- The matrix with columns `e_j + v_j e_a`. -/
def elL (r a : ℕ) (v : FVec) : FMat :=
  (List.range r).map fun i => (List.range r).map fun j =>
    addE (if i = j then [1] else []) (if i = a then v.getD j [] else [])

/-- The row `ri` of `G`, restricted to the columns after `lim`. -/
def vecL (r ri lim : ℕ) (G : FMat) : FVec :=
  (List.range r).map fun l => if lim < l then entry G ri l else []

/-- The vector `c e_b`. -/
def unitVL (r b : ℕ) (c : FElt) : FVec := (List.range r).map fun i => if i = b then c else []

/-- `θ^l`. -/
def thetaL (l : ℕ) : FElt := List.replicate l 0 ++ [1]

/-- Whether a field element is nonzero. -/
def nzL (F : FieldPres) (e : FElt) : Bool := !eqE F e []

/-- One step of the inverse square root. -/
def isqStep (F : FieldPres) (st : FElt × FElt) (_ : ℕ) : FElt × FElt :=
  (mulE F st.1 st.2, mulE F st.2 st.2)

/-- `a^{2^{f-1} - 1}`, i.e. `1/√a` for `a ≠ 0` in `F_{2^f}` (inverse Frobenius). -/
def isqE (F : FieldPres) (a : FElt) : FElt :=
  ((List.range (F.deg - 1)).foldl (isqStep F) (rd F [1], rd F a)).1

/-- `a^{2^f - 2} = 1/a` for `a ≠ 0` in `F_{2^f}`. -/
def invE (F : FieldPres) (a : FElt) : FElt := mulE F (isqE F a) (isqE F a)

/-- `P E`. -/
def mvL (x : HermInst) (P E : FMat) : FMat := matMul x.F x.r P E

/-- Exchange the basis vectors `a` and `b`. -/
def swMove (x : HermInst) (a b : ℕ) (P : FMat) : FMat := mvL x P (swL x.r a b)

/-- Scale the basis vector `a` by `c`. -/
def scMove (x : HermInst) (a : ℕ) (c : FElt) (P : FMat) : FMat := mvL x P (dgL x.r a c)

/-- Add to the basis vectors `e_l`, `l > lim`, the multiple `b(e_{ri}, e_l) e_a`. -/
def elimL (x : HermInst) (a ri lim : ℕ) (P : FMat) : FMat :=
  mvL x P (elL x.r a (vecL x.r ri lim (gramL x P)))

/-- The transvection `e_b ↦ e_b + c e_a`. -/
def tvL (x : HermInst) (a b : ℕ) (c : FElt) (P : FMat) : FMat :=
  mvL x P (elL x.r a (unitVL x.r b c))

/-- The first `i ≥ k` with `b(e_i, e_i) ≠ 0`. -/
def pickD (x : HermInst) (k : ℕ) (G : FMat) : ℕ :=
  W7MTC.firstT x.r k fun i => decide (k ≤ i) && nzL x.F (entry G i i)

/-- Whether some `i ≥ k` has `b(e_i, e_i) ≠ 0`. -/
def hasDiag (x : HermInst) (k : ℕ) (G : FMat) : Bool :=
  (List.range x.r).any fun i => decide (k ≤ i) && nzL x.F (entry G i i)

/-- The first `j` with `b(e_k, e_j) ≠ 0`. -/
def pickJ (x : HermInst) (k : ℕ) (G : FMat) : ℕ :=
  W7MTC.firstT x.r k fun j => nzL x.F (entry G k j)

/-- The first `l` such that `e_k + θ^l e_j` has nonzero norm. -/
def pickT (x : HermInst) (k j : ℕ) (P : FMat) : ℕ :=
  W7MTC.firstT x.F.deg 0 fun l => nzL x.F (entry (gramL x (tvL x j k (thetaL l) P)) k k)

/-- `caseD`, first move: `e_{i₀}` to position `k`. -/
def dP1 (x : HermInst) (k : ℕ) (P : FMat) : FMat := swMove x k (pickD x k (gramL x P)) P

/-- `caseD`, second move: divide `e_k` by the square root of its norm. -/
def dP2 (x : HermInst) (k : ℕ) (P : FMat) : FMat :=
  scMove x k (isqE x.F (entry (gramL x P) k k)) P

/-- **Split off a basis vector of nonzero norm** at position `k`. -/
def caseD (x : HermInst) (k : ℕ) (P : FMat) : FMat := elimL x k k k (dP2 x k (dP1 x k P))

/-- **Make `b(e_k, e_k) ≠ 0`** in the Hermitian case: `e_k ↦ e_k + θ^l e_j`. -/
def caseH (x : HermInst) (k : ℕ) (P : FMat) : FMat :=
  tvL x (pickJ x k (gramL x P)) k (thetaL (pickT x k (pickJ x k (gramL x P)) P)) P

/-- `pairL`, first move: `e_j` to position `k + 1`. -/
def pP1 (x : HermInst) (k : ℕ) (P : FMat) : FMat := swMove x (k + 1) (pickJ x k (gramL x P)) P

/-- `pairL`, second move: scale `e_{k+1}` so that `b(e_k, e_{k+1}) = 1`. -/
def pP2 (x : HermInst) (k : ℕ) (P : FMat) : FMat :=
  scMove x (k + 1) (invE x.F (entry (gramL x P) k (k + 1))) P

/-- **Split off a hyperbolic pair** at positions `k, k + 1` (`σ = 1`). -/
def pairL (x : HermInst) (k : ℕ) (P : FMat) : FMat :=
  elimL x k (k + 1) (k + 1) (elimL x (k + 1) k (k + 1) (pP2 x k (pP1 x k P)))

/-- **Absorb the hyperbolic pair** at `k, k + 1` with `e_{k-1}`: `e + u, e + u + v, e + v`. -/
def absorbL (x : HermInst) (k : ℕ) (P : FMat) : FMat :=
  tvL x (k + 1) k [1] (tvL x k (k - 1) [1] (tvL x (k - 1) (k + 1) [1] P))

/-- **One step** of the reduction. -/
def stepL (x : HermInst) (st : ℕ × FMat) : ℕ × FMat :=
  if altL x x.B then (st.1 + 2, pairL x st.1 st.2)
  else if hasDiag x st.1 (gramL x st.2) then (st.1 + 1, caseD x st.1 st.2)
  else if sigIdL x.F x.sig then (st.1 + 2, absorbL x st.1 (pairL x st.1 st.2))
  else (st.1 + 1, caseD x st.1 (caseH x st.1 st.2))

/-- Whether the reduction is finished. -/
def doneL (x : HermInst) (st : ℕ × FMat) : Bool := decide (x.r ≤ st.1)

/-- The run: at most `r` steps from `(0, I)`. -/
def runL (x : HermInst) : ℕ × FMat := loopFuel (doneL x) (stepL x) x.r (0, idMat x.F x.r)

/-- **The algorithm of `form_normal`.** -/
def nfAlg (x : HermInst) : FMat := (runL x).2

/-! ### Decoding -/

section Decode

variable {F : FieldPres}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

theorem dec_getD_map_rd (hF : F.Valid) (L : FVec) (l : ℕ) :
    F.dec ((L.map (rd F)).getD l []) = F.dec (L.getD l []) := by
  by_cases h : l < L.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
      List.getD_eq_getElem _ _ h, dec_rd hF]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega)]

theorem nzL_iff (hF : F.Valid) (e : FElt) : nzL F e = true ↔ F.dec e ≠ 0 := by
  rw [nzL, Bool.not_eq_true', ← Bool.not_eq_true, eqE_iff hF, dec_nil]

theorem dec_thetaL (l : ℕ) : F.dec (thetaL l) = θ ^ l := by
  rw [thetaL, dec_replicate_append, dec_one, mul_one]

theorem dec_isqE_aux (hF : F.Valid) (a : FElt) (n : ℕ) :
    F.dec ((List.range n).foldl (isqStep F) (rd F [1], rd F a)).1 = F.dec a ^ (2 ^ n - 1) ∧
      F.dec ((List.range n).foldl (isqStep F) (rd F [1], rd F a)).2 = F.dec a ^ 2 ^ n := by
  induction n with
  | zero => simp [dec_rd hF, dec_one]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, isqStep,
      dec_mulE hF, dec_mulE hF, ih.1, ih.2, ← pow_add, ← pow_add]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    refine ⟨congrArg _ (by rw [pow_succ]; omega), congrArg _ (by rw [pow_succ]; omega)⟩

theorem dec_isqE (hF : F.Valid) (a : FElt) :
    F.dec (isqE F a) = F.dec a ^ (2 ^ (F.deg - 1) - 1) :=
  (dec_isqE_aux hF a _).1

theorem dec_invE (hF : F.Valid) (a : FElt) :
    F.dec (invE F a) = F.dec a ^ (2 ^ (F.deg - 1) - 1) * F.dec a ^ (2 ^ (F.deg - 1) - 1) := by
  rw [invE, dec_mulE hF, dec_isqE hF]

theorem decMat_swL (r : ℕ) {a b : ℕ} (ha : a < r) (hb : b < r) :
    decMat F.dec r r (swL r a b) = swM ⟨a, ha⟩ ⟨b, hb⟩ := by
  ext i j
  rw [decMat, swL, getD_getD_map_range _ _ _ _ i.isLt j.isLt, swM, Matrix.of_apply]
  have e : (i = Equiv.swap (⟨a, ha⟩ : Fin r) ⟨b, hb⟩ j) ↔ (i : ℕ) = swapN a b j := by
    rw [Equiv.swap_apply_def, swapN, Fin.ext_iff]
    by_cases h1 : j = ⟨a, ha⟩
    · subst h1; simp
    · by_cases h2 : j = ⟨b, hb⟩
      · subst h2
        have : b ≠ a := fun h => h1 (Fin.ext h)
        simp [this]
      · have h1' : (j : ℕ) ≠ a := fun h => h1 (Fin.ext h)
        have h2' : (j : ℕ) ≠ b := fun h => h2 (Fin.ext h)
        simp [h1, h2, h1', h2']
  by_cases h : (i : ℕ) = swapN a b j
  · rw [ite_eq_left h, ite_eq_left (e.2 h), dec_one]
  · rw [ite_eq_right h, ite_eq_right (mt e.1 h), dec_nil]

theorem decMat_dgL (r : ℕ) {a : ℕ} (ha : a < r) (c : FElt) :
    decMat F.dec r r (dgL r a c) = dgM ⟨a, ha⟩ (F.dec c) := by
  ext i j
  rw [decMat, dgL, getD_getD_map_range _ _ _ _ i.isLt j.isLt, dgM, Matrix.diagonal_apply, dgV]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases h' : (i : ℕ) = a
    · rw [ite_eq_left h', ite_eq_left (Fin.ext h')]
    · rw [ite_eq_right h', ite_eq_right (fun h'' => h' (congrArg Fin.val h'')), dec_one]
  · rw [ite_eq_right (fun h' => h (Fin.ext h')), ite_eq_right h, dec_nil]

theorem decMat_elL (r : ℕ) {a : ℕ} (ha : a < r) (v : FVec) :
    decMat F.dec r r (elL r a v) = elM ⟨a, ha⟩ (decVec F.dec r v) := by
  ext i j
  rw [decMat, elL, getD_getD_map_range _ _ _ _ i.isLt j.isLt, dec_addE, elM, Matrix.add_apply,
    Matrix.one_apply, Matrix.of_apply]
  congr 1
  · by_cases h : i = j
    · rw [ite_eq_left (congrArg Fin.val h), ite_eq_left h, dec_one]
    · rw [ite_eq_right (fun h' => h (Fin.ext h')), ite_eq_right h, dec_nil]
  · by_cases h : (i : ℕ) = a
    · rw [ite_eq_left h, ite_eq_left (Fin.ext h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (congrArg Fin.val h')), dec_nil]

theorem decVec_vecL (r ri lim : ℕ) (hri : ri < r) (G : FMat) (l : Fin r) :
    decVec F.dec r (vecL r ri lim G) l =
      if lim < (l : ℕ) then decMat F.dec r r G ⟨ri, hri⟩ l else 0 := by
  rw [decVec, vecL, getD_range_map _ _ _ l.isLt]
  by_cases h : lim < (l : ℕ)
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h, dec_nil]

theorem decVec_unitVL (r b : ℕ) (hb : b < r) (c : FElt) :
    decVec F.dec r (unitVL r b c) = Pi.single ⟨b, hb⟩ (F.dec c) := by
  funext l
  rw [decVec, unitVL, getD_range_map _ _ _ l.isLt, Pi.single_apply]
  by_cases h : (l : ℕ) = b
  · rw [ite_eq_left h, ite_eq_left (Fin.ext h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (congrArg Fin.val h')), dec_nil]

end Decode

/-! ### First indices -/

theorem firstT_spec {t d : ℕ} {p : ℕ → Bool} (h : ∃ i < t, p i = true) :
    W7MTC.firstT t d p < t ∧ p (W7MTC.firstT t d p) = true := by
  obtain ⟨i, hi, hpi⟩ := h
  have hmem : i ∈ (List.range t).flatMap fun k => if p k then [k] else [] :=
    List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by simp [hpi]⟩
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  have ha : a ∈ (List.range t).flatMap fun k => if p k then [k] else [] := by
    rw [hl]; exact List.mem_cons_self ..
  have hf : W7MTC.firstT t d p = a := by rw [W7MTC.firstT, hl]; rfl
  obtain ⟨k, hk, hak⟩ := List.mem_flatMap.1 ha
  by_cases hpk : p k = true
  · rw [ite_eq_left hpk, List.mem_singleton] at hak
    subst hak
    exact ⟨hf ▸ List.mem_range.1 hk, hf ▸ hpk⟩
  · rw [ite_eq_right hpk] at hak
    exact absurd hak List.not_mem_nil

/-! ### Gram matrices -/

section Gram

variable {x : HermInst} (hx : x.Valid) {σ : x.F.K →+* x.F.K} (hσ : x.SigOK σ)

/-- The Gram matrix `P^{σt} B P`, decoded. -/
noncomputable def gram (σ : x.F.K →+* x.F.K) (P : FMat) : Matrix (Fin x.r) (Fin x.r) x.F.K :=
  conjT σ (x.dM P) * x.dM x.B * x.dM P

include hx hσ in
theorem decMat_gramL (P : FMat) : x.dM (gramL x P) = gram σ P := by
  have hF := hx.2.1
  have hsig : ∀ l < x.F.deg, x.F.dec ((sigN x).getD l []) =
      σ (AdjoinRoot.root x.F.toPoly ^ l) := fun l hl => by
    rw [sigN, dec_getD_map_rd hF, hσ.2 l hl]
  have hsl : ∀ e ∈ sigN x, e.length ≤ x.F.deg := fun e he => by
    obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
    exact (length_rd _).le
  unfold gramL gram HermInst.dM
  rw [decMat_matMul hF, decMat_matMul hF, decMat_conjTL hF x.r σ (sigN x) hsig hsl]

include hx in
theorem decMat_mvL (P E : FMat) : x.dM (mvL x P E) = x.dM P * x.dM E := by
  unfold mvL HermInst.dM
  rw [decMat_matMul hx.2.1]

include hx in
theorem gram_mvL (P E : FMat) : gram σ (mvL x P E) = cg σ (x.dM E) (gram σ P) := by
  unfold gram cg
  rw [decMat_mvL hx, conjT_mul]
  simp only [Matrix.mul_assoc]

include hx hσ in
theorem gram_symm (P : FMat) : conjT σ (gram σ P) = gram σ P := by
  obtain ⟨-, -, hBs, -⟩ := HermInst.forms hx hσ
  have h := cg_symm σ hσ.1 hBs (x.dM P)
  exact h

end Gram

end GroupIso.W8MTC
