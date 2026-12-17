import GroupIso.GroupIsoSec.Layer.LiftCtx

/-!
# The lifting step: solving `group:lift-equation` and listing the lifted map

`group:extension`, `group:main`.

* `liftMat_mulVec`, `decVec_liftRhs`: `liftMat T g` and `liftRhs T A g f'` are the matrix and the
  right-hand side of `b(q) + θ(σ q) b(s) - b(qs) = A f_G(q, s) - f'(σ q, σ s)` in the coordinates
  `q a + j` of `b`, for the permutation `σ` of `Q` listed by `g`.
* `liftSol_spec`: when the lift equation is solvable, `liftSol` lists a solution.
* `liftL_represents`: `liftL T S αo αi b σ` lists the map
  `x = u s(q) ↦ c_S⁻¹(αo (αi u + b(q))) s_S(σ q)`.
-/

namespace GroupIso.Layer

open CayleyTable GroupIsoSec GroupIsoSec.ModAlg Matrix

theorem blk_lt {n a q j : ℕ} (hq : q < n) (hj : j < a) : q * a + j < n * a :=
  calc q * a + j < q * a + a := by omega
    _ = (q + 1) * a := by ring
    _ ≤ n * a := Nat.mul_le_mul_right _ hq

/-- The blocks of a vector of length `n a`: the value at `q` is the block `q`. -/
def bF {R : Type*} {n a : ℕ} (B : Fin (n * a) → R) (q : Fin n) (j : Fin a) : R :=
  B ⟨q.1 * a + j.1, blk_lt q.2 j.2⟩

section LiftMat

variable {p : ℕ} [Fact p.Prime]

/-- **The matrix of `group:lift-equation`** (`liftMat`): the row `(q n + s) a + i` of
`liftMat T g` applied to the coordinates `B` of `b` is coordinate `i` of
`b(q) + θ(g q) b(s) - b(qs)`. -/
theorem liftMat_mulVec {T Q : CayleyTable} {a : ℕ} (hQe : desc T = Q) (hp : primeL T = p)
    (ha : (basisL T).length = a) [Group (TableGroup Q)]
    (hmul : ∀ x y : TableGroup Q, (x * y).1 = Q.mulD x.1 y.1) (g : List ℕ)
    (B : Fin (Q.length * a) → ZMod p) (q s : TableGroup Q) (i : Fin a) :
    (decMat (decFp p) (Q.length * Q.length * a) (Q.length * a) (liftMat T g) *ᵥ B)
        ⟨(q.1 * Q.length + s.1) * a + i.1, idx2_lt q.2 s.2 i.2⟩ =
      (bF B q + decMat (decFp p) a a (thetaL T (g.getD q.1 0)) *ᵥ bF B s - bF B (q * s)) i := by
  subst hQe hp ha
  obtain ⟨d1, d2, d4⟩ := decode2 (n := (desc T).length) (q := q.1) s.2 i.2
  have hqa : q.1 * (basisL T).length + i.1 < (desc T).length * (basisL T).length :=
    blk_lt q.2 i.2
  have hqsa : (q * s).1 * (basisL T).length + i.1 < (desc T).length * (basisL T).length :=
    blk_lt (q * s).2 i.2
  have hent : ∀ c : Fin ((desc T).length * (basisL T).length),
      decMat (decFp (primeL T)) ((desc T).length * (desc T).length * (basisL T).length)
          ((desc T).length * (basisL T).length) (liftMat T g)
        ⟨(q.1 * (desc T).length + s.1) * (basisL T).length + i.1, idx2_lt q.2 s.2 i.2⟩ c =
      (if (c : ℕ) = q.1 * (basisL T).length + i.1 then 1 else 0) +
        (if (c : ℕ) / (basisL T).length = s.1 then
          (thE T (g.getD q.1 0) i ((c : ℕ) % (basisL T).length) : ZMod (primeL T)) else 0) +
        (if (c : ℕ) = (q * s).1 * (basisL T).length + i.1 then -1 else 0) := by
    intro c
    have hrow : (liftMat T g).getD ((q.1 * (desc T).length + s.1) * (basisL T).length + i.1) [] =
        (List.range ((desc T).length * (basisL T).length)).map fun c =>
          [liftEntry T g ((q.1 * (desc T).length + s.1) * (basisL T).length + i.1) c] := by
      rw [liftMat, List.getD_eq_getElem _ _ (by simpa using idx2_lt q.2 s.2 i.2),
        List.getElem_map, List.getElem_range]
    simp only [decMat, hrow]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
      decFp_singleton, liftEntry, d1, d2, d4, liftCore, ZMod.natCast_mod]
    push_cast [natCast_indE, natCast_thBlk, natCast_pred_self, hmul]
    simp
  have s1 := sum_ite_val_eq _ hqa (1 : ZMod (primeL T)) B
  have s2 := sum_blk_eq (M := (desc T).length) (s := s.1) s.2
    (fun j => (thE T (g.getD q.1 0) i j : ZMod (primeL T))) B
  have s3 := sum_ite_val_eq _ hqsa (-1 : ZMod (primeL T)) B
  rw [Matrix.mulVec, dotProduct]
  simp only [hent]
  rw [sum_add3_mul, s1, s2, s3]
  simp only [Pi.sub_apply, Pi.add_apply, bF, Matrix.mulVec, dotProduct, decMat_thetaL]
  ring

/-- **The right-hand side of `group:lift-equation`** (`liftRhs`): entry `(q n + s) a + i` is
coordinate `i` of `A f_G(q, s) - f'(g q, g s)`, for listed vectors with entries below `p`. -/
theorem decVec_liftRhs {T Q : CayleyTable} {a : ℕ} (hQe : desc T = Q) (hp : primeL T = p)
    (ha : (basisL T).length = a) (A : FMat) (g : List ℕ) (f' : List FVec)
    (hf' : ∀ k i, velt (f'.getD k []) i < p) (q s : TableGroup Q) (i : Fin a) :
    decVec (decFp p) (Q.length * Q.length * a) (liftRhs T A g f')
        ⟨(q.1 * Q.length + s.1) * a + i.1, idx2_lt q.2 s.2 i.2⟩ =
      (decMat (decFp p) a a A *ᵥ decVec (decFp p) a (fV T q.1 s.1) -
        decVec (decFp p) a (f'.getD (g.getD q.1 0 * Q.length + g.getD s.1 0) [])) i := by
  subst hQe hp ha
  obtain ⟨d1, d2, d4⟩ := decode2 (n := (desc T).length) (q := q.1) s.2 i.2
  have hv := hf' (g.getD q.1 0 * (desc T).length + g.getD s.1 0) i
  simp only [decVec, liftRhs]
  rw [List.getD_eq_getElem _ _ (by simpa using idx2_lt q.2 s.2 i.2), List.getElem_map,
    List.getElem_range, decFp_singleton, d1, d2, d4, ZMod.natCast_mod, Nat.cast_add,
    Nat.cast_sub hv.le, ZMod.natCast_self, zero_sub, ← sub_eq_add_neg]
  rw [show ((velt (mulVecF (primeL T) (basisL T).length A (fV T q.1 s.1)) i : ℕ) :
      ZMod (primeL T)) = decVec (decFp (primeL T)) (basisL T).length
        (mulVecF (primeL T) (basisL T).length A (fV T q.1 s.1)) i from rfl, mulVecF_dec]
  rfl

/-- **`liftSol` solves `group:lift-equation`** whenever it is solvable (`FpLA.solve_some`,
`FpLA.solve_eq_none_iff`). -/
theorem liftSol_spec {T Q : CayleyTable} {a : ℕ} (hQe : desc T = Q) (hp : primeL T = p)
    (ha : (basisL T).length = a) [Group (TableGroup Q)]
    (hmul : ∀ x y : TableGroup Q, (x * y).1 = Q.mulD x.1 y.1) (A : FMat) (g : List ℕ)
    (f' : List FVec) (hf' : ∀ k i, velt (f'.getD k []) i < p)
    (σ : TableGroup Q → TableGroup Q) (hg : ∀ q : TableGroup Q, g.getD q.1 0 = (σ q).1)
    (hsol : ∃ b : TableGroup Q → Fin a → ZMod p, ∀ q s,
      b q + decMat (decFp p) a a (thetaL T (σ q).1) *ᵥ b s - b (q * s) =
        decMat (decFp p) a a A *ᵥ decVec (decFp p) a (fV T q.1 s.1) -
          decVec (decFp p) a (f'.getD ((σ q).1 * Q.length + (σ s).1) [])) :
    ∀ q s : TableGroup Q,
      bF (decVec (decFp p) (Q.length * a) (liftSol T A g f')) q +
          decMat (decFp p) a a (thetaL T (σ q).1) *ᵥ
            bF (decVec (decFp p) (Q.length * a) (liftSol T A g f')) s -
          bF (decVec (decFp p) (Q.length * a) (liftSol T A g f')) (q * s) =
        decMat (decFp p) a a A *ᵥ decVec (decFp p) a (fV T q.1 s.1) -
          decVec (decFp p) a (f'.getD ((σ q).1 * Q.length + (σ s).1) []) := by
  -- the linear system is the lift equation
  have key : ∀ B : Fin (Q.length * a) → ZMod p,
      decMat (decFp p) (Q.length * Q.length * a) (Q.length * a) (liftMat T g) *ᵥ B =
        decVec (decFp p) (Q.length * Q.length * a) (liftRhs T A g f') ↔
      ∀ q s : TableGroup Q, bF B q + decMat (decFp p) a a (thetaL T (σ q).1) *ᵥ bF B s -
          bF B (q * s) =
        decMat (decFp p) a a A *ᵥ decVec (decFp p) a (fV T q.1 s.1) -
          decVec (decFp p) a (f'.getD ((σ q).1 * Q.length + (σ s).1) []) := by
    intro B
    constructor
    · intro hB q s
      funext i
      have h1 := liftMat_mulVec hQe hp ha hmul g B q s i
      have h2 := decVec_liftRhs hQe hp ha A g f' hf' q s i
      rw [hB, h2, hg q, hg s] at h1
      exact h1.symm
    · intro hB
      funext rr
      obtain ⟨h1, h2, h3, he⟩ := encode2 rr.2
      have e1 := liftMat_mulVec hQe hp ha hmul g B (⟨_, h1⟩ : TableGroup Q)
        (⟨_, h2⟩ : TableGroup Q) ⟨_, h3⟩
      have e2 := decVec_liftRhs hQe hp ha A g f' hf' (⟨_, h1⟩ : TableGroup Q)
        (⟨_, h2⟩ : TableGroup Q) ⟨_, h3⟩
      have e3 := congrFun (hB (⟨_, h1⟩ : TableGroup Q) (⟨_, h2⟩ : TableGroup Q)) ⟨_, h3⟩
      rw [hg (⟨_, h1⟩ : TableGroup Q)] at e1 e2
      rw [hg (⟨_, h2⟩ : TableGroup Q)] at e2
      have hrr : (⟨((rr.1 / a / Q.length) * Q.length + rr.1 / a % Q.length) * a + rr.1 % a,
          idx2_lt h1 h2 h3⟩ : Fin (Q.length * Q.length * a)) = rr := Fin.ext he
      rw [hrr] at e1 e2
      rw [e1, e2]
      exact e3
  obtain ⟨b, hb⟩ := hsol
  -- a solution vector exists
  let B₀ : Fin (Q.length * a) → ZMod p := fun c =>
    b ⟨c.1 / a, (Nat.div_lt_iff_lt_mul (by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; exact absurd c.2 (by simp)
      · exact h)).2 c.2⟩ ⟨c.1 % a, Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; exact absurd c.2 (by simp)
      · exact h)⟩
  have hB₀ : ∀ q, bF B₀ q = b q := by
    intro q
    funext j
    obtain ⟨d1, d2⟩ := div_mod_mul_add (x := q.1) j.2
    simp only [bF, B₀]
    congr 1 <;> exact Fin.ext (by simp [d1, d2])
  have hsys : decMat (decFp p) (Q.length * Q.length * a) (Q.length * a) (liftMat T g) *ᵥ B₀ =
      decVec (decFp p) (Q.length * Q.length * a) (liftRhs T A g f') :=
    (key B₀).2 fun q s => by rw [hB₀ q, hB₀ s, hB₀ (q * s)]; exact hb q s
  cases hs : FpLA.solve p (Q.length * Q.length * a) (Q.length * a) (liftMat T g)
      (liftRhs T A g f') with
  | none => exact absurd ⟨B₀, hsys⟩ ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
  | some X =>
    have hX := (FpLA.solve_some hs).1
    have hsol : liftSol T A g f' = X := by
      subst hQe hp ha
      simp only [liftSol]
      rw [hs]
      rfl
    rw [hsol]
    exact (key _).1 hX

end LiftMat

/-! ### Entries of the listed cochains -/

theorem velt_toFVec_mod_lt {p a : ℕ} (hp : 0 < p) (g : ℕ → ℕ) (i : ℕ) :
    velt (FpLA.toFVec ((List.range a).map fun j => g j % p)) i < p := by
  unfold velt FpLA.toFVec
  rw [List.map_map]
  by_cases hi : i < a
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp [Nat.mod_lt _ hp]
  · rw [List.getD_eq_default _ _ (by simpa using hi)]
    simpa using hp

theorem velt_getD_lt {p : ℕ} (hp : 0 < p) {l : List FVec} (hl : ∀ v ∈ l, ∀ i, velt v i < p)
    (k i : ℕ) : velt (l.getD k []) i < p := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact hl _ (List.getElem_mem hk) i
  · rw [List.getD_eq_default _ _ (by omega)]
    simpa [velt] using hp

theorem velt_yL_lt (T S : CayleyTable) (ψL : List ℕ) (k₀ : FMat × List ℕ)
    (hp : 0 < primeL T) (k i : ℕ) : velt ((yL T S ψL k₀).getD k []) i < primeL T := by
  refine velt_getD_lt hp (fun v hv i => ?_) k i
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hv
  exact velt_toFVec_mod_lt hp _ i

theorem velt_xL_lt (T : CayleyTable) (hp : 0 < primeL T) (k i : ℕ) :
    velt ((xL T).getD k []) i < primeL T := by
  refine velt_getD_lt hp (fun v hv i => ?_) k i
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hv
  exact velt_toFVec_mod_lt hp _ i

/-! ### The lifted map -/

/-- The block `q` of a listed vector of length `n a`. -/
def bV (p a : ℕ) {n : ℕ} (b : FVec) (q : Fin n) : Fin a → ZMod p :=
  fun j => (velt b (q.1 * a + j.1) : ZMod p)

theorem bV_eq_bF {p a n : ℕ} (b : FVec) (q : Fin n) :
    bV p a b q = bF (decVec (decFp p) (n * a) b) q := rfl

section LiftL

variable {T S : CayleyTable} [Group (TableGroup T)] [Group (TableGroup S)]
  [Group (TableGroup (desc T))] [Group (TableGroup (desc S))]
  (hmulT : ∀ x y : TableGroup T, (x * y).1 = T.mulD x.1 y.1)
  (hmulS : ∀ x y : TableGroup S, (x * y).1 = S.mulD x.1 y.1)
  {qT : TableGroup (desc T) ≃* TableGroup T ⧸ eachar (TableGroup T)} (hqT : QuotSpec qT)
  {qS : TableGroup (desc S) ≃* TableGroup S ⧸ eachar (TableGroup S)} (hqS : QuotSpec qS)
  {p a : ℕ} {cT : eachar (TableGroup T) ≃* Multiplicative (Fin a → ZMod p)} (hcT : CoordSpec cT)
  {cS : eachar (TableGroup S) ≃* Multiplicative (Fin a → ZMod p)} (hcS : CoordSpec cS)

include hcT hcS in
/-- **`liftL` lists the lifted map** (`group:main`): with the coordinates `x = u s(q)` of
`G` and `H`, `liftL T S αo αi b σ` lists `x ↦ c_S⁻¹(αo (αi u + b(q))) s_S(σ q)`. -/
theorem liftL_represents (αo αi : FMat) (b : FVec) (σL : List ℕ)
    (σ : TableGroup (desc T) → TableGroup (desc S)) (hσ : ∀ q, σL.getD q.1 0 = (σ q).1)
    (Ψ : TableGroup T → TableGroup S)
    (hΨ : ∀ x, Ψ x = (eqvQ hmulS hqS cS).symm (ExtGroup.mk _
      (decMat (decFp p) a a αo *ᵥ (decMat (decFp p) a a αi *ᵥ (eqvQ hmulT hqT cT x).fst +
        bV p a b (eqvQ hmulT hqT cT x).snd)) (σ (eqvQ hmulT hqT cT x).snd))) :
    Represents (n := T.length) (m := S.length) (liftL T S αo αi b σL) Ψ := by
  have := Fact.mk hcT.prime
  refine ⟨by simp [liftL], fun x => ?_⟩
  rw [liftL, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, hΨ x]
  obtain ⟨e1, e2⟩ := eqvQ_apply hmulT hqT hcT x
  set u := (eqvQ hmulT hqT cT x).fst
  set q := (eqvQ hmulT hqT cT x).snd
  set L : FVec := (List.range (basisL T).length).map fun i =>
    [(velt (mulVecF (primeL T) (basisL T).length αi
        (crdV T (T.mulD x.1 (invElt T (secL T (qIdx T (eacharL T) x.1)))))) i +
      velt b (qIdx T (eacharL T) x.1 * (basisL T).length + i)) % primeL T]
  have hL : decVec (decFp p) a L = decMat (decFp p) a a αi *ᵥ u + bV p a b q := by
    funext i
    have hi : (i : ℕ) < (basisL T).length := hcT.ha ▸ i.2
    simp only [L, decVec]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
      decFp_singleton]
    simp only [hcT.hp, hcT.ha]
    rw [ZMod.natCast_mod, Nat.cast_add]
    show decVec (decFp p) a (mulVecF p a αi _) i + _ = _
    rw [mulVecF_dec, e2, ← e1]
    rfl
  have hW : decVec (decFp p) a (mulVecF (primeL T) (basisL T).length αo L) =
      decMat (decFp p) a a αo *ᵥ (decMat (decFp p) a a αi *ᵥ u + bV p a b q) := by
    rw [hcT.hp, hcT.ha, mulVecF_dec, hL]
  rw [← hW, eqvQ_symm_val hmulS hqS hcS]
  have h3 : σL.getD (qIdx T (eacharL T) x.1) 0 = (σ q).1 := by rw [← e1]; exact hσ q
  unfold liftElt
  rw [h3]

end LiftL


end GroupIso.Layer
