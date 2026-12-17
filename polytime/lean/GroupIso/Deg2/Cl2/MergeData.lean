import GroupIso.Deg2.Cl2.MergeDefs
import GroupIso.Deg2.Cl2.Coords
import GroupIso.MTC.Alg.Deg1Defs

/-!
# The merge data, read off from the supplied coordinates

The proof of `Cl2.merge_data` (`sec:deg2-classical`, `app:classical-transporter`): when the dual `V_k` and the
natural module `V_i` of one factor `G ≤ GL(n, K)` are both argument spaces, the supplied
coordinates (`ClassicalQTMTInst.ActionOK`) give `e_i : V_i → K^n` and `e_k : V_k → K^n` with
`e_i(g v) = g^{[r_i]} e_i(v)` and `e_k(g w) = (g^{-t})^{[r_k]} e_k(w)`, and the pairing
`B(v, w) = λ(Σ_a e_i(v)_a^{p^c} e_k(w)_a)`, with `λ` the constant coefficient in the power basis
and `c = r_k + (f - 1) r_i` (so `c + r_i ≡ r_k` modulo `f = [K : F_p]`), is an invariant
nondegenerate `F_p`-bilinear pairing `V_i × V_k → F_p`. Its Gram matrix `T` satisfies
`T ρ_k(g) = ρ_i(g)^{-t} T` and is invertible. This is the trace-form pairing of the dual and the
natural module, with the constant coefficient in place of the trace (any nonzero `F_p`-linear form
on `K` will do).

* `pairMat`: the Gram matrix, entry `(x, y)` the field element `Σ_a e_i(u_x)_a^{p^c} e_k(u_y)_a`
  computed by `MTC.Alg.frobE` and `MTC.Alg.dotE`, whose constant coefficient is read by `decFp`.
* `mdT`, `mdAlg`: the merge data, one triple `(k, i, T)` per dual pair.
* `pair_spec`: `T` is invertible and intertwines (the mathematical core).
* `mdAlg_spec`: `MergeOK I (mdAlg I)` for every valid instance.

The polynomial-time certificate is in `Cl2/MergeDataPolyTime.lean`.
-/

namespace GroupIso.Deg2.Cl2

open GroupIso.Classical GroupIso.MTC.Alg GroupIso.FqLA Matrix

/-! ### The algorithm -/

/-- Entry `(r, c)` of a list matrix, as a natural number. -/
def entN (E : FMat) (r c : ℕ) : ℕ := ((E.getD r []).getD c []).headD 0

/-- The field element `Σ_{t < f} E[t + f a][x] θ^t`: entry `a` of the image `e(u_x)` of the unit
vector `u_x` under the map with matrix `E` (`ClassicalFactor.coordMap`). -/
def colElt (f : ℕ) (E : FMat) (x a : ℕ) : FElt := (List.range f).map fun t => entN E (t + f * a) x

/-- The vector `e(u_x)^{[c]} ∈ K^n`: the entries of `e(u_x)` raised to the power `p^c`. -/
def colVecF (F : FieldPres) (n c : ℕ) (E : FMat) (x : ℕ) : FVec :=
  (List.range n).map fun a => frobE F (colElt F.deg E x a) c

/-- **The Gram matrix of the pairing** (`d_i × d_k`): entry `(x, y)` is the field element
`Σ_a e_i(u_x)_a^{p^c} e_k(u_y)_a` in normal form; `decFp` reads its constant coefficient. -/
def pairMat (F : FieldPres) (n di dk c : ℕ) (Ei Ek : FMat) : FMat :=
  (List.range di).map fun x => (List.range dk).map fun y =>
    dotE F n (colVecF F n c Ei x) (colVecF F n 0 Ek y)

/-- The twist exponent `c = r_k + (f - 1) r_i` of the pairing; `c + r_i = r_k + f r_i`. -/
def twC (f ri rk : ℕ) : ℕ := rk + (f - 1) * ri

/-- The data read by the merge: the dimensions, the labels, the coordinates, and the field and
natural dimension of each factor. -/
abbrev MTup : Type := List ℕ × List (ℕ × Bool) × List (ℕ × FMat) × List ((ℕ × List ℕ) × ℕ)

/-- The data read by the merge from an instance. -/
def mTup (I : ClassicalQTMTInst) : MTup :=
  (I.qtmt.dims, I.factorOf, I.coords, I.cp.factors.map fun F => ((F.field.p, F.field.poly), F.n))

/-- `(k, i)` is a dual pair: `V_k` is the dual and `V_i` the natural module of one factor. -/
def pairB (fo : List (ℕ × Bool)) (k i : ℕ) : Bool :=
  (fo.getD k (0, false)).2 && !(fo.getD i (0, false)).2 &&
    (fo.getD k (0, false)).1 == (fo.getD i (0, false)).1

/-- The field of the factor of the argument space `i`. -/
def fieldT (t : MTup) (i : ℕ) : FieldPres :=
  ⟨(t.2.2.2.getD (t.2.1.getD i (0, false)).1 ((0, []), 0)).1.1,
    (t.2.2.2.getD (t.2.1.getD i (0, false)).1 ((0, []), 0)).1.2⟩

/-- The natural dimension of the factor of the argument space `i`. -/
def natT (t : MTup) (i : ℕ) : ℕ := (t.2.2.2.getD (t.2.1.getD i (0, false)).1 ((0, []), 0)).2

/-- The matrix `T` of the dual pair `(k, i)`. -/
def pairT (t : MTup) (k i : ℕ) : FMat :=
  pairMat (fieldT t i) (natT t i) (t.1.getD i 0) (t.1.getD k 0)
    (twC (fieldT t i).deg (t.2.2.1.getD i (0, [])).1 (t.2.2.1.getD k (0, [])).1)
    (t.2.2.1.getD i (0, [])).2 (t.2.2.1.getD k (0, [])).2

/-- The merge data on tuples: `(k, i, T)` for every dual pair. -/
def mdT (t : MTup) : MergeData :=
  (List.range t.1.length).flatMap fun k => (List.range t.1.length).flatMap fun i =>
    if pairB t.2.1 k i then [(k, i, pairT t k i)] else []

/-- **The merge data of an instance.** -/
def mdAlg (I : ClassicalQTMTInst) : MergeData := mdT (mTup I)

/-! ### Decoding -/

section Decode

variable {F : FieldPres}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

/-- `e^k`, decoded. -/
theorem dec_powE' (hF : F.Valid) (e : FElt) (k : ℕ) : F.dec (powE F e k) = F.dec e ^ k := by
  have h : ∀ k, F.dec ((List.range k).foldl (powStepP ((F.p, F.poly), e)) (rd F [1])) =
      F.dec e ^ k := by
    intro k
    induction k with
    | zero => simp [dec_rd hF, dec_one]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, powStepP]
      change F.dec (mulE F _ e) = _
      rw [dec_mulE hF, ih, pow_succ]
  exact h k

/-- `e^{p^r}`, decoded. -/
theorem dec_frobE (hF : F.Valid) (e : FElt) (r : ℕ) : F.dec (frobE F e r) = F.dec e ^ F.p ^ r := by
  have h : ∀ r, F.dec ((List.range r).foldl (frobStepP (F.p, F.poly)) (rd F e)) =
      F.dec e ^ F.p ^ r := by
    intro r
    induction r with
    | zero => simp [dec_rd hF]
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, frobStepP]
      change F.dec (powE F _ F.p) = _
      rw [dec_powE' hF, ih, ← pow_mul, pow_succ]
  exact h r

/-- A dot product is in normal form. -/
theorem dotE_eq_rd (n : ℕ) (x y : FVec) : ∃ e, dotE F n x y = rd F e := by
  cases n with
  | zero => exact ⟨[], rfl⟩
  | succ n =>
    refine ⟨addE ((List.range n).foldl (dotStep F x y) (rd F []))
      (mulE F (x.getD n []) (y.getD n [])), ?_⟩
    rw [dotE, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, dotStep]

/-- The prime-field reading of a normal form is its constant coordinate in the power basis. -/
theorem decFp_rd (hF : F.Valid) (e : FElt) :
    decFp F.p (rd F e) = coord hF (F.dec e) ⟨0, hF.deg_pos⟩ := by
  rw [coord_dec hF, rd_eq_red hF, decFp, List.headD_eq_getD]

end Decode

/-! ### The pairing -/

section Core

variable {F : ClassicalFactor}

/-- Entry `a` of `e(u_x)` is the decoded `colElt`. -/
theorem dec_colElt [NeZero F.field.p] {d : ℕ} (E : FMat) (x : Fin d) (a : Fin F.n) :
    F.field.dec (colElt F.field.deg E x a) =
      F.coordMap E (Pi.single x 1 : Fin d → ZMod F.field.p) a := by
  rw [coordMap_self, dec_eq_sum_range _ (N := F.field.deg) (by simp [colElt]),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  rw [Matrix.mulVec_single_one]
  simp only [colElt, getD_map_range _ _ _ t.2, Matrix.col_apply, decMat, decFp, entN,
    finProdFinEquiv_apply_val]
  exact (map_natCast _ _).symm

theorem dot_mulVec_rect {R : Type*} [CommRing R] {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (M : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin n) R) (u : Fin m → R)
    (v : Fin n → R) : (A *ᵥ u) ⬝ᵥ M *ᵥ (B *ᵥ v) = u ⬝ᵥ (Aᵀ * M * B) *ᵥ v := by
  rw [← vecMul_transpose, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul, vecMul_vecMul,
    dotProduct_mulVec, Matrix.mul_assoc]

theorem eq_of_dot_rect {R : Type*} [CommRing R] {m n : ℕ} {M N : Matrix (Fin m) (Fin n) R}
    (h : ∀ u v, u ⬝ᵥ M *ᵥ v = u ⬝ᵥ N *ᵥ v) : M = N := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single] using this

/-- The pairing `B(v, w) = λ(Σ_a e_i(v)_a^{p^c} e_k(w)_a)` is `F_p`-bilinear. -/
noncomputable def pairB₂ (hF : F.field.Valid) [Fact F.field.p.Prime]
    [Fact (Irreducible F.field.toPoly)] [CharP F.K F.field.p] [Finite F.K] {di dk : ℕ}
    (Ei Ek : FMat) (c : ℕ) :
    (Fin di → ZMod F.field.p) →ₗ[ZMod F.field.p] (Fin dk → ZMod F.field.p) →ₗ[ZMod F.field.p]
      ZMod F.field.p :=
  LinearMap.mk₂ (ZMod F.field.p)
    (fun v w => coord hF (∑ a, frobR (F := F) c (F.coordMap Ei v a) * F.coordMap Ek w a)
      ⟨0, hF.deg_pos⟩)
    (fun v v' w => by
      rw [coordMap_add rfl]
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, Pi.add_apply])
    (fun s v w => by
      have hs : frobR (F := F) c (s : F.K) = (s : F.K) := by
        rw [frobR_apply, ← map_pow, ZMod.pow_card_pow]
      rw [coordMap_smul]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, hs, mul_assoc, ← Finset.mul_sum]
      rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul]
      rfl)
    (fun v w w' => by
      rw [coordMap_add rfl]
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add, Pi.add_apply])
    (fun s v w => by
      rw [coordMap_smul]
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (s : F.K), ← Finset.mul_sum]
      rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul]
      rfl)

/-- **The pairing core**: the Gram matrix `T` of the pairing is invertible and intertwines the
actions on `V_k` and on the dual of `V_i`. -/
theorem pair_spec (F : ClassicalFactor) (hF : F.field.Valid) {P : ℕ} (hP : F.field.p = P)
    {di dk : ℕ} (Ei Ek : FMat) (ri rk : ℕ)
    (hbi : Function.Bijective (F.coordMap Ei : (Fin di → ZMod P) → Fin F.n → F.K))
    (hbk : Function.Bijective (F.coordMap Ek : (Fin dk → ZMod P) → Fin F.n → F.K)) :
    (∃ T' : Matrix (Fin dk) (Fin di) (ZMod P),
      T' * decMat (decFp P) di dk (pairMat F.field F.n di dk (twC F.field.deg ri rk) Ei Ek) = 1 ∧
      decMat (decFp P) di dk (pairMat F.field F.n di dk (twC F.field.deg ri rk) Ei Ek) * T' =
        1) ∧
    ∀ (Ai : Matrix (Fin di) (Fin di) (ZMod P)) (Ak : Matrix (Fin dk) (Fin dk) (ZMod P))
      (X : GL (Fin F.n) F.K), IsUnit Ai →
      (∀ v, F.coordMap Ei (Ai *ᵥ v) = (X.1.map (· ^ (P ^ ri))) *ᵥ F.coordMap Ei v) →
      (∀ w, F.coordMap Ek (Ak *ᵥ w) =
        ((((X⁻¹ : GL (Fin F.n) F.K)).1)ᵀ.map (· ^ (P ^ rk))) *ᵥ F.coordMap Ek w) →
      decMat (decFp P) di dk (pairMat F.field F.n di dk (twC F.field.deg ri rk) Ei Ek) * Ak =
        (Ai⁻¹)ᵀ * decMat (decFp P) di dk (pairMat F.field F.n di dk (twC F.field.deg ri rk) Ei Ek) := by
  subst hP
  have : Fact F.field.p.Prime := ⟨hF.prime⟩
  have : Fact (Irreducible F.field.toPoly) := ⟨hF.irreducible⟩
  have : CharP F.K F.field.p := charP_K
  let _ : Fintype F.K := fintypeK hF
  have : NeZero F.field.p := ⟨hF.prime.ne_zero⟩
  set c := twC F.field.deg ri rk with hc
  set T := decMat (decFp F.field.p) di dk (pairMat F.field F.n di dk c Ei Ek) with hT
  set B := pairB₂ (F := F) hF (di := di) (dk := dk) Ei Ek c with hB
  -- the entries of `T` are the values of `B` on unit vectors
  have hTB : T = LinearMap.toMatrix₂' (ZMod F.field.p) B := by
    ext x y
    rw [LinearMap.toMatrix₂'_apply, hT, decMat, pairMat, getD_getD_map_range _ _ _ _ x.2 y.2]
    obtain ⟨e, he⟩ := dotE_eq_rd (F := F.field) F.n (colVecF F.field F.n c Ei x)
      (colVecF F.field F.n 0 Ek y)
    rw [he, decFp_rd hF, ← dec_rd hF, ← he, dec_dotE hF]
    simp only [hB, pairB₂, LinearMap.mk₂_apply, dotProduct, decVec, colVecF,
      getD_map_range _ _ _ (Fin.is_lt _), dec_frobE hF, dec_colElt, pow_zero, pow_one,
      frobR_apply]
  have hBT : ∀ v w, B v w = v ⬝ᵥ T *ᵥ w := by
    intro v w
    rw [hTB, ← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']
  have hpos := hF.deg_pos
  have hBapp : ∀ v w, B v w = coord hF (∑ a, frobR (F := F) c (F.coordMap Ei v a) *
      F.coordMap Ek w a) ⟨0, hpos⟩ := fun v w => rfl
  refine ⟨?_, fun Ai Ak X hAi hi hk => ?_⟩
  · -- `T` is invertible: the pairing is nondegenerate and `d_i = d_k`
    have hcard : ∀ d, Fintype.card (Fin d → ZMod F.field.p) = F.field.p ^ d := fun d => by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hdim : di = dk := by
      have h1 := Fintype.card_of_bijective hbi
      have h2 := Fintype.card_of_bijective hbk
      rw [hcard] at h1 h2
      exact Nat.pow_right_injective hF.prime.two_le (h1.trans h2.symm)
    subst hdim
    have hnd : ∀ w, (∀ v, B v w = 0) → w = 0 := by
      intro w hw
      by_contra hne
      have hek : F.coordMap Ek w ≠ 0 := fun h0 =>
        hne (hbk.1 (h0.trans (coordMap_zero rfl Ek).symm))
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hek
      obtain ⟨v, hv⟩ := hbi.2 ((frobV (F := F) c).symm (Pi.single a (F.coordMap Ek w a)⁻¹))
      have h := hw v
      rw [hBapp] at h
      have hfv : ∀ b, frobR (F := F) c (F.coordMap Ei v b) =
          (Pi.single a (F.coordMap Ek w a)⁻¹ : Fin F.n → F.K) b := by
        intro b
        rw [hv, ← frobV_apply, AddEquiv.apply_symm_apply]
      have hsum : ∑ b, frobR (F := F) c (F.coordMap Ei v b) * F.coordMap Ek w b = 1 := by
        simp only [hfv]
        rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
          (by simp)]
        rw [Pi.single_eq_same, inv_mul_cancel₀ (by simpa using ha)]
      rw [hsum] at h
      have h1 : coord hF (1 : F.K) ⟨0, hpos⟩ = 1 := by
        have : (1 : F.K) = powBasis hF ⟨0, hpos⟩ := by rw [powBasis_apply, pow_zero]
        rw [this, coord, Module.Basis.equivFun_self]
        simp
      rw [h1] at h
      exact one_ne_zero h
    have hinj : Function.Injective T.mulVec := by
      intro w w' hww
      have h0 : T *ᵥ (w - w') = 0 := by rw [Matrix.mulVec_sub, hww, sub_self]
      exact sub_eq_zero.1 (hnd (w - w') fun v => by rw [hBT, h0, dotProduct_zero])
    have hu := (Matrix.isUnit_iff_isUnit_det T).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
    exact ⟨T⁻¹, Matrix.nonsing_inv_mul T hu, Matrix.mul_nonsing_inv T hu⟩
  · -- `T` intertwines: the pairing is invariant
    have hX : ∀ a : F.K, (a ^ F.field.p ^ ri) ^ F.field.p ^ c = a ^ F.field.p ^ rk := by
      intro a
      have he : ri + c = (F.field.deg * ri) + rk := by
        rw [hc, twC]
        obtain ⟨f, hf⟩ : ∃ f, F.field.deg = f + 1 := ⟨F.field.deg - 1, by omega⟩
        rw [hf, Nat.add_sub_cancel]
        ring
      rw [← pow_mul, ← pow_add, he, pow_add, pow_mul, pow_mul, ← card_K hF,
        FiniteField.pow_card_pow]
    have hφ : (fun a : F.K => a ^ F.field.p ^ rk) = frobR (F := F) rk := by
      funext a
      rw [frobR_apply]
    have hS : ∀ v w, ∑ a, frobR (F := F) c (F.coordMap Ei (Ai *ᵥ v) a) *
        F.coordMap Ek (Ak *ᵥ w) a =
        ∑ a, frobR (F := F) c (F.coordMap Ei v a) * F.coordMap Ek w a := by
      intro v w
      have e1 : (fun a => frobR (F := F) c (F.coordMap Ei (Ai *ᵥ v) a)) =
          (X.1.map (frobR (F := F) rk)) *ᵥ frobV (F := F) c (F.coordMap Ei v) := by
        funext a
        rw [hi, ← frobV_apply, ← frobV_mulVec, Matrix.map_map]
        congr 2
        funext b
        exact (hX b).trans (congrFun hφ b)
      rw [hk, hφ]
      change (fun a => frobR (F := F) c (F.coordMap Ei (Ai *ᵥ v) a)) ⬝ᵥ _ = _
      rw [e1]
      have e2 := dot_mulVec_rect (X.1.map (frobR (F := F) rk)) 1
        ((((X⁻¹ : GL (Fin F.n) F.K)).1)ᵀ.map (frobR (F := F) rk))
        (frobV (F := F) c (F.coordMap Ei v)) (F.coordMap Ek w)
      rw [Matrix.one_mulVec, Matrix.mul_one] at e2
      rw [e2, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.transpose_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.transpose_one,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      rfl
    have hrel : Aiᵀ * T * Ak = T := by
      refine eq_of_dot_rect fun v w => ?_
      rw [← dot_mulVec_rect, ← hBT, ← hBT, hBapp, hBapp, hS]
    have hdet := (Matrix.isUnit_iff_isUnit_det Ai).1 hAi
    calc T * Ak = (1 : Matrix (Fin di) (Fin di) (ZMod F.field.p)) * T * Ak := by
          rw [Matrix.one_mul]
      _ = (Ai * Ai⁻¹)ᵀ * T * Ak := by rw [Matrix.mul_nonsing_inv Ai hdet, Matrix.transpose_one]
      _ = (Ai⁻¹)ᵀ * (Aiᵀ * T * Ak) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Ai⁻¹)ᵀ * T := by rw [hrel]

end Core

/-! ### Correctness -/

section Spec

theorem mem_mdT (t : MTup) (k i : ℕ) (T : FMat) :
    (k, i, T) ∈ mdT t ↔
      k < t.1.length ∧ i < t.1.length ∧ pairB t.2.1 k i = true ∧ T = pairT t k i := by
  simp only [mdT, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨k', hk', i', hi', h⟩
    split_ifs at h with hb
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hk', hi', hb, rfl⟩
    · simp at h
  · rintro ⟨hk, hi, hb, rfl⟩
    exact ⟨k, hk, i, hi, by simp [hb]⟩

theorem mdT_nodup (t : MTup) : (mdT t).Nodup := by
  unfold mdT
  refine List.nodup_flatMap.2 ⟨fun k _ => List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩, ?_⟩
  · split_ifs <;> simp
  · refine List.nodup_range.pairwise_of_forall_ne fun i _ i' _ hii' e he he' => ?_
    simp only at he he'
    split_ifs at he he' <;> simp_all
  · refine List.nodup_range.pairwise_of_forall_ne fun k _ k' _ hkk' e he he' => ?_
    simp only [List.mem_flatMap, List.mem_range] at he he'
    obtain ⟨i, -, he⟩ := he
    obtain ⟨i', -, he'⟩ := he'
    split_ifs at he he' <;> simp_all

variable (I : ClassicalQTMTInst)

theorem dualPair_iff (k i : ℕ) : DualPair I k i ↔
    k < I.qtmt.dims.length ∧ i < I.qtmt.dims.length ∧ pairB I.factorOf k i = true := by
  simp only [DualPair, pairB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Prod.ext_iff]
  tauto

/-- A dual argument space is paired with at most one natural argument space. -/
theorem pair_unique (hI : I.Valid) {k i i' : ℕ} (hi : i < I.qtmt.dims.length)
    (hi' : i' < I.qtmt.dims.length) (h : pairB I.factorOf k i = true)
    (h' : pairB I.factorOf k i' = true) : i = i' := by
  simp only [pairB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h h'
  have hl := hI.factorOf_len
  have e : I.factorOf.getD i (0, false) = I.factorOf.getD i' (0, false) :=
    Prod.ext (h.2.symm.trans h'.2) (h.1.2.trans h'.1.2.symm)
  rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hi),
    List.getD_eq_getElem _ _ (by rw [hl]; exact hi')] at e
  exact (List.Nodup.getElem_inj_iff hI.factorOf_nodup).1 e

/-- **The merge data are correct** (`sec:deg2-classical`, `app:classical-transporter`). -/
theorem mdAlg_spec (hI : I.Valid) : MergeOK I (mdAlg I) := by
  refine ⟨fun k i => ?_, ?_, fun e he => ?_⟩
  · rw [dualPair_iff]
    constructor
    · rintro ⟨hk, hi, hb⟩
      exact ⟨_, (mem_mdT _ k i _).2 ⟨hk, hi, hb, rfl⟩⟩
    · rintro ⟨T, hT⟩
      obtain ⟨hk, hi, hb, -⟩ := (mem_mdT _ k i T).1 hT
      exact ⟨hk, hi, hb⟩
  · refine (mdT_nodup _).map_on fun e he e' he' hee' => ?_
    obtain ⟨k, i, T⟩ := e
    obtain ⟨k', i', T'⟩ := e'
    simp only at hee'
    subst hee'
    obtain ⟨-, hi, hb, rfl⟩ := (mem_mdT _ _ _ _).1 he
    obtain ⟨-, hi', hb', rfl⟩ := (mem_mdT _ _ _ _).1 he'
    obtain rfl := pair_unique I hI hi hi' hb hb'
    rfl
  · obtain ⟨k, i, T⟩ := e
    obtain ⟨hk, hi, hb, rfl⟩ := (mem_mdT _ _ _ _).1 he
    change k < I.qtmt.dims.length at hk
    change i < I.qtmt.dims.length at hi
    have hb' := hb
    simp only [pairB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb'
    obtain ⟨⟨hδk, hδi⟩, hjk⟩ := hb'
    change (I.factorOf.getD k (0, false)).2 = true at hδk
    change (I.factorOf.getD i (0, false)).2 = false at hδi
    change (I.factorOf.getD k (0, false)).1 = (I.factorOf.getD i (0, false)).1 at hjk
    obtain ⟨π, hπs, -, -, hact⟩ := hI.cover
    obtain ⟨ρ, hρ⟩ := hI.qtmt.2.2.rep
    obtain ⟨j, hj, hbi, hreli⟩ := hact ρ hρ i hi
    obtain ⟨j', hj', hbk, hrelk⟩ := hact ρ hρ k hk
    obtain rfl : j = j' := Fin.ext (hj.symm.trans (hjk.symm.trans hj'))
    have hF := (hI.cp.factors _ (List.getElem_mem j.2)).1
    have hP := (hI.cp.factors _ (List.getElem_mem j.2)).2
    have hT : pairT (mTup I) k i = pairMat (I.cp.factors[j]).field (I.cp.factors[j]).n
        (I.qtmt.d i) (I.qtmt.d k)
        (twC (I.cp.factors[j]).field.deg (I.twistOf i) (I.twistOf k)) (I.coordOf i)
        (I.coordOf k) := by
      have hg : (I.cp.factors.map fun F => ((F.field.p, F.field.poly), F.n)).getD
          (I.factorOf.getD i (0, false)).1 ((0, []), 0) =
          (((I.cp.factors[j]).field.p, (I.cp.factors[j]).field.poly), (I.cp.factors[j]).n) := by
        rw [hj, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
        rfl
      simp only [pairT, fieldT, natT, mTup, hg]
      rfl
    have key := pair_spec (I.cp.factors[j]) hF.field hP (I.coordOf i) (I.coordOf k)
      (I.twistOf i) (I.twistOf k) hbi hbk
    refine ⟨?_, fun j0 hj0 => ?_⟩
    · simp only
      rw [hT]
      exact key.1
    · simp only
      rw [hT]
      have hV := hI.qtmt.2.2
      obtain ⟨σ, hσ⟩ := hV.perms _ (List.getElem_mem hj0)
      obtain ⟨x, hx⟩ := hπs ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj0) hσ⟩
      have hj0r : j0 < I.qtmt.reps.length := by rw [hV.reps_len]; exact hj0
      have hrep : ∀ l < I.qtmt.dims.length, ρ l (π x) =
          decMat (decFp I.qtmt.field.p) (I.qtmt.d l) (I.qtmt.d l)
            ((I.qtmt.reps.getD j0 []).getD l []) := by
        intro l hl
        rw [hx]
        refine (hρ l hl j0 hj0 σ hσ).trans ?_
        rw [List.getD_eq_getElem (I.qtmt.reps.map _) 1 (by simpa using hj0r), List.getElem_map,
          List.getD_eq_getElem I.qtmt.reps [] hj0r]
      rw [← hrep i hi, ← hrep k hk]
      refine key.2 _ _ (x j).1 ((Group.isUnit (π x)).map (ρ i)) (fun v => ?_) (fun w => ?_)
      · rw [hreli x v, hδi]
        rfl
      · rw [hrelk x w, hδk]
        rfl

end Spec

end GroupIso.Deg2.Cl2
