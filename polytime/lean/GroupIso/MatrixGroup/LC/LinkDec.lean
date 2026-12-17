import GroupIso.MatrixGroup.LC.LinkAlg

/-!
# `thm:large-component`, item 4: decoding lemmas for the link algorithm

`thm:large-component`. The list functions of `LinkAlg.lean` against Mathlib:

* `vecSpan_lSpan`: `lSpan` spans `L_s`.
* `blockMat_spec`: `blockMat` is the matrix on the first copy (modulo `L_s`).
* `natMat_spec`: `natMat` is the natural matrix `g` with `g ξ = ξ X`.
* `dec_sigmaE`, `lift_dec`, `decMat_sigmaM`: `sigmaE` is the field homomorphism `θ ↦ θ'`.
* `sysL_eq_zero_iff`: the kernel of `sysL` is the space of intertwiners on the generators.
* `decMat_vecToMat`, `dec_eq_zero_of_isZeroE`, `isZeroE_rd`, `mem_cands`.

All proved.
-/

namespace GroupIso.MatrixGroup.LCLink

open Matrix GroupIso.MatrixGroup.LC GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg
open GroupIso.MTC.Alg (rd addE scaleE mulE dotE entry colL)

variable {p : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v

/-! ### The block matrices -/

theorem vecSpan_lSpan (p d : ℕ) (o : FlagOut) (s : ℕ) :
    vecSpan p d (lSpan o s) = FlagOut.L p d o s := by
  unfold lSpan FlagOut.L FlagOut.flag
  split_ifs with h1 h2 h2
  · simp [vecSpan, spanVecs]
  · exact absurd (beq_iff_eq.1 h1) h2
  · exact absurd (beq_iff_eq.2 h2) h1
  · rfl

theorem vecSpan_append (p d : ℕ) (l l' : List FVec) :
    vecSpan p d (l ++ l') = vecSpan p d l ⊔ vecSpan p d l' := by
  unfold vecSpan spanVecs
  rw [← Submodule.span_union]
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

/-- **The matrix on the first copy**: `M c₀[k] - Σ_l X_{lk} c₀[l] ∈ span L` for `X = blockMat`,
when `M c₀[k] ∈ span c₀ + span L`. -/
theorem blockMat_spec [Fact p.Prime] {d : ℕ} {c0 Lsp : List FVec} {M : FMat}
    (hex : ∀ k : Fin c0.length, decMat (decFp p) d d M *ᵥ (V[d] (c0.getD k [])) ∈
      vecSpan p d c0 ⊔ vecSpan p d Lsp)
    (k : Fin c0.length) :
    decMat (decFp p) d d M *ᵥ (V[d] (c0.getD k [])) -
      ∑ l : Fin c0.length, decMat (decFp p) c0.length c0.length (blockMat p d c0 Lsp M) l k •
        (V[d] (c0.getD l [])) ∈ vecSpan p d Lsp := by
  set b := mulVecF p d M (c0.getD k []) with hb
  have hbV : (V[d] b) = decMat (decFp p) d d M *ᵥ (V[d] (c0.getD k [])) := mulVecF_dec d M _
  -- the system has a solution
  obtain ⟨z, hz⟩ : ∃ z, FpLA.solve p d (c0 ++ Lsp).length (colsMatR d (c0 ++ Lsp)) b = some z := by
    cases h : FpLA.solve p d (c0 ++ Lsp).length (colsMatR d (c0 ++ Lsp)) b with
    | none =>
      exfalso
      apply (FpLA.solve_eq_none_iff _ _ _ _).1 h
      have hmem : (V[d] b) ∈ vecSpan p d (c0 ++ Lsp) := by
        rw [vecSpan_append, hbV]; exact hex k
      rw [← SetLike.mem_coe, ← range_basisMap] at hmem
      obtain ⟨y, hy⟩ := hmem
      exact ⟨y, by rw [← basisMap_eq, hy]⟩
    | some z => exact ⟨z, rfl⟩
  have hsol := (FpLA.solve_some hz).1
  rw [decMat_colsMatR, hbV] at hsol
  -- the entries of the block matrix
  have hent : ∀ l : Fin c0.length,
      decMat (decFp p) c0.length c0.length (blockMat p d c0 Lsp M) l k = decFp p (z.getD l []) := by
    intro l
    simp only [decMat, blockMat]
    rw [FqLA.getD_map_range _ _ _ l.2, FqLA.getD_map_range _ _ _ k.2, blockCol, hz,
      Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt l.2,
      ← List.getD_eq_getElem?_getD]
  -- split the solution at the first copy
  have hlen : (c0 ++ Lsp).length = c0.length + Lsp.length := List.length_append
  have hsplit : ∑ t : Fin (c0 ++ Lsp).length, (V[(c0 ++ Lsp).length] z) t •
        (V[d] (c0 ++ Lsp)[t]) =
      ∑ l : Fin c0.length, decFp p (z.getD l []) • (V[d] (c0.getD l [])) +
        ∑ t ∈ Finset.Ico c0.length (c0 ++ Lsp).length,
          decFp p (z.getD t []) • (V[d] ((c0 ++ Lsp).getD t [])) := by
    have e1 : ∑ t : Fin (c0 ++ Lsp).length, (V[(c0 ++ Lsp).length] z) t •
          (V[d] (c0 ++ Lsp)[t]) =
        ∑ t ∈ Finset.range (c0 ++ Lsp).length,
          decFp p (z.getD t []) • (V[d] ((c0 ++ Lsp).getD t [])) := by
      rw [← Fin.sum_univ_eq_sum_range (fun t => decFp p (z.getD t []) •
        (V[d] ((c0 ++ Lsp).getD t [])))]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [List.getD_eq_getElem _ _ t.2]
      rfl
    rw [e1, ← Finset.sum_range_add_sum_Ico _ (by rw [hlen]; omega : c0.length ≤ (c0 ++ Lsp).length),
      ← Fin.sum_univ_eq_sum_range (fun t => decFp p (z.getD t []) •
        (V[d] ((c0 ++ Lsp).getD t [])))]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [List.getD_append _ _ _ _ l.2]
  rw [hsplit] at hsol
  have hL : ∑ t ∈ Finset.Ico c0.length (c0 ++ Lsp).length,
      decFp p (z.getD t []) • (V[d] ((c0 ++ Lsp).getD t [])) ∈ vecSpan p d Lsp := by
    refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 ht
    rw [List.getD_append_right _ _ _ _ h1, List.getD_eq_getElem _ _ (by rw [hlen] at h2; omega)]
    exact mem_vecSpan_of_mem (List.getElem_mem _)
  simp_rw [hent]
  rw [← hsol, add_sub_cancel_left]
  exact hL

/-! ### Natural matrices -/

section Natural

variable {poly : List ℕ}

/-- A coefficient list of length at most one decodes to the image of its `F_p` value. -/
theorem dec_of_length_le_one (e : FElt) (he : e.length ≤ 1) :
    (coordField p poly).dec e = algebraMap (ZMod p) (coordField p poly).K (decFp p e) := by
  match e, he with
  | [], _ => simp [FieldPres.dec, decFp]
  | [c], _ => simp [FieldPres.dec, decFp]

theorem decMat_xiMul (hF : (coordField p poly).Valid) (a N : ℕ) (ξ X : FMat) :
    decMat (coordField p poly).dec a N (xiMul (coordField p poly) a N ξ X) =
      decMat (coordField p poly).dec a N ξ * decMat (coordField p poly).dec N N X := by
  ext r k
  rw [decMat, xiMul, MTC.Alg.getD_getD_map_range _ _ _ _ r.2 k.2, MTC.Alg.dec_dotE hF,
    Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [decVec, decMat, colL, entry, FqLA.getD_map_range _ _ _ j.2]

theorem decMat_transposeL (a N : ℕ) (ξ : FMat) :
    decMat (coordField p poly).dec N a (transposeL a N ξ) =
      (decMat (coordField p poly).dec a N ξ)ᵀ := by
  ext l r
  simp only [decMat, transposeL, entry, Matrix.transpose_apply,
    MTC.Alg.getD_getD_map_range _ _ _ _ l.2 r.2]

/-- **The natural matrix**: if `g` represents `X` in the natural coordinates `y ↦ ξ y` (which are
onto), then `natMat` computes `g`. -/
theorem natMat_spec (hF : (coordField p poly).Valid) {a N : ℕ} {ξ X : FMat}
    (hX : ∀ i j, ((X.getD i []).getD j []).length ≤ 1)
    (hsurj : Function.Surjective (coordMap (p := p) poly a N ξ))
    {g : Matrix (Fin a) (Fin a) (coordField p poly).K}
    (hg : ∀ y, coordMap poly a N ξ (decMat (decFp p) N N X *ᵥ y) = g *ᵥ coordMap poly a N ξ y) :
    decMat (coordField p poly).dec a a (natMat (coordField p poly) a N ξ X) = g := by
  have hX' : decMat (coordField p poly).dec N N X =
      (decMat (decFp p) N N X).map (algebraMap (ZMod p) (coordField p poly).K) := by
    ext i j
    simp only [decMat, Matrix.map_apply]
    exact dec_of_length_le_one _ (hX i j)
  -- `Ξ X' = g Ξ`
  have hmat : decMat (coordField p poly).dec a N ξ * decMat (coordField p poly).dec N N X =
      g * decMat (coordField p poly).dec a N ξ := by
    ext r l
    have h := congrFun (hg (Pi.single l 1)) r
    simp only [coordMap] at h
    have h1 : (fun k => algebraMap (ZMod p) (coordField p poly).K
        ((decMat (decFp p) N N X *ᵥ Pi.single l 1) k)) =
        decMat (coordField p poly).dec N N X *ᵥ Pi.single l 1 := by
      rw [hX', Matrix.mulVec_single_one, Matrix.mulVec_single_one]
      rfl
    have h2 : (fun k => algebraMap (ZMod p) (coordField p poly).K
        ((Pi.single l (1 : ZMod p) : Fin N → ZMod p) k)) = Pi.single l 1 := by
      funext k
      by_cases hk : k = l
      · subst hk; simp
      · simp [hk]
    rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at h
    exact h
  have hxi := decMat_xiMul hF a N ξ X
  -- each row is solved
  have hrow : ∀ r : Fin a, ∃ v, FqLA.solve (coordField p poly) N a (transposeL a N ξ)
      ((xiMul (coordField p poly) a N ξ X).getD r []) = some v := by
    intro r
    cases h : FqLA.solve (coordField p poly) N a (transposeL a N ξ)
        ((xiMul (coordField p poly) a N ξ X).getD r []) with
    | none =>
      exfalso
      refine (FqLA.solve_eq_none_iff hF _ _ _ _).1 h ⟨fun r' => g r r', ?_⟩
      funext l
      rw [decMat_transposeL]
      have := congrFun (congrFun hmat r) l
      rw [← hxi] at this
      simp only [decVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [show (decMat (coordField p poly).dec a N (xiMul (coordField p poly) a N ξ X)) r l =
        (coordField p poly).dec (((xiMul (coordField p poly) a N ξ X).getD r []).getD l [])
        from rfl] at this
      rw [this, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r' _ => mul_comm _ _
    | some v => exact ⟨v, rfl⟩
  choose v hv using hrow
  have hGrow : ∀ r r', decMat (coordField p poly).dec a a (natMat (coordField p poly) a N ξ X) r r' =
      decVec (coordField p poly).dec a (v r) r' := by
    intro r r'
    simp only [decMat, natMat, FqLA.getD_map_range _ _ _ r.2, hv r, Option.getD_some, decVec]
  have hGmat : decMat (coordField p poly).dec a a (natMat (coordField p poly) a N ξ X) *
      decMat (coordField p poly).dec a N ξ =
      decMat (coordField p poly).dec a N ξ * decMat (coordField p poly).dec N N X := by
    ext r l
    have h := congrFun (FqLA.solve_some hF (hv r)).1 l
    rw [decMat_transposeL] at h
    simp only [decVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h
    rw [Matrix.mul_apply, ← hxi]
    show _ = (coordField p poly).dec (((xiMul (coordField p poly) a N ξ X).getD r []).getD l [])
    rw [← h]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [hGrow, mul_comm]
    rfl
  refine mat_eq_of_mulVec_surj hsurj fun y => ?_
  simp only [coordMap]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGmat, hmat]

end Natural


/-! ### The field homomorphism -/

section Field

variable {F : FieldPres}

theorem toPoly_cons (q c : ℕ) (e : List ℕ) :
    FieldPres.toPoly ⟨q, c :: e⟩ =
      Polynomial.C (c : ZMod q) + Polynomial.X * FieldPres.toPoly ⟨q, e⟩ := by
  simp only [FieldPres.toPoly, List.length_cons]
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, pow_succ']
  ring

theorem toPoly_nil (q : ℕ) : FieldPres.toPoly ⟨q, []⟩ = 0 := by
  simp [FieldPres.toPoly]

theorem dec_single (c : ℕ) : F.dec [c] = algebraMap (ZMod F.p) F.K (c : ZMod F.p) := by
  rw [FqLA.dec_cons, FqLA.dec_nil, mul_zero, add_zero, map_natCast]

/-- `sigmaE` evaluates the polynomial `Σ e_t X^t` at `θ'`. -/
theorem dec_sigmaE (hF : F.Valid) (θ' e : FElt) :
    F.dec (sigmaE F θ' e) =
      (FieldPres.toPoly ⟨F.p, e⟩).eval₂ (algebraMap (ZMod F.p) F.K) (F.dec θ') := by
  induction e with
  | nil => simp [sigmaE, MTC.Alg.dec_rd_nil hF, toPoly_nil]
  | cons c e ih =>
    have h : sigmaE F θ' (c :: e) = rd F (addE (mulE F θ' (sigmaE F θ' e)) [c]) := by
      simp [sigmaE, List.reverse_cons, List.foldl_append]
    rw [h, MTC.Alg.dec_rd hF, MTC.Alg.dec_addE, MTC.Alg.dec_mulE hF, ih, toPoly_cons,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
      dec_single]
    ring

/-- Decoding evaluates the polynomial `Σ e_t X^t` at the root. -/
theorem dec_eq_eval₂ (e : FElt) :
    F.dec e = (FieldPres.toPoly ⟨F.p, e⟩).eval₂ (algebraMap (ZMod F.p) F.K)
      (AdjoinRoot.root F.toPoly) := by
  induction e with
  | nil => simp [toPoly_nil]
  | cons c e ih =>
    rw [FqLA.dec_cons, ih, toPoly_cons, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, map_natCast]

end Field

section Lift

variable {p : ℕ} {poly poly' : List ℕ} {θ' : FElt}

/-- **The field homomorphism `θ ↦ θ'` on encoded elements** is `sigmaE`. -/
theorem lift_dec (hF' : (coordField p poly').Valid)
    (hroot : (coordField p poly).toPoly.eval₂ (algebraMap (ZMod p) (coordField p poly').K)
      ((coordField p poly').dec θ') = 0) (e : FElt) :
    AdjoinRoot.lift (algebraMap (ZMod p) (coordField p poly').K) ((coordField p poly').dec θ') hroot
        ((coordField p poly).dec e) =
      (coordField p poly').dec (sigmaE (coordField p poly') θ' e) := by
  rw [dec_eq_eval₂ (F := coordField p poly) e, Polynomial.hom_eval₂, dec_sigmaE hF',
    AdjoinRoot.lift_root]
  congr 1
  exact RingHom.ext_zmod _ _

theorem decMat_sigmaM (hF' : (coordField p poly').Valid)
    (hroot : (coordField p poly).toPoly.eval₂ (algebraMap (ZMod p) (coordField p poly').K)
      ((coordField p poly').dec θ') = 0) (a : ℕ) (G : FMat) :
    decMat (coordField p poly').dec a a (sigmaM (coordField p poly') θ' a G) =
      (decMat (coordField p poly).dec a a G).map (AdjoinRoot.lift (algebraMap (ZMod p)
        (coordField p poly').K) ((coordField p poly').dec θ') hroot) := by
  ext i j
  simp only [decMat, sigmaM, MTC.Alg.getD_getD_map_range _ _ _ _ i.2 j.2, Matrix.map_apply]
  rw [lift_dec hF' hroot]
  rfl

end Lift

/-! ### The linear system -/

section System

variable {F : FieldPres}

theorem dec_subE (hF : F.Valid) (x y : FElt) : F.dec (subE F x y) = F.dec x - F.dec y := by
  rw [subE, MTC.Alg.dec_rd hF, MTC.Alg.dec_addE, MTC.Alg.dec_scaleE]
  have h1 : ((F.p - 1 : ℕ) : F.K) + 1 = 0 := by
    rw [← Nat.cast_one (R := F.K), ← Nat.cast_add, Nat.sub_add_cancel hF.prime.one_lt.le]
    exact FqLA.natCast_p
  rw [eq_neg_of_add_eq_zero_left h1]
  ring

theorem decMat_vecToMat {K : Type*} [Zero K] (dec : FElt → K) (a' a : ℕ) (t : FVec) :
    decMat dec a' a (vecToMat a' a t) = unvecR (decVec dec (a' * a) t) := by
  ext u v
  simp only [decMat, vecToMat, unvecR, decVec]
  rw [FqLA.getD_map_range _ _ _ u.2, FqLA.getD_map_range _ _ _ v.2, finProdFinEquiv_apply_val,
    add_comm, mul_comm]

/-- **The equations of `sysL`**: the row `(j, u, v)` of `sysL t` is the entry `(u, v)` of
`G'_j T - T H_j` (natural) or `G'_j T H_jᵀ - T` (dual), `T = unvec t`. -/
theorem sysL_mulVec (hF : F.Valid) (a a' : ℕ) (dual : Bool) (Hs G's : List FMat)
    (t : Fin (a' * a) → F.K) (j : Fin G's.length) (u : Fin a') (v : Fin a) :
    (decMat F.dec (G's.length * (a' * a)) (a' * a) (sysL F a a' dual Hs G's) *ᵥ t)
        (finProdFinEquiv (j, finProdFinEquiv (u, v))) =
      (if dual then decMat F.dec a' a' (G's.getD j []) * unvecR t *
          (decMat F.dec a a (Hs.getD j []))ᵀ - unvecR t
        else decMat F.dec a' a' (G's.getD j []) * unvecR t -
          unvecR t * decMat F.dec a a (Hs.getD j [])) u v := by
  have ha : 0 < a := Nat.zero_lt_of_lt v.2
  have hm : 0 < a' * a := Nat.mul_pos (Nat.zero_lt_of_lt u.2) ha
  set r := finProdFinEquiv (u, v) with hr
  have hrv : (r : ℕ) = v + a * u := finProdFinEquiv_apply_val _
  have hiv : ((finProdFinEquiv (j, r) : Fin (G's.length * (a' * a))) : ℕ) = r + a' * a * j :=
    finProdFinEquiv_apply_val _
  have hi1 : ((finProdFinEquiv (j, r) : Fin (G's.length * (a' * a))) : ℕ) / (a' * a) = j := by
    rw [hiv, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt r.2, zero_add]
  have hi2 : ((finProdFinEquiv (j, r) : Fin (G's.length * (a' * a))) : ℕ) % (a' * a) = r := by
    rw [hiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
  have hr1 : (r : ℕ) / a = u := by
    rw [hrv, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt v.2, zero_add]
  have hr2 : (r : ℕ) % a = v := by rw [hrv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2]
  -- the coefficients
  have hcoef : ∀ (w : Fin a') (z : Fin a),
      decMat F.dec (G's.length * (a' * a)) (a' * a) (sysL F a a' dual Hs G's)
          (finProdFinEquiv (j, r)) (finProdFinEquiv (w, z)) =
        if dual then decMat F.dec a' a' (G's.getD j []) u w * decMat F.dec a a (Hs.getD j []) v z -
            (if w = u ∧ z = v then 1 else 0)
        else (if z = v then decMat F.dec a' a' (G's.getD j []) u w else 0) -
            (if w = u then decMat F.dec a a (Hs.getD j []) z v else 0) := by
    intro w z
    have hc : ((finProdFinEquiv (w, z) : Fin (a' * a)) : ℕ) = z + a * w :=
      finProdFinEquiv_apply_val _
    have hc1 : ((finProdFinEquiv (w, z) : Fin (a' * a)) : ℕ) / a = w := by
      rw [hc, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt z.2, zero_add]
    have hc2 : ((finProdFinEquiv (w, z) : Fin (a' * a)) : ℕ) % a = z := by
      rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.2]
    simp only [decMat, sysL]
    rw [MTC.Alg.getD_getD_map_range _ _ _ _ (finProdFinEquiv (j, r)).2
      (finProdFinEquiv (w, z)).2, hi1, hi2, sysCoef, hc1, hc2, hr1, hr2]
    cases dual
    · simp only [Bool.false_eq_true, ↓reduceIte, dec_subE hF]
      congr 1
      · by_cases hz : z = v
        · simp [hz, entry]
        · have : ((z : ℕ) == (v : ℕ)) = false := by
            simp [Fin.val_inj, hz]
          simp [this, hz]
      · by_cases hw : w = u
        · simp [hw, entry]
        · have : ((w : ℕ) == (u : ℕ)) = false := by
            simp [Fin.val_inj, hw]
          simp [this, hw]
    · simp only [↓reduceIte, dec_subE hF, MTC.Alg.dec_mulE hF]
      congr 1
      by_cases hwz : w = u ∧ z = v
      · obtain ⟨rfl, rfl⟩ := hwz
        simp [MTC.Alg.dec_one]
      · have : ((w : ℕ) == (u : ℕ) && (z : ℕ) == (v : ℕ)) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Fin.val_inj]
          tauto
        simp [this, hwz]
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [hcoef]
  cases dual
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.sub_apply, Matrix.mul_apply, unvecR,
      sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    congr 1
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq']
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  · simp only [↓reduceIte, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, unvecR,
      sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    · rw [Fintype.sum_eq_single u (fun w hw => by simp [hw]), Fintype.sum_eq_single v
        (fun z hz => by simp [hz])]
      simp

/-- **The kernel of `sysL`** is the space of intertwiners on the listed generators. -/
theorem sysL_eq_zero_iff (hF : F.Valid) (a a' : ℕ) (dual : Bool) (Hs G's : List FMat)
    (t : Fin (a' * a) → F.K) :
    decMat F.dec (G's.length * (a' * a)) (a' * a) (sysL F a a' dual Hs G's) *ᵥ t = 0 ↔
      ∀ j : Fin G's.length,
        if dual then decMat F.dec a' a' (G's.getD j []) * unvecR t *
            (decMat F.dec a a (Hs.getD j []))ᵀ = unvecR t
        else decMat F.dec a' a' (G's.getD j []) * unvecR t =
            unvecR t * decMat F.dec a a (Hs.getD j []) := by
  constructor
  · intro h j
    have : ∀ u v, (if dual then decMat F.dec a' a' (G's.getD j []) * unvecR t *
          (decMat F.dec a a (Hs.getD j []))ᵀ - unvecR t
        else decMat F.dec a' a' (G's.getD j []) * unvecR t -
          unvecR t * decMat F.dec a a (Hs.getD j [])) u v = 0 := fun u v => by
      rw [← sysL_mulVec hF, h]; rfl
    cases dual
    · exact sub_eq_zero.1 (Matrix.ext this)
    · exact sub_eq_zero.1 (Matrix.ext this)
  · intro h
    funext i
    obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective r
    rw [sysL_mulVec hF]
    have hj := h j
    cases dual
    · simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢
      rw [hj, sub_self]; rfl
    · simp only [↓reduceIte] at hj ⊢
      rw [hj, sub_self]; rfl

/-- `sysL_eq_zero_iff` with the number of generators given separately. -/
theorem sysL_eq_zero_iff' (hF : F.Valid) (a a' : ℕ) (dual : Bool) (Hs G's : List FMat) {n : ℕ}
    (hn : G's.length = n) (t : Fin (a' * a) → F.K) :
    decMat F.dec (n * (a' * a)) (a' * a) (sysL F a a' dual Hs G's) *ᵥ t = 0 ↔
      ∀ j : Fin n,
        if dual then decMat F.dec a' a' (G's.getD j []) * unvecR t *
            (decMat F.dec a a (Hs.getD j []))ᵀ = unvecR t
        else decMat F.dec a' a' (G's.getD j []) * unvecR t =
            unvecR t * decMat F.dec a a (Hs.getD j []) := by
  subst hn
  exact sysL_eq_zero_iff hF a a' dual Hs G's t

end System

/-! ### Tests and candidates -/

section Tests

variable {F : FieldPres}

theorem dec_eq_zero_of_isZeroE {e : FElt} (h : isZeroE e = true) : F.dec e = 0 := by
  rw [FqLA.dec_eq_sum_range e le_rfl]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : k < e.length := Finset.mem_range.1 hk
  have h0 : e.getD k 0 = 0 := by
    unfold isZeroE at h
    rw [List.all_eq_true] at h
    rw [List.getD_eq_getElem _ _ hk']
    exact beq_iff_eq.1 (h _ (List.getElem_mem hk'))
  rw [h0, Nat.cast_zero, zero_mul]

theorem isZeroE_rd (hF : F.Valid) {x : FElt} (h : F.dec x = 0) : isZeroE (rd F x) = true := by
  rw [MTC.Alg.rd_eq_red hF]
  unfold isZeroE
  rw [List.all_eq_true]
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc
  have hco := FqLA.coord_dec hF x
  rw [h, map_zero] at hco
  have hk' : k < F.deg := by simpa using hk
  have := congrFun hco ⟨k, hk'⟩
  rw [Pi.zero_apply, List.getD_eq_getElem _ _ hk] at this
  have hlt := FqLA.lt_of_mem_red hF (List.getElem_mem hk)
  have hdvd := (ZMod.natCast_eq_zero_iff _ _).1 this.symm
  exact beq_iff_eq.2 (Nat.eq_zero_of_dvd_of_lt hdvd hlt)

/-- The encoding of a field element in the power basis. -/
noncomputable def encK (hF : F.Valid) (k : F.K) : FElt := List.ofFn fun i => (FqLA.coord hF k i).val

theorem dec_encK (hF : F.Valid) (k : F.K) : F.dec (encK hF k) = k := by
  have : NeZero F.p := ⟨hF.prime.ne_zero⟩
  have hlen : (encK hF k).length = F.deg := by simp [encK]
  have h := (FqLA.powBasis hF).sum_equivFun k
  conv_rhs => rw [← h]
  unfold FieldPres.dec
  rw [← Fin.sum_congr' _ hlen.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ((encK hF k)[(Fin.cast hlen.symm i : ℕ)] : ZMod F.p) =
      (FqLA.powBasis hF).equivFun k i := by
    simp [encK, FqLA.coord]
    rfl
  rw [FqLA.powBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq, ← h1]
  rfl

theorem mem_cands (hF : F.Valid) {budget : ℕ} (hb : F.p ^ F.deg ≤ budget) (k : F.K) :
    encK hF k ∈ cands F.p F.deg budget := by
  have : Fact F.p.Prime := ⟨hF.prime⟩
  have : NeZero F.p := ⟨hF.prime.ne_zero⟩
  refine List.mem_map.2 ⟨List.ofFn fun i => [(FqLA.coord hF k i).val], ?_, ?_⟩
  · refine (mem_allVecs_iff hb _).2 ⟨by simp, fun e he => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    exact ⟨_, ZMod.val_lt _, rfl⟩
  · simp [encK, List.map_ofFn, Function.comp_def]

end Tests

end GroupIso.MatrixGroup.LCLink
