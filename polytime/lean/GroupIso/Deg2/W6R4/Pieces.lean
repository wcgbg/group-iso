import GroupIso.Deg2.W6R4.Labels
import GroupIso.Deg2.W6R4.BlockMV

/-!
# Step L2: the pieces of the factor modules

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`: on an active factor the classical
product acts block-diagonally by natural and dual modules). In the setting of
`Deg2/W6R4/Setup.lean`, for an active factor module `U_i`: the columns of `E_i⁻¹` (`EinvOf i`)
are the images under the column matrices of the natural modules `X_k ⊆ U_i` of the bases of the
argument spaces of their labels (`Pm_col`); they form a basis of `U_i` (`Pm_isUnit`); and in this
basis every `h ∈ H` acts block-diagonally, by `N_{lbk k}(h)` on the piece of `X_k`
(`Pm_blockDiag`). Not a numbered environment; all proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg GroupIso.MatrixGroup
  GroupIso.MatrixGroup.Alg GroupIso.W4Bridge GroupIso.W5R4 Matrix

/-! ### Lists -/

theorem flatMap_getD_offs {α : Type*} (f : ℕ → List α) (d : α) :
    ∀ (l : List ℕ) {t : ℕ} (_ht : t < l.length) {m : ℕ} (_hm : m < (f (l.getD t 0)).length),
      (l.flatMap f).getD (offs (l.map fun k => (f k).length) t + m) d = (f (l.getD t 0)).getD m d
  | [], t, ht, _, _ => absurd ht (by simp)
  | k :: l, 0, _, m, hm => by
    simp only [List.getD_cons_zero] at hm
    simp only [List.flatMap_cons, List.map_cons, offs_zero, zero_add, List.getD_cons_zero]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hm,
      List.getD_eq_getElem _ _ hm]
  | k :: l, t + 1, ht, m, hm => by
    simp only [List.getD_cons_succ] at hm
    simp only [List.flatMap_cons, List.map_cons, offs_cons_succ, List.getD_cons_succ]
    have ih := flatMap_getD_offs f d l (t := t) (by simpa using ht) hm
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, ih]

section Fp

variable {p : ℕ} [Fact p.Prime]

/-- `mulVecF` with the column matrix of a basis. -/
theorem mulVecF_colsMatR {n : ℕ} (b : List FVec) (hb : b.length ≤ n) (v : FVec) :
    decVec (decFp p) n (mulVecF p n (colsMatR n b) v) =
      colM p n b *ᵥ decVec (decFp p) b.length v := by
  funext i
  simp only [decVec, mulVecF]
  rw [FqLA.getD_map_range _ _ _ i.2]
  simp only [decFp, List.headD_cons]
  rw [dotRow_cast]
  simp only [Matrix.mulVec, dotProduct, colM, decMat, decFp, decVec]
  have h0 : ∀ j : ℕ, b.length ≤ j →
      ((((colsMatR n b).getD i []).getD j []).headD 0 : ZMod p) = 0 := by
    intro j hj
    rw [colsMatR, FqLA.getD_map_range _ _ _ i.2, List.getD_eq_default _ _ (by simpa using hj)]
    simp
  simp only [velt]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
      ((((colsMatR n b).getD i []).getD j []).headD 0 : ZMod p) * (((v.getD j []).headD 0 : ℕ) : ZMod p)),
    Fin.sum_univ_eq_sum_range (fun j =>
      ((((colsMatR n b).getD i []).getD j []).headD 0 : ZMod p) * (((v.getD j []).headD 0 : ℕ) : ZMod p))]
  symm
  refine Finset.sum_subset (f := fun j => ((((colsMatR n b).getD i []).getD j []).headD 0 : ZMod p) *
    (((v.getD j []).headD 0 : ℕ) : ZMod p)) (Finset.range_mono hb) fun j _ hj => ?_
  rw [h0 j (by simpa using hj), zero_mul]

end Fp

/-! ### The pieces in the setting -/

namespace Setup

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt} {ordA : PermGrp → ℕ}
  (s : Setup memb ordA R φ)
include s

omit s in
theorem mem_modBlks {i k : ℕ} : k ∈ modBlks (xOf memb φ) i ↔
    k < nbk (xOf memb φ) ∧ (blk (xOf memb φ) k).1 = i := by
  unfold modBlks; simp

omit s in
theorem active_iff {i : ℕ} : i ∈ actIdx (xOf memb φ) ↔ i < nmod φ ∧ kindOf φ i = 0 :=
  mem_actIdx

/-- The dimensions of the natural modules of an active factor add up to its dimension. -/
theorem sum_ndk_modBlks {i : ℕ} (hi : i ∈ actIdx (xOf memb φ)) :
    ((modBlks (xOf memb φ) i).map (ndk (xOf memb φ))).sum = φ.1.d i := by
  have := s.prime
  have h := sum_ndK_blkIdxOf s.hmemb s.hf s.hf.valid.perms (le_H φ) (coreSub_gens s.hcg) s.hρ hi
  rw [← h]
  show _ = ((modBlks (xOf memb φ) i).map (ndK memb φ φ.1.gens)).sum
  congr 1
  refine List.map_congr_left fun k hk => ?_
  exact ndK_eq ((mem_modBlks).1 hk).1

omit s in
theorem pszs_eq (i : ℕ) :
    pszs ordA (xOf memb φ) i = (modBlks (xOf memb φ) i).map fun k => (pieceVecs ordA (xOf memb φ) k).length := by
  unfold pszs pieceVecs; simp

/-- **The pieces fill the factor module.** -/
theorem sum_pszs {i : ℕ} (hi : i ∈ actIdx (xOf memb φ)) :
    (pszs ordA (xOf memb φ) i).sum = φ.1.d i := by
  rw [← s.sum_ndk_modBlks hi]
  unfold pszs
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk' := ((mem_modBlks).1 hk).1
  exact s.ndk_lbk (s.bd (by omega)) hk'

theorem ndk_le {i k : ℕ} (hi : i ∈ actIdx (xOf memb φ)) (hk : k ∈ modBlks (xOf memb φ) i) :
    ndk (xOf memb φ) k ≤ φ.1.d i := by
  rw [← s.sum_ndk_modBlks hi]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨k, hk, rfl⟩)

/-- The decoded matrix `E_i⁻¹`. -/
noncomputable abbrev Pm (i : ℕ) : Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p) :=
  decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (EinvOf ordA (xOf memb φ) i)

/-- The column matrix of the basis of `X_k`, in `U_i`. -/
noncomputable abbrev colI (i k : ℕ) : Matrix (Fin (φ.1.d i)) (Fin (ndk (xOf memb φ) k)) (ZMod R.p) :=
  colM R.p (φ.1.d i) (blk (xOf memb φ) k).2

/-- The columns of the piece of `X_k` in `U_i`: the column matrix of `X_k` times `yOf k`. -/
noncomputable abbrev Ck (i k : ℕ) :
    Matrix (Fin (φ.1.d i)) (Fin (ndk (xOf memb φ) (lbk ordA (xOf memb φ) k))) (ZMod R.p) :=
  colI (memb := memb) (R := R) (φ := φ) i k * Ymat (memb := memb) (R := R) (φ := φ) (ordA := ordA) k

/-- The basis vectors of the piece of `X_k`. -/
theorem pieceVec_dec {i k : ℕ} (hi : i ∈ actIdx (xOf memb φ)) (hkm : k ∈ modBlks (xOf memb φ) i) {m : ℕ}
    (hm : m < ndk (xOf memb φ) (lbk ordA (xOf memb φ) k)) :
    decVec (decFp R.p) (φ.1.d i) ((pieceVecs ordA (xOf memb φ) k).getD m []) =
      Ck (memb := memb) (R := R) (φ := φ) (ordA := ordA) i k *ᵥ Pi.single ⟨m, hm⟩ 1 := by
  have := s.prime
  obtain ⟨-, hbi⟩ := (mem_modBlks).1 hkm
  unfold pieceVecs
  rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map, List.getElem_range]
  rw [hbi, s.x1, dmod_eq, mulVecF_colsMatR _ (s.ndk_le hi hkm)]
  change colM R.p (φ.1.d i) (blk (xOf memb φ) k).2 *ᵥ decVec (decFp R.p) (ndk (xOf memb φ) k)
    (colOfR (ndk (xOf memb φ) k) (yOf ordA (xOf memb φ) k)
      ((⟨m, hm⟩ : Fin (ndk (xOf memb φ) (lbk ordA (xOf memb φ) k))) : ℕ)) = _
  rw [colOfR_dec, Ck, ← Matrix.mulVec_mulVec]
  rfl

/-- **The columns of `E_i⁻¹`.** -/
theorem Pm_col {i : ℕ} (hi : i ∈ actIdx (xOf memb φ)) {t : ℕ}
    (ht : t < (modBlks (xOf memb φ) i).length) {m : ℕ}
    (hm : m < ndk (xOf memb φ) (lbk ordA (xOf memb φ) ((modBlks (xOf memb φ) i).getD t 0)))
    (r : Fin (φ.1.d i)) (hc : offs (pszs ordA (xOf memb φ) i) t + m < φ.1.d i) :
    Pm (memb := memb) (R := R) (φ := φ) (ordA := ordA) i r ⟨_, hc⟩ =
      (Ck (memb := memb) (R := R) (φ := φ) (ordA := ordA) i ((modBlks (xOf memb φ) i).getD t 0) *ᵥ
        Pi.single ⟨m, hm⟩ 1) r := by
  have := s.prime
  have hkm : (modBlks (xOf memb φ) i).getD t 0 ∈ modBlks (xOf memb φ) i := by
    rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
  have hlen : (pieceVecs ordA (xOf memb φ) ((modBlks (xOf memb φ) i).getD t 0)).length =
      ndk (xOf memb φ) (lbk ordA (xOf memb φ) ((modBlks (xOf memb φ) i).getD t 0)) := by
    unfold pieceVecs; rw [List.length_map, List.length_range]
  rw [← s.pieceVec_dec hi hkm hm]
  unfold Pm EinvOf
  have e := flatMap_getD_offs (pieceVecs ordA (xOf memb φ)) [] (modBlks (xOf memb φ) i) ht (m := m)
    (by rw [hlen]; exact hm)
  rw [← pszs_eq i] at e
  rw [dmod_eq, W3Coords.decMat_colsMatR_apply,
    show ((⟨_, hc⟩ : Fin (φ.1.d i)) : ℕ) = offs (pszs ordA (xOf memb φ) i) t + m from rfl, e]

/-- The columns of `E_i⁻¹`, as vectors. -/
theorem Pm_col_vec {i : ℕ} (hi : i ∈ actIdx (xOf memb φ)) {t : ℕ}
    (ht : t < (modBlks (xOf memb φ) i).length) {m : ℕ}
    (hm : m < ndk (xOf memb φ) (lbk ordA (xOf memb φ) ((modBlks (xOf memb φ) i).getD t 0))) :
    Pm (memb := memb) (R := R) (φ := φ) (ordA := ordA) i *ᵥ
        Pi.single ⟨offs (pszs ordA (xOf memb φ) i) t + m, by
          rw [← s.sum_pszs hi]
          refine offs_add_lt (by rw [pszs, List.length_map]; exact ht) ?_
          rw [pszs, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map,
            ← List.getD_eq_getElem _ 0 ht]
          exact hm⟩ 1 =
      Ck (memb := memb) (R := R) (φ := φ) (ordA := ordA) i ((modBlks (xOf memb φ) i).getD t 0) *ᵥ
        Pi.single ⟨m, hm⟩ 1 := by
  funext r
  rw [Matrix.mulVec_single_one, Matrix.col_apply]
  exact s.Pm_col hi ht hm r _

omit s in
theorem pszs_getD {i t : ℕ} (ht : t < (modBlks (xOf memb φ) i).length) :
    (pszs ordA (xOf memb φ) i).getD t 0 =
      ndk (xOf memb φ) (lbk ordA (xOf memb φ) ((modBlks (xOf memb φ) i).getD t 0)) := by
  rw [pszs, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map,
    ← List.getD_eq_getElem _ 0 ht]

/-- The intertwining of the column matrix of `X_k ⊆ U_i`. -/
theorem colI_inter {i k : ℕ} (hk : k < nbk (xOf memb φ)) (hbi : (blk (xOf memb φ) k).1 = i)
    (g : φ.1.H) : s.ρ i g * colI (memb := memb) (R := R) (φ := φ) i k =
      colI (memb := memb) (R := R) (φ := φ) i k * s.N k g := by
  have key : ∀ i', (blk (xOf memb φ) k).1 = i' → ∀ g, colI (memb := memb) (R := R) (φ := φ) i' k *
      s.N k g = s.ρ i' g * colI (memb := memb) (R := R) (φ := φ) i' k := by
    rintro i' rfl
    exact (s.hN k hk).2.2.2.1
  exact (key i hbi g).symm

theorem Ck_inter {i k : ℕ} (hk : k < nbk (xOf memb φ)) (hbi : (blk (xOf memb φ) k).1 = i)
    (g : φ.1.H) : s.ρ i g * Ck (memb := memb) (R := R) (φ := φ) (ordA := ordA) i k =
      Ck (memb := memb) (R := R) (φ := φ) (ordA := ordA) i k * s.N (lbk ordA (xOf memb φ) k) g := by
  unfold Ck
  rw [← Matrix.mul_assoc, s.colI_inter hk hbi, Matrix.mul_assoc,
    (s.yOf_spec (s.bd (by omega)) hk).1 g, Matrix.mul_assoc]

/-- **`E_i⁻¹` is invertible.** -/
theorem Pm_isUnit {i : ℕ} (hi : i ∈ actIdx (xOf memb φ)) :
    IsUnit (Pm (memb := memb) (R := R) (φ := φ) (ordA := ordA) i) := by
  have := s.prime
  suffices htop : LinearMap.range (Matrix.mulVecLin
      (Pm (memb := memb) (R := R) (φ := φ) (ordA := ordA) i)) = ⊤ by
    rw [← Matrix.mulVec_surjective_iff_isUnit]
    intro y
    obtain ⟨x, hx⟩ := (LinearMap.range_eq_top.1 htop) y
    exact ⟨x, hx⟩
  rw [eq_top_iff, ← iSup_blkIdxOf s.hmemb s.hf s.hf.valid.perms (le_H φ) (coreSub_gens s.hcg) s.hρ hi]
  refine iSup₂_le fun k hkm => ?_
  have hkm' : k ∈ modBlks (xOf memb φ) i := hkm
  obtain ⟨hk, hbi⟩ := (mem_modBlks).1 hkm'
  obtain ⟨t, ht, hkt⟩ := List.getElem_of_mem hkm'
  have hkt' : (modBlks (xOf memb φ) i).getD t 0 = k := by rw [List.getD_eq_getElem _ _ ht, hkt]
  show spanVecs (decFp R.p) (φ.1.d i) (blk (xOf memb φ) k).2 ≤ _
  rw [← range_colM]
  rintro _ ⟨w, rfl⟩
  obtain ⟨w', hw'⟩ := (s.yOf_spec (s.bd (by omega)) hk).2.2 w
  have e : Matrix.mulVecLin (colM R.p (φ.1.d i) (blk (xOf memb φ) k).2) w =
      Ck (memb := memb) (R := R) (φ := φ) (ordA := ordA) i k *ᵥ w' := by
    rw [Matrix.mulVecLin_apply, ← hw']
    simp only [Ck, colI]
    exact Matrix.mulVec_mulVec _ _ _
  rw [e]
  have hrange : LinearMap.range (Matrix.mulVecLin (Ck (memb := memb) (R := R) (φ := φ) (ordA := ordA) i k)) ≤
      LinearMap.range (Matrix.mulVecLin (Pm (memb := memb) (R := R) (φ := φ) (ordA := ordA) i)) := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hm : (m : ℕ) < ndk (xOf memb φ) (lbk ordA (xOf memb φ) ((modBlks (xOf memb φ) i).getD t 0)) := by
      rw [hkt']; exact m.2
    have := s.Pm_col_vec hi ht hm
    exact ⟨_, (Matrix.mulVecLin_apply _ _).trans (this.trans (by
      subst hkt'; rw [Matrix.mulVec_single_one]))⟩
  exact hrange ⟨w', rfl⟩

/-- **`H` acts block-diagonally on the pieces of `U_i`**, by `N_{lbk k}(h)` on the piece of
`X_k`. -/
theorem Pm_blockDiag {i : ℕ} (hi : i ∈ actIdx (xOf memb φ)) (h : φ.1.H) :
    BlockDiagMV (pszs ordA (xOf memb φ) i)
      ((Pm (memb := memb) (R := R) (φ := φ) (ordA := ordA) i)⁻¹ * s.ρ i h *
        Pm (memb := memb) (R := R) (φ := φ) (ordA := ordA) i)
      (fun t u v => mv (s.N (lbk ordA (xOf memb φ) ((modBlks (xOf memb φ) i).getD t 0)) h) u v) := by
  have := s.prime
  have hU := s.Pm_isUnit hi
  refine blockDiag_of_cols _ _ _ (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hU))
    _ (s.sum_pszs hi) _ fun t ht m hm r hr => ?_
  have ht' : t < (modBlks (xOf memb φ) i).length := by simpa [pszs] using ht
  rw [pszs_getD ht'] at hm ⊢
  have hkm : (modBlks (xOf memb φ) i).getD t 0 ∈ modBlks (xOf memb φ) i := by
    rw [List.getD_eq_getElem _ _ ht']; exact List.getElem_mem ht'
  obtain ⟨hk, hbi⟩ := (mem_modBlks).1 hkm
  have hc : offs (pszs ordA (xOf memb φ) i) t + m < φ.1.d i := by
    rw [← s.sum_pszs hi]; exact offs_add_lt ht (by rw [pszs_getD ht']; exact hm)
  rw [mv_of_lt _ hr hc]
  have e1 : (s.ρ i h * Pm (memb := memb) (R := R) (φ := φ) (ordA := ordA) i) ⟨r, hr⟩ ⟨_, hc⟩ =
      (Ck (memb := memb) (R := R) (φ := φ) (ordA := ordA) i ((modBlks (xOf memb φ) i).getD t 0) *
        s.N (lbk ordA (xOf memb φ) ((modBlks (xOf memb φ) i).getD t 0)) h) ⟨r, hr⟩ ⟨m, hm⟩ := by
    have := congrFun (congrFun (s.Ck_inter (ordA := ordA) hk hbi h) ⟨r, hr⟩) ⟨m, hm⟩
    rw [← this, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [s.Pm_col hi ht' hm x hc, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [e1, Matrix.mul_apply]
  rw [Finset.sum_range (fun m' => mv (Pm (memb := memb) (R := R) (φ := φ) (ordA := ordA) i) r
    (offs (pszs ordA (xOf memb φ) i) t + m') *
    mv (s.N (lbk ordA (xOf memb φ) ((modBlks (xOf memb φ) i).getD t 0)) h) m' m)]
  refine Finset.sum_congr rfl fun m' _ => ?_
  have hc' : offs (pszs ordA (xOf memb φ) i) t + m' < φ.1.d i := by
    rw [← s.sum_pszs hi]; exact offs_add_lt ht (by rw [pszs_getD ht']; exact m'.2)
  rw [mv_of_lt _ hr hc', mv_of_lt _ m'.2 hm, s.Pm_col hi ht' m'.2 ⟨r, hr⟩ hc',
    Matrix.mulVec_single_one, Matrix.col_apply]

end Setup

end GroupIso.W6R4
