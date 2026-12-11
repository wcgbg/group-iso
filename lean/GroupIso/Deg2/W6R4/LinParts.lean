import GroupIso.Deg2.W6R4.Lin

/-!
# Step L2: the listed matrices of the recognition, decoded

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`). In the setting of
`Deg2/W6R4/Setup.lean`: `E_i` and `E_i⁻¹` decode to mutually inverse matrices (`E_dec`), and
`E_i ρ_i(h) E_i⁻¹` is block-diagonal (`E_blockDiag`); if `h₀ ∈ H` acts on every argument space as
the listed matrices `rgMat (j, k)`, then the listed matrix of the factor generator `(j, k)` on each
active factor module decodes to `ρ_i(h₀)` (`modMat_dec`), and on the factor modules to the
block-diagonal matrix of the action of `h₀` (`xsMat_dec`). Not a numbered environment; all proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.W3R4 GroupIso.Deg2.R2bIndex GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg
  GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg GroupIso.W4Bridge GroupIso.W5R4 Matrix

namespace Setup

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt} {ordA : PermGrp → ℕ}
  (s : Setup memb ordA R φ)
include s

/-- `E_i` decodes to the inverse of `E_i⁻¹`. -/
theorem EOf_dec {i : ℕ} (hi : i ∈ actIdx (xOf memb φ)) :
    decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (EOf ordA (xOf memb φ) i) =
      (Pm (memb := memb) (R := R) (φ := φ) (ordA := ordA) i)⁻¹ := by
  have := s.prime
  have hU := s.Pm_isUnit hi
  unfold EOf
  rw [s.x1, dmod_eq]
  exact FpA.decMat_matInvP _ _ (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU))

/-- **The block-diagonal form of the action on an active factor module.** -/
theorem E_blockDiag {i : ℕ} (hi : i ∈ actIdx (xOf memb φ)) (h : φ.1.H) :
    BlockDiagMV (pszs ordA (xOf memb φ) i)
      (decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (EOf ordA (xOf memb φ) i) * s.ρ i h *
        decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (EinvOf ordA (xOf memb φ) i))
      (fun t u v => mv (s.N (lbk ordA (xOf memb φ) ((modBlks (xOf memb φ) i).getD t 0)) h) u v) := by
  rw [s.EOf_dec hi]
  exact s.Pm_blockDiag hi h

/-- **The listed matrix of a factor generator on an active factor module.** -/
theorem modMat_dec {i : ℕ} (hi : i ∈ actIdx (xOf memb φ)) (jg : ℕ × ℕ) {h0 : φ.1.H}
    (hrg : ∀ k0 < nbk (xOf memb φ), lbk ordA (xOf memb φ) k0 = k0 →
      decMat (decFp R.p) (ndk (xOf memb φ) k0) (ndk (xOf memb φ) k0)
        (rgMat ordA (xOf memb φ) jg k0) = s.N k0 h0) :
    decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (modMat ordA (xOf memb φ) i jg) = s.ρ i h0 := by
  have := s.prime
  have hU := s.Pm_isUnit hi
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hU
  obtain ⟨-, hk⟩ := (active_iff).1 hi
  have hk' : (xOf memb φ).2.2.2.1.getD i 0 = 0 := hk
  unfold modMat
  rw [ite_eq_left (by rw [hk']; rfl), s.x1, dmod_eq, FpA.decMat_matMulP, FpA.decMat_matMulP]
  rw [show decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (EOf ordA (xOf memb φ) i) =
    (Pm (memb := memb) (R := R) (φ := φ) (ordA := ordA) i)⁻¹ from s.EOf_dec hi]
  -- the decoded block-diagonal matrix
  set D := decMat (decFp R.p) (φ.1.d i) (φ.1.d i) (bdBlk ordA (xOf memb φ) i jg) with hD
  have hlen : (modBlks (xOf memb φ) i).length = (pszs ordA (xOf memb φ) i).length := by
    simp [pszs]
  have hDb : BlockDiagMV (pszs ordA (xOf memb φ) i) D
      (fun t u v => mv (s.N (lbk ordA (xOf memb φ) ((modBlks (xOf memb φ) i).getD t 0)) h0) u v) := by
    have h1 := blockDiag_tensorMatP (p := R.p) (pszs ordA (xOf memb φ) i) (pmats ordA (xOf memb φ) i jg)
      (pinvs ordA (xOf memb φ) i jg)
      (fun t => decMat (decFp R.p) _ _ ((pmats ordA (xOf memb φ) i jg).getD t []))
      (fun t _ => rfl) (φ.1.d i) (s.sum_pszs hi).symm
    rw [hD]
    unfold bdBlk
    rw [s.x1, dmod_eq, hlen]
    refine blockDiag_congr h1 fun t ht u hu v hv => ?_
    have ht' : t < (modBlks (xOf memb φ) i).length := hlen ▸ ht
    have hkm : (modBlks (xOf memb φ) i).getD t 0 ∈ modBlks (xOf memb φ) i := by
      rw [List.getD_eq_getElem _ _ ht']; exact List.getElem_mem ht'
    obtain ⟨hk0, -⟩ := (mem_modBlks).1 hkm
    obtain ⟨-, hl, -, -⟩ := lbk_spec ordA (xOf memb φ) hk0
    have hpm : (pmats ordA (xOf memb φ) i jg).getD t [] =
        rgMat ordA (xOf memb φ) jg (lbk ordA (xOf memb φ) ((modBlks (xOf memb φ) i).getD t 0)) := by
      unfold pmats; exact getD_map_of_lt _ _ _ 0 ht'
    rw [hpm, mv_decMat_congr _ (pszs_getD ht'), hrg _ hl (lbk_lbk ordA (xOf memb φ) hk0)]
  have hPb := s.Pm_blockDiag hi h0
  have hEq : D = (Pm (memb := memb) (R := R) (φ := φ) (ordA := ordA) i)⁻¹ * s.ρ i h0 *
      Pm (memb := memb) (R := R) (φ := φ) (ordA := ordA) i :=
    blockDiag_unique (s.sum_pszs hi) hDb hPb
  rw [hEq]
  simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- **The listed matrix of a factor generator on the factor modules.** -/
theorem xsMat_dec (jg : ℕ × ℕ) {h0 : φ.1.H}
    (hrg : ∀ k0 < nbk (xOf memb φ), lbk ordA (xOf memb φ) k0 = k0 →
      decMat (decFp R.p) (ndk (xOf memb φ) k0) (ndk (xOf memb φ) k0)
        (rgMat ordA (xOf memb φ) jg k0) = s.N k0 h0) :
    decMat (decFp R.p) (dimSum φ.1.dims) (dimSum φ.1.dims) (xsMat ordA (xOf memb φ) jg) =
      bdMat R.p φ.1 (actFam R φ (actImage φ R s.ρ h0)) := by
  have := s.prime
  unfold xsMat
  rw [s.x1]
  refine decMat_tensorMatP_bdMat (I := φ.1) _ _ _ fun i hi => ?_
  have hi' : i < (xOf memb φ).2.1.length := hi
  rw [FpA.getD_map_range _ _ hi']
  have hin : i < nmod φ := hi
  by_cases hk : kindOf φ i = 0
  · have hia : i ∈ actIdx (xOf memb φ) := (active_iff).2 ⟨hin, hk⟩
    rw [s.modMat_dec hia jg hrg, actFam, dite_eq_left hin, s.actImage_val h0 ⟨i, hin⟩ hk]
  · have hk0 : (xOf memb φ).2.2.2.1.getD i 0 ≠ 0 := hk
    have hk' : ((xOf memb φ).2.2.2.1.getD i 0 == 0) = false := by
      simpa using hk0
    unfold modMat
    rw [ite_eq_right (by rw [hk']; exact Bool.false_ne_true), s.x1, dmod_eq, FpA.decMat_idMatP, actFam,
      dite_eq_left hin]
    simp [actImage, hk]

end Setup

end GroupIso.W6R4
