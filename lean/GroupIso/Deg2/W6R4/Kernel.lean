import GroupIso.Deg2.W6R4.Cover

/-!
# Step L2: the kernel of the cover map

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`). In the setting of
`Deg2/W6R4/Setup.lean`: the kernel of `Ψ : H → ∏ G_j` is the kernel of the action of `H` on the
active factors (`ker_Psi_le`, `ker_le_Psi`), so that the action factors through an injective
homomorphism from `∏ G_j` (`exists_lift`). Not a numbered environment; all proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.R2bIndex GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.W4Bridge GroupIso.W5R4 Matrix

namespace Setup

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt} {ordA : PermGrp → ℕ}
  (s : Setup memb ordA R φ)
include s

theorem actImage_val (h : φ.1.H) (i : Fin (nmod φ)) (hk : kindOf φ i = 0) :
    ((actImage φ R s.ρ h i : (Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p))ˣ) :
      Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)) = s.ρ i h := by
  simp [actImage, hk]

/-- The factor index of a natural module, in the recognized central product. -/
theorem jIdx_lt {k : ℕ} (B : BlkData memb R φ s.N) (hk : k < nbk (xOf memb φ)) :
    jOf ordA (xOf memb φ) k < (cpR memb ordA φ).factors.length := by
  rw [cpR_len]; exact (s.jOf_facts B hk).1

/-- An element in the kernel of `Ψ` acts trivially on every natural module. -/
theorem N_eq_one_of_psi (ψ : (j : (cpR memb ordA φ).ι) →
      φ.1.H →* GL (Fin ((cpR memb ordA φ).factors[j]).n) ((cpR memb ordA φ).factors[j]).K)
    (hψ : ∀ j, s.PsiOK ((cpR memb ordA φ).factors[j]) (repJ ordA (xOf memb φ) j.val) (ψ j))
    {h : φ.1.H} (hh : ∀ j, ψ j h = 1) {k : ℕ} (hk : k < nbk (xOf memb φ)) : s.N k h = 1 := by
  have := s.prime
  let B := s.bd (by omega)
  obtain ⟨-, hl, -, -⟩ := lbk_spec ordA (xOf memb φ) hk
  refine s.N_eq_one B hk ?_
  set kl := lbk ordA (xOf memb φ) k with hkl
  have hll : lbk ordA (xOf memb φ) kl = kl := lbk_lbk ordA (xOf memb φ) hk
  let j : (cpR memb ordA φ).ι := ⟨jOf ordA (xOf memb φ) kl, s.jIdx_lt B hl⟩
  obtain ⟨hFv, hFs, hFp, -, -⟩ := s.cpR_fac j
  rw [← map_one (s.N kl)]
  exact s.N_eq_of_psi B hl hll _ (cpR_get j) hFv hFs hFp (ψ j) (hψ j) (by rw [hh j, map_one])

/-- **The kernel of `Ψ` acts trivially on the active factors.** -/
theorem ker_Psi_le (ψ : (j : (cpR memb ordA φ).ι) →
      φ.1.H →* GL (Fin ((cpR memb ordA φ).factors[j]).n) ((cpR memb ordA φ).factors[j]).K)
    (hψ : ∀ j, s.PsiOK ((cpR memb ordA φ).factors[j]) (repJ ordA (xOf memb φ) j.val) (ψ j)) :
    (PsiAll ψ fun j => (hψ j).1).ker ≤ (actImage φ R s.ρ).ker := by
  have := s.prime
  intro h hh
  rw [MonoidHom.mem_ker] at hh
  have hh' : ∀ j, ψ j h = 1 := fun j => by
    have := congrArg (fun y : (cpR memb ordA φ).Cover => (y j).1) hh
    exact this
  rw [MonoidHom.mem_ker]
  funext i
  by_cases hk : kindOf φ i = 0
  · apply Units.ext
    rw [s.actImage_val h i hk]
    show s.ρ i h = 1
    have hi : (i : ℕ) ∈ actIdx (xOf memb φ) := (active_iff).2 ⟨i.2, hk⟩
    refine eq_one_of_fix (iSup_blkIdxOf s.hmemb s.hf s.hf.valid.perms (le_H φ) (coreSub_gens s.hcg)
      s.hρ hi) fun k hkm v hv => ?_
    have hkm' : k ∈ modBlks (xOf memb φ) i := hkm
    obtain ⟨hk', hbi⟩ := (mem_modBlks).1 hkm'
    have hv' : v ∈ spanVecs (decFp R.p) (φ.1.d i) (blk (xOf memb φ) k).2 := hv
    rw [← range_colM] at hv'
    obtain ⟨w, rfl⟩ := hv'
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    have e := s.colI_inter (ordA := ordA) hk' hbi h
    simp only [colI] at e
    erw [e]
    rw [s.N_eq_one_of_psi ψ hψ hh' hk']
    erw [Matrix.mul_one]
  · simp [actImage, hk]

/-- **An element acting trivially on the active factors is in the kernel of `Ψ`.** -/
theorem ker_le_Psi (ψ : (j : (cpR memb ordA φ).ι) →
      φ.1.H →* GL (Fin ((cpR memb ordA φ).factors[j]).n) ((cpR memb ordA φ).factors[j]).K)
    (hψ : ∀ j, s.PsiOK ((cpR memb ordA φ).factors[j]) (repJ ordA (xOf memb φ) j.val) (ψ j)) :
    (actImage φ R s.ρ).ker ≤ (PsiAll ψ fun j => (hψ j).1).ker := by
  have := s.prime
  intro h hh
  rw [MonoidHom.mem_ker] at hh ⊢
  funext j
  apply Subtype.ext
  show ψ j h = 1
  have hj : j.val < nfac ordA (xOf memb φ) := cpR_len (memb := memb) (ordA := ordA) (φ := φ) ▸ j.2
  have hr := repJ_lt ordA (xOf memb φ) hj
  refine s.psi_eq_one_of_N _ _ (ψ j) (hψ j) ?_
  obtain ⟨hia, hli, -, hCN, -⟩ := s.hN _ hr
  obtain ⟨hi, hk⟩ := (active_iff).1 hia
  have hρ : s.ρ (blk (xOf memb φ) (repJ ordA (xOf memb φ) j.val)).1 h = 1 := by
    have := congrArg (fun y : ActTgt R φ => (y ⟨_, hi⟩).1) hh
    simp only at this
    rw [s.actImage_val h ⟨_, hi⟩ hk] at this
    exact this
  have e := hCN h
  rw [hρ, Matrix.one_mul] at e
  exact mul_cancel_of_injective (colM_injective hli) (e.trans (Matrix.mul_one _).symm)

end Setup

end GroupIso.W6R4
