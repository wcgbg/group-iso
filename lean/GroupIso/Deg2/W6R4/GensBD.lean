import GroupIso.Deg2.W6R4.LinParts

/-!
# Step L2: the generator and block-diagonal clauses of the specification

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`), `sec:deg2-classical`. In the setting of
`Deg2/W6R4/Setup.lean`, with the cover map `Ψ` and the factored homomorphisms `π` and `λ_a`: the
listed matrices of the factor generators are their images (`gens_clause`), and `E_i π(x) E_i⁻¹`
is block-diagonal with the blocks `λ_a(x)` (`bd_clause`). Not a numbered environment; all
proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.W3R4 GroupIso.Deg2.R2bIndex GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg
  GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg GroupIso.W4Bridge GroupIso.W5R4 Matrix

namespace Setup

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt} {ordA : PermGrp → ℕ}
  (s : Setup memb ordA R φ)
include s

/-- The decoded matrix of a factor generator on an argument space. -/
theorem rg_dec (ψ : (j : (rcg ordA memb φ).cp.ι) →
      φ.1.H →* GL (Fin ((rcg ordA memb φ).cp.factors[j]).n) ((rcg ordA memb φ).cp.factors[j]).K)
    (hψ : ∀ j, s.PsiOK ((rcg ordA memb φ).cp.factors[j]) (repJ ordA (xOf memb φ) j.val) (ψ j))
    {k0 : ℕ} (hk0 : k0 < nbk (xOf memb φ)) (hl : lbk ordA (xOf memb φ) k0 = k0)
    (j : (rcg ordA memb φ).cp.ι) {g0 : ℕ} (hg0 : g0 < φ.1.gens.length) {σ : Equiv.Perm (Fin φ.1.m)}
    (hσ : PermRep φ.1.m φ.1.gens[g0] σ) {h0 : φ.1.H} (hj : ψ j h0 = ψ j (genH φ hg0 hσ))
    (hother : ∀ j', j' ≠ j → ψ j' h0 = 1) :
    decMat (decFp R.p) (ndk (xOf memb φ) k0) (ndk (xOf memb φ) k0)
      (rgMat ordA (xOf memb φ) (j.val, g0) k0) = s.N k0 h0 := by
  have := s.prime
  unfold rgMat
  by_cases hjk : jOf ordA (xOf memb φ) k0 = j.val
  · have hb : ((labB ordA (xOf memb φ) k0).1 == (j.val, g0).1) = true := by
      simp [labB, hjk]
    rw [ite_eq_left hb, s.hdec k0 hk0 g0 hg0 σ hσ]
    exact (s.N_det ψ hψ hk0 hl j hjk hj).symm
  · have hb : ((labB ordA (xOf memb φ) k0).1 == (j.val, g0).1) = false := by
      simp [labB, hjk]
    rw [ite_eq_right (by rw [hb]; exact Bool.false_ne_true), s.x1, FpA.decMat_idMatP]
    let j' : (rcg ordA memb φ).cp.ι := ⟨jOf ordA (xOf memb φ) k0, s.jIdx_lt (s.bd (by omega)) hk0⟩
    have hne : j' ≠ j := fun h => hjk (congrArg Fin.val h)
    rw [s.N_det ψ hψ hk0 hl j' rfl (h' := 1) (by rw [hother j' hne, map_one]), map_one]

set_option maxHeartbeats 800000 in
/-- **The generator clause** of `W5R4.RecSpec.lin`. -/
theorem gens_clause (ψ : (j : (rcg ordA memb φ).cp.ι) →
      φ.1.H →* GL (Fin ((rcg ordA memb φ).cp.factors[j]).n) ((rcg ordA memb φ).cp.factors[j]).K)
    (hψ : ∀ j, s.PsiOK ((rcg ordA memb φ).cp.factors[j]) (repJ ordA (xOf memb φ) j.val) (ψ j))
    (π : (rcg ordA memb φ).cp.Cover →* ActTgt R φ)
    (Ψ : φ.1.H →* (rcg ordA memb φ).cp.Cover) (hΨ : ∀ h j, ((Ψ h) j).1 = ψ j h)
    (hsurj : Function.Surjective Ψ)
    (hπ : ∀ h, π (Ψ h) = actImage φ R s.ρ h)
    (lam : (a : ℕ) → (rcg ordA memb φ).cp.Cover →* Matrix (Fin (ldimOf (rcg ordA memb φ) a)) (Fin (ldimOf (rcg ordA memb φ) a)) (ZMod R.p))
    (hlam : ∀ a < (rcg ordA memb φ).labs.length, ∀ (h : φ.1.H) (u v : ℕ), mv (lam a (Ψ h)) u v =
      mv (s.N ((labBlks ordA (xOf memb φ)).getD a 0) h) u v)
    (j : (rcg ordA memb φ).cp.ι) (k : ℕ) (hk : k < ((rcg ordA memb φ).cp.factors[j]).gens.length) (g : ↥((rcg ordA memb φ).cp.factors[j]).group)
    (hg : decMat ((rcg ordA memb φ).cp.factors[j]).field.dec ((rcg ordA memb φ).cp.factors[j]).n ((rcg ordA memb φ).cp.factors[j]).n
          (((rcg ordA memb φ).cp.factors[j]).gens[k]) = g.1.1) :
    decMat (decFp R.p) (dimSum φ.1.dims) (dimSum φ.1.dims) ((rcg ordA memb φ).Xs.getD ((rcg ordA memb φ).cp.genOffset j + k) []) =
          bdMat R.p φ.1 (actFam R φ (π (Pi.mulSingle j g))) ∧
        ∀ a < (rcg ordA memb φ).labs.length, decMat (decFp R.p) (ldimOf (rcg ordA memb φ) a) (ldimOf (rcg ordA memb φ) a)
            (((rcg ordA memb φ).Rg.getD ((rcg ordA memb φ).cp.genOffset j + k) []).getD a []) = lam a (Pi.mulSingle j g) := by
  have := s.prime
  have hk' : k < φ.1.gens.length := by rw [← (s.cpR_fac j).2.2.2.1]; exact hk
  obtain ⟨σ, hσ⟩ := s.genH_exists hk'
  obtain ⟨h0, hh0⟩ := hsurj (Pi.mulSingle j g)
  have hj0 : ψ j h0 = g.1 := by
    have := congrArg (fun y : (rcg ordA memb φ).cp.Cover => (y j).1) hh0
    rw [hΨ] at this
    simpa using this
  have hjg : ψ j (genH φ hk' hσ) = g.1 := by
    apply Units.ext
    rw [← (hψ j).2.2.2.2 k hk' σ hσ, List.getD_eq_getElem _ _ hk]
    exact hg
  have hother : ∀ j', j' ≠ j → ψ j' h0 = 1 := by
    intro j' hne
    have := congrArg (fun y : (rcg ordA memb φ).cp.Cover => (y j').1) hh0
    rw [hΨ] at this
    simpa [Pi.mulSingle_eq_of_ne hne] using this
  have hrg : ∀ k0 < nbk (xOf memb φ), lbk ordA (xOf memb φ) k0 = k0 →
      decMat (decFp R.p) (ndk (xOf memb φ) k0) (ndk (xOf memb φ) k0)
        (rgMat ordA (xOf memb φ) (j.val, k) k0) = s.N k0 h0 :=
    fun k0 hk0 hl => s.rg_dec ψ hψ hk0 hl j hk' hσ (hj0.trans hjg.symm) hother
  have hjn : j.val < nfac ordA (xOf memb φ) := cpR_len (memb := memb) (ordA := ordA) (φ := φ) ▸ j.2
  have hkn : k < ngen (xOf memb φ) := by rw [ngen_eq]; exact hk'
  have hoff : (rcg ordA memb φ).cp.genOffset j + k = j.val * ngen (xOf memb φ) + k := by rw [genOffset_eq]
  have hgi := getD_gensIdx ordA (xOf memb φ) hjn hkn
  have hlenG : j.val * ngen (xOf memb φ) + k < (gensIdx ordA (xOf memb φ)).length := by
    rw [length_gensIdx]
    calc j.val * ngen (xOf memb φ) + k < j.val * ngen (xOf memb φ) + ngen (xOf memb φ) := by omega
      _ = (j.val + 1) * ngen (xOf memb φ) := by ring
      _ ≤ nfac ordA (xOf memb φ) * ngen (xOf memb φ) := Nat.mul_le_mul_right _ hjn
  constructor
  · have hX : (rcg ordA memb φ).Xs.getD ((rcg ordA memb φ).cp.genOffset j + k) [] = xsMat ordA (xOf memb φ) (j.val, k) := by
      rw [hoff, rcg_Xs, getD_map_of_lt _ _ _ (0, 0) hlenG, hgi]
    rw [hX, ← hh0, hπ]
    exact s.xsMat_dec _ hrg
  · intro a ha
    have hlabs : (rcg ordA memb φ).labs.length = (labBlks ordA (xOf memb φ)).length := by
      rw [rcg_labs, List.length_map]
    have ha' : a < (labBlks ordA (xOf memb φ)).length := hlabs ▸ ha
    have hka := getD_labBlks_lt ordA (xOf memb φ) ha'
    have hlk := lbk_getD_labBlks ordA (xOf memb φ) ha'
    have hR : ((rcg ordA memb φ).Rg.getD ((rcg ordA memb φ).cp.genOffset j + k) []).getD a [] =
        rgMat ordA (xOf memb φ) (j.val, k) ((labBlks ordA (xOf memb φ)).getD a 0) := by
      rw [hoff, rcg_Rg, getD_map_of_lt _ _ _ (0, 0) hlenG, hgi, getD_map_of_lt _ _ _ 0 ha']
    have hld : ldimOf (rcg ordA memb φ) a = ndk (xOf memb φ) ((labBlks ordA (xOf memb φ)).getD a 0) := by
      rw [ldimOf, rcg_ldims]; exact getD_map_of_lt _ _ _ 0 ha'
    rw [hR, ← hh0]
    ext u v
    have h1 := hlam a ha h0 u v
    rw [← hrg _ hka hlk, ← mv_decMat_congr _ hld] at h1
    have e1 := mv_of_lt (decMat (decFp R.p) (ldimOf (rcg ordA memb φ) a) (ldimOf (rcg ordA memb φ) a)
      (rgMat ordA (xOf memb φ) (j.val, k) ((labBlks ordA (xOf memb φ)).getD a 0))) u.2 v.2
    have e2 := mv_of_lt (lam a (Ψ h0)) u.2 v.2
    simp only [Fin.eta] at e1 e2
    rw [← e1, ← e2, h1]

/-- **The block-diagonal clause** of `W5R4.RecSpec.lin`. -/
theorem bd_clause (ψ : (j : (rcg ordA memb φ).cp.ι) →
      φ.1.H →* GL (Fin ((rcg ordA memb φ).cp.factors[j]).n) ((rcg ordA memb φ).cp.factors[j]).K)
    (_hψ : ∀ j, s.PsiOK ((rcg ordA memb φ).cp.factors[j]) (repJ ordA (xOf memb φ) j.val) (ψ j))
    (π : (rcg ordA memb φ).cp.Cover →* ActTgt R φ)
    (Ψ : φ.1.H →* (rcg ordA memb φ).cp.Cover) (_hΨ : ∀ h j, ((Ψ h) j).1 = ψ j h)
    (hsurj : Function.Surjective Ψ)
    (hπ : ∀ h, π (Ψ h) = actImage φ R s.ρ h)
    (lam : (a : ℕ) → (rcg ordA memb φ).cp.Cover →* Matrix (Fin (ldimOf (rcg ordA memb φ) a)) (Fin (ldimOf (rcg ordA memb φ) a)) (ZMod R.p))
    (hlam : ∀ a < (rcg ordA memb φ).labs.length, ∀ (h : φ.1.H) (u v : ℕ), mv (lam a (Ψ h)) u v =
      mv (s.N ((labBlks ordA (xOf memb φ)).getD a 0) h) u v)
    (i : ℕ) (hi : i < nmod φ) (hk : kindOf φ i = 0) (x : (rcg ordA memb φ).cp.Cover) :
    BlockDiagMV (pieceSizes (rcg ordA memb φ) i)
      (decMat (decFp R.p) (φ.1.d i) (φ.1.d i) ((rcg ordA memb φ).E.getD i []) * actFam R φ (π x) i *
        decMat (decFp R.p) (φ.1.d i) (φ.1.d i) ((rcg ordA memb φ).Einv.getD i []))
      (fun t u v => mv (lam (((rcg ordA memb φ).bl.getD i []).getD t 0) x) u v) := by
  have := s.prime
  obtain ⟨h, rfl⟩ := hsurj x
  have hia : i ∈ actIdx (xOf memb φ) := (active_iff).2 ⟨hi, hk⟩
  have hi' : i < (xOf memb φ).2.1.length := hi
  have hE : (rcg ordA memb φ).E.getD i [] = EOf ordA (xOf memb φ) i := by
    rw [rcg_E]; exact FpA.getD_map_range _ _ hi'
  have hEi : (rcg ordA memb φ).Einv.getD i [] = EinvOf ordA (xOf memb φ) i := by
    rw [rcg_Einv]; exact FpA.getD_map_range _ _ hi'
  have hbl : (rcg ordA memb φ).bl.getD i [] = (modBlks (xOf memb φ) i).map (labIdx ordA (xOf memb φ)) := by
    rw [rcg_bl]; exact FpA.getD_map_range _ _ hi'
  have hlabs : (rcg ordA memb φ).labs.length = (labBlks ordA (xOf memb φ)).length := by
    rw [rcg_labs, List.length_map]
  have hps : pieceSizes (rcg ordA memb φ) i = pszs ordA (xOf memb φ) i := by
    unfold pieceSizes pszs
    rw [hbl, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    obtain ⟨hk', -⟩ := (mem_modBlks).1 hk
    obtain ⟨h1, h2⟩ := labIdx_spec ordA (xOf memb φ) hk'
    show ldimOf (rcg ordA memb φ) (labIdx ordA (xOf memb φ) k) = _
    rw [ldimOf, rcg_ldims, getD_map_of_lt _ _ _ 0 h1, h2]
  have hact : actFam R φ (π (Ψ h)) i = s.ρ i h := by
    rw [hπ, actFam, dite_eq_left hi, s.actImage_val h ⟨i, hi⟩ hk]
  rw [hE, hEi, hact, hps]
  refine blockDiag_congr (s.E_blockDiag hia h) fun t ht u hu v hv => ?_
  have ht' : t < (modBlks (xOf memb φ) i).length := by simpa [pszs] using ht
  have hkm : (modBlks (xOf memb φ) i).getD t 0 ∈ modBlks (xOf memb φ) i := by
    rw [List.getD_eq_getElem _ _ ht']; exact List.getElem_mem ht'
  obtain ⟨hk0, -⟩ := (mem_modBlks).1 hkm
  obtain ⟨h1, h2⟩ := labIdx_spec ordA (xOf memb φ) hk0
  have hbt : ((rcg ordA memb φ).bl.getD i []).getD t 0 = labIdx ordA (xOf memb φ) ((modBlks (xOf memb φ) i).getD t 0) := by
    rw [hbl]; exact getD_map_of_lt _ _ _ 0 ht'
  rw [hbt, hlam _ (hlabs ▸ h1), h2]
