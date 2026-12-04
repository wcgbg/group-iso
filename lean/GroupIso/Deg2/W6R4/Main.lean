import GroupIso.Deg2.W6R4.PolyTime
import GroupIso.Deg2.W6R4.LinMain
import GroupIso.Deg2.W6R4.Struct
import GroupIso.Cited.Algorithmic.Sims71

/-!
# Step L2: the recognition of the classical factors of a core call

`quadratic:step-classical` (Step L2 of `quadratic:completion`), `transport:quadratic-terminal` (proof of
`transport:quadratic-terminal`), `thm:large-component` (4), `matrix:local-structural-input-its-construction` (natural
coordinates, type and form) and `sec:deg2-classical` (`def:explicit-classical-central-product`,
`prop:deg2-classical`). Not a numbered environment.

`core_recognition_proof` is the statement of `GroupIso.W5R4.core_recognition`, with the algorithm
`rcg` of `Deg2/W6R4/Alg.lean` (polynomial time: `rcg_polyTime`, from `Cited.sims71_membership` and
`Cited.sims71_order`) and its correctness `rec_spec`. All proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg GroupIso.W4Bridge
  GroupIso.W5R4 Matrix Turing.MultiTapeTM

/-- **Correctness of the recognition algorithm** (Step L2 of `quadratic:completion`, `quadratic:step-classical`; proof of `transport:quadratic-terminal`; natural coordinates of
`thm:large-component`(4), `thm:large-component`, `matrix:local-structural-input-its-construction`). For a classical core call `φ` with two
positions, the output of `rcg` (`Deg2/W6R4/Alg.lean`) meets `RecSpec`.

Proof, following the paper (`Deg2/W6R4/`): the natural modules `X_k`
of the active factors form a system of blocks for the explicit central product of `R4.CoreGrp`
(`blk_reps`, `blk_system`); the same-factor test groups them by factors (`same_iff_fac`); on the
representative of a factor, `natCoords` and `formAlg` give a valid stable classical factor whose
group is the image of `H` in natural coordinates (`factor_spec`, through `natCoords_block`,
`NatHyp64.natCoords_spec`, `classical_dual`); the dual argument spaces have dual coordinates
(`dual_iso`, Schur's lemma `schur`); the pieces of the factor modules are identified with the
argument spaces of their labels by intertwiners, so that `H` acts block-diagonally in the
coordinates `E_i` (`Pm_blockDiag`); the representations `ψ_j` of the factors combine into a
surjective `Ψ : H → ∏ G_j` (`Psi_surj`) with the kernel of the action on the active factors
(`ker_Psi_le`, `ker_le_Psi`), so the cover acts through an injective `π` with the image of `H`, and
on the argument spaces through `λ_a` (`lin_main`); the remaining fields are `Struct.lean`. -/
theorem rec_spec {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb)
    {ordA : PermGrp → ℕ} (hord : ∀ I : PermGrp, I.Valid → ordA I = Nat.card I.G)
    (R : RootPar) (_hr : R.r = 2) (_hB : R.Bounds) (φ : CallSt) (hf : Pre φ R) (hcg : CoreGrp R φ) :
    RecSpec R φ (rcg ordA memb φ) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  obtain ⟨ρ0, hρ0⟩ := hf.valid.rep
  obtain ⟨s, -⟩ := exists_setup (ordA := ordA) hmemb hord hf hcg ρ0 hρ0
  obtain ⟨hcpv, hst, hcen⟩ := s.cp_facts
  obtain ⟨hbl, hbc⟩ := s.budget_facts
  have hlabs : (rcg ordA memb φ).labs.length = (labBlks ordA (xOf memb φ)).length := by
    rw [rcg_labs, List.length_map]
  refine
    { cp := hcpv, stable := hst, centre := hcen
      labs_nodup := by rw [rcg_labs]; exact labs_nodup ordA _
      ldims_len := by rw [rcg_ldims, rcg_labs, List.length_map, List.length_map]
      labs_fac := fun a ha => ?_
      bl_lt := fun i hi hk a ha => ?_
      bl_sum := fun i hi hk => by
        rw [Setup.pieceSizes_eq hi]; exact s.sum_pszs (Setup.active_of hi hk)
      E_wf := fun i hi hk => s.E_wf hi hk
      E_inv := fun i hi hk => s.E_inv hi hk
      Rg_len := by rw [rcg_Rg, List.length_map, length_gensIdx, Setup.ngens_cp]
      Rg_wf := fun r hr => ?_
      Xs_len := by rw [rcg_Xs, List.length_map, length_gensIdx, Setup.ngens_cp]
      Xs_wf := fun X hX => ?_
      budget_l := hbl
      budget_cp := hbc
      lin := fun ρ hρ => ?_ }
  · have ha' : a < (labBlks ordA (xOf memb φ)).length := hlabs ▸ ha
    have hka := getD_labBlks_lt ordA (xOf memb φ) ha'
    rw [W5R4.labOf, rcg_labs, getD_map_of_lt _ _ _ 0 ha']
    show _ < (Setup.cpR memb ordA φ).factors.length
    rw [Setup.cpR_len]
    exact (s.jOf_facts (s.bd (by omega)) hka).1
  · have hi' : i < (xOf memb φ).2.1.length := hi
    rw [rcg_bl, Alg2.FpA.getD_map_range _ _ hi'] at ha
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 ha
    rw [hlabs]
    exact (labIdx_spec ordA (xOf memb φ) ((Setup.mem_modBlks).1 hk').1).1
  · rw [rcg_Rg] at hr
    obtain ⟨jg, hjg, rfl⟩ := List.mem_map.1 hr
    refine ⟨by rw [List.length_map, hlabs], fun a ha => ?_⟩
    have ha' : a < (labBlks ordA (xOf memb φ)).length := hlabs ▸ ha
    have hka := getD_labBlks_lt ordA (xOf memb φ) ha'
    have hld : ldimOf (rcg ordA memb φ) a = ndk (xOf memb φ) ((labBlks ordA (xOf memb φ)).getD a 0) := by
      rw [ldimOf, rcg_ldims]; exact getD_map_of_lt _ _ _ 0 ha'
    rw [getD_map_of_lt _ _ _ 0 ha', hld]
    obtain ⟨-, hg⟩ := Setup.mem_gensIdx hjg
    unfold rgMat
    split_ifs
    · refine s.gmk_wf hka _ ?_
      have hg' : jg.2 < (gmk (xOf memb φ) ((labBlks ordA (xOf memb φ)).getD a 0)).length := by
        simpa [gmk, ngen] using hg
      rw [List.getD_eq_getElem (gmk (xOf memb φ) ((labBlks ordA (xOf memb φ)).getD a 0)) [] hg']
      exact List.getElem_mem _
    · rw [s.x1]; exact wf_idMatP' _
  · rw [rcg_Xs] at hX
    obtain ⟨jg, -, rfl⟩ := List.mem_map.1 hX
    unfold xsMat
    rw [s.x1]
    exact wf_tensorMatP _ _ _ _ _
  · obtain ⟨s', rfl⟩ := exists_setup (ordA := ordA) hmemb hord hf hcg ρ hρ
    exact s'.lin_main

/-- **The recognition of the classical factors of a core call, in natural coordinates**: the
statement of `GroupIso.W5R4.core_recognition`, proved with the algorithm `rcg`. -/
theorem core_recognition_proof : ∃ rcg : CallSt → RecOut,
    ComputableInPolyTime rcg encCallSt RecOut.enc ∧
    ∀ R : RootPar, R.r = 2 → R.Bounds → ∀ φ, Pre φ R → CoreGrp R φ → RecSpec R φ (rcg φ) := by
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  obtain ⟨ordA, hordPT, hord⟩ := Cited.sims71_order
  exact ⟨rcg ordA memb, rcg_polyTime hordPT hmembPT,
    fun R hr hB φ hf hcg => rec_spec (fun G σ hG hσ => hmemb G σ hG hσ) hord R hr hB φ hf hcg⟩

end GroupIso.W6R4
