import GroupIso.Deg2.W4Bridge.NatData

/-!
# The natural modules of a classical core: the decompositions and the natural representations

For a call with a classical core `H_D` (`R4.CoreSub`) and a representation `ρ` of the call
(`thm:deg3`, `tensor:completing-equation-m`; the decomposition of `group:finding-the-socle`). Not a numbered
environment; all proved.

* `decomp_active`: every active factor is a semisimple `H_D`-module (`socle_eq_top`, with
  `natActD_addIrreducible`), so the decomposition of `nmAlg` is a decomposition into simple
  submodules of the right total dimension (`ModAlg.decomp_spec`).
* `natBlock_facts`: every natural module of `nmAlg` is a simple invariant span with independent
  columns.
* `natBlockRep`: the matrices of `H_D` on the natural modules, with the column matrices
  intertwining them with the action on the factor modules; `matOn` computes them.
-/

namespace GroupIso.W4Bridge

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg GroupIso.Deg2 GroupIso.Deg2.Alg
  GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 Matrix

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {f : CallSt} {gD : List (List ℕ)}

/-- The prime field of the call. -/
theorem field_p (hf : Pre f R) : f.1.field.p = R.p := by rw [hf.field]; rfl

theorem field_deg (hf : Pre f R) : f.1.field.deg = 1 := by rw [hf.field]; rfl

/-- `p^{d_i} ≤ budget`. -/
theorem pow_d_le (hf : Pre f R) {i : ℕ} (hi : i < nmod f) : R.p ^ f.1.d i ≤ f.1.budget := by
  have hb := hf.valid.budget
  rw [field_p hf, field_deg hf, one_mul] at hb
  refine le_trans (Nat.pow_le_pow_right hf.prime.pos ?_) hb
  rw [QTMTInst.d, List.getD_eq_getElem _ _ hi]
  exact List.le_sum_of_mem (List.getElem_mem _)

/-- **The decomposition of an active factor** into simple `H_D`-submodules. -/
theorem decomp_active [Fact R.p.Prime] (hmemb : MembOK' memb) (hf : Pre f R) (hgp : PermsOK f.1.m gD)
    (hle : genGroup f.1.m gD ≤ f.1.H) (hcore : CoreSub R f gD)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) {i : ℕ} (hi : i ∈ actIdx (nmData memb (f, gD))) :
    DInv (p := R.p) (f.1.d i) (θD hle ρ i)
        (simpleVecs R.p (f.1.d i) f.1.budget
          ((nmData memb (f, gD)).2.2.2.2.map fun r => r.getD i []))
        (facDec (nmData memb (f, gD)) i) ∧
      (facDec (nmData memb (f, gD)) i).1.length = f.1.d i ∧
      spanVecs (decFp R.p) (f.1.d i) (facDec (nmData memb (f, gD)) i).1 = ⊤ := by
  obtain ⟨hin, hk⟩ := mem_actIdx.1 hi
  have hin' : i < nmod f := hin
  have hinv := ginv_iff_invariant_gen (p := R.p) (θD hle ρ i) (length_mats f gD i)
    (decMat_mats hmemb hf hle hρ i) hgp
  obtain ⟨-, cp, π, hcp, hst, hrange, hnat⟩ := hcore ρ hρ
  obtain ⟨k, fac, dual, e, he⟩ := hnat ⟨i, hin'⟩ hk
  have hc := coverRel_core hle hrange (i := ⟨i, hin'⟩) hk he
  have hirr : IrredN (fun t x =>
      (Matrix.mulVecLin (natActD cp (fac t) (dual t) x)).toAddMonoidHom) :=
    fun t W hW => natActD_addIrreducible cp hcp hst (fac t) (dual t) W hW
  have hss : socle (θD hle ρ i) = ⊤ := socle_eq_top hc hirr
  have hfp : (nmData memb (f, gD)).1 = R.p := field_p hf
  have key := decomp_spec (pow_d_le hf hin') (θD hle ρ i) _ hinv hss
  unfold facDec
  rw [hfp]
  exact key

/-- **Every natural module is a simple invariant span with independent columns.** -/
theorem natBlock_facts [Fact R.p.Prime] (hmemb : MembOK' memb) (hf : Pre f R) (hgp : PermsOK f.1.m gD)
    (hle : genGroup f.1.m gD ≤ f.1.H) (hcore : CoreSub R f gD)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) {ib : ℕ × List FVec} (hib : ib ∈ natBlocks (nmData memb (f, gD))) :
    ib.1 ∈ actIdx (nmData memb (f, gD)) ∧
    LinearIndependent (ZMod R.p) (fun t : Fin ib.2.length => decVec (decFp R.p) (f.1.d ib.1) ib.2[t]) ∧
    IsSimpleSub (θD hle ρ ib.1) (spanVecs (decFp R.p) (f.1.d ib.1) ib.2) := by
  obtain ⟨i, b⟩ := ib
  obtain ⟨hi, j, hj, he⟩ := mem_natBlocks.1 hib
  obtain ⟨hD, -, -⟩ := decomp_active hmemb hf hgp hle hcore hρ hi
  simp only at he
  subst he
  exact ⟨hi, blkOf_li hD j, blkOf_simple hD hj⟩

/-- The natural module `k`. -/
abbrev blkK (memb : PermGrp × List ℕ → Option SLP) (f : CallSt) (gD : List (List ℕ)) (k : ℕ) :
    ℕ × List FVec :=
  (natBlocks (nmData memb (f, gD))).getD k (0, [])

theorem blkK_mem {k : ℕ} (hk : k < (natBlocks (nmData memb (f, gD))).length) :
    blkK memb f gD k ∈ natBlocks (nmData memb (f, gD)) := by
  rw [blkK, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _

/-- The dimension of the natural module `k`. -/
abbrev ndK (memb : PermGrp × List ℕ → Option SLP) (f : CallSt) (gD : List (List ℕ)) (k : ℕ) : ℕ :=
  (nmAlg memb (f, gD)).1.getD k 0

theorem ndK_eq {k : ℕ} (hk : k < (natBlocks (nmData memb (f, gD))).length) :
    (blkK memb f gD k).2.length = ndK memb f gD k := by
  show ((natBlocks (nmData memb (f, gD))).getD k (0, [])).2.length =
    ((natBlocks (nmData memb (f, gD))).map fun ib => ib.2.length).getD k 0
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

theorem length_natDims : (nmAlg memb (f, gD)).1.length = (natBlocks (nmData memb (f, gD))).length := by
  simp [nmAlg, nmCore]

/-- **The natural representations**: column matrices `C k` of the natural modules and matrices
`N k g` of `H_D` on them with `C k · N k g = ρ_i(g) · C k`, computed by `matOn` on the
generators. -/
theorem natBlockRep [Fact R.p.Prime] (hmemb : MembOK' memb) (hf : Pre f R) (hgp : PermsOK f.1.m gD)
    (hle : genGroup f.1.m gD ≤ f.1.H) (hcore : CoreSub R f gD)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) :
    ∃ (C : (k : ℕ) → Matrix (Fin (f.1.d (blkK memb f gD k).1)) (Fin (ndK memb f gD k)) (ZMod R.p))
      (N : (k : ℕ) → genGroup f.1.m gD →* Matrix (Fin (ndK memb f gD k)) (Fin (ndK memb f gD k))
        (ZMod R.p)),
      ∀ k < (natBlocks (nmData memb (f, gD))).length,
        Function.Injective (Matrix.mulVecLin (C k)) ∧
        LinearMap.range (Matrix.mulVecLin (C k)) =
          spanVecs (decFp R.p) (f.1.d (blkK memb f gD k).1) (blkK memb f gD k).2 ∧
        (∀ g, C k * N k g = θD hle ρ (blkK memb f gD k).1 g * C k) ∧
        ∀ g s, decMat (decFp R.p) (f.1.d (blkK memb f gD k).1) (f.1.d (blkK memb f gD k).1) s =
            θD hle ρ (blkK memb f gD k).1 g →
          decMat (decFp R.p) (ndK memb f gD k) (ndK memb f gD k)
            (matOn R.p (f.1.d (blkK memb f gD k).1) (blkK memb f gD k).2 s) = N k g := by
  have key : ∀ k, ∃ (C : Matrix (Fin (f.1.d (blkK memb f gD k).1)) (Fin (ndK memb f gD k))
        (ZMod R.p))
      (N : genGroup f.1.m gD →* Matrix (Fin (ndK memb f gD k)) (Fin (ndK memb f gD k)) (ZMod R.p)),
      k < (natBlocks (nmData memb (f, gD))).length →
        Function.Injective (Matrix.mulVecLin C) ∧
        LinearMap.range (Matrix.mulVecLin C) =
          spanVecs (decFp R.p) (f.1.d (blkK memb f gD k).1) (blkK memb f gD k).2 ∧
        (∀ g, C * N g = θD hle ρ (blkK memb f gD k).1 g * C) ∧
        ∀ g s, decMat (decFp R.p) (f.1.d (blkK memb f gD k).1) (f.1.d (blkK memb f gD k).1) s =
            θD hle ρ (blkK memb f gD k).1 g →
          decMat (decFp R.p) (ndK memb f gD k) (ndK memb f gD k)
            (matOn R.p (f.1.d (blkK memb f gD k).1) (blkK memb f gD k).2 s) = N g := by
    intro k
    by_cases hk : k < (natBlocks (nmData memb (f, gD))).length
    · obtain ⟨-, hli, hsimp⟩ := natBlock_facts hmemb hf hgp hle hcore hρ (blkK_mem hk)
      obtain ⟨C, N, h1, h2, h3, h4⟩ := blockRep (θD hle ρ (blkK memb f gD k).1) hli hsimp.1
        (ndK_eq hk)
      exact ⟨C, N, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, 1, fun h => absurd h hk⟩
  choose C N hCN using key
  exact ⟨C, N, fun k hk => hCN k hk⟩

end GroupIso.W4Bridge
