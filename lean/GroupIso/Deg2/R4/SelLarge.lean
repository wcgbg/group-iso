import GroupIso.Deg2.R4.SelAlg
import GroupIso.Deg2.R4.StableClassical
import GroupIso.Deg2.R2b.IndexMain

/-!
# The recomputed classical product for a large threshold constant

`matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data` (`C_*` is chosen sufficiently large), with
`lem:multiplicity-bound` (proof of `lem:multiplicity-bound`). `selAlg` uses
`MatrixGroup.app_matrix_layer` to compute components and their central quotients.

For a classical product `D = π(∏ G_i) ⊴ A` with the properties of `Prepared`, the index `[A : D]`
is at most `p^{c_U d}` for a universal constant `c_U` (`GroupIso.Deg2.R2bIndex.selected_index_aux`,
the argument of `lem:multiplicity-bound`), whatever the index bound `c` stored in `Prepared`
(`index_univ`). So when `C_* ≥ C₂ = max(C₁, c_U)`, the threshold `T_cl = p^{C_* d}` separates the
factors of `D` from the other components of `A` for every `c`, and `selAlg` computes `D`
(`classical_gens_large`). This is the regime of the paper.
-/

namespace GroupIso.Deg2.W3R4

open GroupIso.Deg2.Alg GroupIso.Deg2.R4 GroupIso.Deg2.R4b GroupIso.MatrixGroup Matrix
  Turing.MultiTapeTM

/-- **The universal index bound** (`lem:multiplicity-bound`, through
`GroupIso.Deg2.R2bIndex.selected_index_aux`): there is `C₂` such that for `C_* ≥ C₂`, every
classical product `D = π(∏ G_i)` of a call with the properties of `Prepared` has index at most
`T_cl = p^{C_* d}` in the image `A` of the group on the active factors. -/
theorem index_univ : ∃ C₂ : ℕ, ∀ R : RootPar, C₂ ≤ R.Cstar → R.Bounds → ∀ f, Pre f R →
    ∀ ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p),
    f.1.RepOK (decFp R.p) ρ → ∀ (cp : CentralProductPres) (π : cp.Cover →* ActTgt R f),
    cp.Valid R.p →
    (∀ F ∈ cp.factors, F.Stable ∧
      GroupIso.Deg2.IsNonalternating (↥F.group ⧸ Subgroup.center ↥F.group) ∧
      R.p ^ (R.Cstar * R.d) < Nat.card (↥F.group ⧸ Subgroup.center ↥F.group)) →
    π.range ≤ (actImage f R ρ).range →
    (∀ a ∈ (actImage f R ρ).range, ∀ x ∈ π.range, a * x * a⁻¹ ∈ π.range) →
    NatAct R f cp π →
    (π.range.subgroupOf (actImage f R ρ).range).index ≤ R.p ^ (R.Cstar * R.d) := by
  obtain ⟨C₁, hC₁⟩ := GroupIso.Deg2.R2bIndex.selected_index_aux
  obtain ⟨cU, hU⟩ := hC₁ C₁ le_rfl
  refine ⟨max C₁ cU, fun R hC hB f hf ρ hρ cp π hcp hfac hle hnorm hnat => ?_⟩
  have hp := hf.prime
  have hv : vOf f ≤ R.d := vOf_le_d hf hB.one_le_kap
  have hT : ∀ t : cp.ι, (cp.factors[t]).field.Valid ∧ (cp.factors[t]).field.p = R.p ∧
      IsClassicalMatrixGroup 64 32 (cp.factors[t]).group ∧
      R.p ^ (C₁ * R.d) < Nat.card (↥(cp.factors[t]).group ⧸
        Subgroup.center ↥(cp.factors[t]).group) := by
    intro t
    have hF : cp.factors[t] ∈ cp.factors := List.getElem_mem _
    obtain ⟨hFv, hFp⟩ := hcp.factors _ hF
    obtain ⟨hst, -, hbig⟩ := hfac _ hF
    set F := cp.factors[t]
    have : Fact F.field.p.Prime := ⟨hFv.field.prime⟩
    have : Fact (Irreducible F.field.toPoly) := ⟨hFv.field.irreducible⟩
    have : Module.Finite (ZMod F.field.p) F.K := Module.Finite.of_basis (FqLA.powBasis hFv.field)
    have : Finite F.K := Module.finite_of_finite (ZMod F.field.p)
    let _ : Fintype F.K := Fintype.ofFinite F.K
    refine ⟨hFv.field, hFp, isClassical_stable F hFv hst, lt_of_le_of_lt ?_ hbig⟩
    exact Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) hC))
  have hbound := hU R.p R.d hp (nmod f) f.1.d (fun i => kindOf f i = 0)
    (by unfold vOf at hv; convert hv) (actImage f R ρ).range
    (by
      rintro a ⟨h, rfl⟩ i hi
      simp [actImage, hi])
    cp.factors.length (fun t => (cp.factors[t]).field) (fun t => (cp.factors[t]).n)
    (fun t => (cp.factors[t]).group) π hT hle hnorm
    (by
      intro i hi
      obtain ⟨m', fac, dual, e, he⟩ := hnat i hi
      refine ⟨m', fac, dual, e, fun x v => ?_⟩
      rw [he x v]
      funext s
      congr 1)
  exact hbound.trans (Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_right _
    (le_trans (le_max_right _ _) hC)))

/-- **The recomputed classical product is correct for a large threshold constant**: for
`C_* ≥ C₂` (`index_univ`) and every index bound `c`, on a prepared call the matrices listed by
`selAlg` are the block-diagonal matrices of generators of the classical product `D` of
`Prepared` (`ClassGens`). -/
theorem selAlg_spec_large {layA : MatGrpInst → LayerOut} {ordA : PermGrp → ℕ}
    (hlay : ∀ I : MatGrpInst, I.Valid → LayerSpec I.H (layA I))
    (hord : ∀ G : PermGrp, G.Valid → ordA G = Nat.card G.G) {C₂ : ℕ}
    (hC₂ : ∀ R : RootPar, C₂ ≤ R.Cstar → R.Bounds → ∀ f, Pre f R →
      ∀ ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p),
      f.1.RepOK (decFp R.p) ρ → ∀ (cp : CentralProductPres) (π : cp.Cover →* ActTgt R f),
      cp.Valid R.p →
      (∀ F ∈ cp.factors, F.Stable ∧
        GroupIso.Deg2.IsNonalternating (↥F.group ⧸ Subgroup.center ↥F.group) ∧
        R.p ^ (R.Cstar * R.d) < Nat.card (↥F.group ⧸ Subgroup.center ↥F.group)) →
      π.range ≤ (actImage f R ρ).range →
      (∀ a ∈ (actImage f R ρ).range, ∀ x ∈ π.range, a * x * a⁻¹ ∈ π.range) →
      NatAct R f cp π →
      (π.range.subgroupOf (actImage f R ρ).range).index ≤ R.p ^ (R.Cstar * R.d))
    {R : RootPar} (hC : C₂ ≤ R.Cstar) (hB : R.Bounds) {cst : ℕ} {f : CallSt} (hf : Pre f R)
    (hp : Prepared f R cst) : ClassGens R cst f (selAlg layA ordA R.Cstar f) := by
  intro ρ hρ
  obtain ⟨cp, π, hcp, hfac, hle, hnorm, hidx, hnat⟩ := hp ρ hρ
  exact selAlg_spec_wit hlay hord hf hρ hcp hfac hle hnorm hidx hnat
    (hC₂ R hC hB f hf ρ hρ cp π hcp hfac hle hnorm hnat)

/-- **The classical product of a prepared call, for a large threshold constant** (step R4(a),
`rewrite:step-local`, with `C_*` sufficiently large as in `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`): there
is `C₂` such that for every `C_* ≥ C₂` and every `c`, the classical product of a prepared call is
computable in polynomial time (`ClassGens`), by `selAlg`. -/
theorem classical_gens_large : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ cst : ℕ, ∃ cg : CallSt → List FMat,
    ComputableInPolyTime cg encCallSt (encList QTMTInst.encFMat) ∧
    ∀ R : RootPar, R.Cstar = Cstar → R.Bounds → ∀ f, Pre f R → Prepared f R cst →
      ClassGens R cst f (cg f) := by
  obtain ⟨C₂, hC₂⟩ := index_univ
  obtain ⟨layA, hlayPT, hlay⟩ := MatrixGroup.app_matrix_layer
  obtain ⟨ordA, hordPT, hord⟩ := Cited.sims71_order
  refine ⟨C₂, fun Cstar hC cst => ⟨selAlg layA ordA Cstar, selAlg_polyTime Cstar hlayPT hordPT,
    fun R hRC hB f hf hp => ?_⟩⟩
  subst hRC
  exact selAlg_spec_large hlay hord hC₂ hC hB hf hp

end GroupIso.Deg2.W3R4
