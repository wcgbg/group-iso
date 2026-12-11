import GroupIso.Deg2.R4.CoreGens

/-!
# The normal classical core: generators of a normal classical product

`transport:joint-core` (restated and proved `transport:r4-joint-classical-subgroup`), `rewrite:step-local` (step
R4(a) of `rewrite:common-algorithm`: "Lemma `transport:joint-core` gives a normal classical
subgroup `D ⊴ J`"), `transport:structural-guarantees-recursive-data` ("the full selected classical product `D ⊴ A`"), `thm:deg3` (the
local step of the proof of `thm:deg3`).

The sub-step `GroupIso.Deg2.W3Bridge.normal_core` asks for generators of the full preimage
`H_D = θ⁻¹(D × 1)` of a classical product `D` that is *normal* in the image `A` of the group on
the active factors. `R4.joint_gens` computes `H_D` from the generators of a classical product
(`W3R4.classical_gens`, `W3R4.ClassGens`) whose specification does not record normality. This
file records it:

* `ClassGensN`: `ClassGens` together with `D ⊴ A`;
* `selAlg_specN`, `selAlg_specN_large`: the recomputed classical product `W3R4.selAlg` (the
  components of `A` whose simple central quotients have order above `T_cl = p^{C_* d}`) is the
  classical product `D ⊴ A` of `Prepared` itself (`W3R4.selAlg_spec_wit_eq`), so it is normal,
  when `c ≤ C_*` or `C_* ≥ C₂` (`W3R4.index_univ`, the regime of the paper);
* `classical_gens_normal`, `classical_gens_normal_large`: the computation of `ClassGensN` for
  every threshold constant `C_* ≥ C₂` (the paper fixes `C_*` sufficiently large, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`);
* `jgOf_normal`, `jgOf_ker_le`: the generators `W3R4.jgOf` of `H_D` (lifts of the generators of `D`
  and the kernel of the action on the factor modules) generate a normal subgroup of `H`
  containing every element acting trivially on the factor modules.
-/

namespace GroupIso.W4Bridge

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.W3R4 GroupIso.MatrixGroup Matrix Turing.MultiTapeTM

section Defs

variable (R : RootPar)

/-- **Generators of a normal classical product** (`transport:structural-guarantees-recursive-data`, `rewrite:step-local`): `ClassGens`
(the listed matrices are the block-diagonal matrices of generators `x_1, …, x_k` of a classical
product `D` of the call), with `D` normal in the image `A` of the group on the active factors. -/
def ClassGensN (cst : ℕ) (f : CallSt) (out : List FMat) : Prop :=
  ∀ ρ, f.1.RepOK (decFp R.p) ρ → ∃ xs : List (ActTgt R f),
    List.Forall₂ (fun X x => decMat (decFp R.p) (dimSum f.1.dims) (dimSum f.1.dims) X =
      bdMat R.p f.1 (actFam R f x)) out xs ∧
    ClassWit R cst f ρ (Subgroup.closure {x | x ∈ xs}) ∧
    ∀ a ∈ (actImage f R ρ).range, ∀ x ∈ Subgroup.closure {x | x ∈ xs},
      a * x * a⁻¹ ∈ Subgroup.closure {x | x ∈ xs}

end Defs

variable {R : RootPar}

/-- `ClassGensN` implies `ClassGens`. -/
theorem ClassGensN.classGens {cst : ℕ} {f : CallSt} {out : List FMat}
    (h : ClassGensN R cst f out) : ClassGens R cst f out := fun ρ hρ => by
  obtain ⟨xs, h1, h2, -⟩ := h ρ hρ
  exact ⟨xs, h1, h2⟩

/-! ### The recomputed classical product is normal -/

section Sel

variable {layA : MatGrpInst → LayerOut} {ordA : PermGrp → ℕ}

/-- **The recomputed classical product is the normal classical product of `Prepared`** (`transport:structural-guarantees-recursive-data`, `rewrite:step-local`), when its index bound is at most the threshold: if for every representation
the classical product `D ⊴ A` of `Prepared` has index at most `T_cl = p^{C_* d}`, the matrices
listed by `selAlg` are those of generators of `D` itself, which is normal in `A`. -/
theorem selAlg_specN_of_index (hlay : ∀ I : MatGrpInst, I.Valid → LayerSpec I.H (layA I))
    (hord : ∀ G : PermGrp, G.Valid → ordA G = Nat.card G.G) {cst : ℕ} {f : CallSt}
    (hf : Pre f R) (hp : Prepared f R cst)
    (hT : ∀ ρ, f.1.RepOK (decFp R.p) ρ → ∀ (cp : CentralProductPres)
      (π : cp.Cover →* ActTgt R f), cp.Valid R.p →
      (∀ F ∈ cp.factors, F.Stable ∧
        GroupIso.Deg2.IsNonalternating (↥F.group ⧸ Subgroup.center ↥F.group) ∧
        R.p ^ (R.Cstar * R.d) < Nat.card (↥F.group ⧸ Subgroup.center ↥F.group)) →
      π.range ≤ (actImage f R ρ).range →
      (∀ a ∈ (actImage f R ρ).range, ∀ x ∈ π.range, a * x * a⁻¹ ∈ π.range) →
      (π.range.subgroupOf (actImage f R ρ).range).index ≤ R.p ^ (cst * R.d) →
      NatAct R f cp π →
      (π.range.subgroupOf (actImage f R ρ).range).index ≤ R.p ^ (R.Cstar * R.d)) :
    ClassGensN R cst f (selAlg layA ordA R.Cstar f) := by
  intro ρ hρ
  obtain ⟨cp, π, hcp, hfac, hle, hnorm, hidx, hnat⟩ := hp ρ hρ
  obtain ⟨xs, h1, h2, h3⟩ := selAlg_spec_wit_eq hlay hord hf hρ hcp hfac hle hnorm hidx hnat
    (hT ρ hρ cp π hcp hfac hle hnorm hidx hnat)
  refine ⟨xs, h1, h2, ?_⟩
  rw [h3]
  exact hnorm

/-- **The recomputed classical product is normal, for `c ≤ C_*`** (`transport:structural-guarantees-recursive-data`, `rewrite:step-local`; as `W3R4.selAlg_spec`). -/
theorem selAlg_specN (hlay : ∀ I : MatGrpInst, I.Valid → LayerSpec I.H (layA I))
    (hord : ∀ G : PermGrp, G.Valid → ordA G = Nat.card G.G) {cst : ℕ}
    (hcst : cst ≤ R.Cstar) {f : CallSt} (hf : Pre f R) (hp : Prepared f R cst) :
    ClassGensN R cst f (selAlg layA ordA R.Cstar f) :=
  selAlg_specN_of_index hlay hord hf hp fun _ _ _ _ _ _ _ _ hidx _ =>
    hidx.trans (Nat.pow_le_pow_right hf.prime.pos (Nat.mul_le_mul_right _ hcst))

/-- **The recomputed classical product is normal, for `C_* ≥ C₂`** (`transport:structural-guarantees-recursive-data`, `rewrite:step-local`, with `lem:multiplicity-bound` through `W3R4.index_univ`; as
`W3R4.selAlg_spec_large`). -/
theorem selAlg_specN_large (hlay : ∀ I : MatGrpInst, I.Valid → LayerSpec I.H (layA I))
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
    (hC : C₂ ≤ R.Cstar) (hB : R.Bounds) {cst : ℕ} {f : CallSt} (hf : Pre f R)
    (hp : Prepared f R cst) : ClassGensN R cst f (selAlg layA ordA R.Cstar f) :=
  selAlg_specN_of_index hlay hord hf hp fun ρ hρ cp π hcp hfac hle hnorm _ hnat =>
    hC₂ R hC hB f hf ρ hρ cp π hcp hfac hle hnorm hnat

end Sel

/-- **The normal classical product of a prepared call** (step R4(a) of `rewrite:common-algorithm`,
`rewrite:step-local`; `D` is "the full selected classical product `D ⊴ A`", `transport:structural-guarantees-recursive-data`;
the threshold constant `C_*` is sufficiently large, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`): there is
`C₂` such that for every `C_* ≥ C₂` and every `c`, on a prepared call, block-diagonal matrices of
generators of a classical product `D ⊴ A` of the call (`ClassGensN`) are computable in
polynomial time, by `selAlg` (`selAlg_specN_large`, with `C₂` the constant of
`W3R4.index_univ`, from `lem:multiplicity-bound`). The case `c ≤ C_*` is `selAlg_specN`. -/
theorem classical_gens_normal : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ cst : ℕ,
    ∃ cg : CallSt → List FMat,
      ComputableInPolyTime cg encCallSt (encList QTMTInst.encFMat) ∧
      ∀ R : RootPar, R.Cstar = Cstar → R.Bounds → ∀ f, Pre f R → Prepared f R cst →
        ClassGensN R cst f (cg f) := by
  obtain ⟨C₂, hC₂⟩ := index_univ
  obtain ⟨layA, hlayPT, hlay⟩ := MatrixGroup.app_matrix_layer
  obtain ⟨ordA, hordPT, hord⟩ := Cited.sims71_order
  refine ⟨C₂, fun Cstar hC cst => ⟨selAlg layA ordA Cstar, selAlg_polyTime Cstar hlayPT hordPT,
    fun R hRC hB f hf hp => ?_⟩⟩
  subst hRC
  exact selAlg_specN_large hlay hord hC₂ hC hB hf hp

/-- **The normal classical product for a large threshold constant**: the statement of
`classical_gens_normal` (kept under this name since wave 4). -/
theorem classical_gens_normal_large : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ cst : ℕ,
    ∃ cg : CallSt → List FMat,
      ComputableInPolyTime cg encCallSt (encList QTMTInst.encFMat) ∧
      ∀ R : RootPar, R.Cstar = Cstar → R.Bounds → ∀ f, Pre f R → Prepared f R cst →
        ClassGensN R cst f (cg f) :=
  classical_gens_normal

/-! ### The preimage of a normal classical product -/

section Preimage

variable {f : CallSt} {memb : PermGrp × List ℕ → Option SLP} {pws : PermGrp × List ℕ → ElemsOut}
  {cg : CallSt → List FMat}

/-- **The generated subgroup is the preimage of `D × 1`** (`transport:joint-core`), for one
representation, from `ClassGensN`. -/
theorem jgOf_genGroup_N (hmemb : MembOK' memb) (hpws : PwsOK pws) (hf : Pre f R) {cst : ℕ}
    (hcg : ClassGensN R cst f (cg f))
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) : ∃ D : Subgroup (ActTgt R f),
      (∀ a ∈ (actImage f R ρ).range, ∀ x ∈ D, a * x * a⁻¹ ∈ D) ∧
      genGroup f.1.m (jgOf cg memb pws f) =
        (D.comap (actImage f R ρ) ⊓ (auxImage f R ρ).ker).map f.1.H.subtype := by
  obtain ⟨xs, hxs, hw, hnorm⟩ := hcg ρ hρ
  obtain ⟨cp, π, hcp, hfac, hle, -, -, hπD⟩ := id hw
  have hsep : Subgroup.closure {x | x ∈ xs} ≤ (auxImage f R ρ).ker.map (actImage f R ρ) :=
    hπD ▸ range_le_map_ker hf hρ hcp hfac hle
  exact ⟨_, hnorm, (jgOf_genGroup hmemb hpws hf hρ hxs hsep).2⟩

/-- **`H_D ⊴ H`** (`tensor:removing-translations-action-kernel`, `tensor:one-remaining-fibre`): the subgroup generated by `jgOf` is normal in
the group of the call, since `D ⊴ A`. -/
theorem jgOf_normal (hmemb : MembOK' memb) (hpws : PwsOK pws) (hf : Pre f R) {cst : ℕ}
    (hcg : ClassGensN R cst f (cg f)) :
    ∀ h ∈ f.1.H, ∀ k ∈ genGroup f.1.m (jgOf cg memb pws f),
      h * k * h⁻¹ ∈ genGroup f.1.m (jgOf cg memb pws f) := by
  obtain ⟨ρ, hρ⟩ := hf.valid.rep
  obtain ⟨D, hnorm, hgen⟩ := jgOf_genGroup_N hmemb hpws hf hcg hρ
  intro h hh k hk
  rw [hgen] at hk ⊢
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hk
  refine ⟨⟨h, hh⟩ * s * ⟨h, hh⟩⁻¹, ⟨?_, ?_⟩, rfl⟩
  · show actImage f R ρ (⟨h, hh⟩ * s * ⟨h, hh⟩⁻¹) ∈ D
    rw [map_mul, map_mul, map_inv]
    exact hnorm _ ⟨_, rfl⟩ _ hs1
  · show auxImage f R ρ (⟨h, hh⟩ * s * ⟨h, hh⟩⁻¹) = 1
    rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 hs2, mul_one, mul_inv_cancel]

/-- **`R₀ ≤ H_D`** (`tensor:one-remaining-fibre`: the full inverse image in `H`, "including every
generator of `R₀`"): every element of the group of the call acting trivially on all factor
modules lies in the subgroup generated by `jgOf`. -/
theorem jgOf_ker_le (hmemb : MembOK' memb) (hpws : PwsOK pws) (hf : Pre f R) {cst : ℕ}
    (hcg : ClassGensN R cst f (cg f)) :
    ∀ ρ, f.1.RepOK (decFp R.p) ρ → ∀ h : f.1.H, (∀ i, ρ i h = 1) →
      h.1 ∈ genGroup f.1.m (jgOf cg memb pws f) := by
  intro ρ hρ h hh
  obtain ⟨D, -, hgen⟩ := jgOf_genGroup_N hmemb hpws hf hcg hρ
  rw [hgen]
  have hk : h ∈ fullKer ρ := (mem_fullKer_iff hf h).2 hh
  refine ⟨h, ⟨?_, hk.2⟩, rfl⟩
  show actImage f R ρ h ∈ D
  rw [MonoidHom.mem_ker.1 hk.1]
  exact D.one_mem

end Preimage

end GroupIso.W4Bridge
