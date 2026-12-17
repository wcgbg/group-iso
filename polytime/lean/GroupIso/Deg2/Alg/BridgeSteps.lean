import GroupIso.Deg2.R4.JointAlg
import GroupIso.ThreeTensor.Alg.Interface
import GroupIso.Deg2.W4Bridge.NormalCore
import GroupIso.Deg2.W4Bridge.NatSpec3

/-!
# The local step of the cubic template: the normal core and the natural modules

`transport:joint-core`, `thm:deg3` (the local step of the proof of
`thm:deg3`: "Lemma `transport:joint-core` supplies the joint action `θ : H ↠ J`, its kernel `R₀`,
and the normal classical subgroup `D ⊴ J` … restricted to `D`, the current tensor presentation is
a direct sum of fixed copies of tensor products of at most three natural, dual, or recorded
twisted-natural factors"), `rewrite:step-local` (step R4(a) of `rewrite:common-algorithm`).

The local step on call states (`GroupIso.Deg2.Alg.deg3_local_bridge`) builds, at a prepared call
`f`, the data of a local call `ThreeTensor.Alg.LocInst` with base the instance `f.1` of the call.
Its kernel `R₀` (the pointwise stabilizer of the vectors of the factor modules,
`GroupIso.Deg2.R4b.kerGens`) and a transversal of `H_D` in `H` (coset enumeration,
`GroupIso.Deg2.R4.coset_reps`) are computed by proved algorithms. The two remaining parts are the
two steps of this file:

* `normal_core` (`transport:joint-core` with `D ⊴ J`): generators of the full preimage
  `H_D = θ⁻¹(D × 1)` of a normal classical subgroup `D ⊴ A` with `D × 1 ≤ J`, of index
  `p^{O(d)}` in `H` (`NormalCore`: the specification `R4.JointGens` of `R4.joint_gens`, together
  with `H_D ⊴ H` and `R₀ ≤ H_D`), for every threshold constant `C_*` above a universal constant
  (the paper fixes `C_*` sufficiently large, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`). Proved from the
  generators of a normal classical product (`GroupIso.W4Bridge.classical_gens_normal`,
  `Deg2/W4Bridge/NormalCore.lean`); `normal_core_large` is the same statement under its wave-4
  name.
* `natural_modules` (the natural coordinates of `thm:large-component`(1),(4) on the active
  factors): for a classical core `H_D` (`R4.CoreSub`), the natural modules of `D` as
  representations of `H_D` itself, with the classical structure, faithfulness on the active
  factors and the fixed-copies form of the tensor module (`NatOK`). Proved
  (`Deg2/W4Bridge/Nat*.lean`).

The cover `Ĥ` of `tensor:completing-equation-m` is `H_D` itself (`natLoc`): the natural modules of `D` that
occur as summands of the active factors are representations of `H_D`, since `H_D` acts on each
active factor through `D` (`R4.NatAct`).
-/

namespace GroupIso.Deg2.W3Bridge

open GroupIso.Deg2.Alg GroupIso.Deg2.R4 GroupIso.ThreeTensor.Alg Turing.MultiTapeTM

variable (R : RootPar)

/-- **The specification of `normal_core`** (`transport:joint-core`, `rewrite:step-local`, `thm:deg3`): listed
generators
of a subgroup `H_D ≤ H` that is a classical core of index at most `b₀! · p^{(c + c_stab b₀) d}`
(`R4.JointGens`), normal in `H`, and containing every element of `H` that acts trivially on all
factor modules (the kernel `R₀ = ker θ`; `H_D` is the full preimage of `D × 1`). -/
structure NormalCore (b0 cst : ℕ) (f : CallSt) (gD : List (List ℕ)) : Prop where
  joint : JointGens R b0 cst f gD
  normal : ∀ h ∈ f.1.H, ∀ k ∈ genGroup f.1.m gD, h * k * h⁻¹ ∈ genGroup f.1.m gD
  ker_le : ∀ ρ, f.1.RepOK (decFp R.p) ρ → ∀ h : f.1.H, (∀ i, ρ i h = 1) →
    h.1 ∈ genGroup f.1.m gD

/-- **The lifts of a normal classical product generate a normal classical core** (`transport:joint-core`, `thm:deg3`, `tensor:one-remaining-fibre`): from generators of a classical product `D ⊴ A`
(`W4Bridge.ClassGensN`), the list `W3R4.jgOf` (lifts of the generators of `D` by constructive
membership, and the kernel of the action on the factor modules) meets `NormalCore`. -/
theorem normalCore_jgOf {memb : PermGrp × List ℕ → Option SLP}
    {pws : PermGrp × List ℕ → ElemsOut} (hmemb : Alg2.MembOK' memb) (hpws : R4b.PwsOK pws)
    {R : RootPar} {f : CallSt} (hf : Pre f R) {cst b0 : ℕ} (hb : bnum f ≤ b0)
    {cg : CallSt → List FMat} (hcg : W4Bridge.ClassGensN R cst f (cg f)) :
    NormalCore R b0 cst f (W3R4.jgOf cg memb pws f) :=
  ⟨W3R4.jgOf_spec hmemb hpws hf hb hcg.classGens, W4Bridge.jgOf_normal hmemb hpws hf hcg,
    W4Bridge.jgOf_ker_le hmemb hpws hf hcg⟩

/-- **The normal classical core** (`transport:joint-core`, restated and proved `transport:r4-joint-classical-subgroup`, with `lem:joint-separation`; the
normal classical subgroup `D ⊴ J` of step R4(a) of `rewrite:common-algorithm`, `rewrite:step-local`, and of the local step of `thm:deg3`). On a prepared call with
`b ≤ b₀`:
compute the joint image `θ = (ρ_U, ρ_aux) : H ↠ J ≤ A × B` (as a permutation group on the vectors
of the factor modules, of degree `p^{O(d)}`), a classical subgroup `D ⊴ A` with `D × 1 ≤ J` in
natural coordinates (`thm:large-component`(2)–(4), with the threshold `T_cl = p^{C_* d}` read from
the stored `d`, `origDim`), and generators of the full preimage `H_D = θ⁻¹(D × 1)` (lifts of
generators of `D × 1` with `Cited.sims71_membership`, together with generators of `ker θ`).

Why it is true. Let `D = π(∏ G_i)` be the classical product of `Prepared`; it is normal in `A`.
Its factors are quasisimple (`Cited.kleidmanLiebeck90_classical_quasisimple`, stable range) with
nonalternating simple quotients of order above `T_cl`, while `transport:hereditary` (`Pre.hered`)
bounds the nonalternating simple sections of `B` by `T_cl`; so `D × 1 ≤ J`
(`R4.prepared_joint_core`). Its full preimage `H_D` is normal in `H` (as `D × 1 ⊴ J`), contains
`ker θ`, is a classical core (`R4.CoreSub`), and has index `[J : D × 1] ≤ [A : D] |B|`, with
`|B| ≤ s! · p^{c_stab d s}` and `s ≤ b ≤ b₀` (`R4.auxImage_card_le`, `R4.auxCount_le_bnum`). The
existence of such a subgroup is proved as `prepared_normal_core_exists`
(`Deg2/Alg/BridgeCore.lean`). The statement differs from `R4.joint_gens` only by the two
conclusions `H_D ⊴ H` and `ker θ ≤ H_D`, which the local step of `thm:deg3` uses
(`ThreeTensor.Alg.LocInst.Valid`; `tensor:removing-translations-action-kernel`: "Normality of `D` in `J` makes `𝔯 Q̄` invariant
under `J`"; `tensor:one-remaining-fibre`: the full inverse image in `H`, "including every generator of `R₀`").

The threshold constant `C_*` is taken above a universal constant `C₂`, as in the paper
(`matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`: `C_*` is sufficiently large; `T_cl = p^{C_* d}`). Proved
(`normalCore_jgOf`) by the algorithm of `R4.joint_gens` (`W3R4.jgOf`: lifts of the generators of
`D` and the kernel of the action on the factor modules), fed with generators of a classical
product `D` that is normal in `A` (`W4Bridge.classical_gens_normal`): the recomputed product
`W3R4.selAlg` is the classical product of `Prepared` itself (`W3R4.selAlg_spec_wit_eq`) when
`C_* ≥ C₂` (`W3R4.index_univ`, from `lem:multiplicity-bound`). -/
theorem normal_core : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ r b0 cst kap cstab : ℕ,
    ∃ ng : CallSt → List (List ℕ), ComputableInPolyTime ng encCallSt encPermLs ∧
      ∀ R : RootPar, R.r = r → R.kap = kap → R.cstab = cstab → R.Cstar = Cstar → R.Bounds →
        ∀ f, Pre f R → Prepared f R cst → bnum f ≤ b0 → NormalCore R b0 cst f (ng f) := by
  obtain ⟨C₂, hC₂⟩ := W4Bridge.classical_gens_normal
  refine ⟨C₂, fun Cstar hC r b0 cst kap cstab => ?_⟩
  obtain ⟨cg, hcgPT, hcg⟩ := hC₂ Cstar hC cst
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  obtain ⟨pws, hpwsPT, hpws⟩ := Cited.sims71_pointwiseStabilizer
  exact ⟨W3R4.jgOf cg memb pws, W3R4.jgOf_polyTime hcgPT hmembPT hpwsPT,
    fun R _ _ _ hC' hB f hf hp hb => normalCore_jgOf (fun G σ hG hσ => hmemb G σ hG hσ)
      (fun G A hG hA => hpws G A hG hA) hf hb (hcg R hC' hB f hf hp)⟩

/-- **`normal_core` for a large threshold constant**: the statement of `normal_core` (kept under
this name since wave 4). -/
theorem normal_core_large : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ r b0 cst kap cstab : ℕ,
    ∃ ng : CallSt → List (List ℕ), ComputableInPolyTime ng encCallSt encPermLs ∧
      ∀ R : RootPar, R.r = r → R.kap = kap → R.cstab = cstab → R.Cstar = Cstar → R.Bounds →
        ∀ f, Pre f R → Prepared f R cst → bnum f ≤ b0 → NormalCore R b0 cst f (ng f) :=
  normal_core

/-- The local call with cover `Ĥ = H_D` (`cm = m`, `cGens = cImg = gD`) and natural modules `o`;
the kernel and the transversal are left empty (they do not enter `NatOK`). -/
def natLoc (f : CallSt) (gD : List (List ℕ)) (o : List ℕ × List (List FMat)) : LocInst :=
  ⟨f.1, [], gD, [], f.1.m, gD, gD, o.1, o.2⟩

/-- **The specification of `natural_modules`** (`thm:deg3`, `tensor:completing-equation-m`): with cover
`Ĥ = H_D = ⟨gD⟩` acting through the inclusion, `o = (natDims, natReps)` lists well-formed matrices
of the generators on natural modules `X_k = F_p^{natDims[k]}` such that

* the joint action of `H_D` on `⊕_k X_k` is the natural action of an explicit central product of
  classical groups in the stable range (`LocInst.ClassicalOK`, natural or dual modules);
* an element of `H_D` acting trivially on every `X_k` acts trivially on every factor module of
  the call (the `X_k` exhaust the active factors, and `H_D` fixes the auxiliary modules);
* restricted to `H_D`, the tensor module of the call is a direct sum of fixed copies of tensor
  products of at most three factors `X_k` or their duals (`LocInst.FixedCopiesOK`);
* `p^{Σ dim X_k} ≤ budget`. -/
structure NatOK (f : CallSt) (gD : List (List ℕ)) (o : List ℕ × List (List FMat)) : Prop where
  natReps_len : o.2.length = gD.length
  natReps_wf : ∀ r ∈ o.2, r.length = o.1.length ∧
    ∀ k < o.1.length, WellFormedMat f.1.field.p 1 ((natLoc f gD o).nd k) ((natLoc f gD o).nd k)
      (r.getD k [])
  natRep : ∃ ρN, (natLoc f gD o).NatRepOK ρN
  faithful : ∀ ρN, (natLoc f gD o).NatRepOK ρN → ∀ g : (natLoc f gD o).Hc,
    (∀ k < o.1.length, ρN k g = 1) → ∀ ρ, f.1.RepOK (decFp f.1.field.p) ρ →
      ∀ h : f.1.H, h.1 = g.1 → ∀ i, ρ i h = 1
  classical : ∃ cp : CentralProductPres, cp.Valid f.1.field.p ∧ (∀ F ∈ cp.factors, F.Stable) ∧
    ∀ ρN, (natLoc f gD o).NatRepOK ρN → (natLoc f gD o).ClassicalOK ρN cp
  fixedCopies : ∃ natShape : TensorShape, natShape.degree ≤ 3 ∧
    (∀ c ∈ natShape, ∀ x ∈ c, x.idx < o.1.length) ∧
    ∀ ρ, f.1.RepOK (decFp f.1.field.p) ρ → ∀ ρN, (natLoc f gD o).NatRepOK ρN →
      ∀ κ, (natLoc f gD o).CoverOK κ → (natLoc f gD o).FixedCopiesOK natShape ρ ρN κ
  natBudget : f.1.field.p ^ o.1.sum ≤ f.1.budget

/-- **The natural modules computed by `W4Bridge.nmAlg` meet `NatOK`** (`thm:deg3`, `tensor:completing-equation-m`), from the decomposition of the active factors into simple `H_D`-submodules and the
irreducibility of the natural modules over `F_p` (`W4Bridge.natRep_addIrreducible`). -/
theorem natOK_nmAlg {memb : PermGrp × List ℕ → Option SLP} (hmemb : Alg2.MembOK' memb)
    {R : RootPar} (hr : R.r ≤ 3) {f : CallSt} {gD : List (List ℕ)} (hf : Pre f R)
    (hgp : PermsOK f.1.m gD) (hle : genGroup f.1.m gD ≤ f.1.H) (hcore : CoreSub R f gD) :
    NatOK f gD (W4Bridge.nmAlg memb (f, gD)) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  obtain ⟨⟨⟨p0, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  obtain ⟨ρ, hρ⟩ := hf.valid.rep
  refine ⟨W4Bridge.natReps_len, W4Bridge.natReps_wf hf, ?_, ?_, ?_, ?_,
    W4Bridge.natBudget hmemb hf hgp hle hcore⟩
  · obtain ⟨C, N', hN', -⟩ := W4Bridge.natBlockRep' hmemb hf hgp hle hcore hρ
    exact ⟨N', hN'⟩
  · intro ρN hρN g hg ρ' hρ' h hh i
    exact W4Bridge.natFaithful hmemb hf hgp hle hcore ρN hρN g hg ρ' hρ' h hh i
  · obtain ⟨cp, hcp, hst, hcl⟩ := W4Bridge.natClassical hmemb hf hgp hle hcore
    exact ⟨cp, hcp, hst, fun ρN hρN => hcl ρN hρN⟩
  · refine ⟨W4Bridge.natShape memb _ gD, W4Bridge.natShape_degree hf hr, W4Bridge.natShape_idx,
      fun ρ' hρ' ρN hρN κ hκ => ?_⟩
    exact W4Bridge.natFixedCopies hmemb hf hgp hle hcore hρ' ρN hρN κ hκ

/-- **The natural modules of a classical core** (the natural coordinates of
`thm:large-component`(1),(4), `thm:large-component`, on the active factors of a call,
as in `transport:joint-core`; used in the local step of `thm:deg3`, with the cover convention of `tensor:completing-equation-m`). For a call with at most three
positions and a classical core `H_D = ⟨gD⟩ ≤ H` (`R4.CoreSub`): decompose every active factor,
as a module for `H_D`, into its natural and dual summands, and list the matrices of the
generators of `H_D` on these summands (`NatOK`).

Why it is true. By `R4.CoreSub`, `H_D` fixes the auxiliary modules, and acts on each active
factor `U_i`, through `D = π(∏ G_i)`, as a direct sum `⊕_t X_{i,t}` of natural or dual modules of
the factors (`R4.NatAct`); the kernel of `π` acts trivially on `U_i`, so each `X_{i,t}` is an
`H_D`-module, and `Ĥ = H_D` needs no further cover. Taking all `X_{i,t}` as the natural modules,
`H_D` acts on them as `∏ G_i` does, an element acting trivially on all of them acts trivially on
every factor module, and distributing the tensor products over the direct sums (the auxiliary
factors becoming fixed copies) presents the tensor module of degree at most three as fixed copies
of tensor products of at most three `X_{i,t}`; `Σ dim X_{i,t} = v ≤ Σ d_i` and
`p^{Σ d_i} ≤ budget`. The natural modules of the classical groups in the stable range are
irreducible over `F_p`, so the summands can be found by splitting `U_i` into irreducible
`H_D`-submodules (spinning vectors; `p^{d_i} ≤ budget`), or read off from the recognition.

Proved (`natOK_nmAlg`) with the algorithm `W4Bridge.nmAlg` (`Deg2/W4Bridge/NatAlg.lean`): the
matrices of the generators of `H_D` on the factor modules (membership programs,
`Cited.sims71_membership`), a decomposition of every active factor into simple
`H_D`-submodules (`GroupIsoSec.ModAlg.decomp`, `group:finding-the-socle`), and the matrices on the
summands (`MatrixGroup.Alg.matOn`). The active factors are semisimple and their simple summands
are natural or dual modules (`W4Bridge.socle_eq_top`, `W4Bridge.simple_iso`), by the
irreducibility of the natural modules over `F_p` (`W4Bridge.natRep_addIrreducible`, root
elements with a parameter); fixed copies by the similarity calculus `W4Bridge.SimFam`
(`W4Bridge.natFixedCopies`). -/
theorem natural_modules :
    ∃ nm : CallSt × List (List ℕ) → List ℕ × List (List FMat),
      ComputableInPolyTime nm (encPair encCallSt encPermLs)
        (encPair (encList encUnary) (encList (encList QTMTInst.encFMat))) ∧
      ∀ R : RootPar, R.r ≤ 3 → ∀ f gD, Pre f R → PermsOK f.1.m gD →
        genGroup f.1.m gD ≤ f.1.H → CoreSub R f gD → NatOK f gD (nm (f, gD)) := by
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  exact ⟨W4Bridge.nmAlg memb, W4Bridge.nmAlg_polyTime hmembPT,
    fun R hr f gD hf hgp hle hcore => natOK_nmAlg (fun G σ hG hσ => hmemb G σ hG hσ) hr hf hgp hle
      hcore⟩

end GroupIso.Deg2.W3Bridge
