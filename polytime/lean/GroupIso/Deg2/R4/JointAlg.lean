import GroupIso.Deg2.R4.Core
import GroupIso.Deg2.R4.Cosets
import GroupIso.Deg2.R4.CallBudget
import GroupIso.Deg2.R4.CoreGens

/-!
# Step R4(a): the classical core and its cosets

`rewrite:step-local` (step R4(a) of `rewrite:common-algorithm`), `transport:joint-core` (proof of `transport:joint-core`: "a complete list of coset representatives for `J/D`, with lifts to `H`, can be
computed in this time"). The sub-step `joint_core`, stated (like `joint_gens`) for every
threshold constant `C_*` above a universal constant `C₂` (the paper fixes `C_*` sufficiently
large, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`), is assembled from two algorithmic steps:

* `joint_gens` (proved, `Deg2/R4/CoreGens.lean`): generators of the preimage `H_D` of the
  classical core `D × 1 ≤ J`, a classical core of index at most `b₀! · p^{(c + c_stab b₀) d}` in
  `H` (`JointGens`): lifts of generators of `D` by constructive membership in the action on the
  vectors, and the kernel of the action on the factor modules. `D` is recomputed from the
  components of the image on the active factors (`GroupIso.Deg2.W3R4.classical_gens`,
  `Deg2/R4/SelAlg.lean`, through `MatrixGroup.app_matrix_layer`);
* `coset_reps` (proved, `Deg2/R4/Cosets.lean`): for permutation groups `K ≤ H ≤ Sym(m)` given
  by generators, with `[H : K] ≤ N` and `N` in unary, a complete list of left coset
  representatives of `K` in `H` (coset enumeration with membership tests in `K`).

The index bound `N = b₀! · budget^{c + c_stab b₀}` is read from the call (`p^d ≤ budget`), so the
enumeration runs in polynomial time on every input.
-/

namespace GroupIso.Deg2.R4

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-- **The preimage of the classical core** (step R4(a) of `rewrite:common-algorithm`, `rewrite:step-local`; `transport:joint-core`, proof of `transport:joint-core`, with `lem:joint-separation`). There is `C₂` such that for every threshold constant `C_* ≥ C₂` (the paper fixes
`C_*` sufficiently large, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`) the following is computable in
polynomial time. On a prepared call with `b ≤ b₀`:
compute the joint image `θ = (ρ_U, ρ_aux) : H ↠ J ≤ A × B` (as a permutation group on the vectors
of the factor modules, of degree `p^{O(d)}`), a classical subgroup `D ⊴ A` with `D × 1 ≤ J` and
natural coordinates (`thm:large-component`(2)–(4), with the threshold `T_cl = p^{C_* d}` read
from the stored `d`, `origDim`), and generators of the full preimage `H_D = θ⁻¹(D × 1)` (lifts
of generators of `D × 1` with `Cited.sims71_membership`, together with the kernel of `θ`).

Why it is true. Let `D = π(∏ G_i)` be the classical product of `Prepared`. Its factors are
quasisimple (`Cited.kleidmanLiebeck90_classical_quasisimple`, stable range) with nonalternating
simple quotients of order above `T_cl`, while `transport:hereditary` (`Pre.hered`) bounds the
nonalternating simple sections of `B` by `T_cl`; so `D × 1 ≤ J`, and `H_D` is a classical core
(`CoreSub`) of index `[J : D × 1] ≤ [A : D] |B| ≤ p^{c d} |B|` (`prepared_joint_core`). Finally
`|B| ≤ s! · p^{c_stab d s}` with `s ≤ b ≤ b₀` (`AuxOK`: `B` permutes the `s` selected summands,
and an element fixing all of them is determined by its block parts, each in a set of at most
`p^{c_stab d}` matrices; `auxImage_card_le`, `auxCount_le_bnum`). The existence of such a
subgroup, with this index bound, is proved as `prepared_core_exists` (given the quasisimplicity
of the stable factors, discharged in `GroupIso.Deg2.R4b.prepared_core_exists_cited` from
`Cited.kleidmanLiebeck90_classical_quasisimple`). The algorithm need not find the same `D`: any
classical core with this index bound will do.

Proved (`GroupIso.Deg2.W3R4.joint_gens_main`, `Deg2/R4/CoreGens.lean`) from
`GroupIso.Deg2.W3R4.classical_gens`, which computes block-diagonal matrices of generators of a
classical product `D` with the properties of `Prepared` (`rewrite:step-local`): the subgroup generated
by the components of `A` (`app:matrix-layer`, `app:matrix-components`) whose simple central quotients
have order above `T_cl = p^{C_* d}` (`Cited.sims71_order`). It is `D` when `[A : D] ≤ T_cl`, that is
when `C_*` is at least a universal constant `C₂` (`lem:multiplicity-bound`, `W3R4.index_univ`,
with `Cited.steinberg60_out_classical`); this is why the statement asks `C_* ≥ C₂`, as the paper
does (`matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`: `C_*` is sufficiently large; the constant of
`lem:multiplicity-bound`, does not depend on `C_*`). The components are found by
`MatrixGroup.app_matrix_layer`. Each
generator of `D` is lifted to `H` by a straight-line program for its permutation of the vectors of
the factor modules, evaluated on the generators of `H` (`Cited.sims71_membership`); the generators
of the kernel of the action on the factor modules are added (`Cited.sims71_pointwiseStabilizer`;
`transport:joint-core`, `lem:joint-separation`). That the lifts can be chosen trivial on the auxiliary modules
(`D × 1 ≤ J`) uses `Cited.kleidmanLiebeck90_classical_quasisimple`. -/
theorem joint_gens : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ r b0 cst kap cstab : ℕ,
    ∃ jg : CallSt → List (List ℕ), ComputableInPolyTime jg encCallSt encPermLs ∧
      ∀ R : RootPar, R.r = r → R.kap = kap → R.cstab = cstab → R.Cstar = Cstar → R.Bounds →
        ∀ f, Pre f R → Prepared f R cst → bnum f ≤ b0 → JointGens R b0 cst f (jg f) :=
  W3R4.joint_gens_main

/-- **Coset representatives of a subgroup of bounded index** (algorithmic sub-step: the coset
enumeration of `transport:joint-core`, "breadth-first coset
enumeration in `J/D`, using constructive membership in `D`"). For permutation groups
`K = ⟨gK⟩ ≤ H = ⟨gens⟩ ≤ Sym(m)` with `[H : K] ≤ N`: start from the identity, and repeatedly add
`g r` for a generator `g` and a listed `r` whose coset `g r K` is new (membership tests
`r'⁻¹ g r ∈ K` by `Cited.sims71_membership`). After at most `N` additions no coset is new; the
listed cosets are then closed under left multiplication by the generators, so they cover the
finite group `H`. With `N` in unary this is polynomial time. Proved by `cosReps_spec`
(`Deg2/R4/Cosets.lean`). -/
theorem coset_reps : ∃ cr : ℕ × List (List ℕ) × List (List ℕ) × ℕ → List (List ℕ),
    ComputableInPolyTime cr encCosIn encPermLs ∧
    ∀ m gens gK N, PermsOK m gens → PermsOK m gK → genGroup m gK ≤ genGroup m gens →
      ((genGroup m gK).subgroupOf (genGroup m gens)).index ≤ N →
      CosetsOK m gens gK (cr (m, gens, gK, N)) := by
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  exact ⟨cosReps memb, (cosReps_spec hmemb hmembPT).1, (cosReps_spec hmemb hmembPT).2⟩

/-- The bound `N = b₀! · budget^{c + c_stab b₀}` on the number of cosets. -/
def nCos (b0 cst cstab : ℕ) (f : CallSt) : ℕ := b0.factorial * cbudOf f ^ (cst + cstab * b0)

/-- **Step R4(a)**: the coset representatives of `H_D` in `H` and the generators of `H_D`. -/
def jointOf (jg : CallSt → List (List ℕ)) (cr : ℕ × List (List ℕ) × List (List ℕ) × ℕ →
    List (List ℕ)) (b0 cst cstab : ℕ) (f : CallSt) : List (List ℕ) × List (List ℕ) :=
  (cr (cmOf f, cgensOf f, jg f, nCos b0 cst cstab f), jg f)

theorem jointOf_polyTime {jg : CallSt → List (List ℕ)}
    {cr : ℕ × List (List ℕ) × List (List ℕ) × ℕ → List (List ℕ)} (b0 cst cstab : ℕ)
    (hjg : ComputableInPolyTime jg encCallSt encPermLs)
    (hcr : ComputableInPolyTime cr encCosIn encPermLs) :
    ComputableInPolyTime (jointOf jg cr b0 cst cstab) encCallSt (encPair encPermLs encPermLs) := by
  have hb := cbudOf_polyTime
  have hm := cmOf_polyTime
  have hg := cgensOf_polyTime
  have hn : ComputableInPolyTime (nCos b0 cst cstab) encCallSt encUnary := by
    clear hjg hcr hm hg; unfold nCos; polytime
  have h1 : ComputableInPolyTime (fun f : CallSt => (cmOf f, cgensOf f, jg f, nCos b0 cst cstab f))
      encCallSt encCosIn :=
    hm.prod (hg.prod (hjg.prod hn))
  exact (hcr.comp h1).prod hjg

variable {R : RootPar} {f : CallSt}

/-- `p^{c d} ≤ budget^c`, from `p^{r κ d} ≤ budget` with `r, κ ≥ 1`. -/
theorem pow_le_budget (hB : R.Bounds) (hr : 1 ≤ R.r) (hf : Pre f R) (c : ℕ) :
    R.p ^ (c * R.d) ≤ cbudOf f ^ c := by
  have h1 : R.p ^ R.d ≤ R.p ^ (R.r * R.kap * R.d) := by
    refine Nat.pow_le_pow_right (by have := hB.two_le_p; omega) ?_
    have : 1 ≤ R.r * R.kap := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega)
      (by have := hB.one_le_kap; omega))
    calc R.d = 1 * R.d := (one_mul _).symm
      _ ≤ R.r * R.kap * R.d := Nat.mul_le_mul_right _ this
  have h2 : R.p ^ R.d ≤ cbudOf f := by
    have := hB.pd_fb
    rw [cbudOf, hf.budget]
    omega
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h2 c

/-- **Step R4(a) is correct**: from the specifications of `joint_gens` and `coset_reps`. -/
theorem jointOut_jointOf {jg : CallSt → List (List ℕ)}
    {cr : ℕ × List (List ℕ) × List (List ℕ) × ℕ → List (List ℕ)} {b0 cst : ℕ}
    (hcr : ∀ m gens gK N, PermsOK m gens → PermsOK m gK → genGroup m gK ≤ genGroup m gens →
      ((genGroup m gK).subgroupOf (genGroup m gens)).index ≤ N →
      CosetsOK m gens gK (cr (m, gens, gK, N)))
    (hB : R.Bounds) (hr : 1 ≤ R.r) (hf : Pre f R) (hjg : JointGens R b0 cst f (jg f)) :
    JointOut R f (jointOf jg cr b0 cst R.cstab f) := by
  have hm : cmOf f = R.m := hf.m_eq
  have hgens : PermsOK R.m f.1.gens := (pre_validM hf).perms
  have hle : genGroup R.m (jg f) ≤ genGroup R.m f.1.gens := genGroup_le hjg.gens_mem
  have hidx : ((genGroup R.m (jg f)).subgroupOf (genGroup R.m f.1.gens)).index ≤
      nCos b0 cst R.cstab f := by
    refine hjg.index.trans (Nat.mul_le_mul_left _ ?_)
    exact pow_le_budget hB hr hf _
  have hout := hcr (cmOf f) (cgensOf f) (jg f) (nCos b0 cst R.cstab f) (hm ▸ hgens)
    (hm ▸ hjg.gens) (hm ▸ hle) (hm ▸ hidx)
  unfold jointOf
  generalize cr (cmOf f, cgensOf f, jg f, nCos b0 cst R.cstab f) = out at hout ⊢
  rw [hm] at hout
  exact ⟨hout.1, hout.2, hjg.gens, hjg.gens_mem, hjg.core⟩

/-- **The joint classical core and its cosets** (step R4(a) of `rewrite:common-algorithm`, `rewrite:step-local`; `transport:joint-core`, proof of `transport:joint-core`). There is `C₂` such that
for every threshold constant `C_* ≥ C₂` (`matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`: `C_*` is sufficiently
large): on a prepared call with `b ≤ b₀` and `r ≥ 1` positions, coset representatives `u_j ∈ H`
and generators of the preimage `H_D` of a classical core `D × 1 ≤ J` with `H = ⋃ u_j H_D`
(`JointOut`). Proved from `joint_gens` and `coset_reps`. -/
theorem joint_core : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ r b0 cst kap cstab : ℕ, 1 ≤ r →
    ∃ joint : CallSt → List (List ℕ) × List (List ℕ),
      ComputableInPolyTime joint encCallSt (encPair encPermLs encPermLs) ∧
      ∀ R : RootPar, R.r = r → R.kap = kap → R.cstab = cstab → R.Cstar = Cstar → R.Bounds →
        ∀ f, Pre f R → Prepared f R cst → bnum f ≤ b0 → JointOut R f (joint f) := by
  obtain ⟨C₂, hC₂⟩ := joint_gens
  refine ⟨C₂, fun Cstar hC r b0 cst kap cstab hr => ?_⟩
  obtain ⟨jg, hjgPT, hjg⟩ := hC₂ Cstar hC r b0 cst kap cstab
  obtain ⟨cr, hcrPT, hcr⟩ := coset_reps
  refine ⟨jointOf jg cr b0 cst cstab, jointOf_polyTime b0 cst cstab hjgPT hcrPT,
    fun R hR hk hc hs hB f hf hp hb => ?_⟩
  subst hc
  exact jointOut_jointOf hcr hB (hR ▸ hr) hf (hjg R hR hk rfl hs hB f hf hp hb)

end GroupIso.Deg2.R4
