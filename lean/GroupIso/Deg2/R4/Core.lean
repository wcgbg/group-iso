import GroupIso.Deg2.Alg.Correct

/-!
# Step R4 for two positions: the joint classical core and the classical calls

`rewrite:common-algorithm` (step R4 of `rewrite:common-algorithm`), `transport:joint-core` (proof of `transport:joint-core`), `quadratic:completion` (`quadratic:completion` and `transport:quadratic-terminal`), with
`lem:joint-separation`, `transport:translation-kernel`,
`struct:additive-kernel`, `transport:union` and
`prop:deg2-classical` (`transport:problem-and-main-results`).

Step R4 on a prepared call `f` with `b ≤ b₀` is assembled (`Deg2/R4/Terminal.lean`) from the
following algorithmic sub-steps:

* `joint_core` (R4(a), `transport:joint-core`; proved in `Deg2/R4/JointAlg.lean` from the
  sub-steps `joint_gens` and `coset_reps`): coset representatives `u_1, …, u_k ∈ H` and
  generators of the preimage `H_D = θ⁻¹(D × 1)` of a classical subgroup `D ≤ J` in `H`, covering
  `H = ⋃ u_j H_D`. The group `H_D` acts trivially on the selected auxiliary modules, and its image
  on the active factors is an explicit central product of classical groups in the stable range
  acting by natural or dual modules (`CoreSub`).
* `trans_kernel` (R4(b) and the restoration of R4(d), Steps L1 and L3 of
  `quadratic:completion`, `transport:translation-kernel`): the translations of the kernel `K` of
  the factor action are quotiented out (`KerFree`), and answers are lifted back;
* `classical_reduce` (R4(c), Steps L2 and L3): a classical core call (`CoreGrp`) whose kernel
  fixes `Q` is reduced, in polynomial time, to one instance of `prop:deg2-classical`, and the
  complete answer of the call is read off from the complete answer of that instance.

Their composite `core_reduce` (proved from them) solves a classical core call with one call to
`prop:deg2-classical`. The three theorems `trans_kernel` (proved, `Deg2/R4b/TransKernel.lean`),
`classical_reduce` and `core_reduce` (`Deg2/R4b/Reduce.lean`) are stated after their sub-steps,
in the namespace `GroupIso.Deg2.R4`. `joint_gens` is proved (`Deg2/R4/CoreGens.lean`) for every
threshold constant `C_*` above a universal constant (the paper fixes `C_*` sufficiently large,
`matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`); `classical_reduce` is
proved (`Deg2/R4b/ReduceBack.lean`, `Deg2/R4b/W5*.lean`, with the recognition in Step L2
`GroupIso.W5R4.core_recognition`, proved in `Deg2/W6R4/`).

For each coset `u_j H_D`, the call restricted to `H_D` with target `α_{u_j⁻¹}(y)` is the proved
fibre call of `transport:fiber` on the whole quotient (`Deg2/R4/Restrict.lean`); its answer is
the part `Trans ∩ u_j H_D` of the transporter, and the parts are reunited by `transport:union`
(`Deg2/R4/Union.lean`).

## Main definitions

* `NatAct R φ cp π`: on each active factor of `φ`, `π` acts as a direct sum of natural or dual
  modules of the factors of `cp` (the last condition of `Prepared`).
* `CoreGrp R φ`: the group of the call `φ` acts trivially on the auxiliary modules, and its image
  on the active factors is the image of an explicit central product of classical groups in the
  stable range acting by natural or dual modules.
* `CoreSub R f gs`: the same condition for the subgroup `⟨gs⟩` of the group of `f`.
* `JointOut R f o`: the specification of `joint_core`.
* `JointGens R b₀ c f gD`: the specification of `joint_gens`.
* `KerFree R φ`: elements acting trivially on all factor modules fix `Q` pointwise.
-/

namespace GroupIso.Deg2.R4

open GroupIso.Deg2.Alg Turing.MultiTapeTM

variable (R : RootPar)

/-- The target of the joint action of a call on its factor modules: invertible matrices, one for
each factor module. -/
abbrev ActTgt (φ : CallSt) : Type :=
  (i : Fin (nmod φ)) → (Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p))ˣ

/-- **Natural action on the active factors** (`transport:structural-guarantees-recursive-data`, the last condition of
`Prepared`): on each active factor `U_i` of `φ`, the homomorphism `π` from the cover of `cp`
acts, after an additive (hence `F_p`-linear) isomorphism `e`, as a direct sum of natural or dual
modules of factors of `cp`. -/
def NatAct (φ : CallSt) (cp : CentralProductPres) (π : cp.Cover →* ActTgt R φ) : Prop :=
  ∀ i : Fin (nmod φ), kindOf φ i = 0 →
    ∃ (k : ℕ) (fac : Fin k → cp.ι) (dual : Fin k → Bool)
      (e : (Fin (φ.1.d i) → ZMod R.p) ≃+
        ((t : Fin k) → Fin (cp.factors[fac t]).n → (cp.factors[fac t]).K)),
      ∀ x v, e (((π x i : (Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p))ˣ) :
          Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)).mulVec v) =
        fun t => (natActD cp (fac t) (dual t) x).mulVec (e v t)

/-- **A classical core call** (`rewrite:step-local`, `transport:quadratic-terminal`): the group `G` of the call acts
trivially on every auxiliary factor (the selected modules `R_ν[S_{i,ν}]` and the spaces `L_ℓ`),
and its image on the active factors is the image `π(∏ G_i)` of an explicit central product of
classical groups in the stable range, acting on each active factor by natural or dual modules.
Then the linear action of `G` on `Q` factors through this classical image, and the kernel
`K` acts on `Q` by translations only. -/
def CoreGrp (φ : CallSt) : Prop :=
  ∀ ρ, φ.1.RepOK (decFp R.p) ρ →
    (∀ h, auxImage φ R ρ h = 1) ∧
    ∃ (cp : CentralProductPres) (π : cp.Cover →* ActTgt R φ),
      cp.Valid R.p ∧ (∀ F ∈ cp.factors, F.Stable) ∧ π.range = (actImage φ R ρ).range ∧
      NatAct R φ cp π

/-- **The subgroup `⟨gs⟩` of the group of `f` is a classical core** (`transport:joint-core`): `⟨gs⟩` acts trivially on the auxiliary factors, and its image on the active
factors is the image of an explicit central product of classical groups in the stable range
acting by natural or dual modules. -/
def CoreSub (f : CallSt) (gs : List (List ℕ)) : Prop :=
  ∀ ρ, f.1.RepOK (decFp R.p) ρ →
    (∀ h : f.1.H, h.1 ∈ genGroup f.1.m gs → auxImage f R ρ h = 1) ∧
    ∃ (cp : CentralProductPres) (π : cp.Cover →* ActTgt R f),
      cp.Valid R.p ∧ (∀ F ∈ cp.factors, F.Stable) ∧
      π.range = Subgroup.map (actImage f R ρ) ((genGroup f.1.m gs).comap f.1.H.subtype) ∧
      NatAct R f cp π

/-- **The specification of `joint_core`** (`rewrite:step-local`, `transport:joint-core`): coset representatives
`u_j ∈ H` (the first list) and generators of a subgroup `H_D ≤ H` (the second list) with
`H = ⋃_j u_j H_D`, and `H_D` a classical core (`CoreSub`). -/
structure JointOut (f : CallSt) (o : List (List ℕ) × List (List ℕ)) : Prop where
  reps : ∀ l ∈ o.1, ∃ σ, PermRep R.m l σ ∧ σ ∈ grp f R.m
  cover : ∀ g ∈ grp f R.m, ∃ l ∈ o.1, ∃ σ, PermRep R.m l σ ∧ σ⁻¹ * g ∈ genGroup R.m o.2
  gens : PermsOK R.m o.2
  gens_mem : ∀ l ∈ o.2, ∀ σ, PermRep R.m l σ → σ ∈ grp f R.m
  core : CoreSub R f o.2

/-- **The specification of `joint_gens`** (`transport:joint-core`, `rewrite:step-local`): listed generators of a
subgroup `H_D ≤ H` that is a classical core (`CoreSub`), of index at most
`b₀! · p^{(c + c_stab b₀) d}` in `H` (`transport:joint-core`: `[J : D × 1] ≤ [A : D] |B|`). -/
structure JointGens (b0 cst : ℕ) (f : CallSt) (gD : List (List ℕ)) : Prop where
  gens : PermsOK R.m gD
  gens_mem : ∀ l ∈ gD, ∀ σ, PermRep R.m l σ → σ ∈ grp f R.m
  core : CoreSub R f gD
  index : ((genGroup R.m gD).subgroupOf (grp f R.m)).index ≤
    b0.factorial * R.p ^ ((cst + R.cstab * b0) * R.d)

/-- **The kernel of the factor action fixes `Q`** (`quadratic:step-kernel`, after Step L1): every
element of the group of `φ` acting trivially on all factor modules (so trivially on `Z`) has
its translation in `P`, so it fixes every point of `Q = N/P`. Then the affine action of the
group factors through its image on the factor modules. -/
def KerFree (φ : CallSt) : Prop :=
  ∀ ρ ch, φ.1.RepOK (decFp R.p) ρ → φ.1.CocycleOK (decFp R.p) ρ ch →
    ∀ h, (∀ i, ρ i h = 1) → ch h ∈ φ.1.Psp (decFp R.p)

end GroupIso.Deg2.R4
