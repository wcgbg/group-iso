import GroupIso.Classical.Alg.Defs

/-!
# The constructive reduction of degree-two subquotients: definitions of the split

`family:representation-reduction` (proof of `family:representation-reduction`) is reduced to two
algorithmic steps, following the proof. This file holds the definitions they share.

1. **The explicit injective cogenerator** (`reprRed_cogenerator_alg`, `family:representation-reduction` and
   the models of Propositions `family:odd-image`, `family:binary-images` and their lemmas): from
   the input, compute one module `C` (an answer `out₀` of the type `ReprRedOut`, its `ι` unused)
   that receives every nonzero vector of `Q = N/P` under some equivariant map
   (`ReprRedInst.Cogenerates`), together with `π₀ : C → E₀` and the degree-one presentation of
   `ker π₀`, such that every power `C^s` (`powOut`) satisfies the specification of the theorem
   apart from the two clauses on `ι` (`ReprRedInst.SpecCore`), including the explicit coordinates
   of the target model (`ReprRedInst.ModelOK`; powers replicate the model, `powModel`). It is split
   by the characteristic, as in the proof, into `reprRed_cogenerator_odd` (`family:representation-reduction`)
   and `reprRed_cogenerator_two` (`family:representation-reduction`). These statements are in
   `ReprRedCogen.lean` (moved there unchanged), where they are reduced to the computation of the
   cogenerator (`W3Cogen.reprRed_oddModel_alg`, `W3Cogen.reprRed_twoModel_alg`, reduced to the
   field data of the factors, `W4Cogen.fieldData_alg`, proved, and the constructions given them,
   `W3Cogen.oddModel_of_fieldData`, proved, and `W3Cogen.twoModel_of_fieldData`, proved modulo
   the algorithmic sub-step `W8Cogen.twoTarget_alg`, the target model); the rest of the argument
   (`family:odd-whole-hom`, `π = id` in odd characteristic, the kernel presentation in
   characteristic two, and the passage to the powers `C^s`) is proved in `Classical/Alg/Cogen/`.
2. **The embedding by linear algebra** (`reprRed_embed_alg`, `family:cogenerator`, used at `family:representation-reduction` and `family:representation-reduction`): a spanning set `f_1, …, f_s` of the
   equivariant maps `Q → C` is computed by linear equations, `I = C^s`, `E = E₀^s`, `π = π₀^s`,
   and `ι = (f_1, …, f_s)`, which is injective because `C` cogenerates `Q`.

Step 2 is proved in `Embed.lean` and `EmbedPolyTime.lean`; `ReprRedMain.lean` assembles the
theorem from the two steps (`reprRed_of_steps`).

## Definitions

* `blockDiagL`, `blockVecL`, `blockRowsL`, `powQ`, `powModel`, `powOut`: block-diagonal powers on
  lists.
* `ReprRedInst.genMat`: the action of the `j`-th generator on `M`, from the generator matrices.
* `ReprRedInst.CoreClauses`, `ReprRedInst.IotaClauses`: the clauses of `ReprRedInst.Spec` without
  and with `ι` (`ReprRedInst.spec_iff`); `ReprRedInst.SpecCore`.
* `ReprRedInst.Cogenerates`: for every `x ∈ N ∖ P` some linear map `F : M → C` maps `N` into the
  numerator, `P` into the denominator, commutes with the generators modulo the denominator on
  `N`, and does not send `x` into the denominator.
-/

namespace GroupIso.Classical

open Matrix Turing.MultiTapeTM

namespace Alg

/-! ### Block-diagonal powers -/

/-- The block-diagonal matrix with `s` copies of the `r × c` matrix `A`. -/
def blockDiagL (s r c : ℕ) (A : FMat) : FMat :=
  (List.range (s * r)).map fun i => (List.range (s * c)).map fun j =>
    if i / r = j / c then (A.getD (i % r) []).getD (j % c) [] else []

/-- The vector `v ∈ F_p^n` placed in block `i` of `F_p^{s n}`. -/
def blockVecL (s n i : ℕ) (v : FVec) : FVec :=
  (List.range (s * n)).map fun k => if k / n = i then v.getD (k % n) [] else []

/-- The matrix `X` (with `n` rows) placed in the rows of block `i` of an `s n`-row matrix. -/
def blockRowsL (s n i : ℕ) (X : FMat) : FMat :=
  (List.range (s * n)).map fun k => if k / n = i then X.getD (k % n) [] else []

/-- The `s`-fold power of a presented subquotient: block-diagonal action, numerator and
denominator spanned by the block copies of the spanning vectors. -/
def powQ (s : ℕ) (Q : QuotPres) : QuotPres where
  dim := s * Q.dim
  act := Q.act.map (blockDiagL s Q.dim Q.dim)
  A := (List.range s).flatMap fun i => Q.A.map (blockVecL s Q.dim i)
  B := (List.range s).flatMap fun i => Q.B.map (blockVecL s Q.dim i)

/-- The `s`-fold power of a presented target model: `s` copies of the list of summands (so copy
`i` occupies block `i` of the flattened coordinates) and the block copies of the relations. -/
def powModel (s : ℕ) (M : ModelPres) : ModelPres where
  summands := (List.range s).flatMap fun _ => M.summands
  rel := (List.range s).flatMap fun i => M.rel.map (blockVecL s M.dim i)

/-- The `s`-fold power of an answer: `I^s`, `E^s`, `π^s`, `s` block copies of the kernel
presentation, the power of the target model and the block-diagonal isomorphism onto it. The map
`ι` is left empty. -/
def powOut (s : ℕ) (o : ReprRedOut) : ReprRedOut where
  modI := powQ s o.modI
  modE := powQ s o.modE
  iota := []
  pi := blockDiagL s o.modE.dim o.modI.dim o.pi
  ker := (List.range s).flatMap fun i =>
    o.ker.map fun e => (e.1, e.2.1, blockRowsL s o.modI.dim i e.2.2)
  model := powModel s o.model
  toModel := blockDiagL s o.model.dim o.modE.dim o.toModel

end Alg

namespace ReprRedInst

variable (I : ReprRedInst)

/-- The action of the `j`-th listed generator on `M`, from its component matrices. -/
noncomputable def genMat (j : ℕ) : Matrix (Fin I.D) (Fin I.D) (ZMod I.p) :=
  shapeMat I.p I.d (fun i => decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i []))
    I.shape

/-- The clauses of `Spec` that do not involve `ι`, for given actions `ρI`, `ρE`. -/
def CoreClauses [Fact I.p.Prime] (out : ReprRedOut)
    (ρI : I.grp →* GL (Fin out.modI.dim) (ZMod I.p))
    (ρE : I.grp →* GL (Fin out.modE.dim) (ZMod I.p)) : Prop :=
  I.PresRep out.modI ρI ∧ I.PresRep out.modE ρE ∧
    IsInv (matRepZ ρI) (I.numOf out.modI) ∧ IsInv (matRepZ ρI) (I.denOf out.modI) ∧
    IsInv (matRepZ ρE) (I.numOf out.modE) ∧ IsInv (matRepZ ρE) (I.denOf out.modE) ∧
    I.denOf out.modI ≤ I.numOf out.modI ∧ I.denOf out.modE ≤ I.numOf out.modE ∧
    MapsAdd (matRepZ ρI) (I.numOf out.modI) (I.denOf out.modI) (matRepZ ρE) (I.numOf out.modE)
      (I.denOf out.modE) (I.matMap out.modE.dim out.modI.dim out.pi) ∧
    H1QuotZero (matRepZ ρE) (I.numOf out.modE) (I.denOf out.modE) ∧
    ((∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      (I.p ≠ 2 → out.modE = out.modI ∧
        decMat (decFp I.p) out.modE.dim out.modI.dim out.pi = scalarRect 1 ∧
        ∃ Mo : OddTargetModel Fs,
          IsoAdd ((matRepZ ρI).comp Φ) (I.numOf out.modI) (I.denOf out.modI) Mo.rep ⊤ Mo.C) ∧
      (I.p = 2 → ∃ Mo : BinaryTargetModel Fs, Mo.Valid ∧
        IsoAdd ((matRepZ ρE).comp Φ) (I.numOf out.modE) (I.denOf out.modE) Mo.rep Mo.num
          Mo.den)) ∧ I.ModelOK out ρE) ∧
    (∀ e ∈ out.ker, (∀ u, e.1 = some u → u.1 < I.t) ∧
      MapsAdd (I.kerRep e) ⊤ ⊥ (matRepZ ρI) (I.numOf out.modI) (I.denOf out.modI)
        (I.kerEmb out.modI.dim e) ∧
      ∀ x, I.matMap out.modE.dim out.modI.dim out.pi (I.kerEmb out.modI.dim e x) ∈
        I.denOf out.modE) ∧
    (∀ y ∈ I.numOf out.modI, I.matMap out.modE.dim out.modI.dim out.pi y ∈ I.denOf out.modE →
      ∃ xs : ∀ e : Fin out.ker.length, Fin (I.kerDim out.ker[e]) → ZMod I.p,
        y - ∑ e, I.kerEmb out.modI.dim out.ker[e] (xs e) ∈ I.denOf out.modI) ∧
    (∀ xs : ∀ e : Fin out.ker.length, Fin (I.kerDim out.ker[e]) → ZMod I.p,
      ∑ e, I.kerEmb out.modI.dim out.ker[e] (xs e) ∈ I.denOf out.modI → ∀ e, xs e = 0)

/-- The two clauses of `Spec` on `ι`: equivariance and injectivity on `N/P`. -/
def IotaClauses [Fact I.p.Prime] (out : ReprRedOut)
    (ρI : I.grp →* GL (Fin out.modI.dim) (ZMod I.p)) : Prop :=
  MapsAdd I.repM I.Nsp I.Psp (matRepZ ρI) (I.numOf out.modI) (I.denOf out.modI)
      (I.matMap out.modI.dim I.D out.iota) ∧
    ∀ x ∈ I.Nsp, I.matMap out.modI.dim I.D out.iota x ∈ I.denOf out.modI → x ∈ I.Psp

/-- The specification without the clauses on `ι`. -/
def SpecCore [Fact I.p.Prime] (out : ReprRedOut) : Prop :=
  ∃ ρI ρE, I.CoreClauses out ρI ρE

theorem spec_iff [Fact I.p.Prime] (out : ReprRedOut) :
    I.Spec out ↔ ∃ ρI ρE, I.CoreClauses out ρI ρE ∧ I.IotaClauses out ρI := by
  constructor
  · rintro ⟨ρI, ρE, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
    exact ⟨ρI, ρE, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h11, h12, h13, h14, h15, h16⟩, h9, h10⟩
  · rintro ⟨ρI, ρE, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h11, h12, h13, h14, h15, h16⟩, h9, h10⟩
    exact ⟨ρI, ρE, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- The clauses without `ι` do not depend on `ι`. -/
theorem coreClauses_iota [Fact I.p.Prime] (o : ReprRedOut) (ι : FMat)
    (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p)) (ρE : I.grp →* GL (Fin o.modE.dim) (ZMod I.p)) :
    I.CoreClauses { o with iota := ι } ρI ρE ↔ I.CoreClauses o ρI ρE := Iff.rfl

/-- **Cogeneration** (`family:cogenerator`): every vector of `N` outside `P` survives some linear map
`F` from `M` to the module `I` of `out` that maps `N` into the numerator, `P` into the
denominator, and commutes with the listed generators modulo the denominator on `N`. -/
def Cogenerates [Fact I.p.Prime] (out : ReprRedOut) : Prop :=
  ∀ x ∈ I.Nsp, x ∉ I.Psp → ∃ F : Matrix (Fin out.modI.dim) (Fin I.D) (ZMod I.p),
    (∀ y ∈ I.Nsp, F *ᵥ y ∈ I.numOf out.modI) ∧ (∀ y ∈ I.Psp, F *ᵥ y ∈ I.denOf out.modI) ∧
    (∀ j < I.gens.length, ∀ y ∈ I.Nsp, F *ᵥ (I.genMat j *ᵥ y) -
      decMat (decFp I.p) out.modI.dim out.modI.dim (out.modI.act.getD j []) *ᵥ (F *ᵥ y) ∈
        I.denOf out.modI) ∧
    F *ᵥ x ∉ I.denOf out.modI

end ReprRedInst

end GroupIso.Classical
