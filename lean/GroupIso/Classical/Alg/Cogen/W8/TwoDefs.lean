import GroupIso.Classical.Alg.EmbedPolyTime
import GroupIso.Classical.Alg.Cogen.PowMain
import GroupIso.Classical.Alg.Cogen.W4.FieldAlg

/-!
# Step 1 of `family:representation-reduction` in characteristic two: maps into a target model

Definitions for the proof of `W7Cogen.twoModel_core` (`family:representation-reduction`), namespace
`GroupIso.W8Cogen`.

The proof of `family:representation-reduction` in characteristic two (`family:representation-reduction`)
embeds `Q = N/P` into an injective cogenerator `I` (`family:representation-reduction`) and projects `I` onto
a characteristic-two target model `E` with `H^1(D, E) = 0` (`family:representation-reduction`), with explicit
coordinates for `E` (`family:representation-reduction`) and a kernel `ker π` that is a direct sum of natural,
dual and trivial modules (`family:representation-reduction`). The Lean statement `twoModel_core` asks only for
the specification apart from `ι` and for cogeneration (`ReprRedInst.Cogenerates`), which does not
require `I` to be injective. We therefore use `I = Q` itself and, for `π`, the stack of a basis of
all admissible maps `Q → E` into a fixed target model `E` (computed by the linear algebra of
`family:cogenerator`, `Alg.embAlg`): `E^s` is a power of a target model, so it satisfies the
target clauses (`W3Cogen.specCore_powOut`), `Q` cogenerates itself, and `ker π` is the joint
kernel of all admissible maps `Q → E`. Composing the paper's `ι : Q ↪ I` with its projection
`π : I → E` shows that this joint kernel embeds in the paper's `ker π`; so it is a direct sum of
natural, dual and trivial modules as soon as the fixed target model receives every summand of the
paper's target.

* `qPres`: `Q = N/P` as a presented subquotient of `F_p^D`, with the generator matrices of `M`.
* `twoOut`: the answer: `I = Q`, `E = E₀^s`, `π` the stack of the admissible maps `Q → E₀` of
  `Alg.embAlg`, the power of the target coordinates of `E₀`, and an empty kernel presentation.
* `TwoTargetFacts`: `E₀` is a target model in explicit coordinates with `H^1(D, E₀) = 0`: an answer
  with `E = I`, `π = id`, no kernel, satisfying the specification apart from `ι`.
* `AdmMap`, `jointKer`: the admissible maps `Q → E₀` (as in `ReprRedInst.Cogenerates`) and the
  vectors of `N` that all of them send into the denominator of `E₀`.
* `TypeMap`, `JointKerSpanned`: `jointKer / P` is spanned by the images of equivariant maps from
  the trivial line and the natural modules of the factors and their duals, that is, it is a direct
  sum of such modules (`family:representation-reduction` for `I = Q`).
-/

namespace GroupIso.W8Cogen

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.GroupIsoSec.CohomAlg2 Matrix

variable (I : ReprRedInst)

/-- `Q = N/P` as a presented subquotient of `F_p^m`: the generator matrices of `M`, numerator
`N`, denominator `P`. -/
def qPresM (m : ℕ) : QuotPres :=
  ⟨m, genMatsL I.p m I.dims I.gens (shapeT I.shape), I.N, I.P⟩

/-- `Q = N/P` as a presented subquotient, with the dimension read from the listed vectors. -/
def qPres : QuotPres := qPresM I (dimML I.P I.N)

/-- The admissible maps `F_p^m → I(o)` (`homSolsL`), for the dimension `m`. -/
def embSolsM (m : ℕ) (o : ReprRedOut) : List FVec :=
  homSolsL I.p o.modI.dim m (genMatsL I.p m I.dims I.gens (shapeT I.shape)) o.modI.act I.N I.P
    o.modI.A o.modI.B

/-- The answer for the dimension `m`: `I = Q`, `E = E₀^s` for the `s` admissible maps, `π` their
stack, the power of the target coordinates of `E₀`, and an empty kernel presentation. -/
def twoOutM (m : ℕ) (o : ReprRedOut) : ReprRedOut where
  modI := qPresM I m
  modE := powQ (embSolsM I m o).length o.modE
  iota := []
  pi := iotaL o.modI.dim m (embSolsM I m o)
  ker := []
  model := powModel (embSolsM I m o).length o.model
  toModel := blockDiagL (embSolsM I m o).length o.model.dim o.modE.dim o.toModel

/-- **The answer** (`family:representation-reduction`, with `I = Q`): `I = Q = N/P`, `E = E₀^s` for a basis of
the `s` admissible maps `Q → E₀` into the target model `E₀` computed by `Alg.embAlg`, `π` their
stack, the power of the target coordinates of `E₀`, and an empty kernel presentation (it is
computed afterwards, `W7Cogen.kerPres_alg`). -/
def twoOut (o : ReprRedOut) : ReprRedOut where
  modI := qPres I
  modE := (embAlg (I, o)).modE
  iota := []
  pi := (embAlg (I, o)).iota
  ker := []
  model := (embAlg (I, o)).model
  toModel := (embAlg (I, o)).toModel

theorem twoOut_eq (o : ReprRedOut) : twoOut I o = twoOutM I (dimML I.P I.N) o := rfl

/-- **A characteristic-two target model in explicit coordinates** (`family:representation-reduction`): an answer
with `E = I`, `π` the identity matrix and an empty kernel presentation that satisfies the
specification apart from `ι`. So `E` carries a representation agreeing with the listed generator
matrices, `H^1(D, E) = 0`, `E` is isomorphic to a characteristic-two target model for every
classical witness, and the listed coordinates are correct (`ReprRedInst.ModelOK`). -/
def TwoTargetFacts [Fact I.p.Prime] (o : ReprRedOut) : Prop :=
  o.modE = o.modI ∧ decMat (decFp I.p) o.modE.dim o.modI.dim o.pi = scalarRect 1 ∧ o.ker = [] ∧
    I.SpecCore o

/-- **The admissible maps `Q → E₀`** (as in `ReprRedInst.Cogenerates`): linear maps `F` from `M`
to the module of `o` that send `N` into the numerator, `P` into the denominator, and commute with
the listed generators modulo the denominator on `N`. -/
def AdmMap [Fact I.p.Prime] (o : ReprRedOut) (F : Matrix (Fin o.modI.dim) (Fin I.D) (ZMod I.p)) :
    Prop :=
  (∀ y ∈ I.Nsp, F *ᵥ y ∈ I.numOf o.modI) ∧ (∀ y ∈ I.Psp, F *ᵥ y ∈ I.denOf o.modI) ∧
    ∀ j < I.gens.length, ∀ y ∈ I.Nsp, F *ᵥ (I.genMat j *ᵥ y) -
      decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []) *ᵥ (F *ᵥ y) ∈
        I.denOf o.modI

/-- **The joint kernel** of the admissible maps `Q → E₀`: the vectors of `N` that every admissible
map sends into the denominator. -/
def jointKer [Fact I.p.Prime] (o : ReprRedOut) : AddSubgroup (Fin I.D → ZMod I.p) where
  carrier := {y | y ∈ I.Nsp ∧ ∀ F, AdmMap I o F → F *ᵥ y ∈ I.denOf o.modI}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨add_mem hx hy, fun F hF => by rw [Matrix.mulVec_add]; exact add_mem (hx' F hF) (hy' F hF)⟩
  zero_mem' := ⟨zero_mem _, fun F _ => by rw [Matrix.mulVec_zero]; exact zero_mem _⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨neg_mem hx, fun F hF => by rw [Matrix.mulVec_neg]; exact neg_mem (hx' F hF)⟩

theorem mem_jointKer [Fact I.p.Prime] (o : ReprRedOut) (y : Fin I.D → ZMod I.p) :
    y ∈ jointKer I o ↔ y ∈ I.Nsp ∧ ∀ F, AdmMap I o F → F *ᵥ y ∈ I.denOf o.modI := Iff.rfl

/-- **An equivariant map from a kernel type into the joint kernel**, modulo `P`: a matrix
`X : U_τ → F_p^D` from the trivial line (`τ = none`) or the natural module of a factor or its dual
(`τ = some (i, δ)`, action `ReprRedInst.kerTypeRep`) whose image lies in the joint kernel and which
commutes with `D` modulo `P`. -/
def TypeMap [Fact I.p.Prime] (o : ReprRedOut) (τ : Option (ℕ × Bool))
    (X : Matrix (Fin I.D) (Fin (I.udim τ)) (ZMod I.p)) : Prop :=
  (∀ x, X *ᵥ x ∈ jointKer I o) ∧
    ∀ (g : I.grp) x, X *ᵥ (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) -
      I.repM g (X *ᵥ x) ∈ I.Psp

/-- **The joint kernel is a sum of natural, dual and trivial modules** (`family:representation-reduction`, for
`I = Q`): modulo `P`, the joint kernel is spanned by the images of the equivariant maps into it
from the trivial line and the natural modules of the factors and their duals. These types are
simple over `F_p` (`W7Cogen.kerType_simple`), so this says that `jointKer / P` is a direct sum of
such modules. -/
def JointKerSpanned [Fact I.p.Prime] (o : ReprRedOut) : Prop :=
  ∀ y ∈ jointKer I o, y ∈ Submodule.span (ZMod I.p) ((I.Psp : Set (Fin I.D → ZMod I.p)) ∪
    {v | ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) ∧
      ∃ X, TypeMap I o τ X ∧ ∃ x, v = X *ᵥ x})

end GroupIso.W8Cogen
