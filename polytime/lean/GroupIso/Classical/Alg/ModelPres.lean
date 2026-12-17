import GroupIso.Classical.Models
import GroupIso.Prelim.QTMT
import Mathlib.Algebra.Field.ZMod

/-!
# Target models in explicit coordinates

The coordinate presentations of the target models of `family:representation-reduction`
(`family:representation-reduction`; Definitions `family:odd-target-models`, and
`family:binary-target-models`): "an explicit presentation includes the field and action
data, quotient coordinate maps, and one `F_p`-basis for `C` in the coordinates of `B`" (`family:odd-target-models`),
"bases for every subspace being quotiented out, all field maps, and all `F_2`-linear relations among
scalar coordinates" (`family:binary-target-models`). These are the coordinates in which the classical solver works
(`family:projected-equation-construction`). The answer of the reduction (`ReprRedOut`) lists such a presentation and the
matrix of an explicit isomorphism of `E` onto it; the specification is `ReprRedInst.ModelOK`
(`Classical/Alg/Defs.lean`).

* `presCoord F n E`: the map `F_p^d → L^n` with matrix `E` in the power-basis coordinates of the
  presented field `L = F` (as `Deg2.ClassicalFactor.coordMap`).
* `SumPres` (a summand): `Mat(a × b, L)²` over a presented field `L`, on which `g` acts by
  `A ↦ ρ₁(g) A ρ₂(g)ᵀ` on both copies; `ρ₁`, `ρ₂` are basic modules given by coordinates
  (`src`, `coord`: trivial, or the `i`-th input module or its dual identified with `L^a`); the
  `kind` selects numerator and denominator: `0` the full matrix space (first copy), `1` the
  Hermitian matrices for `σ(z) = z^{p^{f/2}}`, `2`–`5` the square models `T`, `T/A`, `T/Kω`, `I_0`
  of the table in `family:binary-target-models` (with `ρ₁ = ρ₂` and `J = form` the Gram matrix of the
  invariant alternating form). An odd-characteristic summand `Hom(X, Y)` is kind `0` with
  `ρ₁ = ρ_Y` and `ρ₂ = ρ_X^{-t}`, the dual of `X` (`family:odd-target-models`).
* `ModelPres` (a model): a list of summands and spanning vectors of the relations `C` among
  scalar coordinates in the flattened ambient space (`dim` coordinates over `F_p`; summand `j`
  starts at `off j`, copy `c`, entry `(x, y)`, coefficient `t` at
  `off j + ((c a + x) b + y) f + t`).
* `ModelPres.rep`, `num`, `den`, `relSub`, `sigma`: the action, numerator, denominator `⊕ den_j + C`,
  the relations and the fixed scalar subspace `Σ` of the odd models.
* Encodings: `SumPres.enc`, `ModelPres.enc`.
-/

namespace GroupIso.Classical

open Matrix Turing.MultiTapeTM

noncomputable section

/-! ### Coordinates over a presented field -/

/-- **Coordinates over a presented field**: the map `F_p^d → L^n` whose matrix in the power-basis
coordinates of `L = F` is `E` (`n f` rows, `d` columns, `f = [L : F_p]`). Entry `a` of the image of
`v` is `Σ_{t < f} (E v)_{a f + t} θ^t`, read through `ZMod.val` (so the map is `F_p`-linear when
`P` is the characteristic of `L`). -/
def presCoord (F : FieldPres) (n : ℕ) {P d : ℕ} (E : FMat) (v : Fin d → ZMod P) : Fin n → F.K :=
  fun a => ∑ t : Fin F.deg,
    (((((decMat (decFp P) (n * F.deg) d E).mulVec v) (finProdFinEquiv (a, t))).val :
      ZMod F.p) : F.K) * AdjoinRoot.root F.toPoly ^ (t : ℕ)

/-- Entry `k` of a vector, `0` out of range. -/
def vget {P N : ℕ} (v : Fin N → ZMod P) (k : ℕ) : ZMod P := if h : k < N then v ⟨k, h⟩ else 0

/-! ### Summands -/

/-- **A summand of a target model in explicit coordinates**: `Mat(a × b, L)²` over the presented
field `L`, with `g` acting by `A ↦ ρ₁(g) A ρ₂(g)ᵀ`. The basic module `ρ₁` is trivial
(`src₁ = none`) or the `i`-th input module (`δ = false`) or its dual (`δ = true`) for
`src₁ = some (i, δ)`, identified with `L^a` by the `F_p`-isomorphism with matrix `coord₁`
(`presCoord`); likewise `ρ₂` on `L^b`. `kind`: `0` full matrices, `1` Hermitian matrices, `2`–`5`
the square models `T`, `T/A`, `T/Kω`, `I_0`; `form` is the Gram matrix `J` of the square models
`T/Kω` and `I_0`. -/
structure SumPres where
  field : FieldPres
  a : ℕ
  b : ℕ
  src₁ : Option (ℕ × Bool)
  coord₁ : FMat
  src₂ : Option (ℕ × Bool)
  coord₂ : FMat
  kind : ℕ
  form : FMat

namespace SumPres

/-- The flat tuple form. -/
abbrev Tuple : Type :=
  (ℕ × List ℕ) × ℕ × ℕ × Option (ℕ × Bool) × FMat × Option (ℕ × Bool) × FMat × ℕ × FMat

/-- Summands as tuples. -/
def equivTuple : SumPres ≃ Tuple where
  toFun S := ((S.field.p, S.field.poly), S.a, S.b, S.src₁, S.coord₁, S.src₂, S.coord₂, S.kind,
    S.form)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of the tuple form. -/
abbrev encTup : Tuple ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
    (encPair (encOption (encPair encUnary encBool)) (encPair QTMTInst.encFMat
      (encPair (encOption (encPair encUnary encBool)) (encPair QTMTInst.encFMat
        (encPair encUnary QTMTInst.encFMat)))))))

/-- The encoding of summands. -/
def enc : SumPres ↪ List Bool := encOfEquiv equivTuple encTup

variable (S : SumPres)

/-- The field `L`. -/
abbrev L : Type := S.field.K

/-- One copy `Mat(a × b, L)`. -/
abbrev Mat : Type := Matrix (Fin S.a) (Fin S.b) S.L

/-- The ambient space `Mat(a × b, L)²`. -/
abbrev Amb : Type := S.Mat × S.Mat

/-- The number `2 a b f` of `F_p`-coordinates of the summand. -/
def size : ℕ := 2 * (S.a * S.b * S.field.deg)

/-- The summand read from the flattened coordinates `v` starting at `off`: copy `c`, entry
`(x, y)`, coefficient `t` at `off + ((c a + x) b + y) f + t`. -/
def unflat {P N : ℕ} (v : Fin N → ZMod P) (off : ℕ) : S.Amb :=
  (fun x y => ∑ t : Fin S.field.deg,
      ((((vget v (off + ((x : ℕ) * S.b + y) * S.field.deg + t)).val : ℕ) : ZMod S.field.p) :
        S.L) * AdjoinRoot.root S.field.toPoly ^ (t : ℕ),
    fun x y => ∑ t : Fin S.field.deg,
      ((((vget v (off + ((S.a + (x : ℕ)) * S.b + y) * S.field.deg + t)).val : ℕ) :
        ZMod S.field.p) : S.L) * AdjoinRoot.root S.field.toPoly ^ (t : ℕ))

/-- The involution `σ(z) = z^{p^{f/2}}` of the Hermitian summands. -/
def sigma (z : S.L) : S.L := z ^ (S.field.p ^ (S.field.deg / 2))

/-- The Hermitian matrices `σ(A_{xy}) = A_{yx}` (`family:binary-target-models`), as the additive subgroup they
generate (in characteristic `p` they form one). -/
def hermSub : AddSubgroup S.Mat :=
  AddSubgroup.closure {A | ∀ (x : Fin S.a) (y : Fin S.b) (hx : (x : ℕ) < S.b) (hy : (y : ℕ) < S.a),
    S.sigma (A x y) = A ⟨y, hy⟩ ⟨x, hx⟩}

/-- The square model of a kind `k + 2`. -/
def sqKindOf : ℕ → SqKind
  | 0 => .T
  | 1 => .TmodA
  | 2 => .TmodOmega
  | _ => .I0

/-- A summand with `a = b` viewed as a pair of square matrices. -/
def sqView (h : S.a = S.b) : S.Amb →+
    (Matrix (Fin S.a) (Fin S.a) S.L × Matrix (Fin S.a) (Fin S.a) S.L) where
  toFun A := (A.1.submatrix id (Fin.cast h), A.2.submatrix id (Fin.cast h))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The Gram matrix `J` of a square summand. -/
def formMat : Matrix (Fin S.a) (Fin S.a) S.L := decMat S.field.dec S.a S.a S.form

/-- **The kind conditions of a summand** (`family:binary-target-models`): at most `5`; a Hermitian summand
(kind `1`) has `a = b`, an even field degree (so `σ` is an involution) and `ρ₂ = σ(ρ₁)`
(`family:binary-target-models`); a square summand (kinds `2`–`5`) has `a = b` and `ρ₁ = ρ₂` (the same
coordinates); for `T/Kω` and `I_0` (kinds `4`, `5`) the form `J` is alternating, nondegenerate
and invariant, `ρ₁(g)ᵀ J ρ₁(g) = J`. -/
def KindOK {G : Type*} [Group G] (ρ₁ : G →* GL (Fin S.a) S.L) (ρ₂ : G →* GL (Fin S.b) S.L) :
    Prop :=
  S.kind ≤ 5 ∧
  (S.kind = 1 → Even S.field.deg ∧ ∃ h : S.a = S.b, ∀ g (x y : Fin S.b),
    ((ρ₂ g : GL _ _) : Matrix _ _ S.L) x y =
      S.sigma (((ρ₁ g : GL _ _) : Matrix _ _ S.L) (Fin.cast h.symm x) (Fin.cast h.symm y))) ∧
  (2 ≤ S.kind → S.a = S.b ∧ S.src₁ = S.src₂ ∧ S.coord₁ = S.coord₂) ∧
  (4 ≤ S.kind → S.formMatᵀ = S.formMat ∧ (∀ x, S.formMat x x = 0) ∧ IsUnit S.formMat.det ∧
    ∀ g, ((ρ₁ g : GL _ _) : Matrix _ _ S.L)ᵀ * S.formMat * ((ρ₁ g : GL _ _) : Matrix _ _ S.L) =
      S.formMat)

/-- **The square models allowed for the factor** (`family:binary-target-models`): a square summand
(kinds `2`–`5`) is a model of the tensor square of a natural, dual or twisted module `V` of a
factor `i` over its full field (`a = n_i`), allowed by the table for the type of the factor. -/
def SqOK {p t : ℕ} (Fs : Fin t → ClFactor p) : Prop :=
  2 ≤ S.kind → ∃ (i : Fin t) (δ : Bool), S.src₁ = some ((i : ℕ), δ) ∧ S.a = (Fs i).n ∧
    SqKind.Allowed (Fs i).form (sqKindOf (S.kind - 2))

variable [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]

/-- **The numerator of a summand**: the first copy (kind `0`), the Hermitian matrices in the first
copy (kind `1`), or the numerator of the square model (kinds `2`–`5`, `family:binary-target-models`, `family:sp-injectives`). -/
def num : AddSubgroup S.Amb :=
  match S.kind with
  | 0 => (⊤ : AddSubgroup S.Mat).prod ⊥
  | 1 => S.hermSub.prod ⊥
  | k + 2 => if h : S.a = S.b then
      ((sqNum (K := S.L) (n := S.a) (sqKindOf k) (S.a / 2)).toAddSubgroup).comap (S.sqView h)
    else ⊥

/-- **The denominator of a summand**: `0` (kinds `0`, `1`), or the denominator of the square model
for the form `J` (kinds `2`–`5`, `family:binary-target-models`, `family:sp-injectives`). -/
def den : AddSubgroup S.Amb :=
  match S.kind with
  | k + 2 => if h : S.a = S.b then
      ((sqDen (sqKindOf k) (S.a / 2) S.formMat).toAddSubgroup).comap (S.sqView h)
    else ⊥
  | _ => ⊥

end SumPres

/-! ### Models -/

/-- **A target model in explicit coordinates**: the summands, and spanning vectors (in the
flattened ambient space, `ModelPres.dim` coordinates over `F_p`) of the relations `C` among scalar
coordinates, which may involve different summands. -/
structure ModelPres where
  summands : List SumPres
  rel : List FVec

namespace ModelPres

/-- The encoding of models. -/
def enc : ModelPres ↪ List Bool :=
  encOfEquiv ⟨fun M => (M.summands, M.rel), fun t => ⟨t.1, t.2⟩, fun _ => rfl, fun _ => rfl⟩
    (encPair (encList SumPres.enc) (encList QTMTInst.encFVec))

variable (M : ModelPres)

/-- The number of summands. -/
abbrev s : ℕ := M.summands.length

/-- The summand `j`. -/
abbrev S (j : Fin M.s) : SumPres := M.summands[j]

/-- The ambient space `⊕_j Mat(a_j × b_j, L_j)²`. -/
abbrev Amb : Type := ∀ j : Fin M.s, (M.S j).Amb

/-- The number of `F_p`-coordinates of the ambient space. -/
def dim : ℕ := (M.summands.map SumPres.size).sum

/-- The first coordinate of the summand `j`. -/
def off (j : ℕ) : ℕ := ((M.summands.take j).map SumPres.size).sum

/-- The ambient element with flattened coordinates `v`. -/
def unflat {P N : ℕ} (v : Fin N → ZMod P) : M.Amb := fun j => (M.S j).unflat v (M.off j)

/-- The `F_p`-span `C` of the listed relations (in characteristic `p`, the additive subgroup they
generate). -/
def relSub (P : ℕ) : AddSubgroup M.Amb :=
  AddSubgroup.closure {A | ∃ r ∈ M.rel, M.unflat (decVec (decFp P) M.dim r) = A}

variable {G : Type*} [Group G]

/-- **The action** `A ↦ ρ₁(g) A ρ₂(g)ᵀ` on both copies of every summand. -/
def rep (ρ₁ : ∀ j, G →* GL (Fin (M.S j).a) (M.S j).L)
    (ρ₂ : ∀ j, G →* GL (Fin (M.S j).b) (M.S j).L) : Representation ℤ G M.Amb where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun A j => (((ρ₁ j g : GL _ _) : Matrix _ _ _) * (A j).1 *
          ((ρ₂ j g : GL _ _) : Matrix _ _ _)ᵀ,
        ((ρ₁ j g : GL _ _) : Matrix _ _ _) * (A j).2 * ((ρ₂ j g : GL _ _) : Matrix _ _ _)ᵀ)
      map_zero' := by ext <;> simp
      map_add' := fun A B => by ext <;> simp [Matrix.mul_add, Matrix.add_mul] }
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp [Matrix.mul_assoc, Matrix.transpose_mul]

/-- The fixed scalar subspace `Σ` of the odd models (`family:odd-target-models`): scalar matrices in the
first copies (`0` unless `a_j = b_j`), zero second copies, fixed by the action. -/
def sigma (ρ : Representation ℤ G M.Amb) : AddSubgroup M.Amb :=
  (AddSubgroup.pi Set.univ fun j => (scalarSub (L := (M.S j).L) (M.S j).a (M.S j).b).prod ⊥) ⊓
    fixedSub ρ

variable [∀ j, Fact (M.S j).field.p.Prime] [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

/-- The numerator `⊕_j num_j`. -/
def num : AddSubgroup M.Amb := AddSubgroup.pi Set.univ fun j => (M.S j).num

/-- The denominator `⊕_j den_j + C`. -/
def den (P : ℕ) : AddSubgroup M.Amb :=
  AddSubgroup.pi Set.univ (fun j => (M.S j).den) ⊔ M.relSub P

end ModelPres

end

end GroupIso.Classical
