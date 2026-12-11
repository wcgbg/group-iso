import GroupIso.Prelim.TensorModule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
import CslibFrontier.Tactic.PolyTime

/-!
# The quotient tensor module transporter

`def:QTMT`, `def:QTMT-deg1`, `def:QTMT-deg2` and `def:QTMT-deg3`
(`def:QTMT-deg3`).

An instance consists of:

* the group `H ≤ Sym(m)`, given by generators;
* representations `ρ_i : H → GL(V_i)`, `V_i = K^{d_i}`, given on the generators, which need not
  be faithful;
* a tensor module `Z` over `(V_1, …, V_s)`;
* invariant subspaces `P ≤ N ≤ Z`, spanned by listed vectors;
* translation vectors `c_g ∈ N` for the generators `g`, promised to extend to an affine action
  `ψ_h(z) = L_h(z) + c_h` of `H` on `Q = N/P`;
* points `x, y ∈ N`.

The task is to compute `Trans_H(x + P, y + P)`, as a witness and generators of the source
stabilizer (`prelim:group-encoding`). The specification works in `Z` modulo `P`, which avoids quotient
types. A lift `ĉ : H → N` of the translations is a 1-cocycle modulo `P`, and

  `Trans = {h ∈ H : L_h x + ĉ_h - y ∈ P}`.

The paper states the instances over `F_p` (degrees 2 and 3) or over `F_q` (degree 1). The
semantics below take a field decoding `dec`, and `p` is the characteristic, used by Frobenius
twists. The bound `p^{O(d)}·poly(ℓ, log p)` is expressed through a unary budget field: valid
instances have `p ^ (f · Σ d_i) ≤ budget`, where `f` is the degree of the field over `F_p`.
-/

namespace GroupIso

open Turing.MultiTapeTM

/-- An instance of the quotient tensor module transporter, as lists. -/
structure QTMTInst where
  /-- The field: `p` and the defining polynomial of `F_q` over `F_p` (`[0, 1]` for `F_p`). -/
  field : FieldPres
  /-- The degree of the permutation group `H ≤ Sym(m)`. -/
  m : ℕ
  /-- Generators of `H`. -/
  gens : List (List ℕ)
  /-- The dimensions `d_i` of the argument spaces. -/
  dims : List ℕ
  /-- `reps[j][i] = ρ_i(gens[j])`. -/
  reps : List (List FMat)
  /-- The tensor module. -/
  shape : TensorShape
  /-- Spanning vectors of `P` and `N`, in the coordinates of `Z`. -/
  P : List FVec
  N : List FVec
  /-- `c[j]` represents `c_{gens[j]} ∈ N/P`. -/
  c : List FVec
  /-- Source and target points, represented in `N`. -/
  x : FVec
  y : FVec
  /-- A unary budget of at least `p^d`. -/
  budget : ℕ

namespace QTMTInst

/-- The flat tuple form of an instance, for encoding. -/
abbrev Tuple : Type :=
  (ℕ × List ℕ) × ℕ × List (List ℕ) × List ℕ × List (List FMat) ×
    List (List (ℕ × Bool × ℕ)) × List FVec × List FVec × List FVec × FVec × FVec × ℕ

/-- Instances as flat tuples. -/
def equivTuple : QTMTInst ≃ Tuple where
  toFun I := ((I.field.p, I.field.poly), I.m, I.gens, I.dims, I.reps,
    I.shape.map (List.map fun f => (f.idx, f.dual, f.twist)), I.P, I.N, I.c, I.x, I.y, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1,
    t.2.2.2.2.2.1.map (List.map fun f => ⟨f.1, f.2.1, f.2.2⟩), t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv I := by
    rcases I with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
    simp [Function.comp_def]
  right_inv t := by
    rcases t with ⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩
    simp [Function.comp_def]

/-- Unary encoding of field elements, vectors and matrices. -/
abbrev encElt : FElt ↪ List Bool := encList encUnary
abbrev encFVec : FVec ↪ List Bool := encList encElt
abbrev encFMat : FMat ↪ List Bool := encList encFVec

/-- The encoding of instances. -/
noncomputable def enc : QTMTInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair (encPair encUnary (encList encUnary))
      (encPair encUnary (encPair (encList (encList encUnary)) (encPair (encList encUnary)
        (encPair (encList (encList encFMat))
          (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
            (encPair (encList encFVec) (encPair (encList encFVec) (encPair (encList encFVec)
              (encPair encFVec (encPair encFVec encUnary)))))))))))

/-- The encoding of transporter answers (permutations as image lists). -/
abbrev encOut : TransOut ↪ List Bool :=
  encOption (encPair (encList encUnary) (encList (encList encUnary)))

variable (I : QTMTInst)

/-- The dimension function `i ↦ d_i`. -/
def d (i : ℕ) : ℕ := I.dims.getD i 0

/-- The dimension of `Z`. -/
def D : ℕ := shapeDim I.d I.shape

/-- The group `H`. -/
def H : Subgroup (Equiv.Perm (Fin I.m)) := genGroup I.m I.gens

section Semantics

variable {K : Type*} [CommRing K] (dec : FElt → K)

/-- Representations of `H` with the listed values on the generators. -/
def RepOK (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K) : Prop :=
  ∀ i < I.dims.length,
    HomOnGens I.gens (I.reps.map fun r => decMat dec (I.d i) (I.d i) (r.getD i [])) (ρ i)

/-- The linear action of `h ∈ H` on `Z` (a homomorphism by `shapeMat_mul`). -/
noncomputable def L (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K) (h : I.H) :
    Matrix (Fin I.D) (Fin I.D) K :=
  shapeMat I.field.p I.d (fun i => ρ i h) I.shape

/-- The subspace `P`. -/
def Psp : Submodule K (Fin I.D → K) := spanVecs dec I.D I.P

/-- The subspace `N`. -/
def Nsp : Submodule K (Fin I.D → K) := spanVecs dec I.D I.N

/-- A lift `ĉ : H → N` of the translations that is a 1-cocycle modulo `P`: the maps
`ψ_h(z) = L_h z + ĉ_h` then form an affine action of `H` on `N/P`. -/
def CocycleOK (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K)
    (ch : I.H → Fin I.D → K) : Prop :=
  (∀ h, ch h ∈ I.Nsp dec) ∧
  (∀ g h, ch (g * h) - (ch g + (I.L ρ g).mulVec (ch h)) ∈ I.Psp dec) ∧
  ∀ (j : ℕ) (hj : j < I.gens.length) (σ : Equiv.Perm (Fin I.m)) (hσ : PermRep I.m I.gens[j] σ),
    ch ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ - decVec dec I.D (I.c.getD j []) ∈
      I.Psp dec

/-- The transporter `Trans_H(x + P, y + P)` under `ψ`. -/
def Trans (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K)
    (ch : I.H → Fin I.D → K) : Set (Equiv.Perm (Fin I.m)) :=
  {σ | ∃ h : I.H, h.1 = σ ∧
    (I.L ρ h).mulVec (decVec dec I.D I.x) + ch h - decVec dec I.D I.y ∈ I.Psp dec}

/-- Validity over a decoding, for tensor modules of degree at most `k`. The conditions are
well-formedness plus the promises of `def:QTMT`: invariance of `P ≤ N`, and that the translations
extend to an affine action. -/
structure ValidOver (k : ℕ) : Prop where
  perms : PermsOK I.m I.gens
  reps_len : I.reps.length = I.gens.length
  reps_wf : ∀ r ∈ I.reps, r.length = I.dims.length ∧
    ∀ i < I.dims.length, WellFormedMat I.field.p I.field.deg (I.d i) (I.d i) (r.getD i [])
  rep : ∃ ρ, I.RepOK dec ρ
  factors : ∀ c ∈ I.shape, ∀ f ∈ c, f.idx < I.dims.length
  degree : I.shape.degree ≤ k
  vecs_wf : ∀ v ∈ I.P ++ I.N ++ I.c ++ [I.x, I.y], WellFormedVec I.field.p I.field.deg I.D v
  P_le_N : I.Psp dec ≤ I.Nsp dec
  invariant : ∀ ρ, I.RepOK dec ρ → ∀ h,
    (I.Nsp dec).map (Matrix.toLin' (I.L ρ h)) ≤ I.Nsp dec ∧
      (I.Psp dec).map (Matrix.toLin' (I.L ρ h)) ≤ I.Psp dec
  cocycle : ∀ ρ, I.RepOK dec ρ → ∃ ch, I.CocycleOK dec ρ ch
  x_mem : decVec dec I.D I.x ∈ I.Nsp dec
  y_mem : decVec dec I.D I.y ∈ I.Nsp dec
  budget : I.field.p ^ (I.field.deg * I.dims.sum) ≤ I.budget

/-- The output specification: the complete transporter. -/
def SpecOver (out : TransOut) : Prop :=
  ∀ ρ, I.RepOK dec ρ → ∀ ch, I.CocycleOK dec ρ ch → TransOutSpec I.H (I.Trans dec ρ ch) out

end Semantics

/-- Validity over `F_q` (`def:QTMT`, `def:QTMT-deg1`). -/
def ValidFq (k : ℕ) : Prop := I.field.Valid ∧ I.ValidOver I.field.dec k

/-- The specification over `F_q`. -/
def SpecFq (out : TransOut) : Prop := I.SpecOver I.field.dec out

/-- Validity over `F_p` (`def:QTMT-deg2`, `def:QTMT-deg3`): the field is presented as `F_p`. -/
def ValidFp (k : ℕ) : Prop :=
  I.field.p.Prime ∧ I.field = FieldPres.prime I.field.p ∧ I.ValidOver (decFp I.field.p) k

/-- The specification over `F_p`. -/
def SpecFp (out : TransOut) : Prop := I.SpecOver (decFp I.field.p) out

end QTMTInst

end GroupIso
