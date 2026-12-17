import GroupIso.GroupIsoSec.ModuleTransport.Recursion
import GroupIso.GroupIsoSec.ModuleTransport.LayerTheory
import GroupIso.Repr.PermSLP

/-!
# Matching the socle and its quotient: triples

`group:module-transport`, in the proof of `group:module-transport`. Let `U ≤ M`, `U' ≤ M'` be the socles,
`V = M/U`, `V' = M'/U'`, with adapted bases `P`, `P'` (the first `s` columns span the socles). In
these bases the actions are block upper triangular,
`P⁻¹ θ(q) P = [[θ_U(q), d_q], [0, θ_V(q)]]`.

* A *triple* `(u, v, g) ∈ GL(s) × GL(a - s) × Sym(m)` consists of a map of the socles, a map of the
  quotients and a permutation (`Triple`); listed as `(FMat, FMat, List ℕ)` (`TripleRep`).
* `DiagCompat`: the triples compatible on both layers (`group:matching-socle-its-quotient`):
  `g ∈ Γ`, `u θ_U(q) = θ'_U(β_g q) u` and `v θ_V(q) = θ'_V(β_g q) v`.
* `Liftable`: the triples that lift (`group:lifting-the-triples`): for some off-diagonal block `t`, the map
  `α = P' [[u, t], [0, v]] P⁻¹` satisfies `α θ(q) = θ'(β_g q) α`.

Both are described by coset answers in `GL(s) × GL(a - s) × Γ` (`CosetOutSpec`).
-/

namespace GroupIso.GroupIsoSec.ModAlg2

open GroupIso.GroupIsoSec.ModAlg Matrix Turing.MultiTapeTM GroupIso.CayleyTable

/-! ### Blocks -/

section Blocks

variable {K : Type*} [Zero K] {a : ℕ}

/-- The upper left `s × s` block of an `a × a` matrix (zero outside the matrix). -/
def upperLeft (s : ℕ) (X : Matrix (Fin a) (Fin a) K) : Matrix (Fin s) (Fin s) K :=
  fun i j => if h : (i : ℕ) < a ∧ (j : ℕ) < a then X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The upper right `s × (a - s)` block of an `a × a` matrix (zero outside the matrix). -/
def upperRight (s : ℕ) (X : Matrix (Fin a) (Fin a) K) : Matrix (Fin s) (Fin (a - s)) K :=
  fun i j => if h : (i : ℕ) < a then X ⟨i, h⟩ ⟨s + j, by omega⟩ else 0

/-- The `a × a` matrix with blocks `[[u, t], [0, v]]`. -/
def blockMat (s : ℕ) (u : Matrix (Fin s) (Fin s) K) (t : Matrix (Fin s) (Fin (a - s)) K)
    (v : Matrix (Fin (a - s)) (Fin (a - s)) K) : Matrix (Fin a) (Fin a) K :=
  fun i j =>
    if hi : (i : ℕ) < s then
      (if hj : (j : ℕ) < s then u ⟨i, hi⟩ ⟨j, hj⟩ else t ⟨i, hi⟩ ⟨j - s, by omega⟩)
    else (if (j : ℕ) < s then 0 else v ⟨i - s, by omega⟩ ⟨j - s, by omega⟩)

end Blocks

/-! ### Triples -/

/-- A listed triple `(u, v, g)`. -/
abbrev TripleL : Type := FMat × FMat × List ℕ

/-- The encoding of listed triples. -/
abbrev encTripleL : TripleL ↪ List Bool := encPair encFMat (encPair encFMat encPermL)

/-- Coset answers in the group of triples: a witness and generators. -/
abbrev TripleOut : Type := Option (TripleL × List TripleL)

/-- The encoding of coset answers of triples. -/
abbrev encTripleOut : TripleOut ↪ List Bool := encOption (encPair encTripleL (encList encTripleL))

/-- The input of a step on triples: the instance, its socle data, and a coset of triples. -/
noncomputable abbrev encTripleIn : (ModuleCompatInst × (SocleOut × SocleOut)) × TripleOut ↪ List Bool :=
  encPair (encPair ModuleCompatInst.enc SocleOut.encPair') encTripleOut

section Triples

variable (I : ModuleCompatInst) (d : SocleOut × SocleOut)

/-- The triples `(u, v, g) ∈ GL(s) × GL(a - s) × Sym(m)`, `s = dim U`. -/
abbrev Triple : Type :=
  GL (Fin d.1.s) (ZMod I.base.p) × GL (Fin (I.a - d.1.s)) (ZMod I.base.p) ×
    Equiv.Perm (Fin I.base.m)

/-- A listed triple represents a triple. -/
def TripleRep (e : TripleL) (x : Triple I d) : Prop :=
  decMat (decFp I.base.p) d.1.s d.1.s e.1 = x.1.val ∧
    decMat (decFp I.base.p) (I.a - d.1.s) (I.a - d.1.s) e.2.1 = x.2.1.val ∧
      PermRep I.base.m e.2.2 x.2.2

/-- The ambient group `GL(s) × GL(a - s) × Γ` of the triples. -/
def tripleGroup : Subgroup (Triple I d) := Subgroup.prod ⊤ (Subgroup.prod ⊤ I.base.Γ)

/-- The adapted basis of the source module. -/
noncomputable def srcP : Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p) :=
  decMat (decFp I.base.p) I.a I.a d.1.P

/-- The adapted basis of the target module. -/
noncomputable def tgtP : Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p) :=
  decMat (decFp I.base.p) I.a I.a d.2.P

variable (hQ : IsGroupTable I.base.Q)
  (θ θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p))
  (β : I.base.Γ →* TableAut hQ)

/-- **The triples compatible on both layers** (`group:matching-socle-its-quotient`). -/
def DiagCompat : Set (Triple I d) :=
  letI := hQ.group
  {x | ∃ hg : x.2.2 ∈ I.base.Γ, ∀ q,
    x.1.val * upperLeft d.1.s ((srcP I d)⁻¹ * θ q * srcP I d) =
        upperLeft d.1.s ((tgtP I d)⁻¹ * θ' (β ⟨x.2.2, hg⟩ q) * tgtP I d) * x.1.val ∧
      x.2.1.val * lowerRight d.1.s ((srcP I d)⁻¹ * θ q * srcP I d) =
        lowerRight d.1.s ((tgtP I d)⁻¹ * θ' (β ⟨x.2.2, hg⟩ q) * tgtP I d) * x.2.1.val}

/-- The lift `α = P' [[u, t], [0, v]] P⁻¹` of a triple with off-diagonal block `t`. -/
noncomputable def liftMat (x : Triple I d)
    (t : Matrix (Fin d.1.s) (Fin (I.a - d.1.s)) (ZMod I.base.p)) :
    Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p) :=
  tgtP I d * blockMat d.1.s x.1.val t x.2.1.val * (srcP I d)⁻¹

/-- **The liftable triples** (`group:lifting-the-triples`): some lift is invertible and satisfies
`group:module-condition` (every lift of a triple is invertible, `group:lifting-the-triples`, since its diagonal
blocks are). -/
def Liftable : Set (Triple I d) :=
  letI := hQ.group
  {x | ∃ hg : x.2.2 ∈ I.base.Γ, ∃ t, IsUnit (liftMat I d x t) ∧ ∀ q,
    liftMat I d x t * θ q = θ' (β ⟨x.2.2, hg⟩ q) * liftMat I d x t}

/-- The hypotheses of one level of the recursion with a proper nonzero socle. -/
structure LayerOK : Prop where
  valid : I.Valid
  socle : InstSocleSpec I d
  eq : d.1.s = d.2.s
  pos : 0 < d.1.s
  lt : d.1.s < I.a

end Triples

end GroupIso.GroupIsoSec.ModAlg2
