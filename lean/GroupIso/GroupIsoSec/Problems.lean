import GroupIso.Prelim.QTMT
import GroupIso.Repr.IsoCoset
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The computational problems of §9

`group:problem-and-main-results` (`group:cohomology-problem` and the conventions after it), `group:module-problem`
(`group:module-problem`) and `group:small-subset` (the instance of `group:small-subset`).

* `CosetOutSpec`: a coset answer in an arbitrary group, given by a witness and generators of the
  source stabilizer (`prelim:group-encoding`). `TransOutSpec` is its permutation-group case.
* `ModuleCompatInst` (**`group:module-problem`**): all pairs `(α, g) ∈ Iso(M, M') × Γ` with
  `α θ(q) = θ'(β_g q) α`.
* `CohomTransInst` (**`group:cohomology-problem`**): an affine transporter on an invariant
  subquotient `N/P` of `H^j(Q, B)`, `j ∈ {1, 2}`.
* `SmallSubsetInst` (the input of `group:small-subset`): the setwise transporter of two small
  subsets of a set `Λ` on which a permutation group acts.

The cohomology problem is stated at the cochain level, with no quotient types:

* The coefficient module is `B = N_B/P_B`, a subquotient of a tensor module `Z_B` over argument
  spaces `V_k`. For `j = 2` there is the single argument `V_1 = B`.
* Classes in `H^j(Q, B)` are represented by `j`-cochains with values in `N_B` that are cocycles
  modulo `P_B`.
* The subspaces `N`, `P` of `H^j` are represented by spans of listed cochains, enlarged by the
  coboundaries `δu` with `u` valued in `N_B` and by the cochains with values in `P_B`.
-/

namespace GroupIso

open Turing.MultiTapeTM CayleyTable

/-- A coset answer in a group `X`: `none`, or a witness and generators, each represented in
`α` via `Rep`. -/
def CosetOutSpec {X α : Type*} [Group X] (Rep : α → X → Prop) (H : Subgroup X) (T : Set X) :
    Option (α × List α) → Prop
  | none => ∀ h ∈ H, h ∉ T
  | some (w, gs) =>
    ∃ w' : X, Rep w w' ∧ w' ∈ H ∧ w' ∈ T ∧
      ∃ gs' : List X, List.Forall₂ Rep gs gs' ∧ (∀ g ∈ gs', g ∈ H) ∧
        ∀ h, h ∈ Subgroup.closure {g | g ∈ gs'} ↔ h ∈ H ∧ w' * h ∈ T

/-! ## Data shared by the two problems -/

/-- A table group `Q`, given with a generating set, and a group `Γ ≤ Sym(m)` acting on `Q` by
automorphisms, given on generators. -/
structure ActedTable where
  p : ℕ
  Q : CayleyTable
  /-- A generating set of `Q`, as element indices. -/
  qgens : List ℕ
  m : ℕ
  Γgens : List (List ℕ)
  /-- `βgens[r]` lists the images of the elements of `Q` under `β(Γgens[r])`. -/
  βgens : List (List ℕ)

namespace ActedTable

variable (A : ActedTable)

/-- The group `Γ`. -/
def Γ : Subgroup (Equiv.Perm (Fin A.m)) := genGroup A.m A.Γgens

/-- `β : Γ → Aut(Q)` takes the listed values on the generators. -/
def BetaOK (hQ : IsGroupTable A.Q) (β : A.Γ →* TableAut hQ) : Prop :=
  ∀ (r : ℕ) (hr : r < A.Γgens.length) (σ : Equiv.Perm (Fin A.m))
    (hσ : PermRep A.m A.Γgens[r] σ),
    Represents (n := A.Q.length) (m := A.Q.length) (A.βgens.getD r [])
      (β ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr) hσ⟩)

/-- The listed elements generate `Q`. -/
def QGensOK (hQ : IsGroupTable A.Q) : Prop :=
  (∀ q ∈ A.qgens, q < A.Q.length) ∧
    letI := hQ.group
    Subgroup.closure {x : TableGroup A.Q | x.1 ∈ A.qgens} = ⊤

/-- A homomorphism `ρ : Q → M` takes the listed values on the listed generators. -/
def QHomOK (hQ : IsGroupTable A.Q) {M : Type*} [Monoid M] (vals : List M)
    (ρ : letI := hQ.group; TableGroup A.Q →* M) : Prop :=
  ∀ (r : ℕ) (hr : r < A.qgens.length) (h : A.qgens[r] < A.Q.length),
    ρ ⟨A.qgens[r], h⟩ = vals.getD r 1

/-- Well-formedness of the shared data. -/
structure Valid : Prop where
  prime : A.p.Prime
  table : IsGroupTable A.Q
  gens : QGensOK A table
  perms : PermsOK A.m A.Γgens
  beta_len : A.βgens.length = A.Γgens.length
  beta : ∃ β, A.BetaOK table β

end ActedTable

/-! ## Module action compatibility -/

/-- **`group:module-problem`**. Representations `θ, θ' : Q → GL(a, p)` given
on the generators of `Q`; the task is the coset of pairs `(α, g) ∈ GL(a, p) × Γ` with
`α θ(q) = θ'(β_g q) α` for all `q ∈ Q`. -/
structure ModuleCompatInst where
  base : ActedTable
  a : ℕ
  θ : List FMat
  θ' : List FMat
  /-- A unary budget of at least `p^a`. -/
  budget : ℕ

namespace ModuleCompatInst

variable (I : ModuleCompatInst)

/-- The flat tuple form, for encoding. -/
abbrev Tuple : Type :=
  (ℕ × CayleyTable × List ℕ × ℕ × List (List ℕ) × List (List ℕ)) × ℕ × List FMat × List FMat × ℕ

/-- Instances as tuples. -/
def equivTuple : ModuleCompatInst ≃ Tuple where
  toFun I := ((I.base.p, I.base.Q, I.base.qgens, I.base.m, I.base.Γgens, I.base.βgens),
    I.a, I.θ, I.θ', I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2.1, t.1.2.2.2.2.2⟩,
    t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
noncomputable def enc : ModuleCompatInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair (encPair encUnary (encPair encTable (encPair (encList encUnary) (encPair encUnary
      (encPair (encList (encList encUnary)) (encList (encList encUnary)))))))
      (encPair encUnary (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFMat)
        encUnary))))

/-- Answers: a pair (matrix, permutation) as witness, and such pairs as generators. -/
abbrev Out := Option ((FMat × List ℕ) × List (FMat × List ℕ))

/-- The encoding of answers. -/
abbrev encOut : Out ↪ List Bool :=
  encOption (encPair (encPair QTMTInst.encFMat (encList encUnary))
    (encList (encPair QTMTInst.encFMat (encList encUnary))))

/-- The ambient group `GL(a, p) × Sym(m)`. -/
abbrev X : Type := GL (Fin I.a) (ZMod I.base.p) × Equiv.Perm (Fin I.base.m)

/-- A listed pair represents an element of `GL(a, p) × Sym(m)`. -/
def Rep (e : FMat × List ℕ) (x : I.X) : Prop :=
  decMat (decFp I.base.p) I.a I.a e.1 = (x.1 : Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)) ∧
    PermRep I.base.m e.2 x.2

/-- The compatible pairs, for given `θ, θ', β`. -/
def Compatible (hQ : IsGroupTable I.base.Q)
    (θ θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p))
    (β : I.base.Γ →* TableAut hQ) : Set I.X :=
  letI := hQ.group
  {x | ∃ hg : x.2 ∈ I.base.Γ, ∀ q : TableGroup I.base.Q,
    (x.1 : Matrix _ _ _) * θ q = θ' (β ⟨x.2, hg⟩ q) * (x.1 : Matrix _ _ _)}

/-- Validity: the shared data, and `θ, θ'` extend to representations of `Q`. -/
structure Valid : Prop where
  base : I.base.Valid
  wf : ∀ A ∈ I.θ ++ I.θ', WellFormedMat I.base.p 1 I.a I.a A
  theta_len : I.θ.length = I.base.qgens.length ∧ I.θ'.length = I.base.qgens.length
  theta : ∃ θ, I.base.QHomOK base.table (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ
  theta' : ∃ θ', I.base.QHomOK base.table (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ'
  budget : I.base.p ^ I.a ≤ I.budget

/-- The specification: the complete coset of compatible pairs in `GL(a, p) × Γ`. -/
def Spec (out : Out) : Prop :=
  ∀ (hQ : IsGroupTable I.base.Q) θ θ' β,
    I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
    I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
    I.base.BetaOK hQ β →
    CosetOutSpec I.Rep (Subgroup.prod ⊤ I.base.Γ) (I.Compatible hQ θ θ' β) out

end ModuleCompatInst

/-! ## Cochains -/

section Cochains

variable {G V : Type*} [Monoid G] [AddCommGroup V]

/-- The inhomogeneous coboundary `δ : C^j(G, V) → C^{j+1}(G, V)` for a linear action `L`:
`(δf)(g₀, …, g_j) = L(g₀) f(g₁, …, g_j) + Σ_{i=1}^{j} (-1)^i f(…, g_{i-1} g_i, …)
+ (-1)^{j+1} f(g₀, …, g_{j-1})`. -/
def cobdry (L : G → V →+ V) {j : ℕ} (f : (Fin j → G) → V) : (Fin (j + 1) → G) → V :=
  fun g => L (g 0) (f fun i => g i.succ) +
    ∑ i : Fin j, (-1 : ℤ) ^ ((i : ℕ) + 1) • f (Fin.contractNth i.castSucc (· * ·) g) +
      (-1 : ℤ) ^ (j + 1) • f fun i => g i.castSucc

end Cochains

/-- The position of `(q₁, …, q_j)` in the list of `j`-cochain values: `Σ q_i n^{j-i}`. -/
def cochainIndex (n : ℕ) {j : ℕ} (q : Fin j → Fin n) : ℕ :=
  (List.ofFn fun i => (q i : ℕ)).foldl (fun acc x => acc * n + x) 0

/-! ## Cohomology transport -/

/-- **`group:cohomology-problem`**. Cohomological degree `j ∈ {1, 2}`;
table group `Q` with `Γ` acting compatibly on `Q` and on the argument spaces `V_k`; the
coefficient module `B = N_B/P_B ⊆ Z_B/P_B`; an invariant subquotient `W = N/P` of `H^j(Q, B)`;
the translation part `c` on generators of `Γ`; points `x, y`. Cochains are listed by
`cochainIndex`. -/
structure CohomTransInst where
  base : ActedTable
  j : ℕ
  /-- Dimensions of the argument spaces `V_k`. -/
  dims : List ℕ
  /-- `rhoQ[r][k] = ρ_k(qgens[r])`. -/
  rhoQ : List (List FMat)
  /-- `alphaΓ[r][k] = α_k(Γgens[r])`. -/
  alphaΓ : List (List FMat)
  shape : TensorShape
  PB : List FVec
  NB : List FVec
  /-- Spanning cochains of `N` and `P`, each a list of `|Q|^j` vectors of `Z_B`. -/
  N : List (List FVec)
  P : List (List FVec)
  /-- `c[r]` is the translation of `Γgens[r]`. -/
  c : List (List FVec)
  x : List FVec
  y : List FVec
  /-- A unary budget of at least `p^d`, `d = Σ dim V_k`. -/
  budget : ℕ

namespace CohomTransInst

variable (I : CohomTransInst)

/-- The flat tuple form, for encoding. -/
abbrev Tuple : Type :=
  (ℕ × CayleyTable × List ℕ × ℕ × List (List ℕ) × List (List ℕ)) × ℕ × List ℕ ×
    List (List FMat) × List (List FMat) × List (List (ℕ × Bool × ℕ)) × List FVec × List FVec ×
    List (List FVec) × List (List FVec) × List (List FVec) × List FVec × List FVec × ℕ

/-- Instances as tuples. -/
def equivTuple : CohomTransInst ≃ Tuple where
  toFun I := ((I.base.p, I.base.Q, I.base.qgens, I.base.m, I.base.Γgens, I.base.βgens),
    I.j, I.dims, I.rhoQ, I.alphaΓ, I.shape.map (List.map fun f => (f.idx, f.dual, f.twist)),
    I.PB, I.NB, I.N, I.P, I.c, I.x, I.y, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2.1, t.1.2.2.2.2.2⟩,
    t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1,
    t.2.2.2.2.2.1.map (List.map fun f => ⟨f.1, f.2.1, f.2.2⟩), t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv I := by
    rcases I with ⟨⟨⟩, j, dims, rhoQ, alphaΓ, shape, PB, NB, N, P, c, x, y, budget⟩
    simp [Function.comp_def]
  right_inv t := by
    rcases t with ⟨⟨⟩, j, dims, rhoQ, alphaΓ, shape, PB, NB, N, P, c, x, y, budget⟩
    simp [Function.comp_def]

/-- The encoding of instances. -/
noncomputable def enc : CohomTransInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair (encPair encUnary (encPair encTable (encPair (encList encUnary) (encPair encUnary
      (encPair (encList (encList encUnary)) (encList (encList encUnary)))))))
      (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList QTMTInst.encFMat))
        (encPair (encList (encList QTMTInst.encFMat))
          (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
            (encPair (encList QTMTInst.encFVec) (encPair (encList QTMTInst.encFVec)
              (encPair (encList (encList QTMTInst.encFVec))
                (encPair (encList (encList QTMTInst.encFVec))
                  (encPair (encList (encList QTMTInst.encFVec))
                    (encPair (encList QTMTInst.encFVec)
                      (encPair (encList QTMTInst.encFVec) encUnary)))))))))))))

/-- The dimension function of the arguments. -/
def d (k : ℕ) : ℕ := I.dims.getD k 0

/-- The dimension of `Z_B`. -/
def D : ℕ := shapeDim I.d I.shape

/-- Vectors of `Z_B`. -/
abbrev Vec : Type := Fin I.D → ZMod I.base.p

/-- `j`-cochains of `Q` with values in `Z_B`. -/
abbrev Cochain (hQ : IsGroupTable I.base.Q) : Type :=
  letI := hQ.group; (Fin I.j → TableGroup I.base.Q) → I.Vec

/-- `P_B` and `N_B`. -/
def PBsp : Submodule (ZMod I.base.p) I.Vec := spanVecs (decFp I.base.p) I.D I.PB
def NBsp : Submodule (ZMod I.base.p) I.Vec := spanVecs (decFp I.base.p) I.D I.NB

/-- Decode a listed cochain. -/
def decCochain (hQ : IsGroupTable I.base.Q) (f : List FVec) : I.Cochain hQ :=
  fun q => decVec (decFp I.base.p) I.D (f.getD (cochainIndex I.base.Q.length q) [])

section Semantics

variable (hQ : IsGroupTable I.base.Q)
  (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)))
  (α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))
  (β : I.base.Γ →* TableAut hQ)

/-- The action of `q ∈ Q` on `Z_B`. -/
noncomputable def LQ (q : TableGroup I.base.Q) : Matrix (Fin I.D) (Fin I.D) (ZMod I.base.p) :=
  shapeMat I.base.p I.d (fun k => ρ k q) I.shape

/-- The action of `g ∈ Γ` on `Z_B`. -/
noncomputable def LΓ (g : I.base.Γ) : Matrix (Fin I.D) (Fin I.D) (ZMod I.base.p) :=
  shapeMat I.base.p I.d (fun k => α k g) I.shape

/-- `δ` on cochains of any degree, for the action `LQ`. -/
noncomputable def δ {i : ℕ} (f : (letI := hQ.group; (Fin i → TableGroup I.base.Q) → I.Vec)) :
    (letI := hQ.group; (Fin (i + 1) → TableGroup I.base.Q) → I.Vec) :=
  letI := hQ.group
  cobdry (fun q => (Matrix.toLin' (I.LQ hQ ρ q)).toAddMonoidHom) f

/-- Cocycles modulo `P_B` with values in `N_B`: representatives of classes in `H^j(Q, N_B/P_B)`. -/
def IsCocycle (f : I.Cochain hQ) : Prop :=
  (∀ q, f q ∈ I.NBsp) ∧ ∀ q, I.δ hQ ρ f q ∈ I.PBsp

/-- The zero subspace of `H^j` at the cochain level: the span of the coboundaries `δu` with `u`
valued in `N_B`, and of the cochains valued in `P_B`. -/
def Trivial : Submodule (ZMod I.base.p) (I.Cochain hQ) :=
  letI := hQ.group
  Submodule.span (ZMod I.base.p)
    ({f | ∃ (i : ℕ) (e : i + 1 = I.j) (u : (Fin i → TableGroup I.base.Q) → I.Vec),
        (∀ q, u q ∈ I.NBsp) ∧ ∀ q : Fin I.j → TableGroup I.base.Q,
          f q = I.δ hQ ρ u (fun t => q (Fin.cast e t))} ∪
      {f | ∀ q, f q ∈ I.PBsp})

/-- The numerator `N ≤ H^j(Q, B)`, at the cochain level. -/
def Nsp : Submodule (ZMod I.base.p) (I.Cochain hQ) :=
  Submodule.span (ZMod I.base.p) {f | ∃ g ∈ I.N, I.decCochain hQ g = f} ⊔ I.Trivial hQ ρ

/-- The denominator `P ≤ N`, at the cochain level. -/
def Psp : Submodule (ZMod I.base.p) (I.Cochain hQ) :=
  Submodule.span (ZMod I.base.p) {f | ∃ g ∈ I.P, I.decCochain hQ g = f} ⊔ I.Trivial hQ ρ

/-- The action of `g ∈ Γ` on cochains: `(g f)(q₁, …, q_j) = α_g f(β_g⁻¹ q₁, …, β_g⁻¹ q_j)`
(`group:problem-and-main-results`). -/
noncomputable def act (g : I.base.Γ) (f : I.Cochain hQ) : I.Cochain hQ :=
  fun q => (I.LΓ α g).mulVec (f fun t => (β g)⁻¹ (q t))

/-- A lift `ĉ` of the translations: an affine action of `Γ` on `N/P`, matching the listed
translations on the generators. -/
def CocycleOK (ch : I.base.Γ → I.Cochain hQ) : Prop :=
  (∀ g, ch g ∈ I.Nsp hQ ρ) ∧
  (∀ g h, ch (g * h) - (ch g + I.act hQ α β g (ch h)) ∈ I.Psp hQ ρ) ∧
  ∀ (r : ℕ) (hr : r < I.base.Γgens.length) (σ : Equiv.Perm (Fin I.base.m))
    (hσ : PermRep I.base.m I.base.Γgens[r] σ),
    ch ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr) hσ⟩ - I.decCochain hQ (I.c.getD r [])
      ∈ I.Psp hQ ρ

/-- The transporter `Trans_Γ(x, y)` for `ψ_g(w) = g·w + ĉ_g` on `N/P`. -/
def Trans (ch : I.base.Γ → I.Cochain hQ) : Set (Equiv.Perm (Fin I.base.m)) :=
  {σ | ∃ g : I.base.Γ, g.1 = σ ∧
    I.act hQ α β g (I.decCochain hQ I.x) + ch g - I.decCochain hQ I.y ∈ I.Psp hQ ρ}

/-- Representations of `Q` and actions of `Γ` with the listed generator values, compatible:
`α_k(g) ρ_k(q) = ρ_k(β_g q) α_k(g)`. -/
def ActionsOK : Prop :=
  (∀ k < I.dims.length, I.base.QHomOK hQ
      (I.rhoQ.map fun r => decMat (decFp I.base.p) (I.d k) (I.d k) (r.getD k [])) (ρ k)) ∧
  (∀ k < I.dims.length, HomOnGens I.base.Γgens
      (I.alphaΓ.map fun r => decMat (decFp I.base.p) (I.d k) (I.d k) (r.getD k [])) (α k)) ∧
  I.base.BetaOK hQ β ∧
  letI := hQ.group
  ∀ k g (q : TableGroup I.base.Q), α k g * ρ k q = ρ k (β g q) * α k g

end Semantics

/-- Validity (`group:problem-and-main-results`). The compatible actions on the arguments, given on generators
and fixing the summand labels, are item (iii). -/
structure Valid : Prop where
  base : I.base.Valid
  degree_mem : I.j = 1 ∨ I.j = 2
  factors : ∀ c ∈ I.shape, ∀ f ∈ c, f.idx < I.dims.length ∧ f.twist = 0
  /-- `j = 1`: a tensor presentation of degree at most two. -/
  degree : I.j = 1 → I.shape.degree ≤ 2
  /-- `j = 2`: the single argument space `V_1 = B`. -/
  single : I.j = 2 →
    I.shape = [[⟨0, false, 0⟩]] ∧ I.dims.length = 1 ∧ I.PB = [] ∧ I.NBsp = ⊤
  actions : ∃ ρ α β, I.ActionsOK base.table ρ α β
  wf : ∀ v ∈ I.PB ++ I.NB, WellFormedVec I.base.p 1 I.D v
  cochains_wf : ∀ f ∈ I.N ++ I.P ++ I.c ++ [I.x, I.y],
    f.length = I.base.Q.length ^ I.j ∧ ∀ v ∈ f, WellFormedVec I.base.p 1 I.D v
  /-- The coefficient module: `P_B ≤ N_B`, both invariant. -/
  coeff : I.PBsp ≤ I.NBsp ∧ ∀ ρ α β, I.ActionsOK base.table ρ α β →
    (∀ q, I.NBsp.map (Matrix.toLin' (I.LQ base.table ρ q)) ≤ I.NBsp ∧
      I.PBsp.map (Matrix.toLin' (I.LQ base.table ρ q)) ≤ I.PBsp) ∧
    ∀ g, I.NBsp.map (Matrix.toLin' (I.LΓ α g)) ≤ I.NBsp ∧
      I.PBsp.map (Matrix.toLin' (I.LΓ α g)) ≤ I.PBsp
  /-- The listed cochains are cocycles; `P ≤ N`; both are `Γ`-invariant; the translations extend
  to an affine action; `x, y ∈ N`. -/
  subquotient : ∀ ρ α β, I.ActionsOK base.table ρ α β →
    (∀ f ∈ I.N ++ I.P ++ I.c ++ [I.x, I.y], I.IsCocycle base.table ρ (I.decCochain base.table f)) ∧
    I.Psp base.table ρ ≤ I.Nsp base.table ρ ∧
    (∀ g, ∀ f ∈ I.Nsp base.table ρ, I.act base.table α β g f ∈ I.Nsp base.table ρ) ∧
    (∀ g, ∀ f ∈ I.Psp base.table ρ, I.act base.table α β g f ∈ I.Psp base.table ρ) ∧
    (∃ ch, I.CocycleOK base.table ρ α β ch) ∧
    I.decCochain base.table I.x ∈ I.Nsp base.table ρ ∧
    I.decCochain base.table I.y ∈ I.Nsp base.table ρ
  budget : I.base.p ^ I.dims.sum ≤ I.budget

/-- The specification: the complete transporter in `Γ`. -/
def Spec (out : TransOut) : Prop :=
  ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β →
    ∀ ch, I.CocycleOK hQ ρ α β ch → TransOutSpec I.base.Γ (I.Trans hQ ρ α β ch) out

end CohomTransInst

/-! ## Matching two small subsets -/

/-- The input of **`group:small-subset`**: a permutation group
`Γ = ⟨gens⟩ ≤ Sym(m)` that also acts on an explicitly listed set `Λ = {0, …, lam - 1}`, given by
the images `lamGens[r]` of the generators; two subsets `A, B ⊆ Λ`; and a unary budget of at
least `2^|A|`, so that the bound `2^{O(k)} · poly(InSize)` is polynomial in the encoded length. -/
structure SmallSubsetInst where
  m : ℕ
  gens : List (List ℕ)
  /-- The size of `Λ`. -/
  lam : ℕ
  /-- `lamGens[r]` lists the images of `0, …, lam - 1` under `gens[r]`. -/
  lamGens : List (List ℕ)
  A : List ℕ
  B : List ℕ
  budget : ℕ

namespace SmallSubsetInst

open Turing.MultiTapeTM

/-- Instances as tuples. -/
def equivTuple : SmallSubsetInst ≃
    ℕ × List (List ℕ) × ℕ × List (List ℕ) × List ℕ × List ℕ × ℕ where
  toFun I := (I.m, I.gens, I.lam, I.lamGens, I.A, I.B, I.budget)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
noncomputable def enc : SmallSubsetInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
      (encPair (encList (encList encUnary)) (encPair (encList encUnary)
        (encPair (encList encUnary) encUnary))))))

variable (I : SmallSubsetInst)

/-- The group `Γ`. -/
def Γ : Subgroup (Equiv.Perm (Fin I.m)) := genGroup I.m I.gens

/-- The action `φ : Γ → Sym(Λ)` takes the listed values on the generators. -/
def ActOK (φ : I.Γ →* Equiv.Perm (Fin I.lam)) : Prop :=
  ∀ (r : ℕ) (hr : r < I.gens.length) (σ : Equiv.Perm (Fin I.m)) (hσ : PermRep I.m I.gens[r] σ),
    PermRep I.lam (I.lamGens.getD r []) (φ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr) hσ⟩)

/-- Validity: the generators are permutations of `Ω`; their listed images on `Λ` extend to an
action of `Γ`; `A, B ⊆ Λ` are duplicate-free lists of the same size `k`; and `2^k ≤ budget`. -/
structure Valid : Prop where
  perms : PermsOK I.m I.gens
  lam_len : I.lamGens.length = I.gens.length
  act : ∃ φ, I.ActOK φ
  nodup : I.A.Nodup ∧ I.B.Nodup
  sub : ∀ x ∈ I.A ++ I.B, x < I.lam
  card : I.A.length = I.B.length
  budget : 2 ^ I.A.length ≤ I.budget

/-- The setwise transporter `{g ∈ Γ : g A = B}` for the action `φ`. -/
def Trans (φ : I.Γ →* Equiv.Perm (Fin I.lam)) : Set (Equiv.Perm (Fin I.m)) :=
  {σ | ∃ g : I.Γ, g.1 = σ ∧ ∀ i : Fin I.lam, (i : ℕ) ∈ I.A ↔ (φ g i : ℕ) ∈ I.B}

/-- The specification: the complete transporter in `Γ`, a witness times the source stabilizer. -/
def Spec (out : TransOut) : Prop :=
  ∀ φ, I.ActOK φ → TransOutSpec I.Γ (I.Trans φ) out

end SmallSubsetInst

end GroupIso
