import GroupIso.ThreeTensor.Basic
import GroupIso.Prelim.QTMT
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.FieldTheory.Finite.Trace

/-!
# 3-tensor isomorphism: the problem

* `def:3TI`, restated at `def:3TI`: `tensorAct`, `def_3TI`.
* `thm:tensor-iso`: the instance type `TI3Inst`.
* `tensor:three-tensor`: the instance type `TI3CosetInst`.
* `tensor:algorithm-correctness`, mathematical core: the trace embedding
  `T ↦ T̂` of `tensor:the-initial-comparison` is injective and equivariant (`tensor_algorithm_correctness`).

The theorems `thm_tensor_iso` and `tensor_three_tensor` are in `ThreeTensor/Problem.lean`, after
the algorithm of `ThreeTensor/TTI/`.

## Encodings

A 3-way array over `F_q` is a nested list `A[i][j][k]` of field elements, decoded by `decArr3`.
The field is a `FieldPres` (`prelim:notation`). The bound `q^{O(ℓ+m+n)}` is expressed by a unary
budget field: valid instances have `q^(ℓ+m+n) ≤ budget` (conventions.md). Matrix groups in
`tensor:three-tensor` are given by generator triples of matrices; the output is a triple of
matrices and a list of generator triples, specified by `CosetSpec`.
-/

namespace GroupIso.ThreeTensor

open Turing.MultiTapeTM Matrix

section Action

variable {K : Type*} [CommRing K] {l m n : ℕ}

/-- `ℓ × m × n` 3-way arrays over `K`. -/
abbrev Arr3 (K : Type*) (l m n : ℕ) : Type _ := Fin l → Fin m → Fin n → K

/-- The action of `(R, S, T)` on 3-way arrays (`def:3TI`):
`(R,S,T)·B = (∑_{i',j',k'} r_{i,i'} s_{j,j'} t_{k,k'} b_{i',j',k'})_{i,j,k}`. The matrices may be
rectangular; the action of `def:3TI` is the square case. -/
def tensorAct {l' m' n' : ℕ} (R : Matrix (Fin l') (Fin l) K) (S : Matrix (Fin m') (Fin m) K)
    (T : Matrix (Fin n') (Fin n) K) (B : Arr3 K l m n) : Arr3 K l' m' n' :=
  fun i j k => ∑ i', ∑ j', ∑ k', R i i' * S j j' * T k k' * B i' j' k'

/-- Mode products, one argument at a time. -/
def mode1 {l' : ℕ} (R : Matrix (Fin l') (Fin l) K) (B : Arr3 K l m n) : Arr3 K l' m n :=
  fun i j k => ∑ i', R i i' * B i' j k

/-- The mode product in the second argument. -/
def mode2 {m' : ℕ} (S : Matrix (Fin m') (Fin m) K) (B : Arr3 K l m n) : Arr3 K l m' n :=
  fun i j k => ∑ j', S j j' * B i j' k

/-- The mode product in the third argument. -/
def mode3 {n' : ℕ} (T : Matrix (Fin n') (Fin n) K) (B : Arr3 K l m n) : Arr3 K l m n' :=
  fun i j k => ∑ k', T k k' * B i j k'

theorem tensorAct_eq_mode {l' m' n' : ℕ} (R : Matrix (Fin l') (Fin l) K)
    (S : Matrix (Fin m') (Fin m) K) (T : Matrix (Fin n') (Fin n) K) (B : Arr3 K l m n) :
    tensorAct R S T B = mode1 R (mode2 S (mode3 T B)) := by
  funext i j k
  simp [tensorAct, mode1, mode2, mode3, Finset.mul_sum, mul_assoc]

theorem mode1_mul {l' l'' : ℕ} (R : Matrix (Fin l'') (Fin l') K) (R' : Matrix (Fin l') (Fin l) K)
    (B : Arr3 K l m n) : mode1 (R * R') B = mode1 R (mode1 R' B) := by
  funext i j k
  simp only [mode1, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem mode2_mul {m' m'' : ℕ} (S : Matrix (Fin m'') (Fin m') K) (S' : Matrix (Fin m') (Fin m) K)
    (B : Arr3 K l m n) : mode2 (S * S') B = mode2 S (mode2 S' B) := by
  funext i j k
  simp only [mode2, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem mode3_mul {n' n'' : ℕ} (T : Matrix (Fin n'') (Fin n') K) (T' : Matrix (Fin n') (Fin n) K)
    (B : Arr3 K l m n) : mode3 (T * T') B = mode3 T (mode3 T' B) := by
  funext i j k
  simp only [mode3, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem mode1_mode2 {l' m' : ℕ} (R : Matrix (Fin l') (Fin l) K) (S : Matrix (Fin m') (Fin m) K)
    (B : Arr3 K l m n) : mode1 R (mode2 S B) = mode2 S (mode1 R B) := by
  funext i j k
  simp only [mode1, mode2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mode1_mode3 {l' n' : ℕ} (R : Matrix (Fin l') (Fin l) K) (T : Matrix (Fin n') (Fin n) K)
    (B : Arr3 K l m n) : mode1 R (mode3 T B) = mode3 T (mode1 R B) := by
  funext i j k
  simp only [mode1, mode3, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mode2_mode3 {m' n' : ℕ} (S : Matrix (Fin m') (Fin m) K) (T : Matrix (Fin n') (Fin n) K)
    (B : Arr3 K l m n) : mode2 S (mode3 T B) = mode3 T (mode2 S B) := by
  funext i j k
  simp only [mode2, mode3, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem tensorAct_one (B : Arr3 K l m n) : tensorAct 1 1 1 B = B := by
  funext i j k
  simp [tensorAct, Matrix.one_apply]

theorem tensorAct_mul {l' m' n' l'' m'' n'' : ℕ} (R : Matrix (Fin l'') (Fin l') K)
    (R' : Matrix (Fin l') (Fin l) K) (S : Matrix (Fin m'') (Fin m') K)
    (S' : Matrix (Fin m') (Fin m) K) (T : Matrix (Fin n'') (Fin n') K)
    (T' : Matrix (Fin n') (Fin n) K) (B : Arr3 K l m n) :
    tensorAct (R * R') (S * S') (T * T') B = tensorAct R S T (tensorAct R' S' T' B) := by
  simp only [tensorAct_eq_mode, mode1_mul, mode2_mul, mode3_mul, mode1_mode2, mode1_mode3,
    mode2_mode3]

/-- The ambient group `GL(ℓ) × GL(m) × GL(n)`. -/
abbrev Gam (K : Type*) [CommRing K] (l m n : ℕ) : Type _ :=
  GL (Fin l) K × GL (Fin m) K × GL (Fin n) K

/-- The action of `g ∈ GL(ℓ) × GL(m) × GL(n)` on 3-way arrays. -/
def gamAct (g : Gam K l m n) (B : Arr3 K l m n) : Arr3 K l m n :=
  tensorAct (g.1 : Matrix (Fin l) (Fin l) K) (g.2.1 : Matrix (Fin m) (Fin m) K)
    (g.2.2 : Matrix (Fin n) (Fin n) K) B

/-- `gamAct` is a group action. -/
instance : MulAction (Gam K l m n) (Arr3 K l m n) where
  smul := gamAct
  one_smul B := tensorAct_one B
  mul_smul _ _ B := tensorAct_mul _ _ _ _ _ _ B

theorem gam_smul_def (g : Gam K l m n) (B : Arr3 K l m n) : g • B = gamAct g B := rfl

/-- **`def:3TI`** (restated at `def:3TI`). Two `ℓ × m × n` arrays `A`, `B` are
isomorphic as 3-tensors if there are `R ∈ GL(ℓ)`, `S ∈ GL(m)`, `T ∈ GL(n)` with
`a_{i,j,k} = ∑ r_{i,i'} s_{j,j'} t_{k,k'} b_{i',j',k'}`. -/
def def_3TI (A B : Arr3 K l m n) : Prop :=
  ∃ R : GL (Fin l) K, ∃ S : GL (Fin m) K, ∃ T : GL (Fin n) K,
    A = tensorAct (R : Matrix (Fin l) (Fin l) K) (S : Matrix (Fin m) (Fin m) K)
      (T : Matrix (Fin n) (Fin n) K) B

/-- Isomorphism of 3-tensors is the orbit relation of `Gam`. -/
theorem def_3TI_iff_orbit (A B : Arr3 K l m n) :
    def_3TI A B ↔ ∃ g : Gam K l m n, g • B = A := by
  constructor
  · rintro ⟨R, S, T, h⟩; exact ⟨(R, S, T), h.symm⟩
  · rintro ⟨g, h⟩; exact ⟨g.1, g.2.1, g.2.2, h.symm⟩

/-- The tensor transporter `Trans_Γ(T, T') = {g ∈ Γ : (g₁ ⊗ g₂ ⊗ g₃) T = T'}` (`tensor:three-tensor`). -/
def tensorTrans (Γ : Subgroup (Gam K l m n)) (T T' : Arr3 K l m n) : Set (Gam K l m n) :=
  {g | g ∈ Γ ∧ g • T = T'}

end Action

section Trace

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Fintype L] [Algebra (ZMod p) L]
  {n₁ n₂ n₃ : ℕ}

/-- The trace form `T̂(a₁,a₂,a₃) = Tr_{F_q/F_p}((a₁ ⊗ a₂ ⊗ a₃)(T))` of `tensor:the-initial-comparison`, with
`a_i ∈ U_i^* = F_q^{n_i}` in coordinates. It is `F_p`-trilinear in `(a₁, a₂, a₃)`. -/
noncomputable def traceHat (T : Arr3 L n₁ n₂ n₃) (a₁ : Fin n₁ → L) (a₂ : Fin n₂ → L)
    (a₃ : Fin n₃ → L) : ZMod p :=
  Algebra.trace (ZMod p) L (∑ i, ∑ j, ∑ k, a₁ i * a₂ j * a₃ k * T i j k)

/-- The contragredient action on the trace forms: `(g·F)(a) = F(a ∘ g)`, where `a ∘ g` is
`vecMul a g` in coordinates. -/
def hatAct (g : Gam L n₁ n₂ n₃) (F : (Fin n₁ → L) → (Fin n₂ → L) → (Fin n₃ → L) → ZMod p) :
    (Fin n₁ → L) → (Fin n₂ → L) → (Fin n₃ → L) → ZMod p :=
  fun a₁ a₂ a₃ => F (a₁ ᵥ* (g.1 : Matrix _ _ L)) (a₂ ᵥ* (g.2.1 : Matrix _ _ L))
    (a₃ ᵥ* (g.2.2 : Matrix _ _ L))

omit [Fintype L] in
/-- A row vector as a `1 × n` matrix. -/
def rowM {n : ℕ} (a : Fin n → L) : Matrix (Fin 1) (Fin n) L := fun _ i => a i

omit [Fintype L] in
theorem rowM_mul {n : ℕ} (a : Fin n → L) (g : Matrix (Fin n) (Fin n) L) :
    rowM a * g = rowM (a ᵥ* g) := by
  ext _ j
  simp [rowM, Matrix.mul_apply, Matrix.vecMul, dotProduct]

omit [Fintype L] in
theorem sum_eq_tensorAct_row (T : Arr3 L n₁ n₂ n₃) (a₁ : Fin n₁ → L) (a₂ : Fin n₂ → L)
    (a₃ : Fin n₃ → L) :
    ∑ i, ∑ j, ∑ k, a₁ i * a₂ j * a₃ k * T i j k = tensorAct (rowM a₁) (rowM a₂) (rowM a₃) T 0 0 0 :=
  rfl

theorem traceHat_injective : Function.Injective (traceHat (p := p) (L := L) (n₁ := n₁)
    (n₂ := n₂) (n₃ := n₃)) := by
  intro T T' h
  funext i j k
  have key : ∀ y : L, Algebra.trace (ZMod p) L ((T i j k - T' i j k) * y) = 0 := by
    intro y
    have e := congrFun (congrFun (congrFun h (Pi.single i y)) (Pi.single j 1)) (Pi.single k 1)
    simp [traceHat, Pi.single_apply] at e
    rw [sub_mul, map_sub, mul_comm (T i j k) y, mul_comm (T' i j k) y, e, sub_self]
  by_contra hne
  exact sub_ne_zero.2 hne ((traceForm_nondegenerate (ZMod p) L).1 _ fun y => by
    rw [Algebra.traceForm_apply]; exact key y)

omit [Fintype L] in
theorem traceHat_smul (g : Gam L n₁ n₂ n₃) (T : Arr3 L n₁ n₂ n₃) :
    traceHat (p := p) (g • T) = hatAct g (traceHat T) := by
  funext a₁ a₂ a₃
  simp only [traceHat, hatAct, gam_smul_def, gamAct, sum_eq_tensorAct_row, ← rowM_mul,
    tensorAct_mul]

/-- **`tensor:algorithm-correctness`**, mathematical core. The algorithm is the
fuelled machine of `ThreeTensor/TTI/` (`TTI.solve`), whose correctness is `TTI.solve_correct`.
The ingredient of the statement that concerns the initial call (`tensor:the-initial-comparison`, `tensor:algorithm-correctness`) is formalized here: the
trace embedding `T ↦ T̂` into `F_p`-valued trilinear forms on `∏ U_i^*` is injective and
equivariant for the contragredient action, so comparing `T̂` and `T̂'` under any subgroup
`Γ_in` preserves exactly the transformations between `T` and `T'`, and the initial call computes
`Trans_{Γ_in}(T, T')`. The union-return identity used in the proof is
`GroupIso.stabilizer_eq_closure_of_trans_eq_iUnion` (`transport:union`); the reset count is
`smallerCall_reset_bound`. -/
theorem tensor_algorithm_correctness :
    Function.Injective (traceHat (p := p) (L := L) (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) ∧
    (∀ (g : Gam L n₁ n₂ n₃) (T : Arr3 L n₁ n₂ n₃),
      traceHat (p := p) (g • T) = hatAct g (traceHat T)) ∧
    ∀ (Γ : Subgroup (Gam L n₁ n₂ n₃)) (T T' : Arr3 L n₁ n₂ n₃),
      tensorTrans Γ T T' = {g | g ∈ Γ ∧ hatAct g (traceHat (p := p) T) = traceHat T'} := by
  refine ⟨traceHat_injective, traceHat_smul, fun Γ T T' => ?_⟩
  ext g
  simp only [tensorTrans, Set.mem_ofPred_eq, ← traceHat_smul]
  exact and_congr_right fun _ => traceHat_injective.eq_iff.symm

end Trace

noncomputable section Instances

/-- Decode an `ℓ × m × n` array given as nested lists. -/
def decArr3 {K : Type*} [Zero K] (dec : FElt → K) (l m n : ℕ) (A : List (List FVec)) :
    Arr3 K l m n :=
  fun i j k => dec (((A.getD i []).getD j []).getD k [])

/-- A well-formed `ℓ × m × n` array over `F_q`, `q = p^f`. -/
def WellFormedArr3 (p f l m n : ℕ) (A : List (List FVec)) : Prop :=
  A.length = l ∧ ∀ r ∈ A, r.length = m ∧ ∀ v ∈ r, WellFormedVec p f n v

/-- An instance of `thm:tensor-iso`: two `ℓ × m × n` arrays over `F_q`, and a unary budget. -/
structure TI3Inst where
  field : FieldPres
  l : ℕ
  m : ℕ
  n : ℕ
  A : List (List FVec)
  B : List (List FVec)
  /-- A unary budget of at least `q^(ℓ+m+n)`. -/
  budget : ℕ

namespace TI3Inst

/-- The flat tuple form of an instance. -/
abbrev Tuple : Type :=
  (ℕ × List ℕ) × ℕ × ℕ × ℕ × List (List FVec) × List (List FVec) × ℕ

/-- Instances as flat tuples. -/
def equivTuple : TI3Inst ≃ Tuple where
  toFun I := ((I.field.p, I.field.poly), I.l, I.m, I.n, I.A, I.B, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2⟩
  left_inv I := by rcases I with ⟨⟨p, poly⟩, l, m, n, A, B, budget⟩; rfl
  right_inv t := by rcases t with ⟨⟨p, poly⟩, l, m, n, A, B, budget⟩; rfl

/-- The encoding of instances. -/
noncomputable def enc : TI3Inst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
      (encPair encUnary (encPair (encList (encList QTMTInst.encFVec))
        (encPair (encList (encList QTMTInst.encFVec)) encUnary))))))

variable (I : TI3Inst)

/-- Well-formedness of the data, without the budget. -/
def WellFormed : Prop :=
  I.field.Valid ∧ WellFormedArr3 I.field.p I.field.deg I.l I.m I.n I.A ∧
    WellFormedArr3 I.field.p I.field.deg I.l I.m I.n I.B

/-- Validity: well-formed over a valid presentation of `F_q`, with `q^(ℓ+m+n) ≤ budget`. -/
def Valid : Prop := I.WellFormed ∧ I.field.q ^ (I.l + I.m + I.n) ≤ I.budget

/-- The two arrays are isomorphic as 3-tensors over `F_q`. -/
def Iso : Prop :=
  def_3TI (decArr3 I.field.dec I.l I.m I.n I.A) (decArr3 I.field.dec I.l I.m I.n I.B)

/-- The decision specification. -/
def Spec (b : Bool) : Prop := b = true ↔ I.Iso

end TI3Inst

/-- A triple of matrices, coding an element of `GL(n₁) × GL(n₂) × GL(n₃)`. -/
abbrev MatTriple : Type := FMat × FMat × FMat

/-- An instance of `tensor:three-tensor`: tensors `T, T' ∈ U₁ ⊗ U₂ ⊗ U₃` over `F_q`, generators
of `Γ_in ≤ ∏ GL(U_i)`, and a unary budget. -/
structure TI3CosetInst where
  field : FieldPres
  n₁ : ℕ
  n₂ : ℕ
  n₃ : ℕ
  T : List (List FVec)
  T' : List (List FVec)
  gens : List MatTriple
  /-- A unary budget of at least `q^(n₁+n₂+n₃)`. -/
  budget : ℕ

namespace TI3CosetInst

/-- The flat tuple form of an instance. -/
abbrev Tuple : Type :=
  (ℕ × List ℕ) × ℕ × ℕ × ℕ × List (List FVec) × List (List FVec) × List MatTriple × ℕ

/-- Instances as flat tuples. -/
def equivTuple : TI3CosetInst ≃ Tuple where
  toFun I := ((I.field.p, I.field.poly), I.n₁, I.n₂, I.n₃, I.T, I.T', I.gens, I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2⟩
  left_inv I := by rcases I with ⟨⟨p, poly⟩, n₁, n₂, n₃, T, T', gens, budget⟩; rfl
  right_inv t := by rcases t with ⟨⟨p, poly⟩, n₁, n₂, n₃, T, T', gens, budget⟩; rfl

/-- The encoding of matrix triples. -/
noncomputable abbrev encTriple : MatTriple ↪ List Bool :=
  encPair QTMTInst.encFMat (encPair QTMTInst.encFMat QTMTInst.encFMat)

/-- The encoding of instances. -/
noncomputable def enc : TI3CosetInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encPair encUnary
      (encPair encUnary (encPair (encList (encList QTMTInst.encFVec))
        (encPair (encList (encList QTMTInst.encFVec)) (encPair (encList encTriple) encUnary)))))))

/-- Coset answers: a witness triple and generator triples. -/
abbrev Out : Type := Option (MatTriple × List MatTriple)

/-- The encoding of answers. -/
noncomputable abbrev encOut : Out ↪ List Bool := encOption (encPair encTriple (encList encTriple))

variable (I : TI3CosetInst)

/-- The ambient group `∏ GL(U_i)` over the presented field. -/
abbrev G : Type := Gam I.field.K I.n₁ I.n₂ I.n₃

/-- The code `t` denotes the group element `g`. -/
def Codes (t : MatTriple) (g : I.G) : Prop :=
  (g.1 : Matrix _ _ I.field.K) = decMat I.field.dec I.n₁ I.n₁ t.1 ∧
  (g.2.1 : Matrix _ _ I.field.K) = decMat I.field.dec I.n₂ I.n₂ t.2.1 ∧
  (g.2.2 : Matrix _ _ I.field.K) = decMat I.field.dec I.n₃ I.n₃ t.2.2

/-- The prescribed subgroup `Γ_in`, generated by the decoded generator triples. -/
def Γin : Subgroup I.G := Subgroup.closure {g | ∃ t ∈ I.gens, I.Codes t g}

/-- The decoded tensors. -/
def src : Arr3 I.field.K I.n₁ I.n₂ I.n₃ := decArr3 I.field.dec I.n₁ I.n₂ I.n₃ I.T
/-- The decoded target tensor. -/
def tgt : Arr3 I.field.K I.n₁ I.n₂ I.n₃ := decArr3 I.field.dec I.n₁ I.n₂ I.n₃ I.T'

/-- Validity: a valid field, well-formed tensors, well-formed invertible generator triples, and
`q^(n₁+n₂+n₃) ≤ budget`. -/
def Valid : Prop :=
  I.field.Valid ∧
  WellFormedArr3 I.field.p I.field.deg I.n₁ I.n₂ I.n₃ I.T ∧
  WellFormedArr3 I.field.p I.field.deg I.n₁ I.n₂ I.n₃ I.T' ∧
  (∀ t ∈ I.gens, ∃ g : I.G, I.Codes t g) ∧
  (∀ t ∈ I.gens, WellFormedMat I.field.p I.field.deg I.n₁ I.n₁ t.1 ∧
    WellFormedMat I.field.p I.field.deg I.n₂ I.n₂ t.2.1 ∧
    WellFormedMat I.field.p I.field.deg I.n₃ I.n₃ t.2.2) ∧
  I.field.q ^ (I.n₁ + I.n₂ + I.n₃) ≤ I.budget

/-- The specification: the complete transporter `Trans_{Γ_in}(T, T')` as a coset. -/
def Spec (out : Out) : Prop := CosetSpec I.Codes I.Γin {g | g • I.src = I.tgt} out

end TI3CosetInst

end Instances

end GroupIso.ThreeTensor
