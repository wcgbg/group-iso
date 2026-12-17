import GroupIso.Classical.F2ClCoh.InsSpecProof
import GroupIso.ThreeTensor.TTI2.Deep.T.CanonMath

/-!
# `tensor:cubic-cohomology`: the primitive `b` by linear equations on generators

The algorithmic clause of `tensor:cubic-cohomology`: "a cocycle
`c : D → T/J(T)` specified by its values on the generators has a unique `b ∈ T/J(T)` with
`c(g) = (g - 1) b`, computable by solving these linear equations on generators."

An instance (`PrimInst`) is a presentation of `F_q`, the dimensions `n₁, n₂, n₃` of `T₁, T₂, T₃`,
the matrices of the generators `g_t` of `D` on `T₁, T₂, T₃`, and the values `c(g_t) ∈ T`
(representatives modulo `J(T)`) in the Kronecker coordinates of `T = T₁ ⊗ T₂ ⊗ T₃`
(`F2ClCoh.kronE3`). The algorithm `primAlg`:

1. computes the columns of the pairing map, which span `J(T)` (`F2ClCoh.InsInst.cs`, the
   algorithm of `tensor:insertion-support` (iii));
2. computes a basis `y_k` of the orthogonal complement `J(T)^⊥` (the kernel of the matrix whose
   rows span `J(T)`), so that `w ∈ J(T)` iff `y_k ⬝ w = 0` for all `k` (`mem_spanVecs_iff_perp`);
3. solves the linear equations `y_k ⬝ ((M_t - 1) b) = y_k ⬝ c(g_t)` in `b`, where `M_t` is the
   Kronecker product of the generator matrices (the matrix of `g_t` on `T`).

`primSpec`: a returned `b` satisfies `c(g_t) ≡ (g_t - 1) b (mod J(T))` for every generator, and
`none` is returned only if no such `b` exists.

Not a numbered environment.
-/

namespace GroupIso.F4Alg8

open GroupIso.FqLA GroupIso.MTC.Alg GroupIso.F2ClCoh GroupIso.Classical Matrix
open scoped TensorProduct

/-- An instance of the computation of `b` in `tensor:cubic-cohomology`: a presentation
`(p, poly)` of `F_q`, the dimensions of `T₁, T₂, T₃`, the matrices of the generators of `D` on
`T₁, T₂, T₃`, and the values of the cocycle on the generators in Kronecker coordinates of `T`. -/
structure PrimInst where
  /-- The characteristic. -/
  p : ℕ
  /-- The defining polynomial of `F_q` over `F_p`. -/
  poly : List ℕ
  /-- `dim T₁`. -/
  n₁ : ℕ
  /-- `dim T₂`. -/
  n₂ : ℕ
  /-- `dim T₃`. -/
  n₃ : ℕ
  /-- The matrices of the generators on `T₁, T₂, T₃`. -/
  gens : List (FMat × FMat × FMat)
  /-- The values `c(g_t)` of the cocycle on the generators (Kronecker coordinates of `T`). -/
  cv : List FVec

/-! ### The list algorithm -/

section Defs

variable (F : FieldPres)

/-- The matrix of a generator on `T = T₁ ⊗ (T₂ ⊗ T₃)` (Kronecker coordinates). -/
def cubeM (n₁ n₂ n₃ : ℕ) (g : FMat × FMat × FMat) : FMat :=
  kronQ F n₁ (n₂ * n₃) g.1 (kronQ F n₂ n₃ g.2.1 g.2.2)

/-- The row `y^T (M - 1)` of the equation `y ⬝ ((M - 1) b) = y ⬝ c`. -/
def eqRow (N : ℕ) (M : FMat) (y : FVec) : FVec :=
  (List.range N).map fun v => subE F (dotE F N y (colL N v M)) (y.getD v [])

/-- The equations `y ⬝ ((M_t - 1) b) = y ⬝ c_t` for all generators `t` and all `y ∈ P`. -/
def eqsL (n₁ n₂ n₃ : ℕ) (gens : List (FMat × FMat × FMat)) (cv P : List FVec) :
    List (FVec × FElt) :=
  (List.range gens.length).flatMap fun t => P.map fun y =>
    (eqRow F (n₁ * (n₂ * n₃)) (cubeM F n₁ n₂ n₃ (gens.getD t ([], [], []))) y,
      dotE F (n₁ * (n₂ * n₃)) y (cv.getD t []))

end Defs

namespace PrimInst

variable (I : PrimInst)

/-- The field presentation. -/
abbrev F : FieldPres := ⟨I.p, I.poly⟩

/-- `dim T`. -/
abbrev N : ℕ := I.n₁ * (I.n₂ * I.n₃)

/-- The instance of `tensor:insertion-support` (iii) with the same data (and `U = 0`). -/
abbrev ins : InsInst := ⟨I.p, I.poly, I.n₁, I.n₂, I.n₃, 0, I.gens.map fun g => (g.1, g.2.1, g.2.2, [])⟩

/-- The columns of the pairing map; they span `J(T)`. -/
def js : List FVec := I.ins.cs

/-- A basis of the orthogonal complement `J(T)^⊥`. -/
def perpL : List FVec := kernel I.F I.js.length I.N I.js

/-- The equations on `b`. -/
def eqs : List (FVec × FElt) := eqsL I.F I.n₁ I.n₂ I.n₃ I.gens I.cv I.perpL

end PrimInst

/-- **The algorithm of `tensor:cubic-cohomology`**: a solution `b` of the
linear equations on generators, or `none`. -/
def primAlg (I : PrimInst) : Option FVec :=
  solve I.F I.eqs.length I.N (I.eqs.map Prod.fst) (I.eqs.map Prod.snd)

/-! ### Decoding -/

section Decode

variable {F : FieldPres} [Fact F.p.Prime] [Fact (Irreducible F.toPoly)]

/-- A system given as a list of equations. -/
theorem sys_iff {m : ℕ} (eqs : List (FVec × FElt)) (x : Fin m → F.K) :
    decMat F.dec eqs.length m (eqs.map Prod.fst) *ᵥ x = decVec F.dec eqs.length (eqs.map Prod.snd) ↔
      ∀ e ∈ eqs, decVec F.dec m e.1 ⬝ᵥ x = F.dec e.2 := by
  rw [List.forall_mem_iff_getElem, funext_iff]
  refine ⟨fun h i hi => ?_, fun h i => ?_⟩
  · have := h ⟨i, hi⟩
    simpa [Matrix.mulVec, dotProduct, decMat, decVec, List.getD_eq_getElem _ _ hi,
      List.getElem?_eq_getElem hi] using this
  · have := h i i.2
    simpa [Matrix.mulVec, dotProduct, decMat, decVec, List.getD_eq_getElem _ _ i.2,
      List.getElem?_eq_getElem i.2] using this

/-- **The row of an equation**: `(y^T (M - 1)) ⬝ x = y ⬝ (M x - x)`. -/
theorem eqRow_dot (hF : F.Valid) (N : ℕ) (M : FMat) (y : FVec) (x : Fin N → F.K) :
    decVec F.dec N (eqRow F N M y) ⬝ᵥ x =
      decVec F.dec N y ⬝ᵥ (decMat F.dec N N M *ᵥ x - x) := by
  have hrow : decVec F.dec N (eqRow F N M y) = decVec F.dec N y ᵥ* decMat F.dec N N M -
      decVec F.dec N y := by
    funext v
    simp only [decVec, eqRow, Pi.sub_apply]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, dec_subE hF,
      dec_dotE hF]
    congr 1
    simp only [dotProduct, vecMul, decVec, decMat, colL, entry]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp
  rw [hrow, sub_dotProduct, dotProduct_sub, dotProduct_mulVec]

/-- The linear form `w ↦ y ⬝ w`. -/
def dotLin {K : Type*} [CommRing K] {N : ℕ} (y : Fin N → K) : (Fin N → K) →ₗ[K] K where
  toFun w := y ⬝ᵥ w
  map_add' w w' := dotProduct_add y w w'
  map_smul' c w := dotProduct_smul c y w

/-- **Membership in a span through the orthogonal complement**: `w` lies in the span of the
listed vectors `Js` iff it is orthogonal to every vector of the computed basis of `Js^⊥`. -/
theorem mem_spanVecs_iff_perp (hF : F.Valid) (N : ℕ) (Js : List FVec) (w : Fin N → F.K) :
    w ∈ spanVecs F.dec N Js ↔
      ∀ y ∈ kernel F Js.length N Js, decVec F.dec N y ⬝ᵥ w = 0 := by
  -- the orthogonality condition, as membership in the computed kernel
  have hker : ∀ a : Fin N → F.K, a ∈ spanVecs F.dec N (kernel F Js.length N Js) ↔
      ∀ u ∈ Js, decVec F.dec N u ⬝ᵥ a = 0 := fun a => by
    rw [mem_kernel_span_iff hF]
    rfl
  -- linear conditions on a span
  have hspan : ∀ (L : List FVec) (f : (Fin N → F.K) →ₗ[F.K] F.K),
      (∀ a ∈ spanVecs F.dec N L, f a = 0) ↔ ∀ y ∈ L, f (decVec F.dec N y) = 0 := by
    intro L f
    refine ⟨fun h y hy => h _ (Submodule.subset_span ⟨y, hy, rfl⟩), fun h a ha => ?_⟩
    have hle : spanVecs F.dec N L ≤ LinearMap.ker f := Submodule.span_le.2 fun _ ⟨y, hy, e⟩ =>
      e ▸ h y hy
    exact hle ha
  constructor
  · intro hw y hy
    have hy' : decVec F.dec N y ∈ spanVecs F.dec N (kernel F Js.length N Js) :=
      Submodule.subset_span ⟨y, hy, rfl⟩
    have h1 := (hker _).1 hy'
    have h2 := (hspan Js (dotLin (decVec F.dec N y))).2
      (fun u hu => by
        show decVec F.dec N y ⬝ᵥ _ = 0
        rw [dotProduct_comm]
        exact h1 u hu) w hw
    exact h2
  · intro h
    rw [GroupIso.W12T.mem_iff_dot]
    intro a ha
    have haK : a ∈ spanVecs F.dec N (kernel F Js.length N Js) :=
      (hker a).2 fun u hu => by
        rw [dotProduct_comm]
        exact ha _ (Submodule.subset_span ⟨u, hu, rfl⟩)
    have := (hspan (kernel F Js.length N Js) (dotLin w)).2
      (fun y hy => by
        show w ⬝ᵥ _ = 0
        rw [dotProduct_comm]
        exact h y hy) a haK
    show a ⬝ᵥ w = 0
    rw [dotProduct_comm]
    exact this

end Decode

end GroupIso.F4Alg8
