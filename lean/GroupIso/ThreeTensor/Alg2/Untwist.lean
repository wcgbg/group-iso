import GroupIso.GroupIsoSec.CohomTransport.Restrict.ArithPolyTime
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# Tensor matrices with twists, and orthogonal complements over `F_p`

Supporting facts for the proof of `thm:deg3` (`ThreeTensor/Alg2/`). This file is a copy, in the
namespace `GroupIso.ThreeTensor.Alg2`, of the generic parts of `GroupIso/Classical/Alg/Embed.lean`
and `EmbedPolyTime.lean`. Importing those files above `thm:deg3` brings the classical-group
algorithms into the import closure of the cohomology transport files, which changes their
elaboration; the copy avoids this.

* `untwistT`, `decMat_tensorMatP_untw`: over `F_p` a Frobenius twist acts trivially, so
  `tensorMatP` on the shape with its twists removed decodes to the matrix of the (twisted) tensor
  module (`def:frobenius-twist`, `prelim:representations-groups-algebras`).
* `annL`, `mem_spanVecs_iff_annL`: a basis of the vectors orthogonal to a list, and membership in
  a span by orthogonality.
* `finProdFinEquiv_val`, `div_finProd`, `mod_finProd`: the row-by-row numbering of pairs.
-/

namespace GroupIso.ThreeTensor.Alg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2 Matrix

/-! ### Untwisted shapes -/

/-- A shape in tuple form with every twist `0`. -/
def untwistT (sh : List (List (ℕ × Bool × ℕ))) : List (List (ℕ × Bool × ℕ)) :=
  sh.map (List.map fun f => (f.1, f.2.1, 0))

/-- A factor with twist `0`. -/
def untw (f : Factor) : Factor := ⟨f.idx, f.dual, 0⟩

/-- The shape with every twist `0`. -/
def untwistZ (Z : TensorShape) : TensorShape := Z.map (List.map untw)

theorem untwistT_shapeT (Z : TensorShape) : untwistT (shapeT Z) = shapeT (untwistZ Z) := by
  simp [untwistT, shapeT, untwistZ, List.map_map, Function.comp_def, toT, untw]

theorem compDim_untw (d : ℕ → ℕ) (c : Component) : compDim d (c.map untw) = compDim d c := by
  simp [compDim, List.map_map, Function.comp_def, untw]

theorem shapeDim_untwistZ (d : ℕ → ℕ) (Z : TensorShape) :
    shapeDim d (untwistZ Z) = shapeDim d Z := by
  simp only [shapeDim, untwistZ, List.map_map, Function.comp_def, compDim_untw]

section Decode

variable {p : ℕ} [hp : Fact p.Prime]

theorem factorMat_untw (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p))
    (f : Factor) : factorMat p d M (untw f) = factorMat p d M f := by
  have h : ∀ r, (M f.idx).map (fun x : ZMod p => x ^ p ^ r) = M f.idx := fun r => by
    ext a b; simp [ZMod.pow_card_pow]
  unfold factorMat
  simp only [untw, h]
  rfl

theorem mv_compMat_untw (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p))
    (c : Component) (i j : ℕ) :
    GroupIsoSec.CohomAlg.mv (compMat p d M (c.map untw)) i j =
      GroupIsoSec.CohomAlg.mv (compMat p d M c) i j := by
  induction c generalizing i j with
  | nil => rfl
  | cons f c ih =>
    show GroupIsoSec.CohomAlg.mv (kron (factorMat p d M (untw f)) (compMat p d M (c.map untw))) i j =
      GroupIsoSec.CohomAlg.mv (kron (factorMat p d M f) (compMat p d M c)) i j
    rw [GroupIsoSec.CohomAlg.mv_kron, GroupIsoSec.CohomAlg.mv_kron, ih, factorMat_untw,
      compDim_untw]
    rfl

theorem mv_shapeMat_untwistZ (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p))
    (Z : TensorShape) (i j : ℕ) :
    GroupIsoSec.CohomAlg.mv (shapeMat p d M (untwistZ Z)) i j =
      GroupIsoSec.CohomAlg.mv (shapeMat p d M Z) i j := by
  induction Z generalizing i j with
  | nil => rfl
  | cons c Z ih =>
    show GroupIsoSec.CohomAlg.mv (blockSum (compMat p d M (c.map untw))
        (shapeMat p d M (untwistZ Z))) i j =
      GroupIsoSec.CohomAlg.mv (blockSum (compMat p d M c) (shapeMat p d M Z)) i j
    rw [GroupIsoSec.CohomAlg.mv_blockSum, GroupIsoSec.CohomAlg.mv_blockSum, mv_compMat_untw, ih,
      compDim_untw]

/-- `tensorMatP` on the untwisted shape decodes to the matrix of the (twisted) tensor module. -/
theorem decMat_tensorMatP_untw {dims : List ℕ} {as ais : List FMat}
    {M : (k : ℕ) → Matrix (Fin (dims.getD k 0)) (Fin (dims.getD k 0)) (ZMod p)}
    (hM : FacOK p dims as ais M) (Z : TensorShape) :
    decMat (decFp p) (shapeDim (fun k => dims.getD k 0) Z) (shapeDim (fun k => dims.getD k 0) Z)
        (tensorMatP p (shapeDim (fun k => dims.getD k 0) Z) dims as ais (untwistT (shapeT Z))) =
      shapeMat p (fun k => dims.getD k 0) M Z := by
  have h := decMat_tensorMatP hM (untwistZ Z) (by
    intro c hc f hf
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc
    obtain ⟨f', -, rfl⟩ := List.mem_map.1 hf
    rfl)
  ext a b
  have h1 := congrArg (fun A => GroupIsoSec.CohomAlg.mv A a b) h
  rw [mv_shapeMat_untwistZ, shapeDim_untwistZ] at h1
  rw [untwistT_shapeT]
  exact (GroupIsoSec.CohomAlg.mv_fin _ a b).symm.trans (h1.trans (GroupIsoSec.CohomAlg.mv_fin _ a b))

end Decode

/-! ### Orthogonal complements -/

/-- A basis of the vectors of `F_p^c` orthogonal to all of `S`: the kernel of the matrix with
rows `S`. -/
def annL (p c : ℕ) (S : List FVec) : List FVec := FpLA.kernel p S.length c S

section Orth

variable {K : Type*} [Field K] {c : ℕ}

/-- **Double orthogonality.** A vector lies in a subspace of `K^c` iff it is orthogonal to every
vector orthogonal to the subspace. -/
theorem mem_iff_forall_orth (W : Submodule K (Fin c → K)) (w : Fin c → K) :
    w ∈ W ↔ ∀ z : Fin c → K, (∀ a ∈ W, a ⬝ᵥ z = 0) → w ⬝ᵥ z = 0 := by
  classical
  constructor
  · intro hw z hz; exact hz w hw
  · intro h
    by_contra hw
    obtain ⟨f, hfx, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
    set z : Fin c → K := fun i => f (Pi.single i 1)
    have hf : ∀ v, f v = v ⬝ᵥ z := by
      intro v
      have hv : v = ∑ i, v i • (Pi.single i (1 : K) : Fin c → K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, dotProduct, z]
    apply hfx
    rw [hf]
    refine h z fun a ha => ?_
    rw [← hf]
    have : f a ∈ W.map f := Submodule.mem_map_of_mem ha
    rw [hfW] at this
    simpa using this

end Orth

section Decode2

variable {p : ℕ} [hp : Fact p.Prime]

/-- The rows of a listed matrix vanish on `y` iff `y` is in its kernel. -/
theorem mulVec_eq_zero_iff_rows (m : ℕ) (R : FMat) (y : Fin m → ZMod p) :
    decMat (decFp p) R.length m R *ᵥ y = 0 ↔ ∀ r ∈ R, decVec (decFp p) m r ⬝ᵥ y = 0 := by
  have hrow : ∀ i (hi : i < R.length),
      (decMat (decFp p) R.length m R *ᵥ y) ⟨i, hi⟩ = decVec (decFp p) m R[i] ⬝ᵥ y := by
    intro i hi
    show (fun j : Fin m => decFp p ((R.getD i []).getD j [])) ⬝ᵥ y = _
    rw [List.getD_eq_getElem _ _ hi]
    rfl
  constructor
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    rw [← hrow i hi, h]
    rfl
  · intro h
    funext i
    rw [show i = ⟨i, i.2⟩ from rfl, hrow i i.2, h _ (List.getElem_mem i.2), Pi.zero_apply]

/-- **Membership by orthogonality.** -/
theorem mem_spanVecs_iff_annL (c : ℕ) (S : List FVec) (w : Fin c → ZMod p) :
    w ∈ spanVecs (decFp p) c S ↔ ∀ z ∈ annL p c S, decVec (decFp p) c z ⬝ᵥ w = 0 := by
  have hker := FpLA.kernel_span (p := p) S.length c S
  have hrow : ∀ z : Fin c → ZMod p, decMat (decFp p) S.length c S *ᵥ z = 0 ↔
      ∀ a ∈ spanVecs (decFp p) c S, a ⬝ᵥ z = 0 := by
    intro z
    rw [mulVec_eq_zero_iff_rows]
    constructor
    · intro h a ha
      refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun x y _ _ hx hy => ?_)
        (fun t x _ hx => ?_) ha
      · obtain ⟨r, hr, rfl⟩ := hx; exact h r hr
      · rw [add_dotProduct, hx, hy, add_zero]
      · rw [smul_dotProduct, hx, smul_zero]
    · intro h r hr
      exact h _ (Submodule.subset_span ⟨r, hr, rfl⟩)
  rw [mem_iff_forall_orth]
  constructor
  · intro h z hz
    rw [dotProduct_comm]
    refine h _ fun a ha => ?_
    have hz' : decVec (decFp p) c z ∈ spanVecs (decFp p) c (annL p c S) :=
      Submodule.subset_span ⟨z, hz, rfl⟩
    rw [annL, hker, LinearMap.mem_ker, mulVecLin_apply] at hz'
    exact (hrow _).1 hz' a ha
  · intro h z hz
    have hz' : z ∈ spanVecs (decFp p) c (annL p c S) := by
      rw [annL, hker, LinearMap.mem_ker, mulVecLin_apply]
      exact (hrow z).2 hz
    rw [dotProduct_comm]
    refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun x y _ _ hx hy => ?_)
      (fun t x _ hx => ?_) hz'
    · obtain ⟨r, hr, rfl⟩ := hx; exact h r hr
    · rw [add_dotProduct, hx, hy, add_zero]
    · rw [smul_dotProduct, hx, smul_zero]

end Decode2

/-! ### The numbering of pairs -/

theorem finProdFinEquiv_val {c D : ℕ} (a : Fin c) (b : Fin D) :
    ((finProdFinEquiv (a, b) : Fin (c * D)) : ℕ) = a * D + b := by
  simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

theorem div_finProd {c D : ℕ} (a : Fin c) (b : Fin D) :
    ((finProdFinEquiv (a, b) : Fin (c * D)) : ℕ) / D = a := by
  rw [finProdFinEquiv_val]
  have hb := b.2
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]

theorem mod_finProd {c D : ℕ} (a : Fin c) (b : Fin D) :
    ((finProdFinEquiv (a, b) : Fin (c * D)) : ℕ) % D = b := by
  rw [finProdFinEquiv_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2]

/-! ### Polynomial time -/

theorem annL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec => annL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) (encList encFVec) := by
  have h := FpLA.kernel_polyTime
  unfold annL
  polytime

@[fun_prop]
theorem annL_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p c : γ → ℕ} {S : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hS : ComputableInPolyTime S enc (encList encFVec)) :
    ComputableInPolyTime (fun x => annL (p x) (c x) (S x)) enc (encList encFVec) :=
  annL_polyTime.comp (g := fun x => (p x, c x, S x)) (hp.prod (hc.prod hS))

end GroupIso.ThreeTensor.Alg2
