import GroupIso.ThreeTensor.TTI2.Deep.G6.W12Cubic.Coord
import GroupIso.ThreeTensor.TTI2.Deep.G6.PolyTime

/-!
# Step T0: comparing the action types

The second part of Step T0 of Algorithm `tensor:algorithm` (`tensor:T0`): with `D` the
selected classical product of `thm:large-component` (Step G1) and `σ_i : D → GL(A_i)` its actions,
"the actions on `A_2` and `A_3^*` have the same type if there is an `F_p`-linear bijection
`ι : A_2 → A_3^*` satisfying `ι σ_2(d) = σ_3(d)^{-T} ι` for every `d ∈ D` ... If they agree,
compute and record such an `ι`."

In the call, `A_i = V_i^*` with `V_1, V_2, V_3` the modules `0, 1, 2`. A map `ι : A_2 → A_3^* = V_3`
is an element of `V_3 ⊗ A_2^* = V_3 ⊗ V_2`, and `ι` is `D`-equivariant exactly when the
corresponding element of `V_2 ⊗ V_3` is `D`-fixed: `Hom_D(A_2, A_3^*) = (V_2 ⊗ V_3)^D`, the invariant
pairing `B` of Step G6 (Definition `tensor:pairing-submodule`), whose basis
`W9Deep.bSp C f.1 1 2` is computed from the listed lifts of generators of `D` (`W10Deep.lift_blocks`,
`W12Cubic.mem_bSp_iff_Dh`). As a `dim V_2 × dim V_3` matrix `N` (`matOfV`), the condition reads
`ρ_2(h) N ρ_3(h)^T = N` for `h` in the preimage `D̂ ≤ H` of `D` (`W12Cubic.Dh`), and `ι` is a
bijection exactly when `N` is square of full rank.

* `sameType C I`: the first listed basis vector of `(V_2 ⊗ V_3)^D` that is nondegenerate, if any.
* `sameType_some`: an output is a nondegenerate `D`-invariant pairing, i.e. an equivariant
  bijection `ι`.
* `sameType_none`: if there is no output and `A_2` is irreducible under `D` (`IrredD`; the paper's
  argument `A_2` is one natural module of `D`, `tensor:T2-proof`), there is no equivariant
  bijection: a nonzero `D`-invariant pairing has a `D`-invariant nonzero image, which is all of
  `V_2`.
* `sameType_polyTime`.

How the type is used afterwards (Steps T2 and T3, `tensor:tensor-reductions`): `W14T23.t0With`
(`TTI2/Deep/T/T0Full.lean`, wave 14), where `IrredD` is proved on the inputs of the tensor
reductions (`W14T23.irredD_of_tIn`).
-/

namespace GroupIso.W13T

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (bSp lcC1)
open GroupIso.W12Cubic (Dh mem_bSp_iff_Dh)

/-! ### The algorithm -/

/-- A listed vector of `V_j ⊗ V_l` (coordinates `a_j d_l + a_l`) as a `d_j × d_l` list matrix. -/
def matOfV (d1 d2 : ℕ) (η : FVec) : FMat :=
  (List.range d1).map fun a => (List.range d2).map fun b => η.getD (b + d2 * a) []

/-- The test of a pairing: square of full rank. -/
noncomputable def nondegB (p d1 d2 : ℕ) (η : FVec) : Bool :=
  (d1 == d2) && (d1 == FpLA.rank p d1 d2 (matOfV d1 d2 η))

/-- **The type comparison of Step T0** (`tensor:T0`): the first listed basis vector of
`(V_2 ⊗ V_3)^D` that is a nondegenerate pairing, if any. -/
noncomputable def sameType (C : ℕ) (I : QTMTInst) : Option FVec :=
  ((bSp C I 1 2).filter (nondegB I.field.p (I.d 1) (I.d 2))).head?

/-! ### Decoding -/

section Dec

variable {p : ℕ} [Fact p.Prime]

/-- The matrix of a vector of `F_p^{d_1 d_2}`. -/
def matOf {K : Type*} {d1 d2 : ℕ} (η : Fin (d1 * d2) → K) : Matrix (Fin d1) (Fin d2) K :=
  fun a b => η (finProdFinEquiv (a, b))

omit [Fact p.Prime] in
theorem decMat_matOfV (d1 d2 : ℕ) (η : FVec) :
    decMat (decFp p) d1 d2 (matOfV d1 d2 η) = matOf (decVec (decFp p) (d1 * d2) η) := by
  ext a b
  simp only [decMat, matOfV, matOf, decVec]
  rw [GroupIso.GroupIsoSec.ModAlg.getD_map_range _ _ _ a.2,
    GroupIso.GroupIsoSec.ModAlg.getD_map_range _ _ _ b.2, finProdFinEquiv_apply_val]

theorem matOf_injective {K : Type*} {d1 d2 : ℕ} :
    Function.Injective (matOf (K := K) (d1 := d1) (d2 := d2)) := by
  intro u v h
  funext s
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective s
  exact congrFun (congrFun h a) b

/-- **The Kronecker action is the two-sided action on matrices**: `(A ⊗ B) η` has the matrix
`A N Bᵀ`. -/
theorem matOf_kron_mulVec {K : Type*} [CommRing K] {d1 d2 : ℕ} (A : Matrix (Fin d1) (Fin d1) K)
    (B : Matrix (Fin d2) (Fin d2) K) (η : Fin (d1 * d2) → K) :
    matOf (GroupIso.kron A B *ᵥ η) = A * matOf η * Bᵀ := by
  ext a b
  simp only [matOf, mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [GroupIso.ThreeTensor.TTI.kron_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

end Dec

/-! ### Correctness -/

section Spec

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact f.1.field.p.Prime]
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
  (hρ : f.1.RepOK (decFp f.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg f k)
include hf hC hρ hirr

/-- **The invariant pairings are the `D`-equivariant maps** `A_2 → A_3^*`: a vector of
`V_2 ⊗ V_3` lies in the span of the listed basis of `(V_2 ⊗ V_3)^D` exactly when its matrix `N`
satisfies `ρ_2(h) N ρ_3(h)^T = N` for every `h ∈ D̂`. -/
theorem mem_bSp_iff_mat (η : Fin (f.1.d 1 * f.1.d 2) → ZMod f.1.field.p) :
    η ∈ spanVecs (decFp f.1.field.p) (f.1.d 1 * f.1.d 2) (bSp C f.1 1 2) ↔
      ∀ h ∈ Dh C f ρ, ρ 1 h * matOf η * (ρ 2 h)ᵀ = matOf η := by
  rw [mem_bSp_iff_Dh hf hC hρ hirr (by norm_num) (by norm_num)]
  refine forall₂_congr fun h _ => ?_
  rw [← matOf_kron_mulVec]
  exact matOf_injective.eq_iff.symm

/-- **An output of the type comparison is an equivariant bijection** `ι : A_2 → A_3^*`
(`tensor:T0`): the dimensions agree, the matrix has full rank, and it is fixed by `D`. -/
theorem sameType_some {η : FVec} (h : sameType C f.1 = some η) :
    f.1.d 1 = f.1.d 2 ∧
      (matOf (decVec (decFp f.1.field.p) (f.1.d 1 * f.1.d 2) η)).rank = f.1.d 1 ∧
      ∀ x ∈ Dh C f ρ, ρ 1 x * matOf (decVec (decFp f.1.field.p) (f.1.d 1 * f.1.d 2) η) *
        (ρ 2 x)ᵀ = matOf (decVec (decFp f.1.field.p) (f.1.d 1 * f.1.d 2) η) := by
  have hη : η ∈ (bSp C f.1 1 2).filter (nondegB f.1.field.p (f.1.d 1) (f.1.d 2)) :=
    List.mem_of_mem_head? h
  obtain ⟨hmem, hB⟩ := List.mem_filter.1 hη
  simp only [nondegB, Bool.and_eq_true, beq_iff_eq] at hB
  refine ⟨hB.1, ?_, (mem_bSp_iff_mat hf hC hρ hirr _).1
    (Submodule.subset_span ⟨η, hmem, rfl⟩)⟩
  rw [← decMat_matOfV, ← FpLA.rank_eq]
  exact hB.2.symm

/-- **`A_2` is irreducible under `D`** (`tensor:T2-proof`: the argument is one natural module
for the selected classical product `D`): every subspace of `V_2` invariant under the preimage
`D̂` of `D` is `0` or `V_2`. -/
def IrredD (C : ℕ) (f : CallSt) [Fact f.1.field.p.Prime]
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)) : Prop :=
  ∀ W : Submodule (ZMod f.1.field.p) (Fin (f.1.d 1) → ZMod f.1.field.p),
    (∀ h ∈ Dh C f ρ, W.map (Matrix.toLin' (ρ 1 h)) ≤ W) → W = ⊥ ∨ W = ⊤

omit hf hC hρ hirr in
/-- A nonzero `D`-invariant pairing on an irreducible `A_2` has full rank. -/
theorem rank_of_inv (hD : IrredD C f ρ) {N : Matrix (Fin (f.1.d 1)) (Fin (f.1.d 2))
      (ZMod f.1.field.p)}
    (hN : ∀ x ∈ Dh C f ρ, ρ 1 x * N * (ρ 2 x)ᵀ = N) (h0 : N ≠ 0) : N.rank = f.1.d 1 := by
  have hinv : ∀ x ∈ Dh C f ρ, (LinearMap.range (Matrix.toLin' N)).map
      (Matrix.toLin' (ρ 1 x)) ≤ LinearMap.range (Matrix.toLin' N) := by
    intro x hx
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨(ρ 2 x⁻¹)ᵀ *ᵥ v, ?_⟩
    have e : ρ 1 x * N = N * (ρ 2 x⁻¹)ᵀ := by
      conv_rhs => rw [← hN x hx]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul, ← map_mul,
        inv_mul_cancel, map_one, Matrix.transpose_one, Matrix.mul_one]
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, e]
  rcases hD _ hinv with hb | ht
  · exfalso
    apply h0
    have : Matrix.toLin' N = 0 := LinearMap.range_eq_bot.1 hb
    exact Matrix.toLin'.injective (by rw [this, map_zero])
  · rw [Matrix.rank, show N.mulVecLin = Matrix.toLin' N from rfl, ht, finrank_top,
      Module.finrank_fin_fun]

/-- **No output means different types** (`tensor:T0`): if the type comparison has no
output and `A_2` is irreducible under `D`, there is no `D`-equivariant bijection `A_2 → A_3^*`. -/
theorem sameType_none (h : sameType C f.1 = none) (hD : IrredD C f ρ) (hpos : 0 < f.1.d 1) :
    ¬ ∃ N : Matrix (Fin (f.1.d 1)) (Fin (f.1.d 2)) (ZMod f.1.field.p),
      f.1.d 1 = f.1.d 2 ∧ N.rank = f.1.d 1 ∧ ∀ x ∈ Dh C f ρ, ρ 1 x * N * (ρ 2 x)ᵀ = N := by
  rintro ⟨N, hd, hr, hN⟩
  -- the span of the listed basis is not zero
  obtain ⟨η, rfl⟩ : ∃ η, matOf η = N := ⟨fun s => N (finProdFinEquiv.symm s).1
    (finProdFinEquiv.symm s).2, by ext a b; simp [matOf]⟩
  have hmem := (mem_bSp_iff_mat hf hC hρ hirr η).2 hN
  have hne : η ≠ 0 := by
    rintro rfl
    have : matOf (0 : Fin (f.1.d 1 * f.1.d 2) → ZMod f.1.field.p) = 0 := rfl
    rw [this, Matrix.rank_zero] at hr
    omega
  -- some listed basis vector decodes to a nonzero vector
  obtain ⟨η₀, hη₀, hne₀⟩ : ∃ η₀ ∈ bSp C f.1 1 2,
      decVec (decFp f.1.field.p) (f.1.d 1 * f.1.d 2) η₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    have : spanVecs (decFp f.1.field.p) (f.1.d 1 * f.1.d 2) (bSp C f.1 1 2) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
      refine Submodule.span_induction (fun w hw => ?_) rfl (fun _ _ _ _ ha hb => by
        rw [ha, hb, add_zero]) (fun c _ _ ha => by rw [ha, smul_zero]) hv
      obtain ⟨u, hu, rfl⟩ := hw
      exact hall u hu
    rw [this] at hmem
    exact (Submodule.mem_bot _).1 hmem
  -- it is nondegenerate, so the search succeeds
  have hinv₀ := (mem_bSp_iff_mat hf hC hρ hirr _).1 (Submodule.subset_span ⟨η₀, hη₀, rfl⟩)
  have hr₀ := rank_of_inv hD hinv₀ (fun h0 => hne₀ (matOf_injective (by rw [h0]; rfl)))
  have hB : nondegB f.1.field.p (f.1.d 1) (f.1.d 2) η₀ = true := by
    simp only [nondegB, Bool.and_eq_true, beq_iff_eq]
    refine ⟨hd, ?_⟩
    rw [FpLA.rank_eq, decMat_matOfV, hr₀]
  have hnil : (bSp C f.1 1 2).filter (nondegB f.1.field.p (f.1.d 1) (f.1.d 2)) = [] :=
    List.head?_eq_none_iff.1 h
  have := List.mem_filter.2 ⟨hη₀, hB⟩
  rw [hnil] at this
  exact List.not_mem_nil this

end Spec

/-! ### Polynomial time -/

theorem matOfV_polyTime : ComputableInPolyTime (fun z : ℕ × ℕ × FVec => matOfV z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encUnary QTMTInst.encFVec)) QTMTInst.encFMat := by
  unfold matOfV
  polytime

theorem nondegB_polyTime : ComputableInPolyTime
    (fun z : (ℕ × ℕ × ℕ) × FVec => nondegB z.1.1 z.1.2.1 z.1.2.2 z.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) QTMTInst.encFVec) encBool := by
  have hm := matOfV_polyTime
  have hr := FpLA.rank_polyTime
  unfold nondegB
  polytime

/-- **The type comparison is computed in polynomial time** (for `C ≥ W9Deep.lcC1`). -/
theorem sameType_polyTime {C : ℕ} (hC : lcC1 ≤ C) :
    ComputableInPolyTime (sameType C) QTMTInst.enc (encOption QTMTInst.encFVec) := by
  have hb := GroupIso.W9Deep.bSp_polyTime hC 1 2
  have hp := GroupIso.W9Deep.qp_polyTime
  have h1 := GroupIso.W9Deep.qdk_polyTime 1
  have h2 := GroupIso.W9Deep.qdk_polyTime 2
  have hn := nondegB_polyTime
  have hf : ComputableInPolyTime
      (fun I : QTMTInst => (bSp C I 1 2).filter (nondegB I.field.p (I.d 1) (I.d 2)))
      QTMTInst.enc (encList QTMTInst.encFVec) := by
    refine filterWithInput (test := fun (I : QTMTInst) η => nondegB I.field.p (I.d 1) (I.d 2) η)
      hb ?_
    exact hn.comp (g := fun z : QTMTInst × FVec => ((z.1.field.p, z.1.d 1, z.1.d 2), z.2))
      (((hp.comp (fst _ _)).prod ((h1.comp (fst _ _)).prod (h2.comp (fst _ _)))).prod (snd _ _))
  unfold sameType
  exact (head? _).comp hf

end GroupIso.W13T
