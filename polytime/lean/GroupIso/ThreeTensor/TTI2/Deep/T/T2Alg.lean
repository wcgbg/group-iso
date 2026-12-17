import GroupIso.ThreeTensor.TTI2.Deep.T.T2Quot
import GroupIso.ThreeTensor.TTI2.Deep.T.T23Cos
import GroupIso.MatrixGroup.LC.FacCentLin

/-!
# Step T2: the test, as a list algorithm

The test of Step T2 of Algorithm `tensor:algorithm` (`tensor:T2`), with the computation
of the field quotients in the proof of `tensor:field-quotient-alternative` through `struct:algebra` (`prelim:algebra-structures`, `Cited.ron90_quotient`):

* `fBL`: a basis of `𝔽 = End_D(A₂)`, the commutant of the transposes `(ρ₁(y))ᵀ` of the blocks of
  the listed lifts `y` of generators of `D` (`MatrixGroup.LCLinks.eMats`); `mem_endD_iff`: its
  span is `𝔽` (the lifts and `O_p` of the joint group generate the preimage `D̂`, which acts on
  `A₂ = V₂^*` by `(ρ₁(h)^{-1})ᵀ`);
* `opL`: the operator `O(v) = (Nᵀ)^{-1} C_vᵀ` (`W14T23.opO`);
* `bL`: a basis of `𝓑_S = ⟨𝔽, O(v) : v ∈ S⟩` (`ThreeTensor.Alg2.envBasis`);
* `quotA`: the matrix factors of `𝓑_S / rad 𝓑_S` (`Cited.ron90_quotient`);
* `t2Tst`: some factor of size one has an annihilator of dimension at least `f (a - r)`
  (`W15T23.annDim`).

`t2Tst_spec`: on the inputs of `W14T23.t2_test`, `t2Tst` decides `W14T23.Passes`.

Not a numbered environment.
-/

namespace GroupIso.W15T23

open Matrix Module
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (dG blkJ lcC1)
open GroupIso.W10Deep (GJ rhoJ rhoJ_apply lift_blocks mem_jInst_iff opc_blocks rhoJ_blocks dims3)
open GroupIso.W12Cubic (Dh)
open GroupIso.MatrixGroup (liftGroup matLin)
open GroupIso.GroupIsoSec.CohomAlg2 (elt matMulP matInvP getD_map_range decFp_singleton)
open GroupIso.W12Glue (TIn)
open GroupIso.W13T (sameType matOfV)
open GroupIso.W14T23 (endD actA2 opO algB Passes fDeg aDim rDef annKer pairN dT decTr sqM)

/-! ### The algorithm -/

/-- The transpose of an `n × n` list matrix. -/
def trL (n : ℕ) (A : FMat) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j => [elt A j i]

/-- The transposes `(ρ₁(y))ᵀ` of the blocks on `V₂` (module `1`) of the listed lifts `y` of
generators of `D`. -/
noncomputable def dTr (C : ℕ) (I : QTMTInst) : List FMat :=
  (dG C I).map fun M => trL (I.d 1) (blkJ I 1 M)

/-- **A basis of `𝔽 = End_D(A₂)`**: the commutant of `dTr`. -/
noncomputable def fBL (C : ℕ) (I : QTMTInst) : List FMat :=
  GroupIso.MatrixGroup.LCLinks.eMats I.field.p (I.d 1) (dTr C I)

/-- The listed pairing matrix `N` recorded by Step T0. -/
noncomputable def nL (C : ℕ) (I : QTMTInst) : FMat :=
  matOfV (I.d 1) (I.d 2) ((sameType C I).getD [])

/-- **The operator `O(v) = (Nᵀ)^{-1} C_v(T)ᵀ`** on `A₂`. -/
noncomputable def opL (C : ℕ) (I : QTMTInst) (v : FVec) : FMat :=
  matMulP I.field.p (I.d 1) (matInvP I.field.p (I.d 1) (trL (I.d 1) (nL C I)))
    (trL (I.d 1) (GroupIso.W11DeepT.cM I.field.p (I.d 0) (I.d 1) (I.d 2) v I.x))

/-- The generators of `𝓑_S`: the basis of `𝔽` and the three operators. -/
noncomputable def gensL (C : ℕ) (I : QTMTInst) (S : FVec × FVec × FVec) : List FMat :=
  fBL C I ++ [opL C I S.1, opL C I S.2.1, opL C I S.2.2]

/-- **A basis of `𝓑_S`.** -/
noncomputable def bL (C : ℕ) (I : QTMTInst) (S : FVec × FVec × FVec) : List FMat :=
  GroupIso.ThreeTensor.Alg2.envBasis I.field.p (I.d 1) (gensL C I S)

/-- The algebra `𝓑_S` as an instance of `struct:algebra`. -/
noncomputable def algI (C : ℕ) (I : QTMTInst) (S : FVec × FVec × FVec) : AlgInst :=
  ⟨I.field.p, I.d 1, bL C I S, I.budget⟩

/-- **The matrix factors of `E / rad E`** (`struct:algebra`, `Cited.ron90_quotient`). -/
noncomputable def quotA : AlgInst → AlgInst.QuotOut :=
  Classical.choose GroupIso.Cited.ron90_quotient

/-- `f = [𝔽 : F_p]`, computed. -/
noncomputable def fdegL (C : ℕ) (I : QTMTInst) : ℕ :=
  (FpLA.spanBasis I.field.p (I.d 1 * I.d 1)
    ((fBL C I).map (GroupIso.ThreeTensor.Alg2.flatM I.field.p (I.d 1)))).length

/-- The required annihilator dimension `f (a - r)`, `a = n / f`, `r = ⌊a / 32⌋`. -/
noncomputable def needL (C : ℕ) (I : QTMTInst) : ℕ :=
  fdegL C I * (I.d 1 / fdegL C I - I.d 1 / fdegL C I / 32)

/-- Some factor of size one has an annihilator of dimension at least `need`. -/
noncomputable def tstQ (need p n : ℕ) (Bs : List FMat) (out : AlgInst.QuotOut) : Bool :=
  (List.range out.1.length).any fun j => (out.1.getD j 0 == 1) && decide (need ≤ annDim p n Bs out j)

/-- **The test of Step T2** (`tensor:T2`). -/
noncomputable def t2Tst (C : ℕ) (z : CallSt × (FVec × FVec × FVec)) : Bool :=
  tstQ (needL C z.1.1) z.1.1.field.p (z.1.1.d 1) (bL C z.1.1 z.2) (quotA (algI C z.1.1 z.2))

/-! ### `𝔽 = End_D(A₂)` from the listed lifts -/

section EndD

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact f.1.field.p.Prime]
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
  (hρ : f.1.RepOK (decFp f.1.field.p) ρ)

include hf hC hρ in
/-- **The preimage `D̂` lies in a subgroup determined by `ρ₁`** that contains the listed lifts and
the elements acting trivially on `V₂` (`O_p` of the joint group acts trivially on the irreducible
argument `V₂`, `W10Deep.opc_blocks`). -/
theorem Dh_le (hirr : IrredArg f 1) (T : Subgroup f.1.H)
    (hT : ∀ z z', ρ 1 z = ρ 1 z' → z ∈ T → z' ∈ T) (h1 : ∀ z, ρ 1 z = 1 → z ∈ T)
    (hl : ∀ M ∈ dG C f.1, ∀ y : f.1.H,
      decMat (decFp f.1.field.p) (f.1.d 1) (f.1.d 1) (blkJ f.1 1 M) = ρ 1 y → y ∈ T) :
    Dh C f ρ ≤ T := by
  intro w hw
  have hv := hf.ok.1.2.2
  have h3 := dims3 hf
  have hS : liftGroup (GJ f.1) (dG C f.1) ≤ T.map (rhoJ ρ) := by
    refine sup_le ((Subgroup.closure_le _).2 ?_) ?_
    · rintro g ⟨M, hM, hgM⟩
      obtain ⟨y, hyM, hblk⟩ := lift_blocks hf hC hρ hM
      refine ⟨y, hl M hM y (hblk 1 (by norm_num)), Units.ext ?_⟩
      rw [rhoJ_apply, hgM, matLin, hyM]
    · intro g hg
      have hgH : g ∈ GJ f.1 := by
        obtain ⟨q, -, rfl⟩ := hg; exact q.2
      obtain ⟨z, rfl⟩ := (mem_jInst_iff hρ hv.reps_len hv.perms h3 g).1 hgH
      exact ⟨z, h1 z (opc_blocks hρ hv.reps_len hv.perms h3 (by norm_num) (hirr ρ hρ) hg), rfl⟩
  obtain ⟨z, hz, e⟩ := hS hw
  exact hT z w (rhoJ_blocks ρ e (by norm_num)) hz

theorem decMat_trL {p : ℕ} [Fact p.Prime] (n : ℕ) (A : FMat) :
    decMat (decFp p) n n (trL n A) = (decMat (decFp p) n n A)ᵀ := by
  ext i j
  simp only [decMat, trL, transpose_apply]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2, decFp_singleton]
  rfl

theorem inv_rho1 (h : f.1.H) : (ρ 1 h)⁻¹ = ρ 1 h⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])

include hf hC hρ in
/-- **The span of `fBL` is `𝔽 = End_D(A₂)`.** -/
theorem mem_endD_iff (hirr : IrredArg f 1) (X : Matrix (Fin (f.1.d 1)) (Fin (f.1.d 1))
    (ZMod f.1.field.p)) :
    X ∈ endD f ρ C ↔ X ∈ Submodule.span (ZMod f.1.field.p)
      {M | ∃ N ∈ fBL C f.1, decMat (decFp f.1.field.p) (f.1.d 1) (f.1.d 1) N = M} := by
  rw [fBL, GroupIso.MatrixGroup.LCLinks.mem_eSpan_iff, endD, Subalgebra.mem_centralizer_iff]
  simp only [dTr, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    decMat_trL]
  constructor
  · intro hX M hM
    obtain ⟨y, hyM, hblk⟩ := lift_blocks hf hC hρ hM
    have hy : y⁻¹ ∈ Dh C f ρ := by
      refine (Dh C f ρ).inv_mem (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨M, hM, ?_⟩))
      rw [rhoJ_apply, matLin, hyM]
    have := hX _ ⟨y⁻¹, hy, rfl⟩
    rw [actA2, inv_rho1, inv_inv, ← hblk 1 (by norm_num)] at this
    exact this
  · intro hX
    let T : Subgroup f.1.H :=
      { carrier := {z | (ρ 1 z)ᵀ * X = X * (ρ 1 z)ᵀ}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_mul, transpose_mul] at *
          rw [Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hb, Matrix.mul_assoc]
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at *
          rw [← inv_rho1, transpose_nonsing_inv]
          have hu : IsUnit (ρ 1 a)ᵀ.det := by
            rw [det_transpose]
            exact isUnit_det_of_right_inverse (B := ρ 1 a⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
          calc ((ρ 1 a)ᵀ)⁻¹ * X = ((ρ 1 a)ᵀ)⁻¹ * (X * (ρ 1 a)ᵀ) * ((ρ 1 a)ᵀ)⁻¹ := by
                rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
            _ = X * ((ρ 1 a)ᵀ)⁻¹ := by
                rw [← ha, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul] }
    have hle : Dh C f ρ ≤ T := Dh_le hf hC hρ hirr T
      (fun z z' e hz => by show _ = _; rw [← e]; exact hz)
      (fun z hz => by show _ = _; rw [hz]; simp)
      (fun M hM y hy => by show _ = _; rw [← hy]; exact hX M hM)
    rintro _ ⟨h, hh, rfl⟩
    have := hle ((Dh C f ρ).inv_mem hh)
    show actA2 f ρ h * X = X * actA2 f ρ h
    rw [actA2, inv_rho1]
    exact this

end EndD

/-! ### The algebra `𝓑_S` -/

section B

theorem decMat_sq {p n m : ℕ} (h : n = m) (L : FMat) :
    decMat (decFp p) n n L = sqM h (decMat (decFp p) n m L) := by
  ext i j
  rfl

/-- A square matrix of full rank has a right inverse. -/
theorem exists_mul_eq_one_of_rank {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (h : A.rank = n) : ∃ B, A * B = 1 := by
  have hs : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.2 (by rw [h, Fintype.card_fin])
  choose v hv using hs
  refine ⟨Matrix.of fun i k => v (Pi.single k 1) i, ?_⟩
  ext i k
  have := congrFun (hv (Pi.single k 1)) i
  simp only [mulVec, dotProduct] at this
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [of_apply]
  rw [this, Pi.single_apply]

variable {R : TRoot} {g : CallSt} (hf : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg g k)

include hf hC hρ hirr in
/-- **The listed operator decodes to `O(v)`.** -/
theorem decMat_opL {η : FVec} (hs : sameType C g.1 = some η) (v : FVec) :
    decMat (decFp g.1.field.p) (g.1.d 1) (g.1.d 1) (opL C g.1 v) =
      opO (pairN C g) (GroupIso.W11DeepT.contr g.1.d (decVec (decFp g.1.field.p) (g.1.d 0) v)
        (dT g)) := by
  obtain ⟨hd, hr, -⟩ := GroupIso.W13T.sameType_some hf hC hρ hirr hs
  have hN : decMat (decFp g.1.field.p) (g.1.d 1) (g.1.d 1) (nL C g.1) = sqM hd (pairN C g) := by
    rw [decMat_sq hd, nL, GroupIso.W13T.decMat_matOfV, pairN, hs]
  have hrk : (sqM hd (pairN C g))ᵀ.rank = g.1.d 1 := by
    rw [Matrix.rank_transpose, sqM, show (Fin.cast hd : Fin (g.1.d 1) → Fin (g.1.d 2)) =
      (finCongr hd : Fin (g.1.d 1) ≃ Fin (g.1.d 2)) from rfl]
    rw [show (pairN C g).submatrix id (finCongr hd) =
      (pairN C g).submatrix (Equiv.refl _) (finCongr hd) from rfl,
      Matrix.rank_submatrix (pairN C g) (Equiv.refl _) (finCongr hd)]
    rw [pairN, hs]
    exact hr
  obtain ⟨B, hB⟩ := exists_mul_eq_one_of_rank _ hrk
  have hB' : decMat (decFp g.1.field.p) (g.1.d 1) (g.1.d 1) (trL (g.1.d 1) (nL C g.1)) * B = 1 := by
    rw [decMat_trL, hN]; exact hB
  rw [opL, GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP,
    GroupIso.GroupIsoSec.CohomAlg2.decMat_matInvP _ _ hB', decMat_trL, decMat_trL, hN,
    W14T23.opO, dite_eq_left hd, decMat_sq hd, GroupIso.W11DeepT.decMat_cM]

include hf hC hρ hirr in
/-- **`𝓑_S` is the unital algebra generated by the listed generators.** -/
theorem algB_eq {η : FVec} (hs : sameType C g.1 = some η) (S : FVec × FVec × FVec) :
    algB g ρ C (pairN C g) (dT g) (decTr g.1.field.p (g.1.d 0) S) =
      Algebra.adjoin (ZMod g.1.field.p)
        {x | ∃ G ∈ gensL C g.1 S, decMat (decFp g.1.field.p) (g.1.d 1) (g.1.d 1) G = x} := by
  have hE := mem_endD_iff hf hC hρ (hirr 1 (by norm_num))
  have hO := decMat_opL hf hC hρ hirr hs
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨i, rfl⟩)
    · have hx' := (hE x).1 hx
      refine (Subalgebra.mem_toSubmodule _).1 ((Submodule.span_le.2 ?_ : _ ≤ Subalgebra.toSubmodule _) hx')
      rintro _ ⟨N, hN, rfl⟩
      exact Algebra.subset_adjoin ⟨N, List.mem_append_left _ hN, rfl⟩
    · refine Algebra.subset_adjoin ?_
      fin_cases i
      · exact ⟨opL C g.1 S.1, by simp [gensL], hO _⟩
      · exact ⟨opL C g.1 S.2.1, by simp [gensL], hO _⟩
      · exact ⟨opL C g.1 S.2.2, by simp [gensL], hO _⟩
  · refine Algebra.adjoin_le ?_
    rintro x ⟨G, hG, rfl⟩
    rcases List.mem_append.1 hG with hG | hG
    · exact Algebra.subset_adjoin (Or.inl ((hE _).2 (Submodule.subset_span ⟨G, hG, rfl⟩)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
      refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hG with rfl | rfl | rfl
      · exact ⟨0, (hO _).symm⟩
      · exact ⟨1, (hO _).symm⟩
      · exact ⟨2, (hO _).symm⟩

end B

/-! ### Correctness -/

open GroupIso.ThreeTensor.Alg2 (flatM matOfVec matOfVecL matOfVec_flatM envBasis span_envBasis
  envBasis_wellFormed)

/-- The dimension of the span of listed matrices. -/
theorem finrank_spanM {p : ℕ} [Fact p.Prime] (n : ℕ) (L : List FMat) :
    finrank (ZMod p) (Submodule.span (ZMod p) {M | ∃ N ∈ L, decMat (decFp p) n n N = M}) =
      (FpLA.spanBasis p (n * n) (L.map (flatM p n))).length := by
  have h1 : Submodule.span (ZMod p) {M | ∃ N ∈ L, decMat (decFp p) n n N = M} =
      (spanVecs (decFp p) (n * n) (L.map (flatM p n))).map (matOfVecL (p := p) (D := n)) := by
    rw [spanVecs, Submodule.map_span]
    congr 1
    ext M
    constructor
    · rintro ⟨N, hN, rfl⟩
      exact ⟨_, ⟨flatM p n N, List.mem_map_of_mem hN, rfl⟩, matOfVec_flatM N⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hw
      exact ⟨N, hN, (matOfVec_flatM N).symm⟩
  have hinj : Function.Injective (matOfVecL (p := p) (D := n)) := fun v w h => funext fun s => by
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective s
    exact congrFun (congrFun h a) b
  rw [h1, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, ← FpLA.spanBasis_span, spanVecs,
    FpLA.setOf_mem_eq_range _ (decVec (decFp p) (n * n)),
    finrank_span_eq_card (FpLA.spanBasis_linearIndependent _ _), Fintype.card_fin]

theorem annDim_algI (C : ℕ) (I : QTMTInst) (S : FVec × FVec × FVec) (out : AlgInst.QuotOut)
    (j : ℕ) : annDim (algI C I S).p (algI C I S).m (algI C I S).basis out j =
      annDim I.field.p (I.d 1) (bL C I S) out j := rfl

/-- **The test of Step T2 decides `Passes`** (`tensor:T2`, `tensor:field-quotient-alternative`). -/
theorem t2Tst_spec {C : ℕ} (hC : lcC1 ≤ C) (R : TRoot) (g : CallSt) (S : FVec × FVec × FVec)
    (hT : TIn R C g) (hs : sameType C g.1 ≠ none) [hp : Fact (pOf g).Prime]
    (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g)))
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) :
    t2Tst C (g, S) = true ↔ Passes g ρ C (pairN C g) (dT g) (decTr (pOf g) (g.1.d 0) S) := by
  obtain ⟨η, hη⟩ := Option.ne_none_iff_exists'.1 hs
  have hf := hT.tinv
  have hB : Subalgebra.toSubmodule (algB g ρ C (pairN C g) (dT g) (decTr (pOf g) (g.1.d 0) S)) =
      (algI C g.1 S).E := by
    rw [algB_eq hf hC hρ hT.irr hη S]
    exact (span_envBasis _).symm
  have hvalid : (algI C g.1 S).Valid := by
    refine ⟨(Fact.out : (pOf g).Prime), envBasis_wellFormed _, ?_, ?_, ?_⟩
    · have h1 : (1 : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) ∈
          Subalgebra.toSubmodule (algB g ρ C (pairN C g) (dT g) (decTr (pOf g) (g.1.d 0) S)) :=
        Subalgebra.one_mem _
      rw [hB] at h1
      exact h1
    · intro x hx y hy
      have hx' : x ∈ Subalgebra.toSubmodule
          (algB g ρ C (pairN C g) (dT g) (decTr (pOf g) (g.1.d 0) S)) := by rw [hB]; exact hx
      have hy' : y ∈ Subalgebra.toSubmodule
          (algB g ρ C (pairN C g) (dT g) (decTr (pOf g) (g.1.d 0) S)) := by rw [hB]; exact hy
      have hxy : x * y ∈ Subalgebra.toSubmodule
          (algB g ρ C (pairN C g) (dT g) (decTr (pOf g) (g.1.d 0) S)) :=
        Subalgebra.mul_mem _ hx' hy'
      rw [hB] at hxy
      exact hxy
    · have hb := GroupIso.W4Deep.pd_le_budget hf (i := 0) (by norm_num)
      have h0 := hT.pos 0 (by norm_num)
      exact le_trans (Nat.le_self_pow (by omega) _) hb
  have hQ : (algI C g.1 S).QuotSpec (quotA (algI C g.1 S)) :=
    (Classical.choose_spec GroupIso.Cited.ron90_quotient).2 _ hvalid
  have key := @exists_field_quot_iff (algI C g.1 S) hp _ hB _ hQ (fDeg g ρ C * (aDim g ρ C - rDef g ρ C))
  have hE : Subalgebra.toSubmodule (endD g ρ C) = Submodule.span (ZMod (pOf g))
      {M | ∃ N ∈ fBL C g.1, decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) N = M} :=
    Submodule.ext fun X => mem_endD_iff hf hC hρ (hT.irr 1 (by norm_num)) X
  have hfd : fDeg g ρ C = fdegL C g.1 := by
    rw [fDeg, ← Subalgebra.finrank_toSubmodule, fdegL, hE, finrank_spanM]
  have hneed : needL C g.1 = fDeg g ρ C * (aDim g ρ C - rDef g ρ C) := by
    rw [needL, rDef, aDim, hfd]
  unfold Passes
  refine Iff.trans ?_ key.symm
  rw [t2Tst, tstQ, List.any_eq_true, hneed]
  constructor
  · rintro ⟨j, hj, hb⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    have e := @finrank_annC (algI C g.1 S) hp _ hQ ⟨j, List.mem_range.1 hj⟩ hb.1
    rw [annDim_algI] at e
    exact ⟨⟨j, List.mem_range.1 hj⟩, hb.1, le_of_le_of_eq hb.2 e.symm⟩
  · rintro ⟨j, h, hc⟩
    refine ⟨j, List.mem_range.2 j.2, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    have e := @finrank_annC (algI C g.1 S) hp _ hQ j h
    rw [annDim_algI] at e
    exact ⟨h, le_of_le_of_eq hc e⟩

end GroupIso.W15T23
