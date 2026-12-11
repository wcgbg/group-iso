import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GMath
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupAlg

/-!
# The mixed general-linear pattern: the projected tuple tests as a list algorithm

The tuple tests of the mixed general-linear pattern of `tensor:affine-reduction` ("For the self-dual and mixed general-linear patterns, use the projected operators
constructed above ... test every tuple of at most three marks for each tensor"), with the marks
`(x, φ)` and projections `P_{x,φ}` of `tensor:mixed-general-linear-pattern` in the form of
`TTI2/Deep/W21PGL/GMath.lean` (`v = (ξ, u, ψ)`), the projected algebras of
`tensor:projected-pairing-contractions` (`tensor:removing-pairing-terms-from-marked-contractions`) and the field quotients of
`tensor:field-quotient-alternative` (proof of `tensor:field-quotient-alternative`), for a paired argument pair
`(j, l)` with slices along `i`. This is `TTI2/Deep/W18Paired/TupAlg.lean` for these marks.

* `uGenG`, `wRowsG`, `xGenG`: generators of `U_v = U_ξ + 𝕂 u` and `X_v = N₀ (W_ξ ∩ N₀⁻¹ ker_𝕂 ψ)`,
  with the rows `rowG c ψ` of `y ↦ ψ(c N₀ y)` over the listed elements `c` of `𝕂`;
* `admG`, `pcolG`, `prjG`, `dOpG`, `gensG`, `bG`, `algG`, `passG`, `tupOKG`: as in
  `W18Paired.TupAlg`;
* `pairsG I i o`, `triplesG`, `tupPG`, `tupMG`: the listed marks of the shape `o` (`(ξ, [], ψ)`
  when `o`, `(ξ, u, [])` otherwise), their triples, the existence of a failing triple in the
  orientation `i` with the shape `o = pairB (othL i)` (the other pair is inserted at `l`), and in
  some orientation with `B_i ≠ 0`.

Correctness on a call with the setting of `W17Bal.Bridge` and the insertions of
`W18Paired.Bridge`: `spanVecs_uGenG`, `spanVecs_xGenG`, `admG_iff`, `decMat_prjG`, `tAlgG_eq`,
`passG_iff`, `tupOKG_iff`, `tupPG_iff` (`tupPG` decides `W21PGL.TFailG`).

Not a numbered environment.
-/

namespace GroupIso.W21PGL

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (commSub)
open GroupIso.W16Pair (pairB)
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.GroupIsoSec.CohomAlg2 (matMulP)
open GroupIso.Deg2.Alg2.FpA (unitV dotP colL)
open GroupIso.ThreeTensor.Alg2 (envBasis span_envBasis envBasis_wellFormed)
open GroupIso.W17Bal (Ten con slcN kAll n0L kMats opBL needT kAll_mem kAll_complete eta0 Setting
  decMat_matV opBL_mul mem_kSpan_iff kBas QPass)
open GroupIso.W18Paired (colsM uGen wRows mulVL stabL stabL_iff decMat_colsM getD_map_nil decVec_nil
  colsM_mulVec_single colsM_mulVec_mem spanVecs_le_range_colsM decMat_colsM_append isProj_of_cols
  spanVecs_append spanVecs_uGen wOf_eq_ker decVec_mulVL spanVecs_map_mulVL decVec_colL
  decMat_mulVec_eq_zero_iff rank_eq_finrank_spanVecs prj_eq op_cancel jSl Wof)
open GroupIso.MatrixGroup.Alg (vecR)

/-! ### The algorithm -/

/-- A listed mark `(ξ, u, ψ)`. -/
abbrev MLG : Type := FVec × FVec × FVec

/-- **The row of `y ↦ ψ(c N₀ y)`**: the entry `t` is `ψ(c N₀ e_t)`. -/
noncomputable def rowG (C : ℕ) (I : QTMTInst) (i : ℕ) (c : FMat) (ψ : FVec) : FVec :=
  (List.range (I.d (othL i))).map fun t =>
    [dotP I.field.p (I.d (othJ i)) ψ
      (mulVL I.field.p (I.d (othJ i)) (I.d (othJ i)) c (colL (I.d (othJ i)) t (n0L C I i)))]

/-- **Generators of `U_v = U_ξ + 𝕂 u`.** -/
noncomputable def uGenG (C : ℕ) (I : QTMTInst) (i : ℕ) (v : MLG) : List FVec :=
  uGen C I i v.1 ++ (kAll C I i).map fun c => mulVL I.field.p (I.d (othJ i)) (I.d (othJ i)) c v.2.1

/-- The rows of the mark, with common kernel `W_ξ ∩ N₀⁻¹ ker_𝕂 ψ`. -/
noncomputable def wRowsG (C : ℕ) (I : QTMTInst) (i : ℕ) (v : MLG) : FMat :=
  wRows C I i v.1 ++ (kAll C I i).map fun c => rowG C I i c v.2.2

/-- **Generators of `X_v = N₀ W_ξ ∩ ker_𝕂 ψ`.** -/
noncomputable def xGenG (C : ℕ) (I : QTMTInst) (i : ℕ) (v : MLG) : List FVec :=
  (FpLA.kernel I.field.p (wRowsG C I i v).length (I.d (othL i)) (wRowsG C I i v)).map
    (mulVL I.field.p (I.d (othJ i)) (I.d (othL i)) (n0L C I i))

/-- The generators of `X_v` followed by those of `U_v`. -/
noncomputable def xuG (C : ℕ) (I : QTMTInst) (i : ℕ) (v : MLG) : List FVec :=
  xGenG C I i v ++ uGenG C I i v

/-- **The test of admissibility**: `X_v + U_v` is everything, `dim X_v + dim U_v =
dim (X_v + U_v)`, and both are stable under `𝕂`. -/
noncomputable def admG (C : ℕ) (I : QTMTInst) (i : ℕ) (v : MLG) : Bool :=
  decide (FpLA.rank I.field.p (xuG C I i v).length (I.d (othJ i)) (xuG C I i v) = I.d (othJ i)) &&
    decide (FpLA.rank I.field.p (xGenG C I i v).length (I.d (othJ i)) (xGenG C I i v) +
      FpLA.rank I.field.p (uGenG C I i v).length (I.d (othJ i)) (uGenG C I i v) =
      FpLA.rank I.field.p (xuG C I i v).length (I.d (othJ i)) (xuG C I i v)) &&
    stabL C I i (uGenG C I i v) && stabL C I i (xGenG C I i v)

/-- **The column `s` of `P_v`**: solve `e_s = Σ c_k x_k + Σ c'_k u_k` and keep `Σ c_k x_k`. -/
noncomputable def pcolG (C : ℕ) (I : QTMTInst) (i : ℕ) (v : MLG) (s : ℕ) : FVec :=
  mulVL I.field.p (I.d (othJ i)) (xuG C I i v).length
    (colsM (I.d (othJ i)) (xGenG C I i v ++ (uGenG C I i v).map fun _ => []))
    ((FpLA.solve I.field.p (I.d (othJ i)) (xuG C I i v).length
      (colsM (I.d (othJ i)) (xuG C I i v)) (unitV (I.d (othJ i)) s)).getD [])

/-- **The projection `P_v`** onto `X_v` along `U_v`. -/
noncomputable def prjG (C : ℕ) (I : QTMTInst) (i : ℕ) (v : MLG) : FMat :=
  colsM (I.d (othJ i)) ((List.range (I.d (othJ i))).map (pcolG C I i v))

/-- **The projected operator** `P_v M P_v`, `M = T(ξ) N₀^{-1}`. -/
noncomputable def dOpG (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (v : MLG) : FMat :=
  matMulP I.field.p (I.d (othJ i)) (matMulP I.field.p (I.d (othJ i)) (prjG C I i v)
    (opBL C I i t v.1)) (prjG C I i v)

/-- A triple of marks. -/
abbrev TriG : Type := MLG × MLG × MLG

/-- **The generators of the projected tuple algebra**: the basis of `𝕂`, the three projections
and the three projected operators. -/
noncomputable def gensG (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (S : TriG) : List FMat :=
  kMats C I i ++ [prjG C I i S.1, prjG C I i S.2.1, prjG C I i S.2.2] ++
    [dOpG C I i t S.1, dOpG C I i t S.2.1, dOpG C I i t S.2.2]

/-- **A basis of the projected tuple algebra.** -/
noncomputable def bG (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (S : TriG) : List FMat :=
  envBasis I.field.p (I.d (othJ i)) (gensG C I i t S)

/-- The projected tuple algebra as an instance of `struct:algebra`. -/
noncomputable def algG (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (S : TriG) : AlgInst :=
  ⟨I.field.p, I.d (othJ i), bG C I i t S, I.budget⟩

/-- **The test of a triple of admissible marks**: some field factor of its algebra has an
annihilator of dimension at least `needT`. -/
noncomputable def passG (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (S : TriG) : Bool :=
  GroupIso.W15T23.tstQ (needT C I i) I.field.p (I.d (othJ i)) (bG C I i t S)
    (GroupIso.W15T23.quotA (algG C I i t S))

/-- **A triple passes**: some mark is not admissible, or the algebra passes. -/
noncomputable def tupOKG (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (S : TriG) : Bool :=
  !(admG C I i S.1 && admG C I i S.2.1 && admG C I i S.2.2) || passG C I i t S

/-- **All listed marks of the shape `o`** of the argument `i`: `(ξ, [], ψ)` when `o`, and
`(ξ, u, [])` otherwise. -/
def pairsG (I : QTMTInst) (i : ℕ) (o : Bool) : List MLG :=
  (allVecs I.field.p (I.d i) I.budget).flatMap fun a =>
    (allVecs I.field.p (I.d (othJ i)) I.budget).map fun b =>
      if o then (a, [], b) else (a, b, [])

/-- **All triples of listed marks of the shape `o`.** -/
def triplesG (I : QTMTInst) (i : ℕ) (o : Bool) : List TriG :=
  (pairsG I i o).flatMap fun a => (pairsG I i o).flatMap fun b =>
    (pairsG I i o).map fun c => (a, b, c)

/-- **Some triple of the shape `o` fails the test** in the orientation `i` (`tensor:affine-reduction`). -/
noncomputable def tupPG (C : ℕ) (I : QTMTInst) (i : ℕ) (o : Bool) (t : FVec) : Bool :=
  (triplesG I i o).any fun S => !tupOKG C I i t S

/-- **The shape of the orientation `i`**: the other pair is inserted at `l = othL i`. -/
noncomputable def oG (C : ℕ) (I : QTMTInst) (i : ℕ) : Bool := pairB C I (othL i)

/-- **The projected tuple test of the mixed general-linear pattern**: some orientation with
`B_i ≠ 0` has a failing triple of its shape. -/
noncomputable def tupMG (C : ℕ) (I : QTMTInst) (t : FVec) : Bool :=
  (pairB C I 0 && tupPG C I 0 (oG C I 0) t) || (pairB C I 1 && tupPG C I 1 (oG C I 1) t) ||
    (pairB C I 2 && tupPG C I 2 (oG C I 2) t)

/-! ### Correctness -/

/-- The decoded mark. -/
noncomputable def dmG (p m n : ℕ) (v : MLG) : MG (ZMod p) m n :=
  (decVec (decFp p) m v.1, decVec (decFp p) n v.2.1, decVec (decFp p) n v.2.2)

/-- The decoded triple of marks. -/
noncomputable def dTriG (p m n : ℕ) (S : TriG) : Fin 3 → MG (ZMod p) m n :=
  ![dmG p m n S.1, dmG p m n S.2.1, dmG p m n S.2.2]

section Spec

variable {R : TRoot} {C : ℕ} {g : CallSt} (hg : TInv R g) [hp : Fact g.1.field.p.Prime]
  {i : ℕ} (hi : i < 3) {o : Bool}

variable {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hC : lcC1 ≤ C) (hρ : g.1.RepOK (decFp g.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))

/-- The decoded triple at the index `k`. -/
theorem dTriG_cases (p m n : ℕ) (S : TriG) (k : Fin 3) :
    dTriG p m n S k = dmG p m n S.1 ∨ dTriG p m n S k = dmG p m n S.2.1 ∨
      dTriG p m n S k = dmG p m n S.2.2 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

omit hp in
/-- **The row decodes to `(c N₀)ᵀ ψ`.** -/
theorem decVec_rowG [Fact g.1.field.p.Prime] (c : FMat) (ψ : FVec) :
    decVec (decFp g.1.field.p) (g.1.d (othL i)) (rowG C g.1 i c ψ) =
      (decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) c *
        vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))ᵀ *ᵥ
        decVec (decFp g.1.field.p) (g.1.d (othJ i)) ψ := by
  funext t
  have e1 : decVec (decFp g.1.field.p) (g.1.d (othL i)) (rowG C g.1 i c ψ) t =
      decVec (decFp g.1.field.p) (g.1.d (othJ i)) ψ ⬝ᵥ decVec (decFp g.1.field.p) (g.1.d (othJ i))
        (mulVL g.1.field.p (g.1.d (othJ i)) (g.1.d (othJ i)) c
          (colL (g.1.d (othJ i)) t (n0L C g.1 i))) := by
    simp only [decVec, rowG]
    rw [GroupIso.Deg2.Alg2.FpA.getD_map_range _ _ t.2, GroupIso.Deg2.Alg2.FpA.decFp_singleton,
      GroupIso.Deg2.Alg2.FpA.cast_dotP]
    rfl
  rw [e1, decVec_mulVL, decVec_colL (g.1.d (othJ i)) (g.1.d (othL i)) (n0L C g.1 i) t.2, n0L,
    decMat_matV, Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
    dotProduct_single_one]

include hg hi hC hρ hirr hS

/-- **The listed generators span `U_v`.** -/
theorem spanVecs_uGenG (v : MLG) :
    spanVecs (decFp g.1.field.p) (g.1.d (othJ i)) (uGenG C g.1 i v) =
      UvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) := by
  rw [uGenG, spanVecs_append, spanVecs_uGen hg hi]
  congr 1
  rw [spanVecs]
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
    rw [decVec_mulVL]
    exact Submodule.subset_span ⟨_, kAll_mem hg hC hρ hirr hc, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨c, hc, rfl⟩ := kAll_complete hg hC hρ hirr hS hk
    refine Submodule.subset_span ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, ?_⟩
    rw [decVec_mulVL]
    rfl

/-- **The kernel of the rows is `W_ξ ∩ N₀⁻¹ ker_𝕂 ψ`.** -/
theorem ker_wRowsG (v : MLG) :
    LinearMap.ker (decMat (decFp g.1.field.p) (wRowsG C g.1 i v).length (g.1.d (othL i))
        (wRowsG C g.1 i v)).mulVecLin =
      Wof (jSl C g i (othJ i)) (decVec (decFp g.1.field.p) (g.1.d i) v.1) ⊓
        (kerK (Dh C g ρ) (ρ (othJ i)) (decVec (decFp g.1.field.p) (g.1.d (othJ i)) v.2.2)).comap
          (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i))
            (eta0 C g.1 i))).mulVecLin := by
  ext w
  rw [Submodule.mem_inf, wOf_eq_ker hg hi, LinearMap.mem_ker, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, decMat_mulVec_eq_zero_iff,
    decMat_mulVec_eq_zero_iff, Submodule.mem_comap, Matrix.mulVecLin_apply, mem_kerK, wRowsG]
  simp only [List.mem_append, List.mem_map]
  have hrow : ∀ c : FMat, decVec (decFp g.1.field.p) (g.1.d (othL i)) (rowG C g.1 i c v.2.2) ⬝ᵥ w =
      decVec (decFp g.1.field.p) (g.1.d (othJ i)) v.2.2 ⬝ᵥ
        (decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) c *ᵥ
          (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i))
            (eta0 C g.1 i)) *ᵥ w)) := by
    intro c
    rw [decVec_rowG, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  constructor
  · intro h
    refine ⟨fun r hr => h r (Or.inl hr), fun k hk => ?_⟩
    obtain ⟨c, hc, rfl⟩ := kAll_complete hg hC hρ hirr hS hk
    rw [← hrow]
    exact h _ (Or.inr ⟨c, hc, rfl⟩)
  · rintro ⟨h1, h2⟩ r (hr | ⟨c, hc, rfl⟩)
    · exact h1 r hr
    · rw [hrow]
      exact h2 _ (kAll_mem hg hC hρ hirr hc)

/-- **The listed generators span `X_v = N₀ W_ξ ∩ ker_𝕂 ψ`.** -/
theorem spanVecs_xGenG (v : MLG) :
    spanVecs (decFp g.1.field.p) (g.1.d (othJ i)) (xGenG C g.1 i v) =
      XvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) := by
  set N₀ := vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))
  have hinj : Function.Injective N₀.mulVecLin := GroupIso.W16Jz.ker_bot hS.irrB hS.mem hS.ne
  have hsurj : LinearMap.range N₀.mulVecLin = ⊤ := by
    have := GroupIso.W16Jz.range_top hS.irrA hS.mem hS.ne
    rwa [Matrix.toLin'_apply'] at this
  rw [xGenG, spanVecs_map_mulVL, FpLA.kernel_span, ker_wRowsG hg hi hC hρ hirr hS, n0L, decMat_matV,
    Submodule.map_inf _ hinj, Submodule.map_comap_eq, hsurj, top_inf_eq]
  rfl

/-- **The admissibility test decides `W21PGL.AdmG`** for a mark of the shape `o`. -/
theorem admG_iff (v : MLG) (hsh : ShO o (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v)) :
    admG C g.1 i v = true ↔ AdmG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) := by
  have hU := spanVecs_uGenG hg hi hC hρ hirr hS v
  have hX := spanVecs_xGenG hg hi hC hρ hirr hS v
  have hXU : spanVecs (decFp g.1.field.p) (g.1.d (othJ i)) (xuG C g.1 i v) =
      XvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) ⊔ UvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) := by
    rw [xuG, spanVecs_append, hX, hU]
  set U := UvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v)
  set X := XvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othJ i))
    (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
    (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v)
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq X U
  have h1 : finrank (ZMod g.1.field.p) ↥(X ⊔ U) = g.1.d (othJ i) ↔ U ⊔ X = ⊤ := by
    rw [sup_comm U X]
    constructor
    · intro h; exact Submodule.eq_top_of_finrank_eq (by rw [h, finrank_fin_fun])
    · intro h; rw [h, finrank_top, finrank_fin_fun]
  have h2 : finrank (ZMod g.1.field.p) X + finrank (ZMod g.1.field.p) U =
      finrank (ZMod g.1.field.p) ↥(X ⊔ U) ↔ U ⊓ X = ⊥ := by
    rw [inf_comm, ← Submodule.finrank_eq_zero]
    omega
  rw [admG, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff,
    decide_eq_true_iff, rank_eq_finrank_spanVecs, rank_eq_finrank_spanVecs,
    rank_eq_finrank_spanVecs, hXU, hX, hU, h1, h2, stabL_iff hg hC hρ hirr hS,
    stabL_iff hg hC hρ hirr hS, hU, hX]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨hsh, b, a, c, d⟩, fun ⟨_, b, a, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

/-- **The listed projection is `P_v`** for an admissible mark. -/
theorem decMat_prjG (v : MLG)
    (hv : AdmG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v)) :
    decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (prjG C g.1 i v) =
      pvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) := by
  have hU := spanVecs_uGenG hg hi hC hρ hirr hS v
  have hX := spanVecs_xGenG hg hi hC hρ hirr hS v
  refine (prj_eq hv.disj hv.sup (isProj_of_cols ?_)).symm
  intro s
  have hcol : decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (prjG C g.1 i v) *ᵥ Pi.single s 1 =
      decVec (decFp g.1.field.p) (g.1.d (othJ i)) (pcolG C g.1 i v s) := by
    rw [prjG, colsM_mulVec_single, List.getD_eq_getElem _ _ (by simp),
      List.getElem_map, List.getElem_range]
  -- the system is solvable
  have hsolv : ∃ x : Fin (xuG C g.1 i v).length → ZMod g.1.field.p,
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (xuG C g.1 i v).length (colsM (g.1.d (othJ i)) (xuG C g.1 i v)) *ᵥ x =
        decVec (decFp g.1.field.p) (g.1.d (othJ i)) (unitV (g.1.d (othJ i)) s) := by
    have hmem : decVec (decFp g.1.field.p) (g.1.d (othJ i)) (unitV (g.1.d (othJ i)) s) ∈
        spanVecs (decFp g.1.field.p) (g.1.d (othJ i)) (xuG C g.1 i v) := by
      rw [xuG, spanVecs_append, hX, hU, sup_comm, hv.sup]; trivial
    obtain ⟨x, hx⟩ := spanVecs_le_range_colsM (g.1.d (othJ i)) _ hmem
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ : ∃ x, FpLA.solve g.1.field.p (g.1.d (othJ i)) (xuG C g.1 i v).length (colsM (g.1.d (othJ i)) (xuG C g.1 i v)) (unitV (g.1.d (othJ i)) s) =
      some x := by
    cases hs : FpLA.solve g.1.field.p (g.1.d (othJ i)) (xuG C g.1 i v).length (colsM (g.1.d (othJ i)) (xuG C g.1 i v)) (unitV (g.1.d (othJ i)) s) with
    | none => exact absurd hsolv ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
    | some x => exact ⟨x, rfl⟩
  have hxs := (FpLA.solve_some hx).1
  rw [GroupIso.Deg2.Alg2.FpA.decVec_unitV (g.1.d (othJ i)) s s.2] at hxs
  have hpc : decVec (decFp g.1.field.p) (g.1.d (othJ i)) (pcolG C g.1 i v s) =
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (xuG C g.1 i v).length
        (colsM (g.1.d (othJ i)) (xGenG C g.1 i v ++ (uGenG C g.1 i v).map fun _ => [])) *ᵥ
        decVec (decFp g.1.field.p) (xuG C g.1 i v).length x := by
    rw [pcolG, decVec_mulVL, hx, Option.getD_some]
  rw [hcol, hpc]
  refine ⟨colsM_mulVec_mem (g.1.d (othJ i)) (xuG C g.1 i v).length (fun w hw => ?_) _, ?_⟩
  · rcases List.mem_append.1 hw with hw | hw
    · rw [← hX]; exact Submodule.subset_span ⟨w, hw, rfl⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hw
      rw [decVec_nil]; exact Submodule.zero_mem _
  · have e : (Pi.single s 1 : Fin (g.1.d (othJ i)) → ZMod g.1.field.p) -
        decMat (decFp g.1.field.p) (g.1.d (othJ i)) (xuG C g.1 i v).length
          (colsM (g.1.d (othJ i)) (xGenG C g.1 i v ++ (uGenG C g.1 i v).map fun _ => [])) *ᵥ
          decVec (decFp g.1.field.p) (xuG C g.1 i v).length x =
        decMat (decFp g.1.field.p) (g.1.d (othJ i)) (xuG C g.1 i v).length
          (colsM (g.1.d (othJ i)) ((xGenG C g.1 i v).map (fun _ => ([] : FVec)) ++ uGenG C g.1 i v)) *ᵥ
          decVec (decFp g.1.field.p) (xuG C g.1 i v).length x := by
      rw [← hxs, xuG, decMat_colsM_append, Matrix.add_mulVec, add_sub_cancel_left]
    rw [e]
    refine colsM_mulVec_mem (g.1.d (othJ i)) (xuG C g.1 i v).length (fun w hw => ?_) _
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hw
      rw [decVec_nil]; exact Submodule.zero_mem _
    · rw [← hU]; exact Submodule.subset_span ⟨w, hw, rfl⟩

/-- **The projected tuple algebra is generated by the listed generators.** -/
theorem tAlgG_eq (t : FVec) (S : TriG)
    (hV : AdmVG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S)) :
    tAlgG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S) =
      Algebra.adjoin (ZMod g.1.field.p)
        {x | ∃ G ∈ gensG C g.1 i t S,
          decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) G = x} := by
  have hK := mem_kSpan_iff (i := i) hg hC hρ hirr
  have hO := opBL_mul hg hi hS t
  set N₀ := vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))
  set Adj := Algebra.adjoin (ZMod g.1.field.p)
    {x | ∃ G ∈ gensG C g.1 i t S,
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) G = x}
  have hmem : ∀ G ∈ gensG C g.1 i t S,
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) G ∈ Adj :=
    fun G hG => Algebra.subset_adjoin ⟨G, hG, rfl⟩
  -- the generators of a single mark of the triple
  have hmark : ∀ v : MLG, dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v ∈ Set.range (dTriG g.1.field.p
      (g.1.d i) (g.1.d (othJ i)) S) → prjG C g.1 i v ∈ gensG C g.1 i t S → dOpG C g.1 i t v ∈ gensG C g.1 i t S →
      AdmG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀
        (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) →
      pvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) ∈ Adj ∧
      ∀ X, X * N₀ = con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v).1 →
        pvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) * X *
          pvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) ∈ Adj := by
    intro v _ hp hd hv
    refine ⟨?_, fun X hX => ?_⟩
    · rw [← decMat_prjG hg hi hC hρ hirr hS v hv]; exact hmem _ hp
    · have e : X = decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i))
          (opBL C g.1 i t v.1) := op_cancel hS (hX.trans (hO v.1).symm)
      have := hmem _ hd
      rwa [dOpG, GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP,
        GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP, decMat_prjG hg hi hC hρ hirr hS v hv, ← e] at this
  have hgen : ∀ k : Fin 3, ∃ v : MLG, dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S k =
      dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v ∧ prjG C g.1 i v ∈ gensG C g.1 i t S ∧
      dOpG C g.1 i t v ∈ gensG C g.1 i t S := by
    intro k
    fin_cases k
    · exact ⟨S.1, rfl, by simp [gensG], by simp [gensG]⟩
    · exact ⟨S.2.1, rfl, by simp [gensG], by simp [gensG]⟩
    · exact ⟨S.2.2, rfl, by simp [gensG], by simp [gensG]⟩
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨k, rfl⟩ | ⟨k, X, hX, rfl⟩)
    · have hm : vecR x ∈ spanVecs (decFp g.1.field.p) _ (kBas C g.1 i) :=
        (hK _).2 (by rw [GroupIso.MatrixGroup.Alg.unvecR_vecR]; exact hx)
      have hle : (spanVecs (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othJ i))
          (kBas C g.1 i)).map
          (GroupIso.MatrixGroup.Alg.unvecRLin (ZMod g.1.field.p) (g.1.d (othJ i))
            (g.1.d (othJ i))).toLinearMap ≤ Subalgebra.toSubmodule Adj := by
        rw [spanVecs, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact Algebra.subset_adjoin ⟨GroupIso.MatrixGroup.Alg.vecToMatR (g.1.d (othJ i))
          (g.1.d (othJ i)) v, List.mem_append_left _ (List.mem_append_left _
            (List.mem_map_of_mem hv)), GroupIso.MatrixGroup.Alg.vecToMatR_dec _ _ v⟩
      have := hle ⟨vecR x, hm, rfl⟩
      rwa [show (GroupIso.MatrixGroup.Alg.unvecRLin (ZMod g.1.field.p) (g.1.d (othJ i))
        (g.1.d (othJ i))).toLinearMap (vecR x) = x from
          GroupIso.MatrixGroup.Alg.unvecR_vecR x] at this
    · obtain ⟨v, ev, hp, hd⟩ := hgen k
      have hv := hV k
      rw [ev] at hv ⊢
      exact (hmark v ⟨k, ev⟩ hp hd hv).1
    · obtain ⟨v, ev, hp, hd⟩ := hgen k
      have hv := hV k
      rw [ev] at hv hX ⊢
      exact (hmark v ⟨k, ev⟩ hp hd hv).2 X hX
  · refine Algebra.adjoin_le ?_
    rintro x ⟨G, hG, rfl⟩
    simp only [gensG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with (hG | hG) | hG
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hG
      refine Algebra.subset_adjoin (Or.inl ?_)
      rw [GroupIso.MatrixGroup.Alg.vecToMatR_dec]
      exact (hK _).1 (Submodule.subset_span ⟨v, hv, rfl⟩)
    · have key : ∀ k : Fin 3, ∀ v, dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S k = dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v →
          decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (prjG C g.1 i v) ∈
            tAlgG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀
              (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
              (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S) := by
        intro k v ev
        have hv := hV k
        rw [ev] at hv
        rw [decMat_prjG hg hi hC hρ hirr hS v hv, ← ev]
        exact Algebra.subset_adjoin (Or.inr (Or.inl ⟨k, rfl⟩))
      rcases hG with rfl | rfl | rfl
      · exact key 0 _ rfl
      · exact key 1 _ rfl
      · exact key 2 _ rfl
    · have key : ∀ k : Fin 3, ∀ v, dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S k = dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v →
          decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (dOpG C g.1 i t v) ∈
            tAlgG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) N₀
              (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
              (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S) := by
        intro k v ev
        have hv := hV k
        rw [ev] at hv
        rw [dOpG, GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP,
          GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP, decMat_prjG hg hi hC hρ hirr hS v hv]
        refine Algebra.subset_adjoin (Or.inr (Or.inr ⟨k, _, ?_, by rw [ev]⟩))
        rw [ev]
        exact hO v.1
      rcases hG with rfl | rfl | rfl
      · exact key 0 _ rfl
      · exact key 1 _ rfl
      · exact key 2 _ rfl

/-- **The test of a triple of admissible marks decides the field quotient** (`tensor:field-quotient-alternative`). -/
theorem passG_iff (t : FVec) (S : TriG)
    (hV : AdmVG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S)) :
    passG C g.1 i t S = true ↔
      QPass (needT C g.1 i) (tAlgG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i))
        (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S)) := by
  set Bt := tAlgG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
    (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
    (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S)
  have hB : Subalgebra.toSubmodule Bt = (algG C g.1 i t S).E := by
    rw [show Bt = _ from tAlgG_eq hg hi hC hρ hirr hS t S hV]
    exact (span_envBasis _).symm
  have hvalid : (algG C g.1 i t S).Valid := by
    refine ⟨(Fact.out : g.1.field.p.Prime), envBasis_wellFormed _, ?_, ?_, ?_⟩
    · have h1 : (1 : Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othJ i))) (ZMod g.1.field.p)) ∈
          Subalgebra.toSubmodule Bt := Subalgebra.one_mem _
      rw [hB] at h1
      exact h1
    · intro x hx y hy
      have hx' : x ∈ Subalgebra.toSubmodule Bt := by rw [hB]; exact hx
      have hy' : y ∈ Subalgebra.toSubmodule Bt := by rw [hB]; exact hy
      have hxy : x * y ∈ Subalgebra.toSubmodule Bt := Subalgebra.mul_mem _ hx' hy'
      rw [hB] at hxy
      exact hxy
    · have hb := GroupIso.W4Deep.pd_le_budget hg (GroupIso.W16Jz.othJ_lt' i)
      have h0 : g.1.d (othJ i) ≠ 0 := fun h0 => hS.ne (Matrix.ext fun r _ =>
        absurd r.2 (by have := r.2; omega))
      exact le_trans (Nat.le_self_pow h0 _) hb
  have hQ : (algG C g.1 i t S).QuotSpec (GroupIso.W15T23.quotA (algG C g.1 i t S)) :=
    (Classical.choose_spec GroupIso.Cited.ron90_quotient).2 _ hvalid
  have key := @GroupIso.W15T23.exists_field_quot_iff (algG C g.1 i t S) hp _ hB _ hQ
    (needT C g.1 i)
  unfold QPass
  refine Iff.trans ?_ key.symm
  rw [passG, GroupIso.W15T23.tstQ, List.any_eq_true]
  constructor
  · rintro ⟨j, hj, hb⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    have e := @GroupIso.W15T23.finrank_annC (algG C g.1 i t S) hp _ hQ ⟨j, List.mem_range.1 hj⟩
      hb.1
    exact ⟨⟨j, List.mem_range.1 hj⟩, hb.1, le_of_le_of_eq hb.2 e.symm⟩
  · rintro ⟨j, h, hc⟩
    refine ⟨j, List.mem_range.2 j.2, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    have e := @GroupIso.W15T23.finrank_annC (algG C g.1 i t S) hp _ hQ j h
    exact ⟨h, le_of_le_of_eq hc e⟩

/-- **The test of a triple of the shape `o` decides `TPassG`.** -/
theorem tupOKG_iff (t : FVec) (S : TriG)
    (hsh : ∀ k, ShO o (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S k)) :
    tupOKG C g.1 i t S = true ↔
      TPassG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (needT C g.1 i) (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
        (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S) := by
  have hA : (admG C g.1 i S.1 && admG C g.1 i S.2.1 && admG C g.1 i S.2.2) = true ↔
      AdmVG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S) := by
    rw [Bool.and_eq_true, Bool.and_eq_true, admG_iff hg hi hC hρ hirr hS _ (hsh 0),
      admG_iff hg hi hC hρ hirr hS _ (hsh 1), admG_iff hg hi hC hρ hirr hS _ (hsh 2)]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩ k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    · intro h
      exact ⟨⟨h 0, h 1⟩, h 2⟩
  unfold tupOKG TPassG
  by_cases ha : (admG C g.1 i S.1 && admG C g.1 i S.2.1 && admG C g.1 i S.2.2) = true
  · rw [ha, Bool.not_true, Bool.false_or, passG_iff hg hi hC hρ hirr hS t S (hA.1 ha)]
    exact ⟨fun h _ => h, fun h => h (hA.1 ha)⟩
  · rw [Bool.not_eq_true] at ha
    rw [ha, Bool.not_false, Bool.true_or]
    exact ⟨fun _ h => absurd (hA.2 h) (by rw [ha]; decide), fun _ => rfl⟩

omit hg hi hC hρ hirr hS in
/-- The listed marks have the shape `o`. -/
theorem shO_pairsG {v : MLG} (hv : v ∈ pairsG g.1 i o) :
    ShO o (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) := by
  obtain ⟨a, -, hb⟩ := List.mem_flatMap.1 hv
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
  cases o
  · show decVec (decFp g.1.field.p) (g.1.d (othJ i)) [] = 0
    exact decVec_nil _
  · show decVec (decFp g.1.field.p) (g.1.d (othJ i)) [] = 0
    exact decVec_nil _

omit hg hi hC hρ hirr hS in
/-- The listed triples have the shape `o`. -/
theorem shO_triplesG {S : TriG} (hS' : S ∈ triplesG g.1 i o) (k : Fin 3) :
    ShO o (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S k) := by
  obtain ⟨a, ha, h1⟩ := List.mem_flatMap.1 hS'
  obtain ⟨b, hb, h2⟩ := List.mem_flatMap.1 h1
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h2
  fin_cases k
  · exact shO_pairsG ha
  · exact shO_pairsG hb
  · exact shO_pairsG hc

/-- **`tupPG` decides the existence of a failing triple of the shape `o`** (`tensor:affine-reduction`). -/
theorem tupPG_iff (t : FVec) :
    tupPG C g.1 i o t = true ↔
      TFailG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (needT C g.1 i) (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t)) := by
  have hb := GroupIso.W4Deep.pd_le_budget hg hi
  have hbj := GroupIso.W4Deep.pd_le_budget hg (GroupIso.W16Jz.othJ_lt' i)
  rw [tupPG, List.any_eq_true]
  constructor
  · rintro ⟨S, hS', hS''⟩
    refine ⟨dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S, fun hpass => ?_⟩
    rw [(tupOKG_iff hg hi hC hρ hirr hS t S (shO_triplesG hS')).2 hpass] at hS''
    exact absurd hS'' (by decide)
  · rintro ⟨V, hn⟩
    by_cases hV : AdmVG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) V
    swap
    · exact absurd (fun h => absurd h hV) hn
    have hc : ∀ k, ∃ v ∈ pairsG g.1 i o, dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v = V k := by
      intro k
      have hsh := (hV k).sh
      obtain ⟨u, hu, e1⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hb (V k).1
      cases o
      · obtain ⟨w, hw, e2⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hbj (V k).2.1
        refine ⟨(u, w, []), List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨w, hw, rfl⟩⟩, ?_⟩
        simp only [ShO, Bool.false_eq_true, ite_false] at hsh
        exact Prod.ext e1 (Prod.ext e2 ((decVec_nil _).trans hsh.symm))
      · obtain ⟨w, hw, e2⟩ := GroupIso.GroupIsoSec.ModAlg.allVecs_complete hbj (V k).2.2
        refine ⟨(u, [], w), List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨w, hw, rfl⟩⟩, ?_⟩
        simp only [ShO, ite_true] at hsh
        exact Prod.ext e1 (Prod.ext ((decVec_nil _).trans hsh.symm) e2)
    obtain ⟨a, ha, e0⟩ := hc 0
    obtain ⟨b, hb', e1⟩ := hc 1
    obtain ⟨c, hc', e2⟩ := hc 2
    have hmem : (a, b, c) ∈ triplesG g.1 i o := List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2
      ⟨b, hb', List.mem_map.2 ⟨c, hc', rfl⟩⟩⟩
    have eS : dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (a, b, c) = V := by
      funext k
      fin_cases k
      · exact e0
      · exact e1
      · exact e2
    refine ⟨(a, b, c), hmem, ?_⟩
    rw [Bool.not_eq_true']
    by_contra hcon
    rw [Bool.not_eq_false] at hcon
    exact hn (eS ▸ (tupOKG_iff hg hi hC hρ hirr hS t (a, b, c) (shO_triplesG hmem)).1 hcon)

end Spec

end GroupIso.W21PGL
