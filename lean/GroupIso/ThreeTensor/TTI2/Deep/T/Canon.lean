import GroupIso.ThreeTensor.TTI2.Deep.T.CanonMath
import GroupIso.Deg2.Alg2.FpArith
import GroupIso.GroupIsoSec.ModuleTransport.SocleLists
import GroupIso.MTC.Instances
import GroupIso.Deg2.W5Cl.OddMTC.Transfer

/-!
# Step T4: computing the canonical common zero block

The running-time part of `tensor:g7-canonical-boundary` (`tensor:common-zero-block-chosen-invariantly`): the canonical
subspace `U₀` (the smallest minimizer of `b_𝓛(U) = codim U + dim 𝓛(U)`,
`ThreeTensor.IsSmallestMin`) of a space `𝓛 ≤ End(F_p^n)` spanned by listed matrices, computed
with the maximum-deficiency algorithm of [IQS18, Theorem 1.5 and Corollary 1.7(2)] (the cited
axiom `Cited.iqs18_maxDeficiency`, used at `tensor:g7-canonical-boundary`), here a parameter `iqs`.

The paper makes one call on an amplified space whose maximizers project to `U₀` (`tensor:g7-canonical-boundary`). The computation here is an equivalent arrangement with `p^n + 1` calls, which the
budget `p^n ≤ budget` pays for:

* `mbn iqs p n budget Ms`: the minimum of `b_𝓛`, for `𝓛` spanned by the listed `n × n`
  matrices `Ms`: a basis of `𝓛` (`basisM`, through `FpLA.spanBasis` on flattened matrices), one
  call of `iqs`, and the deficiency of the returned subspace by two rank computations
  (`mbn_spec`).
* `passB`: for a functional `a`, with `Q_a` the matrix whose columns are a basis of `ker a`,
  whether the minimum of `b_{𝓛 ∘ Q_a}` plus `n - rank Q_a` is the minimum of `b_𝓛`; this holds
  exactly when `U₀ ≤ ker a` (`W12T.minVal_comp_iff`).
* `canon iqs p n budget Ms`: a basis of the common kernel of the functionals passing the test,
  which is `U₀` (`canon_spec`).
-/

namespace GroupIso.W12T

open Matrix Module
open GroupIso.ThreeTensor (img bnum IsSmallestMin)
open GroupIso.Deg2.Alg2.FpA (elt vel matMulP matVecP getD_map_range)
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_complete)

/-! ### The algorithm -/

/-- An `n × n` matrix flattened to a vector of length `n²` (index `n i + j`). -/
def flatM (n : ℕ) (B : FMat) : FVec := (List.range (n * n)).map fun k => [elt B (k / n) (k % n)]

/-- A vector of length `n²` as an `n × n` matrix. -/
def unflatM (n : ℕ) (v : FVec) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j => [vel v (n * i + j)]

/-- A basis of the space spanned by listed `n × n` matrices. -/
noncomputable def basisM (p n : ℕ) (Ms : List FMat) : List FMat :=
  (FpLA.spanBasis p (n * n) (Ms.map (flatM n))).map (unflatM n)

/-- The instance of the cited algorithm: the presented prime field, the matrices and the budget
`budget + p ≥ q = p`. -/
abbrev msInst (p n budget : ℕ) (Ps : List FMat) : MatSpaceInst :=
  ⟨FieldPres.prime p, n, Ps, budget + p⟩

/-- The dimension of the span of listed vectors (the rank of the matrix with these rows). -/
noncomputable def rkV (p n : ℕ) (vs : List FVec) : ℕ := FpLA.rank p vs.length n vs

/-- The images `P u` of the returned vectors `u` under the basis matrices `P`. -/
noncomputable def imsV (p n : ℕ) (Ps : List FMat) (out : List FVec) : List FVec :=
  Ps.flatMap fun P => out.map (matVecP p n P)

/-- **The minimum of `b_𝓛`** for `𝓛` spanned by the listed `n × n` matrices `Ms`, from one call
of the maximum-deficiency algorithm `iqs`: `n - dim U + dim 𝓛(U)` for the returned subspace `U`. -/
noncomputable def mbn (iqs : MatSpaceInst → List FVec) (p n budget : ℕ) (Ms : List FMat) : ℕ :=
  n + rkV p n (imsV p n (basisM p n Ms) (iqs (msInst p n budget (basisM p n Ms)))) -
    rkV p n (iqs (msInst p n budget (basisM p n Ms)))

/-- The `n × n` matrix whose first columns are the listed vectors (and zero after them). -/
def colsM (n : ℕ) (vs : List FVec) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j => [vel (vs.getD j []) i]

/-- A basis of the kernel of the functional `a`. -/
noncomputable def kerB (p n : ℕ) (a : FVec) : List FVec := FpLA.kernel p 1 n [a]

/-- **The test of a functional** `a`: whether the minimum of `b_{𝓛 ∘ Q_a}` plus `n - rank Q_a` is
the minimum `m` of `b_𝓛`, where the columns of `Q_a` are a basis of `ker a`. -/
noncomputable def passB (iqs : MatSpaceInst → List FVec) (p n budget : ℕ) (Ms : List FMat) (m : ℕ)
    (a : FVec) : Bool :=
  mbn iqs p n budget (Ms.map fun B => matMulP p n B (colsM n (kerB p n a))) +
    (n - (kerB p n a).length) == m

/-- The functionals passing the test. -/
noncomputable def goodV (iqs : MatSpaceInst → List FVec) (p n budget : ℕ) (Ms : List FMat) :
    List FVec :=
  (allVecs p n budget).filter (passB iqs p n budget Ms (mbn iqs p n budget Ms))

/-- **The canonical subspace** of the space spanned by `Ms`: a basis of the common kernel of the
functionals passing the test. -/
noncomputable def canon (iqs : MatSpaceInst → List FVec) (p n budget : ℕ) (Ms : List FMat) :
    List FVec :=
  FpLA.kernel p (goodV iqs p n budget Ms).length n (goodV iqs p n budget Ms)

/-! ### Decoding -/

section Dec

variable {p : ℕ} [Fact p.Prime]

local notation "M[" n "] " A => decMat (decFp p) n n A
local notation "V[" n "] " v => decVec (decFp p) n v

/-- The decoded matrices of a list. -/
def decSet (p n : ℕ) (Ms : List FMat) : Set (Matrix (Fin n) (Fin n) (ZMod p)) :=
  {M | ∃ B ∈ Ms, decMat (decFp p) n n B = M}

/-- Flattening of matrices, `M ↦ (M_{k / n, k % n})_k`. -/
noncomputable def flatE (K : Type*) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K ≃ₗ[K] (Fin (n * n) → K) :=
  (LinearEquiv.curry K K (Fin n) (Fin n)).symm.trans
    (LinearEquiv.funCongrLeft K K finProdFinEquiv.symm)

theorem flatE_apply {K : Type*} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (k : Fin (n * n)) :
    flatE K n M k = M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

theorem val_symm_fst {n : ℕ} (k : Fin (n * n)) : ((finProdFinEquiv.symm k).1 : ℕ) = k / n := by
  simp [finProdFinEquiv_symm_apply, Fin.coe_divNat]

theorem val_symm_snd {n : ℕ} (k : Fin (n * n)) : ((finProdFinEquiv.symm k).2 : ℕ) = k % n := by
  simp [finProdFinEquiv_symm_apply, Fin.coe_modNat]

theorem decVec_flatM (n : ℕ) (B : FMat) : (V[n * n] (flatM n B)) = flatE (ZMod p) n (M[n] B) := by
  funext k
  rw [flatE_apply]
  simp only [decVec, flatM, decMat]
  rw [getD_map_range _ _ k.2, val_symm_fst, val_symm_snd]
  rfl

theorem flatE_decMat_unflatM (n : ℕ) (v : FVec) :
    flatE (ZMod p) n (M[n] (unflatM n v)) = V[n * n] v := by
  funext k
  rw [flatE_apply]
  simp only [decVec, unflatM, decMat]
  rw [getD_map_range _ _ (finProdFinEquiv.symm k).1.2,
    getD_map_range _ _ (finProdFinEquiv.symm k).2.2, val_symm_fst, val_symm_snd,
    Nat.div_add_mod]
  rfl

theorem decMat_unflatM (n : ℕ) (v : FVec) :
    (M[n] (unflatM n v)) = (flatE (ZMod p) n).symm (V[n * n] v) := by
  rw [← flatE_decMat_unflatM, LinearEquiv.symm_apply_apply]

/-- **The basis spans the same space.** -/
theorem span_basisM (n : ℕ) (Ms : List FMat) :
    Submodule.span (ZMod p) (decSet p n (basisM p n Ms)) =
      Submodule.span (ZMod p) (decSet p n Ms) := by
  have h1 : decSet p n (basisM p n Ms) =
      (flatE (ZMod p) n).symm '' {w | ∃ v ∈ FpLA.spanBasis p (n * n) (Ms.map (flatM n)),
        (V[n * n] v) = w} := by
    ext M
    simp only [decSet, basisM, List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, (decMat_unflatM n v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, rfl⟩, decMat_unflatM n v⟩
  have h2 : decSet p n Ms =
      (flatE (ZMod p) n).symm '' {w | ∃ v ∈ Ms.map (flatM n), (V[n * n] v) = w} := by
    ext M
    simp only [decSet, List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, by rw [decVec_flatM, LinearEquiv.symm_apply_apply]⟩
    · rintro ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, rfl⟩
      exact ⟨B, hB, by rw [decVec_flatM, LinearEquiv.symm_apply_apply]⟩
  rw [h1, h2, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span, ← Submodule.map_span]
  congr 1
  exact FpLA.spanBasis_span (n * n) (Ms.map (flatM n))

/-- **The basis is linearly independent.** -/
theorem linearIndependent_basisM (n : ℕ) (Ms : List FMat) :
    LinearIndependent (ZMod p) fun i : Fin (basisM p n Ms).length =>
      M[n] (basisM p n Ms)[i] := by
  have h := (FpLA.spanBasis_linearIndependent (p := p) (n * n) (Ms.map (flatM n))).map'
    (flatE (ZMod p) n).symm.toLinearMap (LinearEquiv.ker _)
  have hl : (basisM p n Ms).length = (FpLA.spanBasis p (n * n) (Ms.map (flatM n))).length := by
    simp [basisM]
  have key : (fun i : Fin (basisM p n Ms).length => M[n] (basisM p n Ms)[i]) =
      (⇑(flatE (ZMod p) n).symm.toLinearMap ∘
        fun i => V[n * n] (FpLA.spanBasis p (n * n) (Ms.map (flatM n)))[i]) ∘ Fin.cast hl := by
    funext i
    simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [← decMat_unflatM]
    simp only [basisM]
    exact congrArg (decMat (decFp p) n n) (List.getElem_map _)
  rw [key]
  exact h.comp _ (Fin.cast_injective hl)

end Dec

/-! ### The minimum of `b_𝓛` -/

section MinB

variable {p : ℕ} [Fact p.Prime]

local notation "M[" n "] " A => decMat (decFp p) n n A
local notation "V[" n "] " v => decVec (decFp p) n v

/-- `F_p ≅ F_p[X]/(X)`. -/
noncomputable abbrev eP (p : ℕ) : ZMod p ≃+* (FieldPres.prime p).K := W7ClOdd.primeEquiv p

/-- Vectors over `F_p` as vectors over the presented prime field. -/
noncomputable def ΦP (p n : ℕ) : (Fin n → ZMod p) ≃+ (Fin n → (FieldPres.prime p).K) :=
  AddEquiv.piCongrRight fun _ => (eP p).toAddEquiv

omit [Fact p.Prime] in
theorem ΦP_apply (n : ℕ) (x : Fin n → ZMod p) (i : Fin n) : ΦP p n x i = eP p (x i) := rfl

theorem ΦP_smul (n : ℕ) (c : ZMod p) (x : Fin n → ZMod p) : ΦP p n (c • x) = eP p c • ΦP p n x := by
  funext i; simp [ΦP_apply]

omit [Fact p.Prime] in
theorem decVec_prime (n : ℕ) (v : FVec) :
    decVec (FieldPres.prime p).dec n v = ΦP p n (V[n] v) := by
  funext i; rw [ΦP_apply]; exact W7ClOdd.primeEquiv_dec p _

omit [Fact p.Prime] in
theorem decMat_primeP (n : ℕ) (A : FMat) :
    decMat (FieldPres.prime p).dec n n A = (M[n] A).map (eP p) := by
  ext i j; exact W7ClOdd.primeEquiv_dec p _

theorem spanVecs_prime (n : ℕ) (vs : List FVec) :
    spanVecs (FieldPres.prime p).dec n vs = mapS (eP p) (ΦP p n) (ΦP_smul n) (spanVecs (decFp p) n vs) := by
  rw [spanVecs, spanVecs, mapS_span]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨_, ⟨v, hv, rfl⟩, (decVec_prime n v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, decVec_prime n v⟩

theorem img_eq_span (n : ℕ) (S : Set (Matrix (Fin n) (Fin n) (ZMod p)))
    (U : Submodule (ZMod p) (Fin n → ZMod p)) :
    img (matS S) U = Submodule.span (ZMod p) {w | ∃ B ∈ S, ∃ u ∈ U, B *ᵥ u = w} := by
  conv_lhs => rw [← Submodule.span_eq U]
  exact img_matS S U

omit [Fact p.Prime] in
theorem mulVec_prime (n : ℕ) (P : FMat) (x : Fin n → ZMod p) :
    decMat (FieldPres.prime p).dec n n P *ᵥ ΦP p n x = ΦP p n ((M[n] P) *ᵥ x) := by
  funext i
  rw [decMat_primeP, ΦP_apply]
  simp [Matrix.mulVec, dotProduct, map_sum, ΦP_apply]

theorem img_prime (n budget : ℕ) (Ps : List FMat) (U : Submodule (ZMod p) (Fin n → ZMod p)) :
    (msInst p n budget Ps).img (mapS (eP p) (ΦP p n) (ΦP_smul n) U) =
      mapS (eP p) (ΦP p n) (ΦP_smul n) (img (matS (decSet p n Ps)) U) := by
  rw [img_eq_span, mapS_span, MatSpaceInst.img]
  congr 1
  ext w
  constructor
  · rintro ⟨B, hB, _, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hB
    exact ⟨_, ⟨_, ⟨P, hP, rfl⟩, x, hx, rfl⟩, (mulVec_prime n P x).symm⟩
  · rintro ⟨_, ⟨_, ⟨P, hP, rfl⟩, x, hx, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨P, hP, rfl⟩, _, ⟨x, hx, rfl⟩, mulVec_prime n P x⟩

theorem deficiency_prime (n budget : ℕ) (Ps : List FMat) (U : Submodule (ZMod p) (Fin n → ZMod p)) :
    (msInst p n budget Ps).deficiency (mapS (eP p) (ΦP p n) (ΦP_smul n) U) =
      (finrank (ZMod p) U : ℤ) - finrank (ZMod p) (img (matS (decSet p n Ps)) U) := by
  rw [MatSpaceInst.deficiency, img_prime, finrank_mapS, finrank_mapS]

/-- `rkV` is the dimension of the span. -/
theorem rkV_eq (n : ℕ) (vs : List FVec) : rkV p n vs = finrank (ZMod p) (spanVecs (decFp p) n vs) := by
  have key : Set.range (decMat (decFp p) vs.length n vs).row = {w | ∃ v ∈ vs, (V[n] v) = w} := by
    ext w
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨vs[i], List.getElem_mem _, ?_⟩
      funext j
      simp [Matrix.row, decMat, decVec]
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      refine ⟨⟨i, hi⟩, ?_⟩
      funext j
      simp [Matrix.row, decMat, decVec, List.getElem?_eq_getElem hi]
  rw [rkV, FpLA.rank_eq, Matrix.rank_eq_finrank_span_row, key, spanVecs]

theorem spanVecs_imsV (n : ℕ) (Ps : List FMat) (out : List FVec) :
    spanVecs (decFp p) n (imsV p n Ps out) =
      img (matS (decSet p n Ps)) (spanVecs (decFp p) n out) := by
  rw [spanVecs, spanVecs, img_matS]
  congr 1
  ext w
  simp only [imsV, List.mem_flatMap, List.mem_map, Set.mem_ofPred_eq, decSet]
  constructor
  · rintro ⟨_, ⟨P, hP, u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨P, hP, rfl⟩, _, ⟨u, hu, rfl⟩, (GroupIso.Deg2.Alg2.FpA.decVec_matVecP n P u).symm⟩
  · rintro ⟨_, ⟨P, hP, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨P, hP, u, hu, rfl⟩, GroupIso.Deg2.Alg2.FpA.decVec_matVecP n P u⟩

omit [Fact p.Prime] in
theorem wf_unflatM {n : ℕ} {v : FVec} (hv : WellFormedVec p 1 (n * n) v) :
    WellFormedMat p 1 n n (unflatM n v) := by
  refine ⟨by simp [unflatM], fun r hr => ?_⟩
  simp only [unflatM, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨j, hj, rfl⟩ := he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha]
  have hk : n * i + j < v.length := by
    rw [hv.1]
    calc n * i + j < n * i + n := by omega
      _ = n * (i + 1) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left _ hi
  obtain ⟨hl, hlt⟩ := hv.2 _ (List.getElem_mem hk)
  simp only [vel, List.getD_eq_getElem _ _ hk]
  match h : v[n * i + j], hl, hlt with
  | [x], _, hx => exact hx x (by simp)

/-- **The instance of the cited algorithm is valid.** -/
theorem msInst_valid (n budget : ℕ) (Ms : List FMat) : (msInst p n budget (basisM p n Ms)).Valid := by
  refine ⟨MTC.primePres_valid (Fact.out : p.Prime), fun B hB => ?_, ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hB
    exact wf_unflatM (FpLA.spanBasis_wellFormed (p := p) _ _ v hv)
  · have h := (linearIndependent_basisM (p := p) n Ms).map_of_injective_injective
      (eP p).symm (RingHom.mapMatrix ((eP p : ZMod p →+* (FieldPres.prime p).K)) :
        Matrix (Fin n) (Fin n) (ZMod p) →+* _).toAddMonoidHom
      (fun r hr => by simpa using hr)
      (fun M hM => by
        ext i j
        have := congrFun (congrFun hM i) j
        simpa using this)
      (fun r M => by
        ext i j
        simp)
    convert h using 1
    funext i
    simp only [Function.comp_apply]
    exact decMat_primeP n _
  · show p ^ (FieldPres.prime p).deg ≤ budget + p
    simp [FieldPres.deg, FieldPres.prime]

/-- **`mbn` is the minimum of `b_𝓛`** for `𝓛` spanned by the listed matrices, when `iqs` meets the
specification of the cited algorithm. -/
theorem mbn_spec {iqs : MatSpaceInst → List FVec} (hiqs : ∀ I : MatSpaceInst, I.Valid → I.Spec (iqs I))
    (n budget : ℕ) (Ms : List FMat) :
    MinVal (matS (decSet p n Ms)) (mbn iqs p n budget Ms) := by
  obtain ⟨-, hmax⟩ := hiqs _ (msInst_valid (p := p) n budget Ms)
  have hL : matS (decSet p n Ms) = matS (decSet p n (basisM p n Ms)) :=
    matS_congr (span_basisM n Ms).symm
  set Ps := basisM p n Ms with hPs
  set out := iqs (msInst p n budget Ps) with hout
  set So := spanVecs (decFp p) n out with hSo
  set L := matS (decSet p n Ps) with hLdef
  have hdef : ∀ U : Submodule (ZMod p) (Fin n → ZMod p),
      (finrank (ZMod p) U : ℤ) - finrank (ZMod p) (img L U) ≤
        finrank (ZMod p) So - finrank (ZMod p) (img L So) := by
    intro U
    have h := hmax (mapS (eP p) (ΦP p n) (ΦP_smul n) U)
    have e : spanVecs (msInst p n budget Ps).field.dec (msInst p n budget Ps).n out =
        mapS (eP p) (ΦP p n) (ΦP_smul n) So := spanVecs_prime n out
    rw [e, deficiency_prime, deficiency_prime] at h
    exact h
  have hr1 : rkV p n out = finrank (ZMod p) So := rkV_eq n out
  have hr2 : rkV p n (imsV p n Ps out) = finrank (ZMod p) (img L So) := by
    rw [rkV_eq, spanVecs_imsV]
  have hle : finrank (ZMod p) So ≤ n := by
    have := Submodule.finrank_le So
    rwa [Module.finrank_fin_fun] at this
  have hm : mbn iqs p n budget Ms = n + finrank (ZMod p) (img L So) - finrank (ZMod p) So := by
    rw [mbn, ← hPs, ← hout, hr1, hr2]
  rw [hL, hm]
  refine ⟨fun U => ?_, So, ?_⟩
  · have h1 := hdef U
    have h2 := Submodule.finrank_le U
    rw [Module.finrank_fin_fun] at h2
    unfold bnum
    rw [Module.finrank_fin_fun]
    omega
  · unfold bnum
    rw [Module.finrank_fin_fun]
    omega

end MinB

/-! ### The canonical subspace -/

section Canon

variable {p : ℕ} [Fact p.Prime]

local notation "M[" n "] " A => decMat (decFp p) n n A
local notation "V[" n "] " v => decVec (decFp p) n v

/-- **`𝓛 ∘ Q` is spanned by the products `B Q`.** -/
theorem compS_matS (n : ℕ) (Ms : List FMat) (Q : FMat) :
    compS (matS (decSet p n Ms)) (Matrix.toLin' (M[n] Q)) =
      matS (decSet p n (Ms.map fun B => matMulP p n B Q)) := by
  rw [compS, matS, matS, Submodule.map_span]
  congr 1
  ext A
  simp only [Set.mem_image, decSet, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, ?_⟩
    rw [GroupIso.Deg2.Alg2.FpA.decMat_matMulP, Matrix.toLin'_mul]
    rfl
  · rintro ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, ?_⟩
    rw [GroupIso.Deg2.Alg2.FpA.decMat_matMulP, Matrix.toLin'_mul]
    rfl

omit [Fact p.Prime] in
theorem decMat_colsM_col (n : ℕ) (vs : List FVec) (j : Fin n) :
    (M[n] (colsM n vs)).col j = V[n] (vs.getD j []) := by
  funext i
  simp only [Matrix.col_apply, decMat, colsM, decVec]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2]
  rfl

/-- **The range of `Q`** is spanned by the listed vectors, when there are at most `n` of them. -/
theorem range_colsM (n : ℕ) (vs : List FVec) (hl : vs.length ≤ n) :
    LinearMap.range (Matrix.toLin' (M[n] (colsM n vs))) = spanVecs (decFp p) n vs := by
  rw [Matrix.toLin'_apply', Matrix.range_mulVecLin, spanVecs]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [decMat_colsM_col]
    by_cases hj : (j : ℕ) < vs.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact Submodule.subset_span ⟨_, List.getElem_mem hj, rfl⟩
    · rw [List.getD_eq_default _ _ (by omega)]
      have : (V[n] ([] : FVec)) = 0 := by funext i; simp [decVec, decFp]
      rw [this]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    refine Submodule.subset_span ⟨⟨j, by omega⟩, ?_⟩
    rw [decMat_colsM_col]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

theorem mem_spanVecs_kerB (n : ℕ) (a : FVec) (x : Fin n → ZMod p) :
    x ∈ spanVecs (decFp p) n (kerB p n a) ↔ (V[n] a) ⬝ᵥ x = 0 := by
  rw [kerB, FpLA.kernel_span, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have e : ∀ i : Fin 1, (decMat (decFp p) 1 n [a] *ᵥ x) i = (V[n] a) ⬝ᵥ x := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rfl
  constructor
  · intro h
    rw [← e 0, h]; rfl
  · intro h
    funext i
    rw [e i, h]; rfl

theorem length_kerB (n : ℕ) (a : FVec) : (kerB p n a).length ≤ n := by
  have := (FpLA.kernel_linearIndependent (p := p) 1 n [a]).fintype_card_le_finrank
  simpa [kerB] using this

theorem finrank_spanVecs_kerB (n : ℕ) (a : FVec) :
    finrank (ZMod p) (spanVecs (decFp p) n (kerB p n a)) = (kerB p n a).length := by
  have h := FpLA.kernel_linearIndependent (p := p) 1 n [a]
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    ← FpLA.setOf_mem_eq_range (FpLA.kernel p 1 n [a]) (decVec (decFp p) n), Fintype.card_fin] at h
  exact h.symm

/-- **The test of a functional** (`minVal_comp_iff`): `a` passes exactly when the canonical
subspace lies in `ker a`. -/
theorem passB_iff {iqs : MatSpaceInst → List FVec} (hiqs : ∀ I : MatSpaceInst, I.Valid → I.Spec (iqs I))
    (n budget : ℕ) (Ms : List FMat) {U₀ : Submodule (ZMod p) (Fin n → ZMod p)}
    (hU₀ : IsSmallestMin (matS (decSet p n Ms)) U₀) (a : FVec) :
    passB iqs p n budget Ms (mbn iqs p n budget Ms) a = true ↔
      ∀ u ∈ U₀, (V[n] a) ⬝ᵥ u = 0 := by
  set Q := colsM n (kerB p n a) with hQ
  have hrange : LinearMap.range (Matrix.toLin' (M[n] Q)) = spanVecs (decFp p) n (kerB p n a) :=
    range_colsM n _ (length_kerB n a)
  have hm := mbn_spec (p := p) hiqs n budget Ms
  have hm' := mbn_spec (p := p) hiqs n budget (Ms.map fun B => matMulP p n B Q)
  rw [← compS_matS] at hm'
  have key := minVal_comp_iff (Matrix.toLin' (M[n] Q)) hU₀ hm hm'
  rw [hrange, finrank_spanVecs_kerB, Module.finrank_fin_fun] at key
  rw [passB, beq_iff_eq, ← hQ, key]
  constructor
  · intro h u hu
    exact (mem_spanVecs_kerB n a u).1 (h hu)
  · intro h u hu
    exact (mem_spanVecs_kerB n a u).2 (h u hu)

theorem mulVec_rows (n : ℕ) (vs : List FVec) (x : Fin n → ZMod p) (i : Fin vs.length) :
    (decMat (decFp p) vs.length n vs *ᵥ x) i = (V[n] vs[i]) ⬝ᵥ x := by
  simp only [Matrix.mulVec, decMat, decVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem _ _ i.2]
  rfl

/-- **The algorithm computes the canonical subspace** (`tensor:g7-canonical-boundary`, `tensor:common-zero-block-chosen-invariantly`): for listed `n × n` matrices spanning `𝓛` and `p^n ≤ budget`, the output of `canon`
spans the smallest minimizer of `b_𝓛`. -/
theorem canon_spec {iqs : MatSpaceInst → List FVec} (hiqs : ∀ I : MatSpaceInst, I.Valid → I.Spec (iqs I))
    (n budget : ℕ) (Ms : List FMat) (hb : p ^ n ≤ budget) :
    IsSmallestMin (matS (decSet p n Ms)) (spanVecs (decFp p) n (canon iqs p n budget Ms)) := by
  obtain ⟨U₀, hU₀⟩ := GroupIso.ThreeTensor.exists_isSmallestMin (matS (decSet p n Ms))
  suffices h : spanVecs (decFp p) n (canon iqs p n budget Ms) = U₀ by rw [h]; exact hU₀
  ext x
  rw [canon, FpLA.kernel_span, LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_iff_dot U₀ x]
  constructor
  · intro h a ha
    obtain ⟨w, hw, rfl⟩ := allVecs_complete hb a
    have hg : w ∈ goodV iqs p n budget Ms :=
      List.mem_filter.2 ⟨hw, (passB_iff hiqs n budget Ms hU₀ w).2 ha⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have := congrFun h ⟨i, hi⟩
    rwa [mulVec_rows] at this
  · intro h
    funext i
    have hg := (List.mem_filter.1 (List.getElem_mem i.2)).2
    rw [mulVec_rows]
    exact h _ ((passB_iff hiqs n budget Ms hU₀ _).1 hg)

end Canon

end GroupIso.W12T
