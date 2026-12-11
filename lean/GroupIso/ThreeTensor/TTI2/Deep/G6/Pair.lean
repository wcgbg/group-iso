import GroupIso.ThreeTensor.TTI2.Deep.G6.Joint

/-!
# Step G6: the invariant pairings are preserved by `H`

The invariant pairings `B_i = (V_j ⊗ V_l)^D` of the construction of
`tensor:affine-normalization` (`tensor:pairing-map-its-parameters`, `W9Deep.bSp`) and the assertion of `tensor:pairing-map-its-parameters`: "Since `D` is normal in `G` and `H` acts through `G` on the `V_i`, every `B_i` is
preserved by `H`."

* `decMat_kronJ`: the listed Kronecker product of the blocks of a joint matrix decodes to the
  Kronecker product of the decoded blocks;
* `mem_bSp_iff`: the listed basis of `B_i` spans the vectors fixed by the Kronecker products of
  the blocks of all listed lifts of generators of `D`;
* `bSp_inv`: on the calls with irreducible arguments and for `C ≥ W9Deep.lcC1`, the span of the
  listed basis of `B_i` is preserved by `ρ_j(h) ⊗ ρ_l(h)` for every `h ∈ H`. The proof uses that
  `D` is normal in `G` (`thm:large-component`(3)) and that `O_p(H)` acts trivially on the
  irreducible arguments (`W10Deep.opc_blocks`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W10Deep

open Matrix
open GroupIso.MatrixGroup (matGroup matLin GLin Vec opc liftGroup)
open GroupIso.GroupIsoSec.CohomAlg (mv mv_fin mv_blockSum mv_kron)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.Deg2.Alg2.FpA (tensorMatP elt md decFp_singleton getD_map_range cast_md)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep

/-! ### The listed Kronecker products -/

/-- The matrix of a tensor product of two plain factors does not read the listed inverses. -/
theorem tensorMatP_pair_ais (p D : ℕ) (dims : List ℕ) (as ais ais' : List FMat) (j l : ℕ) :
    tensorMatP p D dims as ais (pairShape j l) = tensorMatP p D dims as ais' (pairShape j l) := by
  simp [tensorMatP, GroupIso.Deg2.Alg2.FpA.shapeEntry, GroupIso.Deg2.Alg2.FpA.shapeStep,
    GroupIso.Deg2.Alg2.FpA.compEntry, GroupIso.Deg2.Alg2.FpA.compStep,
    GroupIso.Deg2.Alg2.FpA.facEntry, pairShape]

section Kron

variable {I : QTMTInst} [Fact I.field.p.Prime]

omit [Fact I.field.p.Prime] in
theorem blks_getD (M : FMat) {k : ℕ} (hk : k < 3) : (blks I M).getD k [] = blkJ I k M := by
  interval_cases k <;> rfl

/-- **The listed Kronecker product of two blocks decodes to the Kronecker product** of the
decoded blocks (coordinates `a_j d_l + a_l`). -/
theorem decMat_kronJ {M : FMat}
    {N : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hM : decMat (decFp I.field.p) (jDim I) (jDim I) M = jMatZ I N) {j l : ℕ} (hj : j < 3)
    (hl : l < 3) :
    decMat (decFp I.field.p) (I.d j * I.d l) (I.d j * I.d l) (kronJ I j l M) =
      GroupIso.kron (N j) (N l) := by
  let M' : (k : ℕ) → Matrix (Fin (I.dims.getD k 0)) (Fin (I.dims.getD k 0)) (ZMod I.field.p) :=
    fun k => decMat (decFp I.field.p) _ _ ((blks I M).getD k [])
  let ais : List FMat := (List.range I.dims.length).map fun k =>
    GroupIso.Deg2.W3R4.matOfZ (M' k)⁻¹
  have hfac : GroupIso.Deg2.Alg2.FpA.FacOK I.field.p I.dims (blks I M) ais M' := by
    intro k
    by_cases hk : k < I.dims.length
    · refine ⟨rfl, ?_⟩
      show decMat (decFp I.field.p) (I.dims.getD k 0) (I.dims.getD k 0) (ais.getD k []) =
        (M' k)⁻¹
      rw [getD_map_range _ _ hk, GroupIso.Deg2.W3R4.decMat_matOfZ]
    · have h0 : I.dims.getD k 0 = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
      exact ⟨rfl, GroupIso.Deg2.Alg2.matrix_subsingleton' h0 _ _⟩
  have hM' : ∀ k < 3, M' k = N k := fun k hk => by
    show decMat _ _ _ _ = _
    rw [blks_getD M hk]; exact decMat_blkJ hM hk
  let c : Component := [⟨j, false, 0⟩, ⟨l, false, 0⟩]
  have key := GroupIso.Deg2.Alg2.FpA.decMat_tensorMatP hfac [c]
  have hD : I.d j * I.d l = shapeDim (fun k => I.dims.getD k 0) [c] := by
    simp [c, shapeDim, compDim, QTMTInst.d]
  have e : kronJ I j l M = tensorMatP I.field.p (shapeDim (fun k => I.dims.getD k 0) [c])
      I.dims (blks I M) ais (GroupIso.Deg2.Alg2.FpA.shapeT [c]) := by
    unfold kronJ
    rw [tensorMatP_pair_ais _ _ _ _ [] ais]
    exact congrArg (fun D => tensorMatP I.field.p D I.dims (blks I M) ais (pairShape j l)) hD
  have key' : decMat (decFp I.field.p) (shapeDim (fun k => I.dims.getD k 0) [c])
      (shapeDim (fun k => I.dims.getD k 0) [c]) (kronJ I j l M) =
      shapeMat I.field.p (fun k => I.dims.getD k 0) M' [c] := by
    rw [e]; exact key
  rw [decMat_congr_dim _ hD, key']
  ext a b
  rw [← mv_fin (reindex _ _ _) a b, ← mv_fin (GroupIso.kron _ _) a b,
    GroupIso.W6R4.mv_reindex_finCongr]
  show mv (blockSum (compMat I.field.p (fun k => I.dims.getD k 0) M' c)
    (1 : Matrix (Fin 0) (Fin 0) (ZMod I.field.p))) a b = _
  have ha : (a : ℕ) < compDim (fun k => I.dims.getD k 0) c := by
    have := a.2; simp only [c, compDim, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Nat.mul_one]; exact this
  have hb : (b : ℕ) < compDim (fun k => I.dims.getD k 0) c := by
    have := b.2; simp only [c, compDim, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Nat.mul_one]; exact this
  rw [mv_blockSum, ite_eq_left ha, ite_eq_left hb]
  show mv (GroupIso.kron (factorMat I.field.p (fun k => I.dims.getD k 0) M' ⟨j, false, 0⟩)
    (GroupIso.kron (factorMat I.field.p (fun k => I.dims.getD k 0) M' ⟨l, false, 0⟩)
      (1 : Matrix (Fin 1) (Fin 1) (ZMod I.field.p)))) a b = _
  rw [mv_kron, mv_kron_one, mv_kron, GroupIso.Deg2.Alg2.FpA.mv_factorMat_nondual,
    GroupIso.Deg2.Alg2.FpA.mv_factorMat_nondual, hM' j hj, hM' l hl]
  simp only [Nat.mul_one]
  rfl

end Kron

/-! ### The invariant pairings -/

/-- A listed matrix kills a vector exactly when every listed row does. -/
theorem mulVec_decMat_eq_zero_iff {p m : ℕ} (L : FMat) (x : Fin m → ZMod p) :
    decMat (decFp p) L.length m L *ᵥ x = 0 ↔
      ∀ r ∈ L, ∑ c : Fin m, decFp p (r.getD c []) * x c = 0 := by
  constructor
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
    have := congrFun h ⟨i, hi⟩
    simp only [mulVec, dotProduct, decMat, Pi.zero_apply] at this
    rwa [List.getD_eq_getElem _ _ hi] at this
  · intro h
    funext i
    simp only [mulVec, dotProduct, decMat, Pi.zero_apply]
    rw [List.getD_eq_getElem _ _ i.2]
    exact h _ (List.getElem_mem _)

section Pair

variable {p : ℕ} [Fact p.Prime]

/-- The row `i` of `K - 1` (`W9Deep.subId`) against a vector. -/
theorem subId_row_dot (n : ℕ) (K : FMat) {i : ℕ} (hi : i < n) (x : Fin n → ZMod p) :
    ∑ c : Fin n, decFp p (((subId p n K).getD i []).getD c []) * x c =
      (decMat (decFp p) n n K *ᵥ x) ⟨i, hi⟩ - x ⟨i, hi⟩ := by
  have e : ∀ c : Fin n, decFp p (((subId p n K).getD i []).getD c []) =
      decMat (decFp p) n n K ⟨i, hi⟩ c - if (⟨i, hi⟩ : Fin n) = c then 1 else 0 := by
    intro c
    unfold subId
    rw [getD_map_range _ _ hi, getD_map_range _ _ c.2, decFp_singleton, cast_md]
    have h1 : (if i == (c : ℕ) then 1 else 0) ≤ p := by
      have := (Fact.out : p.Prime).one_lt; split_ifs <;> omega
    rw [Nat.cast_add, Nat.cast_sub h1, ZMod.natCast_self, zero_sub, ← sub_eq_add_neg]
    congr 1
    by_cases hic : i = c
    · have : (⟨i, hi⟩ : Fin n) = c := Fin.ext hic
      simp [hic]
    · have : (⟨i, hi⟩ : Fin n) ≠ c := fun h => hic (congrArg Fin.val h)
      simp [hic, this]
  simp only [e, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mulVec, dotProduct]

/-- **The listed basis of `B = (V_j ⊗ V_l)^D`** spans the vectors fixed by the listed Kronecker
products of the blocks of all listed lifts of generators of `D` (`tensor:pairing-map-its-parameters`). -/
theorem mem_bSp_iff {C : ℕ} {I : QTMTInst} (hp : I.field.p = p) (j l : ℕ)
    (η : Fin (I.d j * I.d l) → ZMod p) :
    η ∈ spanVecs (decFp p) (I.d j * I.d l) (bSp C I j l) ↔
      ∀ M ∈ dG C I, decMat (decFp p) (I.d j * I.d l) (I.d j * I.d l) (kronJ I j l M) *ᵥ η = η := by
  unfold bSp
  rw [hp, FpLA.kernel_span, LinearMap.mem_ker, mulVecLin_apply, mulVec_decMat_eq_zero_iff]
  constructor
  · intro h M hM
    funext i
    have hrow : ((subId p (I.d j * I.d l) (kronJ I j l M)).getD i []) ∈ bRows C I j l := by
      unfold bRows
      rw [hp]
      refine List.mem_flatMap.2 ⟨M, hM, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [subId])]
      exact List.getElem_mem _
    have := h _ hrow
    rw [subId_row_dot _ _ i.2] at this
    exact sub_eq_zero.1 this
  · intro h r hr
    unfold bRows at hr
    rw [hp] at hr
    obtain ⟨M, hM, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
    have hi' : i < I.d j * I.d l := by simpa [subId] using hi
    have e := subId_row_dot (p := p) _ (kronJ I j l M) hi' η
    rw [List.getD_eq_getElem _ _ hi] at e
    rw [e, h M hM, sub_self]

end Pair

/-! ### `H` preserves the invariant pairings -/

section Inv

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact f.1.field.p.Prime]
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
  (hρ : f.1.RepOK (decFp f.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg f k)
include hf hC hρ hirr

/-- **`H` preserves the invariant pairings** (`tensor:pairing-map-its-parameters`): on a call with irreducible
arguments, for `C ≥ W9Deep.lcC1`, the span of the listed basis of `B = (V_j ⊗ V_l)^D` is
preserved by `ρ_j(h) ⊗ ρ_l(h)` for every `h ∈ H`. -/
theorem bSp_inv {j l : ℕ} (hj : j < 3) (hl : l < 3) (x : f.1.H)
    {η : Fin (f.1.d j * f.1.d l) → ZMod f.1.field.p}
    (hη : η ∈ spanVecs (decFp f.1.field.p) (f.1.d j * f.1.d l) (bSp C f.1 j l)) :
    GroupIso.kron (ρ j x) (ρ l x) *ᵥ η ∈
      spanVecs (decFp f.1.field.p) (f.1.d j * f.1.d l) (bSp C f.1 j l) := by
  have hv := hf.ok.1.2.2
  have h3 := dims3 hf
  set Kz : f.1.H → Matrix (Fin (f.1.d j * f.1.d l)) (Fin (f.1.d j * f.1.d l))
    (ZMod f.1.field.p) := fun z => GroupIso.kron (ρ j z) (ρ l z) with hKz
  have hKmul : ∀ a b, Kz (a * b) = Kz a * Kz b := fun a b => by
    simp only [hKz, map_mul, GroupIso.kron_mul]
  have hKone : Kz 1 = 1 := by simp only [hKz, map_one, GroupIso.kron_one]
  have hKinv : ∀ a, Kz a⁻¹ * Kz a = 1 := fun a => by rw [← hKmul, inv_mul_cancel, hKone]
  have hKinv' : ∀ a, Kz a * Kz a⁻¹ = 1 := fun a => by rw [← hKmul, mul_inv_cancel, hKone]
  -- the stabilizer of `η`
  let T : Subgroup f.1.H :=
    { carrier := {z | Kz z *ᵥ η = η}
      one_mem' := by show Kz 1 *ᵥ η = η; rw [hKone, one_mulVec]
      mul_mem' := fun {a b} ha hb => by
        show Kz (a * b) *ᵥ η = η
        rw [hKmul, ← mulVec_mulVec, show Kz b *ᵥ η = η from hb, show Kz a *ᵥ η = η from ha]
      inv_mem' := fun {a} ha => by
        show Kz a⁻¹ *ᵥ η = η
        conv_lhs => rw [← show Kz a *ᵥ η = η from ha]
        rw [mulVec_mulVec, hKinv, one_mulVec] }
  have hT : ∀ z, z ∈ T ↔ Kz z *ᵥ η = η := fun z => Iff.rfl
  -- the lifts of generators of `D` fix `η`
  have hgen : ∀ M ∈ dG C f.1, ∃ y : f.1.H, rhoJ ρ y ∈ matGroup f.1.field.p (jDim f.1) (dG C f.1) ∧
      decMat (decFp f.1.field.p) (f.1.d j * f.1.d l) (f.1.d j * f.1.d l) (kronJ f.1 j l M) =
        Kz y := by
    intro M hM
    obtain ⟨y, hyM, -⟩ := lift_blocks hf hC hρ hM
    refine ⟨y, Subgroup.subset_closure ⟨M, hM, ?_⟩, decMat_kronJ hyM hj hl⟩
    rw [rhoJ_apply, matLin, hyM]
  have hS : liftGroup (GJ f.1) (dG C f.1) ≤ T.map (rhoJ ρ) := by
    refine sup_le ((Subgroup.closure_le _).2 ?_) ?_
    · rintro g ⟨M, hM, hgM⟩
      obtain ⟨y, hyM, -⟩ := lift_blocks hf hC hρ hM
      refine ⟨y, ?_, Units.ext ?_⟩
      · show Kz y *ᵥ η = η
        have e1 := (mem_bSp_iff rfl j l η).1 hη M hM
        have e2 : decMat (decFp f.1.field.p) (f.1.d j * f.1.d l) (f.1.d j * f.1.d l)
            (kronJ f.1 j l M) = Kz y := decMat_kronJ hyM hj hl
        rw [← e2]; exact e1
      · rw [rhoJ_apply, hgM, matLin, hyM]
    · intro g hg
      have hgH : g ∈ GJ f.1 := by
        obtain ⟨q, -, rfl⟩ := hg; exact q.2
      obtain ⟨z, rfl⟩ := (mem_jInst_iff hρ hv.reps_len hv.perms h3 g).1 hgH
      refine ⟨z, ?_, rfl⟩
      have e1 := opc_blocks hρ hv.reps_len hv.perms h3 hj (hirr j hj ρ hρ) hg
      have e2 := opc_blocks hρ hv.reps_len hv.perms h3 hl (hirr l hl ρ hρ) hg
      show GroupIso.kron (ρ j z) (ρ l z) *ᵥ η = η
      rw [e1, e2, GroupIso.kron_one, one_mulVec]
  have hlift : ∀ w : f.1.H, rhoJ ρ w ∈ liftGroup (GJ f.1) (dG C f.1) → Kz w *ᵥ η = η := by
    intro w hw
    obtain ⟨z, hz, e⟩ := hS hw
    have e1 := rhoJ_blocks ρ e hj
    have e2 := rhoJ_blocks ρ e hl
    have : Kz w = Kz z := by simp only [hKz, e1, e2]
    rw [this]; exact hz
  rw [mem_bSp_iff rfl j l]
  intro M hM
  obtain ⟨y, hyD, hyM⟩ := hgen M hM
  rw [hyM]
  -- `x⁻¹ y x` lies in `D`
  have hxG := rhoJ_mem hρ hv.reps_len hv.perms h3 x⁻¹
  have hn := dG_normal hf hC _ hxG _ (Subgroup.mem_sup_left hyD)
  rw [← map_inv, inv_inv, ← map_mul, ← map_mul] at hn
  have hfix := hlift _ hn
  rw [hKmul, hKmul] at hfix
  calc Kz y *ᵥ (Kz x *ᵥ η) = Kz x *ᵥ ((Kz x⁻¹ * Kz y * Kz x) *ᵥ η) := by
        simp only [mulVec_mulVec, ← Matrix.mul_assoc, hKinv', Matrix.one_mul]
    _ = Kz x *ᵥ η := by rw [hfix]

end Inv

end GroupIso.W10Deep
