import GroupIso.ThreeTensor.TTI2.Deep.G6.Defs
import GroupIso.Deg2.W6R4.BlockMV
import GroupIso.Deg2.W6R4.Struct

/-!
# Step G6: the joint action of `H` and the lifts of generators of `D`

Supporting lemmas for Step G6 of Algorithm `tensor:algorithm` (`tensor:G6`) and for the
construction of `tensor:affine-normalization`: the matrix group of the
joint action of `H` on `V_0 ⊕ V_1 ⊕ V_2` (`W9Deep.jInst`) is the image of `H`, and the lifts of
generators of the selected classical product `D` listed by `thm:large-component`(3)
(`W9Deep.dG`) are joint matrices of elements of `H`, whose diagonal blocks are the matrices of
these elements on the three arguments (`tensor:pairing-map-its-parameters`). Since the arguments of a call
reaching Step G6 are irreducible, `O_p(H)` acts trivially on them (`tensor:pairing-map-its-parameters`).

* `jMatZ I N`: the block-diagonal matrix of the factor matrices `N 0, N 1, N 2`; `rhoJ ρ`: the
  joint action `H → GL(V_0 ⊕ V_1 ⊕ V_2)`;
* `decMat_jMat`, `decMat_blkJ`: the listed joint matrices and their diagonal blocks decode to
  `jMatZ` and to the blocks;
* `mem_jInst_iff`: the joint matrix group is the image of `H`; `rhoJ_blocks`: the joint action
  determines the actions on the three arguments;
* `jInst_valid`, `lcAlg_spec`: on the calls, the joint matrix group is a valid input of
  `thm:large-component`, so `W9Deep.lcAlg C` meets its specification for `C ≥ W9Deep.lcC1`;
* `lift_blocks`: every listed lift of a generator of `D` is the joint matrix of an element of
  `H`, and its blocks are the matrices of that element;
* `opc_blocks`: on irreducible arguments, the elements of `H` acting jointly in `O_p` act
  trivially on the three arguments.

Not a numbered environment; all proved.
-/

namespace GroupIso.W10Deep

open Matrix
open GroupIso.MatrixGroup (MatGrpInst LargeCompInst LargeCompSpec matGroup matLin MatOK GLin Vec
  opc liftGroup LiftsOK exists_fixed_mod)
open GroupIso.GroupIsoSec.CohomAlg (mv mv_fin mv_blockSum mv_kron)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.Deg2.Alg2.FpA (elt decFp_singleton getD_map_range)
open GroupIso.Deg2.R4b (sumShape sumShapeT shapeT_sumShape)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.TTI2 (sum3_le_sum)
open GroupIso.W9Deep

/-! ### The block-diagonal matrix of three factor matrices -/

section Mats

variable {K : Type*} [CommRing K]

theorem shapeDim_sum3 (d : ℕ → ℕ) : shapeDim d (sumShape 3) = d 0 + d 1 + d 2 := by
  simp [shapeDim, sumShape, compDim, List.range_succ, Nat.add_assoc]

theorem jSz (I : QTMTInst) : jDim I = shapeDim I.d (sumShape 3) := (shapeDim_sum3 I.d).symm

/-- **The block-diagonal matrix** of the factor matrices `N 0, N 1, N 2` on `V_0 ⊕ V_1 ⊕ V_2`. -/
noncomputable def jMatZ (I : QTMTInst) (N : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) K) :
    Matrix (Fin (jDim I)) (Fin (jDim I)) K :=
  reindex (finCongr (jSz I).symm) (finCongr (jSz I).symm) (shapeMat I.field.p I.d N (sumShape 3))

theorem mv_jMatZ (I : QTMTInst) (N : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) K) (r c : ℕ) :
    mv (jMatZ I N) r c = mv (shapeMat I.field.p I.d N (sumShape 3)) r c :=
  GroupIso.W6R4.mv_reindex_finCongr _ _ r c

theorem mv_kron_one (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (i j : ℕ) :
    mv (GroupIso.kron A (1 : Matrix (Fin 1) (Fin 1) K)) i j = mv A i j := by
  rw [mv_kron, Nat.div_one, Nat.div_one, Nat.mod_one, Nat.mod_one,
    GroupIso.GroupIsoSec.CohomAlg.mv_one_one]
  simp

theorem mv_compMat_single (p : ℕ) (d : ℕ → ℕ) (N : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (i a b : ℕ) : mv (compMat p d N [⟨i, false, 0⟩]) a b = mv (N i) a b := by
  show mv (GroupIso.kron (factorMat p d N ⟨i, false, 0⟩) (1 : Matrix (Fin 1) (Fin 1) K)) a b = _
  rw [mv_kron_one]
  simp [factorMat, mv]

theorem offJ_add_le (I : QTMTInst) {k : ℕ} (hk : k < 3) : offJ I k + I.d k ≤ jDim I := by
  interval_cases k <;> simp [offJ, jDim]; omega

/-- **The diagonal blocks of `jMatZ`.** -/
theorem mv_jMatZ_blk (I : QTMTInst) (N : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) K) {k : ℕ}
    (hk : k < 3) {a b : ℕ} (ha : a < I.d k) (hb : b < I.d k) :
    mv (jMatZ I N) (offJ I k + a) (offJ I k + b) = mv (N k) a b := by
  rw [mv_jMatZ]
  have e : sumShape 3 = [[⟨0, false, 0⟩], [⟨1, false, 0⟩], [⟨2, false, 0⟩]] := rfl
  rw [e]
  show mv (blockSum (compMat I.field.p I.d N [⟨0, false, 0⟩])
    (blockSum (compMat I.field.p I.d N [⟨1, false, 0⟩])
      (blockSum (compMat I.field.p I.d N [⟨2, false, 0⟩]) (1 : Matrix (Fin 0) (Fin 0) K)))) _ _ = _
  have c : ∀ i, compDim I.d [⟨i, false, 0⟩] = I.d i := fun i => by simp [compDim]
  interval_cases k
  · simp only [offJ, List.getD_cons_zero, zero_add] at ha hb ⊢
    rw [mv_blockSum, ite_eq_left (by rw [c]; exact ha), ite_eq_left (by rw [c]; exact hb), mv_compMat_single]
  · simp only [offJ, List.getD_cons_succ, List.getD_cons_zero] at ha hb ⊢
    rw [mv_blockSum, ite_eq_right (by rw [c]; omega), ite_eq_right (by rw [c]; omega), mv_blockSum,
      show I.d 0 + a - compDim I.d [⟨0, false, 0⟩] = a by rw [c]; omega,
      show I.d 0 + b - compDim I.d [⟨0, false, 0⟩] = b by rw [c]; omega,
      ite_eq_left (by rw [c]; exact ha), ite_eq_left (by rw [c]; exact hb), mv_compMat_single]
  · simp only [offJ, List.getD_cons_succ, List.getD_cons_zero] at ha hb ⊢
    rw [mv_blockSum, ite_eq_right (by rw [c]; omega), ite_eq_right (by rw [c]; omega), mv_blockSum,
      ite_eq_right (by rw [c, c]; omega), ite_eq_right (by rw [c, c]; omega), mv_blockSum,
      show I.d 0 + I.d 1 + a - compDim I.d [⟨0, false, 0⟩] - compDim I.d [⟨1, false, 0⟩] = a by
        rw [c, c]; omega,
      show I.d 0 + I.d 1 + b - compDim I.d [⟨0, false, 0⟩] - compDim I.d [⟨1, false, 0⟩] = b by
        rw [c, c]; omega,
      ite_eq_left (by rw [c]; exact ha), ite_eq_left (by rw [c]; exact hb), mv_compMat_single]

end Mats

/-! ### Decoding -/

section Decode

variable {I : QTMTInst} [hpI : Fact I.field.p.Prime]

theorem shapeMat_sum3_congr {d : ℕ → ℕ} {p : ℕ} {K : Type*} [CommRing K]
    {M N : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K} (h : ∀ i < 3, M i = N i) :
    shapeMat p d M (sumShape 3) = shapeMat p d N (sumShape 3) := by
  have e : sumShape 3 = [[⟨0, false, 0⟩], [⟨1, false, 0⟩], [⟨2, false, 0⟩]] := rfl
  have hf : ∀ i < 3, factorMat p d M ⟨i, false, 0⟩ = factorMat p d N ⟨i, false, 0⟩ :=
    fun i hi => by unfold factorMat; rw [h i hi]
  rw [e]
  show blockSum (GroupIso.kron (factorMat p d M ⟨0, false, 0⟩) 1)
      (blockSum (GroupIso.kron (factorMat p d M ⟨1, false, 0⟩) 1)
        (blockSum (GroupIso.kron (factorMat p d M ⟨2, false, 0⟩) 1) 1)) =
    blockSum (GroupIso.kron (factorMat p d N ⟨0, false, 0⟩) 1)
      (blockSum (GroupIso.kron (factorMat p d N ⟨1, false, 0⟩) 1)
        (blockSum (GroupIso.kron (factorMat p d N ⟨2, false, 0⟩) 1) 1))
  rw [hf 0 (by norm_num), hf 1 (by norm_num), hf 2 (by norm_num)]

theorem decMat_congr_dim {K : Type*} [Zero K] (dec : FElt → K) {n n' : ℕ} (h : n = n')
    (A : FMat) : decMat dec n n A = reindex (finCongr h.symm) (finCongr h.symm) (decMat dec n' n' A) := by
  subst h; rfl

/-- **The listed joint matrix decodes to the block-diagonal matrix** of the decoded blocks. -/
theorem decMat_jMat (r : List FMat)
    (N : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (hN : ∀ i < 3, decMat (decFp I.field.p) (I.d i) (I.d i) (r.getD i []) = N i) :
    decMat (decFp I.field.p) (jDim I) (jDim I) (jMat I r) = jMatZ I N := by
  let M' : (k : ℕ) → Matrix (Fin (I.dims.getD k 0)) (Fin (I.dims.getD k 0)) (ZMod I.field.p) :=
    fun k => decMat (decFp I.field.p) _ _ (r.getD k [])
  let ais : List FMat := (List.range I.dims.length).map fun k =>
    GroupIso.Deg2.W3R4.matOfZ (M' k)⁻¹
  have hfac : GroupIso.Deg2.Alg2.FpA.FacOK I.field.p I.dims r ais M' := by
    intro k
    by_cases hk : k < I.dims.length
    · refine ⟨rfl, ?_⟩
      show decMat (decFp I.field.p) (I.dims.getD k 0) (I.dims.getD k 0) (ais.getD k []) =
        (M' k)⁻¹
      rw [getD_map_range _ _ hk, GroupIso.Deg2.W3R4.decMat_matOfZ]
    · have h0 : I.dims.getD k 0 = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
      exact ⟨rfl, GroupIso.Deg2.Alg2.matrix_subsingleton' h0 _ _⟩
  have key := GroupIso.Deg2.Alg2.FpA.decMat_tensorMatP hfac (sumShape 3)
  have e : jMat I r = GroupIso.Deg2.Alg2.FpA.tensorMatP I.field.p
      (shapeDim (fun k => I.dims.getD k 0) (sumShape 3)) I.dims r ais
      (GroupIso.Deg2.Alg2.FpA.shapeT (sumShape 3)) := by
    rw [shapeT_sumShape, ← GroupIso.Deg2.W3R4.tensorMatP_sumShapeT _ _ _ _ [] ais]
    exact congrArg (fun D => GroupIso.Deg2.Alg2.FpA.tensorMatP I.field.p D I.dims r [] jShape)
      (jSz I)
  have hc : shapeMat I.field.p (fun k => I.dims.getD k 0) M' (sumShape 3) =
      shapeMat I.field.p I.d N (sumShape 3) := shapeMat_sum3_congr fun i hi => hN i hi
  have key' : decMat (decFp I.field.p) (shapeDim I.d (sumShape 3)) (shapeDim I.d (sumShape 3))
      (jMat I r) = shapeMat I.field.p I.d N (sumShape 3) := by
    rw [e]; exact key.trans hc
  rw [decMat_congr_dim _ (jSz I), key']
  rfl

/-- **The diagonal blocks of a joint matrix**: if `M` decodes to `jMatZ I N`, its block on the
argument `k` decodes to `N k`. -/
theorem decMat_blkJ {M : FMat} {N : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hM : decMat (decFp I.field.p) (jDim I) (jDim I) M = jMatZ I N) {k : ℕ} (hk : k < 3) :
    decMat (decFp I.field.p) (I.d k) (I.d k) (blkJ I k M) = N k := by
  ext a b
  have hle := offJ_add_le I hk
  simp only [decMat, blkJ, blkG]
  rw [getD_map_range _ _ a.2, getD_map_range _ _ b.2, decFp_singleton]
  have h1 := mv_jMatZ_blk I N hk a.2 b.2
  rw [mv_fin] at h1
  rw [← h1, ← hM]
  simp only [mv, decMat]
  rw [dite_eq_left ⟨by omega, by omega⟩]
  rfl

end Decode

/-! ### The joint action -/

section Action

variable {I : QTMTInst} [hpI : Fact I.field.p.Prime]
  (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))

/-- The joint action of `H` on `V_0 ⊕ V_1 ⊕ V_2`, as matrices. -/
noncomputable def jHom : I.H →* Matrix (Fin (jDim I)) (Fin (jDim I)) (ZMod I.field.p) where
  toFun h := jMatZ I fun i => ρ i h
  map_one' := by
    simp only [map_one, jMatZ, shapeMat_one, reindex_apply, submatrix_one_equiv]
  map_mul' g h := by
    simp only [map_mul, jMatZ, shapeMat_mul, reindex_apply, submatrix_mul_equiv]

/-- The joint matrix group `(jInst I).H`, with the field and dimension of the call. -/
noncomputable def GJ (I : QTMTInst) : Subgroup (GLin (ZMod I.field.p) (Vec I.field.p (jDim I))) :=
  matGroup I.field.p (jDim I) (jGens I)

theorem GJ_eq (I : QTMTInst) : GJ I = (jInst I).H := rfl

theorem jHom_apply (h : I.H) : jHom ρ h = jMatZ I fun i => ρ i h := rfl

/-- **The joint action** `H → GL(V_0 ⊕ V_1 ⊕ V_2)`. -/
noncomputable def rhoJ : I.H →* GLin (ZMod I.field.p) (Vec I.field.p (jDim I)) :=
  (Units.map (Matrix.toLinAlgEquiv' : Matrix (Fin (jDim I)) (Fin (jDim I)) (ZMod I.field.p) ≃ₐ[_]
    _).toMonoidHom).comp (jHom ρ).toHomUnits

theorem rhoJ_apply (h : I.H) :
    ((rhoJ ρ h : GLin (ZMod I.field.p) (Vec I.field.p (jDim I))) :
      Vec I.field.p (jDim I) →ₗ[ZMod I.field.p] Vec I.field.p (jDim I)) =
      Matrix.toLin' (jMatZ I fun i => ρ i h) := by
  ext v
  simp [rhoJ, jHom, Matrix.toLinAlgEquiv'_apply, Matrix.toLin'_apply]

/-- **The joint action determines the actions on the three arguments.** -/
theorem rhoJ_blocks {h h' : I.H} (e : rhoJ ρ h = rhoJ ρ h') {k : ℕ} (hk : k < 3) :
    ρ k h = ρ k h' := by
  have e1 : Matrix.toLin' (jMatZ I fun i => ρ i h) = Matrix.toLin' (jMatZ I fun i => ρ i h') := by
    rw [← rhoJ_apply, ← rhoJ_apply, e]
  have e2 := Matrix.toLin'.injective e1
  ext a b
  have := mv_jMatZ_blk I (fun i => ρ i h) hk a.2 b.2
  rw [e2, mv_jMatZ_blk I (fun i => ρ i h') hk a.2 b.2, mv_fin, mv_fin] at this
  exact this.symm

variable {ρ} (hρ : I.RepOK (decFp I.field.p) ρ) (hlen : I.reps.length = I.gens.length)
  (hperms : PermsOK I.m I.gens) (h3 : 3 ≤ I.dims.length)

include hρ hlen h3 in
/-- The listed joint matrix of a generator decodes to its joint action. -/
theorem decMat_jGen {j : ℕ} (hj : j < I.gens.length) {σ : Equiv.Perm (Fin I.m)}
    (hσ : PermRep I.m I.gens[j] σ) :
    decMat (decFp I.field.p) (jDim I) (jDim I) (jMat I (I.reps.getD j [])) =
      jMatZ I fun i => ρ i ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ :=
  decMat_jMat _ _ fun i hi =>
    (GroupIso.W4Deep.repOK_apply hρ hlen (by omega) hj hσ _ rfl).symm

include hρ hlen hperms h3 in
/-- **The joint matrix group is the image of `H`.** -/
theorem mem_jInst_iff (g : GLin (ZMod I.field.p) (Vec I.field.p (jDim I))) :
    g ∈ GJ I ↔ ∃ h, rhoJ ρ h = g := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨M, hM, hgM⟩ := hg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hM
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hr
      have hj' : j < I.gens.length := by omega
      obtain ⟨σ, hσ⟩ := hperms _ (List.getElem_mem hj')
      refine ⟨⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj') hσ⟩, Units.ext ?_⟩
      have e := decMat_jGen hρ hlen h3 hj' hσ
      rw [List.getD_eq_getElem _ _ hj] at e
      rw [rhoJ_apply, ← e]
      exact hgM.symm
    | one => exact ⟨1, map_one _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ _ _⟩
    | inv x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨a⁻¹, map_inv _ _⟩
  · rintro ⟨⟨σ, hσ⟩, rfl⟩
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨l, hl, hxl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
      refine Subgroup.subset_closure ⟨jMat I (I.reps.getD j []), ?_, ?_⟩
      · refine List.mem_map.2 ⟨I.reps.getD j [], ?_, rfl⟩
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      · rw [rhoJ_apply]
        exact congrArg Matrix.toLin' (decMat_jGen hρ hlen h3 hj hxl).symm
    | one =>
      have := (GJ I).one_mem
      rw [← map_one (rhoJ ρ)] at this
      exact this
    | mul x y hx hy ihx ihy =>
      have := (GJ I).mul_mem ihx ihy
      rw [← map_mul] at this
      exact this
    | inv x hx ih =>
      have := (GJ I).inv_mem ih
      rw [← map_inv] at this
      exact this

include hρ hlen hperms h3 in
theorem rhoJ_mem (h : I.H) : rhoJ ρ h ∈ GJ I :=
  (mem_jInst_iff hρ hlen hperms h3 _).2 ⟨h, rfl⟩

/-! ### `O_p(H)` acts trivially on irreducible arguments -/

include hρ hlen hperms h3 in
/-- **On irreducible arguments `O_p(H)` acts trivially** (`tensor:pairing-map-its-parameters`): an element of
`H` whose joint action lies in `O_p` of the joint matrix group acts trivially on every argument
`V_k` on which `H` acts irreducibly. -/
theorem opc_blocks {k : ℕ} (hk : k < 3)
    (hirr : ∀ W : Submodule (ZMod I.field.p) (Fin (I.d k) → ZMod I.field.p),
      (∀ h : I.H, W.map (Matrix.toLin' (ρ k h)) ≤ W) → W = ⊥ ∨ W = ⊤)
    {z : I.H} (hz : rhoJ ρ z ∈ opc (GJ I)) : ρ k z = 1 := by
  set p := I.field.p
  set G := GJ I
  -- the elements of `H` acting jointly in `O_p`
  have hnorm : ∀ x : I.H, rhoJ ρ x ∈ opc G → ∀ h : I.H, rhoJ ρ (h⁻¹ * x * h) ∈ opc G := by
    intro x hx h
    obtain ⟨q, hq, hqe⟩ := hx
    have hhG := rhoJ_mem hρ hlen hperms h3 h
    have hc := (GroupIso.MatrixGroup.pCore_normal p G).conj_mem q hq (⟨rhoJ ρ h, hhG⟩ : G)⁻¹
    refine ⟨_, hc, ?_⟩
    have hq' : (q : GLin (ZMod p) (Vec p (jDim I))) = rhoJ ρ x := hqe
    simp [hq']
  let Pre : Subgroup I.H :=
    { carrier := {x | rhoJ ρ x ∈ opc G}
      one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact Subgroup.one_mem _
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; exact Subgroup.mul_mem _ ha hb
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_inv] at ha ⊢; exact Subgroup.inv_mem _ ha }
  let Q : Subgroup (GLin (ZMod p) (Fin (I.d k) → ZMod p)) := Pre.map (GroupIso.W5Deep.rhoU ρ k)
  have hQ : IsPGroup p Q := by
    rintro ⟨g, x, hx, rfl⟩
    obtain ⟨q, hq, hqe⟩ := (hx : rhoJ ρ x ∈ opc G)
    obtain ⟨n, hn⟩ := GroupIso.MatrixGroup.isPGroup_pCore p G ⟨q, hq⟩
    refine ⟨n, Subtype.ext ?_⟩
    have h1 : rhoJ ρ (x ^ p ^ n) = rhoJ ρ 1 := by
      rw [map_pow, map_one, ← hqe]
      have := congrArg (fun y : GroupIso.MatrixGroup.pCore p G => ((y : G) : GLin (ZMod p) (Vec p (jDim I)))) hn
      simpa using this
    have h2 := rhoJ_blocks ρ h1 hk
    rw [map_one] at h2
    simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
    rw [← map_pow]
    refine Units.ext ?_
    rw [GroupIso.W5Deep.rhoU_apply, h2]
    ext v
    simp
  rcases Nat.eq_zero_or_pos (I.d k) with h0 | hpos
  · exact GroupIso.Deg2.Alg2.matrix_subsingleton' h0 _ _
  -- the fixed space of `Q`
  let W : Submodule (ZMod p) (Fin (I.d k) → ZMod p) :=
    { carrier := {v | ∀ g ∈ Q, (g : (Fin (I.d k) → ZMod p) →ₗ[ZMod p] _) v = v}
      add_mem' := fun {a b} ha hb g hg => by rw [map_add, ha g hg, hb g hg]
      zero_mem' := fun g _ => map_zero _
      smul_mem' := fun c a ha g hg => by rw [map_smul, ha g hg] }
  have hWinv : ∀ h : I.H, W.map (Matrix.toLin' (ρ k h)) ≤ W := by
    rintro h _ ⟨v, hv, rfl⟩ g ⟨x, hx, rfl⟩
    have hx' := hv _ ⟨h⁻¹ * x * h, hnorm x hx h, rfl⟩
    rw [GroupIso.W5Deep.rhoU_apply, Matrix.toLin'_apply] at hx'
    rw [GroupIso.W5Deep.rhoU_apply, Matrix.toLin'_apply, Matrix.toLin'_apply]
    have hAB : ρ k h * ρ k h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [map_mul, map_mul] at hx'
    calc ρ k x *ᵥ (ρ k h *ᵥ v) = ρ k h *ᵥ ((ρ k h⁻¹ * ρ k x * ρ k h) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
      _ = ρ k h *ᵥ v := by rw [hx']
  have : Nonempty (Fin (I.d k)) := ⟨⟨0, hpos⟩⟩
  have hWne : W ≠ ⊥ := by
    obtain ⟨v, -, hv0, hfix⟩ := exists_fixed_mod (p := p) Q hQ (L := ⊥) (U := ⊤) bot_lt_top
      (fun _ _ _ _ => trivial) (fun g _ u hu => by
        rw [Submodule.mem_bot] at hu ⊢; rw [hu, map_zero])
    intro hW
    apply hv0
    have hvW : v ∈ W := fun g hg => by
      have := hfix g hg
      rwa [Submodule.mem_bot, sub_eq_zero] at this
    rw [hW] at hvW
    exact hvW
  rcases hirr W hWinv with h | h
  · exact absurd h hWne
  have hzQ : GroupIso.W5Deep.rhoU ρ k z ∈ Q := ⟨z, hz, rfl⟩
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  have hvW : v ∈ W := by rw [h]; trivial
  have := hvW _ hzQ
  rw [GroupIso.W5Deep.rhoU_apply] at this
  rw [this, Matrix.toLin'_one, LinearMap.id_apply]

end Action

/-! ### On the calls -/

section Calls

variable {R : TRoot} {f : CallSt} (hf : TInv R f)
include hf

theorem dims3 : 3 ≤ f.1.dims.length := by rcases hf.mods with h | h <;> omega

/-- On the calls, the joint matrix group is a valid matrix group (with the budget of the call:
`p^{d_0 + d_1 + d_2} ≤ budget`). -/
theorem jInst_valid : (jInst f.1).Valid := by
  have : Fact f.1.field.p.Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  refine ⟨hf.ok.1.1, fun M hM => ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hM
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hr
    have hj' : j < f.1.gens.length := by rw [← hv.reps_len]; exact hj
    obtain ⟨σ, hσ⟩ := hv.perms _ (List.getElem_mem hj')
    refine ⟨GroupIso.W6R4.wf_tensorMatP (p := f.1.field.p) _ _ _ _ _, ?_⟩
    have e := decMat_jGen hρ hv.reps_len (dims3 hf) hj' hσ
    rw [List.getD_eq_getElem _ _ hj] at e
    show IsUnit (decMat (decFp f.1.field.p) (jDim f.1) (jDim f.1) _).det
    rw [e, ← Matrix.isUnit_iff_isUnit_det]
    exact (Group.isUnit _).map (jHom ρ)
  · have hb := hv.budget
    have hdeg : f.1.field.deg = 1 := by rw [hf.ok.1.2.1]; rfl
    rw [hdeg, one_mul] at hb
    exact le_trans (Nat.pow_le_pow_right hf.ok.1.1.pos (sum3_le_sum _)) hb

/-- On the calls, the instance of `thm:large-component` for the joint action is valid. -/
theorem jLC_valid : (jLC f.1).Valid :=
  ⟨jInst_valid hf, GroupIso.W5Deep.flagA_spec _ (jInst_valid hf)⟩

end Calls

/-- **`W9Deep.lcAlg C` is the algorithm of `thm:large-component`** for `C ≥ W9Deep.lcC1`. -/
theorem lcAlg_spec {C : ℕ} (hC : lcC1 ≤ C) (J : LargeCompInst) (hJ : J.Valid) :
    LargeCompSpec J.base.H J.flag lcC0 C (lcAlg C J) := by
  unfold lcAlg
  rw [dite_eq_left hC]
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    GroupIso.MatrixGroup.thm_large_component lcC0 le_rfl) C (le_trans lcC1Thm_le hC))).2 J hJ

section Lifts

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
include hf hC

/-- **The listed lifts of generators of `D` normalise `D`** (`thm:large-component`(3): `D` is
normal in `G`). -/
theorem dG_normal : ∀ g ∈ GJ f.1, ∀ x ∈ liftGroup (GJ f.1) (dG C f.1),
    g * x * g⁻¹ ∈ liftGroup (GJ f.1) (dG C f.1) :=
  (lcAlg_spec hC (jLC f.1) (jLC_valid hf)).item3.normal

/-- **The lifts of generators of `D` are joint matrices of elements of `H`** (`tensor:pairing-map-its-parameters`): every listed lift `M` decodes to the joint matrix of some `h ∈ H`, and its
diagonal blocks decode to the matrices of `h` on the three arguments. -/
theorem lift_blocks [Fact f.1.field.p.Prime]
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
    (hρ : f.1.RepOK (decFp f.1.field.p) ρ) {M : FMat} (hM : M ∈ dG C f.1) :
    ∃ h : f.1.H, decMat (decFp f.1.field.p) (jDim f.1) (jDim f.1) M = jMatZ f.1 (fun i => ρ i h) ∧
      ∀ k < 3, decMat (decFp f.1.field.p) (f.1.d k) (f.1.d k) (blkJ f.1 k M) = ρ k h := by
  have hv := hf.ok.1.2.2
  obtain ⟨-, g, hg, hgM⟩ := (lcAlg_spec hC (jLC f.1) (jLC_valid hf)).item3.lifts M hM
  obtain ⟨h, rfl⟩ := (mem_jInst_iff hρ hv.reps_len hv.perms (dims3 hf) g).1 hg
  have e : decMat (decFp f.1.field.p) (jDim f.1) (jDim f.1) M = jMatZ f.1 (fun i => ρ i h) := by
    apply Matrix.toLin'.injective
    rw [← rhoJ_apply]
    exact hgM.symm
  exact ⟨h, e, fun k hk => decMat_blkJ e hk⟩

/-- The listed lifts lie in the joint matrix group. -/
theorem dG_mem {M : FMat} (hM : M ∈ dG C f.1) :
    ∃ g ∈ GJ f.1, (g : Vec f.1.field.p (jDim f.1) →ₗ[ZMod f.1.field.p] _) =
      matLin f.1.field.p (jDim f.1) M :=
  ((lcAlg_spec hC (jLC f.1) (jLC_valid hf)).item3.lifts M hM).2

end Lifts

end GroupIso.W10Deep
