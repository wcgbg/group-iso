import GroupIso.MatrixGroup.LC.FacCentAlg
import GroupIso.MatrixGroup.LC.FacCentRep

/-!
# `app:matrix-links`: the central elements of the local components, linear algebra

Correctness of the linear algebra of `centStep` (`app:matrix-operations`):

* `cBas_basOK`: `cBas` is a basis of `U_j` modulo `L_j`; `cBlk_isLift`: `cBlk` is the matrix of
  the block homomorphism `LC.stabHom`;
* `mem_eSpan_iff`, `mem_fSpan_iff`: the spans of `eMats` and `fVecs` are the commutant `E` of the
  listed matrices and the centre of `E`;
* `fVecs_length_le`: `dim F ≤ n` when the group of the listed matrices acts semisimply and
  homogeneously (`finrank_center_le`);
* `mem_fUnits`, `exists_fUnits`: `fUnits` lists invertible elements of the centre, and all of them
  when `p^{dim F} ≤ budget`.
-/

namespace GroupIso.MatrixGroup.LCLinks

open Matrix GroupIso.GroupIsoSec.ModAlg

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v

/-! ### The basis and the block matrices -/

section Basis

variable {d : ℕ} {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- The decoded basis of `U_j` modulo `L_j`. -/
noncomputable def basOf (p d : ℕ) (o : FlagOut) (j : ℕ) : Fin (cBas p d o j).length → Vec p d :=
  fun k => decVec (decFp p) d (cBas p d o j)[k]

theorem span_basOf (j : ℕ) :
    Submodule.span (ZMod p) (Set.range (basOf p d o j)) = vecSpan p d (cBas p d o j) :=
  (LC.vecSpan_eq_span_range d _).symm

/-- **`cBas` is a basis of `U_j` modulo `L_j`.** -/
theorem cBas_basOK (hS : FlagOut.Spec p d o H) {j : ℕ} (hj : j < FlagOut.t o) :
    LC.BasOK (FlagOut.L p d o j) (FlagOut.U p d o j) (basOf p d o j) := by
  obtain ⟨hsub, hind, hspan⟩ := Alg.selB_spec (p := p) (d := d) (LCLink.lSpan o j) (uSpan o j)
  have hL := LCLink.vecSpan_lSpan p d o j
  have hU := vecSpan_uSpan (p := p) d o j
  have hLU : FlagOut.L p d o j ≤ FlagOut.U p d o j := (flag_U_le H o hS j hj).1.le
  refine ⟨hLU, le_antisymm (sup_le hLU ?_) ?_, fun y hy => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, ← hU]
    exact Alg.mem_vecSpan_of_mem (hsub.subset (List.getElem_mem _))
  · rw [← hU, span_basOf, ← hL]
    exact Alg.vecSpan_le_iff.2 fun x hx => hspan x hx
  · have hsum : ∑ k, y k • (vecSpan p d (LCLink.lSpan o j)).mkQ (V[d] (cBas p d o j)[k]) = 0 := by
      simp only [← map_smul, ← map_sum]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hL]
      rw [LC.liftL_apply] at hy
      exact hy
    funext k
    exact Fintype.linearIndependent_iff.1 hind y hsum k

/-- **`cBlk` is the matrix of the block homomorphism.** -/
theorem cBlk_isLift (hS : FlagOut.Spec p d o H) {j : ℕ} (hj : j < FlagOut.t o) {M : FMat}
    {g : GLin (ZMod p) (Vec p d)} (hg : g ∈ stabSub H (FlagOut.U p d o j)) (hM : IsLift p d M g) :
    IsLift p (cBas p d o j).length (cBlk p d o j M)
      (LC.stabHom (cBas_basOK hS hj) (fun h hh => flag_L_map H o hS j hj h hh) ⟨g, hg⟩) := by
  have hb := cBas_basOK hS hj
  have hL := LCLink.vecSpan_lSpan p d o j
  have hgv : ∀ v, (g : Vec p d →ₗ[ZMod p] Vec p d) v = decMat (decFp p) d d M *ᵥ v := by
    intro v
    rw [← hM]
    rfl
  have hex : ∀ k : Fin (cBas p d o j).length, decMat (decFp p) d d M *ᵥ
      (V[d] ((cBas p d o j).getD k [])) ∈
        vecSpan p d (cBas p d o j) ⊔ vecSpan p d (LCLink.lSpan o j) := by
    intro k
    have h2 := LC.stab_mapsU hg _ (hb.mem k)
    rw [← hb.span, span_basOf, ← hL, sup_comm] at h2
    rw [List.getD_eq_getElem _ _ k.2, ← hgv]
    exact h2
  have hcol := fun k => LCLink.blockMat_spec (p := p) hex k
  unfold IsLift
  symm
  apply LC.stabHom_eq_of
  intro y
  have hbas : ∀ k : Fin (cBas p d o j).length,
      basOf p d o j k = V[d] ((cBas p d o j).getD k []) := fun k => by
    rw [basOf, List.getD_eq_getElem _ _ k.2]; rfl
  have h1 : (g : Vec p d →ₗ[ZMod p] Vec p d) (LC.liftL (basOf p d o j) y) =
      ∑ k, y k • (decMat (decFp p) d d M *ᵥ (V[d] ((cBas p d o j).getD k []))) := by
    rw [LC.liftL_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hgv, hbas]
  have h2 : LC.liftL (basOf p d o j) (matLin p (cBas p d o j).length (cBlk p d o j M) y) =
      ∑ k, y k • ∑ l, decMat (decFp p) (cBas p d o j).length (cBas p d o j).length
        (cBlk p d o j M) l k • (V[d] ((cBas p d o j).getD l [])) := by
    rw [LC.liftL_apply, matLin, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul, hbas]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
  have hdiff : (g : Vec p d →ₗ[ZMod p] Vec p d) (LC.liftL (basOf p d o j) y) -
      LC.liftL (basOf p d o j) (matLin p (cBas p d o j).length (cBlk p d o j M) y) =
      ∑ k, y k • (decMat (decFp p) d d M *ᵥ (V[d] ((cBas p d o j).getD k [])) -
        ∑ l, decMat (decFp p) (cBas p d o j).length (cBas p d o j).length
          (cBlk p d o j M) l k • (V[d] ((cBas p d o j).getD l []))) := by
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_sub]
  rw [hdiff, ← hL]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hcol k)

end Basis

/-! ### The commutant and its centre -/

section Centre

variable {n : ℕ}

local notation "M[" k "] " A => decMat (decFp p) k k A

/-- **The span of `eMats` is the commutant** of the listed matrices. -/
theorem mem_eSpan_iff (ys : List FMat) (X : Matrix (Fin n) (Fin n) (ZMod p)) :
    X ∈ Submodule.span (ZMod p) {M | ∃ N ∈ eMats p n ys, (M[n] N) = M} ↔
      ∀ y ∈ ys, (M[n] y) * X = X * (M[n] y) := by
  have h := Alg.span_interBasis_mats (p := p) n n (ys.map fun y => (y, y))
  rw [← SetLike.mem_coe, eMats, h]
  simp

/-- The commutation submodule of a matrix. -/
def commSub (X : Matrix (Fin n) (Fin n) (ZMod p)) :
    Submodule (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)) where
  carrier := {M | X * M = M * X}
  add_mem' {a b} ha hb := by
    change X * a = a * X at ha
    change X * b = b * X at hb
    change X * (a + b) = (a + b) * X
    rw [Matrix.mul_add, Matrix.add_mul, ha, hb]
  zero_mem' := by
    change X * 0 = 0 * X
    simp
  smul_mem' c a ha := by
    change X * a = a * X at ha
    change X * (c • a) = (c • a) * X
    rw [Matrix.mul_smul, Matrix.smul_mul, ha]

/-- **The span of `fVecs` is the centre of the commutant**, as `n²`-vectors. -/
theorem mem_fSpan_iff (ys : List FMat) (v : Fin (n * n) → ZMod p) :
    v ∈ spanVecs (decFp p) (n * n) (fVecs p n ys) ↔
      (∀ y ∈ ys, (M[n] y) * Alg.unvecR v = Alg.unvecR v * (M[n] y)) ∧
        ∀ e ∈ eMats p n ys, (M[n] e) * Alg.unvecR v = Alg.unvecR v * (M[n] e) := by
  rw [fVecs, Alg.mem_interBasis_span]
  constructor
  · intro h
    exact ⟨fun y hy => h (y, y) (List.mem_map.2 ⟨y, List.mem_append_left _ hy, rfl⟩),
      fun e he => h (e, e) (List.mem_map.2 ⟨e, List.mem_append_right _ he, rfl⟩)⟩
  · rintro ⟨h1, h2⟩ AB hAB
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hAB
    rcases List.mem_append.1 hy with hy | hy
    · exact h1 y hy
    · exact h2 y hy

/-- An element of the centre commutes with the whole commutant. -/
theorem comm_of_mem_fSpan {ys : List FMat} {v : Fin (n * n) → ZMod p}
    (hv : v ∈ spanVecs (decFp p) (n * n) (fVecs p n ys)) {C : Matrix (Fin n) (Fin n) (ZMod p)}
    (hC : ∀ y ∈ ys, (M[n] y) * C = C * (M[n] y)) : Alg.unvecR v * C = C * Alg.unvecR v := by
  have hCE := (mem_eSpan_iff ys C).2 hC
  have hle : Submodule.span (ZMod p) {M | ∃ N ∈ eMats p n ys, (M[n] N) = M} ≤
      commSub (Alg.unvecR v) := by
    rw [Submodule.span_le]
    rintro _ ⟨N, hN, rfl⟩
    exact ((mem_fSpan_iff ys v).1 hv).2 N hN |>.symm
  exact hle hCE

theorem fVecs_linearIndependent (ys : List FMat) :
    LinearIndependent (ZMod p) fun i : Fin (fVecs p n ys).length =>
      V[n * n] (fVecs p n ys)[i] := by
  unfold fVecs Alg.interBasis
  exact FpLA.kernel_linearIndependent _ _ _

/-- The subgroup of elements commuting with a linear map. -/
def centOf {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] (f : V →ₗ[K] V) :
    Subgroup (GLin K V) where
  carrier := {s | f * (s : V →ₗ[K] V) = (s : V →ₗ[K] V) * f}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change f * (a : V →ₗ[K] V) = (a : V →ₗ[K] V) * f at ha
    change f * (b : V →ₗ[K] V) = (b : V →ₗ[K] V) * f at hb
    change f * ((a * b : GLin K V) : V →ₗ[K] V) = ((a * b : GLin K V) : V →ₗ[K] V) * f
    rw [Units.val_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  inv_mem' {a} ha := by
    change f * (a : V →ₗ[K] V) = (a : V →ₗ[K] V) * f at ha
    change f * ((a⁻¹ : GLin K V) : V →ₗ[K] V) = ((a⁻¹ : GLin K V) : V →ₗ[K] V) * f
    calc f * ((a⁻¹ : GLin K V) : V →ₗ[K] V)
        = ((a⁻¹ : GLin K V) : V →ₗ[K] V) * (a : V →ₗ[K] V) * f *
            ((a⁻¹ : GLin K V) : V →ₗ[K] V) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = ((a⁻¹ : GLin K V) : V →ₗ[K] V) * (f * (a : V →ₗ[K] V)) *
            ((a⁻¹ : GLin K V) : V →ₗ[K] V) := by rw [ha, mul_assoc _ (a : V →ₗ[K] V) f]
      _ = ((a⁻¹ : GLin K V) : V →ₗ[K] V) * f := by
          rw [mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- **The centre has dimension at most `n`**, when the group of the listed matrices acts
semisimply and homogeneously on `F_p^n` (`finrank_center_le`). -/
theorem fVecs_length_le {ys : List FMat}
    (hys : ∀ y ∈ ys, ∃ s : GLin (ZMod p) (Vec p n), IsLift p n y s)
    (hss : IsSemisimpleRestr (matGroup p n ys)) (hhom : IsHomogeneousRestr (matGroup p n ys)) :
    (fVecs p n ys).length ≤ n := by
  let φ : (Fin (n * n) → ZMod p) ≃ₗ[ZMod p] (Vec p n →ₗ[ZMod p] Vec p n) :=
    (Alg.unvecRLin (ZMod p) n n).trans LinearMap.toMatrix'.symm
  set F := (spanVecs (decFp p) (n * n) (fVecs p n ys)).map φ.toLinearMap with hF
  have hrank : Module.finrank (ZMod p) F = (fVecs p n ys).length := by
    rw [hF, LinearEquiv.finrank_map_eq]
    have h := finrank_span_eq_card (fVecs_linearIndependent (p := p) (n := n) ys)
    rw [Fintype.card_fin] at h
    have e : spanVecs (decFp p) (n * n) (fVecs p n ys) = Submodule.span (ZMod p)
        (Set.range fun i : Fin (fVecs p n ys).length => V[n * n] (fVecs p n ys)[i]) :=
      LC.vecSpan_eq_span_range (p := p) (n * n) _
    rw [e]
    exact h
  have hcen : ∀ f ∈ F, CenterS (matGroup p n ys) f := by
    rintro _ ⟨v, hv, rfl⟩
    have hφv : φ v = Matrix.toLin' (Alg.unvecR v) := rfl
    rw [LinearEquiv.coe_coe, hφv]
    obtain ⟨hys', -⟩ := (mem_fSpan_iff ys v).1 hv
    refine ⟨?_, ?_⟩
    · have hle : matGroup p n ys ≤ centOf (Matrix.toLin' (Alg.unvecR v)) := by
        rw [matGroup, Subgroup.closure_le]
        rintro s ⟨y, hy, hs⟩
        change Matrix.toLin' (Alg.unvecR v) * (s : Vec p n →ₗ[ZMod p] Vec p n) =
          (s : Vec p n →ₗ[ZMod p] Vec p n) * Matrix.toLin' (Alg.unvecR v)
        rw [hs, matLin, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
          ← Matrix.toLin'_mul, hys' y hy]
      intro s hs
      exact hle hs
    · intro χ hχ
      have hC : ∀ y ∈ ys, (M[n] y) * LinearMap.toMatrix' χ = LinearMap.toMatrix' χ * (M[n] y) := by
        intro y hy
        obtain ⟨s, hsy⟩ := hys y hy
        have hsS : s ∈ matGroup p n ys := Subgroup.subset_closure ⟨y, hy, hsy.symm⟩
        have h1 := congrArg LinearMap.toMatrix' (hχ s hsS)
        have hsM : LinearMap.toMatrix' (s : Vec p n →ₗ[ZMod p] Vec p n) = (M[n] y) := by
          rw [← hsy, matLin, LinearMap.toMatrix'_toLin']
        rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, hsM] at h1
        exact h1.symm
      have h2 := comm_of_mem_fSpan hv hC
      apply LinearMap.toMatrix'.injective
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
      exact h2
  have := finrank_center_le hss hhom F hcen
  rwa [hrank, Module.finrank_fin_fun] at this

end Centre

/-! ### The units of the centre -/

section Units

variable {n budget : ℕ}

local notation "M[" k "] " A => decMat (decFp p) k k A

theorem combo_mem_span (N : ℕ) (c : FVec) (vs : List FVec) :
    (V[N] (combo p N c vs)) ∈ spanVecs (decFp p) N vs := by
  rw [combo_dec]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
  exact mem_spanVecs_of_mem (List.getElem_mem _)

/-- The listed elements of the centre. -/
theorem mem_fAll {ys : List FMat} {X : FMat} (hX : X ∈ fAll p n budget ys) :
    ∃ v ∈ spanVecs (decFp p) (n * n) (fVecs p n ys), (M[n] X) = Alg.unvecR v := by
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hX
  exact ⟨_, combo_mem_span _ _ _, Alg.vecToMatR_dec n n _⟩

theorem isUnit_of_rank {X : Matrix (Fin n) (Fin n) (ZMod p)} (h : X.rank = n) : IsUnit X := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  have htop : LinearMap.range X.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact h
  intro y
  have : y ∈ LinearMap.range X.mulVecLin := by rw [htop]; trivial
  obtain ⟨x, hx⟩ := this
  exact ⟨x, hx⟩

/-- **The listed units**: invertible elements of the centre. -/
theorem mem_fUnits {ys : List FMat} {Z : FMat} (hZ : Z ∈ fUnits p n budget ys) :
    IsUnit (M[n] Z) ∧ ∃ v ∈ spanVecs (decFp p) (n * n) (fVecs p n ys), (M[n] Z) = Alg.unvecR v := by
  obtain ⟨hZ, hr⟩ := List.mem_filter.1 hZ
  refine ⟨isUnit_of_rank ?_, mem_fAll hZ⟩
  rw [← FpLA.rank_eq]
  exact beq_iff_eq.1 hr

/-- **All units are listed** when the centre has at most `budget` elements. -/
theorem exists_fUnits {ys : List FMat} (hb : p ^ (fVecs p n ys).length ≤ budget)
    {v : Fin (n * n) → ZMod p} (hv : v ∈ spanVecs (decFp p) (n * n) (fVecs p n ys))
    (hu : IsUnit (Alg.unvecR v)) : ∃ Z ∈ fUnits p n budget ys, (M[n] Z) = Alg.unvecR v := by
  rw [show spanVecs (decFp p) (n * n) (fVecs p n ys) = Submodule.span (ZMod p)
      (Set.range fun i : Fin (fVecs p n ys).length => V[n * n] (fVecs p n ys)[i]) from
    LC.vecSpan_eq_span_range (p := p) (n * n) _, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, hc⟩ := hv
  obtain ⟨w, hw, hwc⟩ := allVecs_complete hb c
  have hdec : (M[n] (Alg.vecToMatR n n (combo p (n * n) w (fVecs p n ys)))) = Alg.unvecR v := by
    rw [Alg.vecToMatR_dec, combo_dec, ← hc]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hwc]
  refine ⟨_, List.mem_filter.2 ⟨List.mem_map.2 ⟨w, hw, rfl⟩, ?_⟩, hdec⟩
  rw [beq_iff_eq, FpLA.rank_eq, hdec, Matrix.rank_of_isUnit _ hu, Fintype.card_fin]

end Units

end GroupIso.MatrixGroup.LCLinks
