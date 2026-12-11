import GroupIso.ThreeTensor.TTI2.Deep.G1.Basis

/-!
# Step G1: block triangularity and the bottom layer of `N`

Step G1 of Algorithm `tensor:algorithm` (`tensor:G1`) and `transport:fiber`.

* `triK_of`: in a basis whose first vectors span an invariant subspace `L`, the matrices are
  block upper triangular (`TriK`).
* `fibF I k Bi`: a spanning list of `N ∩ ker Phi`, the vectors of `N` whose top layer
  vanishes (the bottom layer of `N`, on which the fibre call works); `span_fibF`.
-/

namespace GroupIso.W4Deep

open Matrix Module GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.GroupIsoSec.ModAlg (velt colsMatR combo combo_dec)
open GroupIso.MatrixGroup.Alg (decMat_colsMatR mem_vecSpan_of_mem)
open GroupIso.MatrixGroup (vecSpan)
open GroupIso.ThreeTensor.TTI (rootShape)

/-- The vectors of `N` whose top layer vanishes: combinations of the listed vectors of `N`
with coefficients in the kernel of the top selection. -/
def fibF (I : QTMTInst) (k : ℕ) (Bi : FMat) : List FVec :=
  (FpLA.kernel I.field.p
      (cdim I k (I.d k - (subK I k).length) 0 * cdim I k (I.d k - (subK I k).length) 1 *
        cdim I k (I.d k - (subK I k).length) 2) I.N.length
      (colsMatR (cdim I k (I.d k - (subK I k).length) 0 * cdim I k (I.d k - (subK I k).length) 1 *
          cdim I k (I.d k - (subK I k).length) 2)
        (I.N.map (cvec I k (subK I k).length (I.d k - (subK I k).length) Bi)))).map
    fun c => combo I.field.p (I.d 0 * I.d 1 * I.d 2) c I.N

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "Mt[" n "] " A => decMat (decFp p) n n A

/-! ### Block triangularity -/

theorem colsMatR_single {N : ℕ} (cols : List FVec) {i : ℕ} (hi : i < cols.length) (hiN : i < N) :
    (Mt[N] colsMatR N cols) *ᵥ Pi.single ⟨i, hiN⟩ 1 = V[N] cols[i] := by
  funext r
  rw [Matrix.mulVec_single_one]
  simp [decMat, colsMatR, decVec, decFp, velt, List.getD_eq_getElem?_getD, hi]

/-- **Block triangularity** in a basis whose first vectors span an invariant subspace. -/
theorem triK_of {J : QTMTInst} {k : ℕ} {Bi : FMat} (L rest : List FVec)
    (hl : (L ++ rest).length = J.d k)
    (hinv : (Mt[J.d k] colsMatR (J.d k) (L ++ rest)) * (Mt[J.d k] Bi) = 1)
    {G : Type*} [Group G] (ρ : (i : ℕ) → G →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p))
    (hinvar : ∀ g, ∀ u ∈ vecSpan p (J.d k) L, ρ k g *ᵥ u ∈ vecSpan p (J.d k) L) :
    TriK J k (colsMatR (J.d k) (L ++ rest)) Bi hinv ρ L.length := by
  intro g a b hb ha
  have hBiB : (Mt[J.d k] Bi) * (Mt[J.d k] colsMatR (J.d k) (L ++ rest)) = 1 :=
    mul_eq_one_comm.1 hinv
  -- the vectors whose coordinates in the basis vanish from `l` on
  let S : Submodule (ZMod p) (Fin (J.d k) → ZMod p) :=
    { carrier := {u | ∀ a' : Fin (J.d k), L.length ≤ a' → ((Mt[J.d k] Bi) *ᵥ u) a' = 0}
      add_mem' := fun {u v} hu hv a' ha' => by
        rw [Matrix.mulVec_add, Pi.add_apply, hu a' ha', hv a' ha', add_zero]
      zero_mem' := fun a' _ => by rw [Matrix.mulVec_zero]; rfl
      smul_mem' := fun c u hu a' ha' => by
        rw [Matrix.mulVec_smul, Pi.smul_apply, hu a' ha', smul_zero] }
  have hLS : vecSpan p (J.d k) L ≤ S := by
    refine (GroupIso.GroupIsoSec.ModAlg.spanVecs_le_iff).2 fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    have hi' : i < (L ++ rest).length := by simp; omega
    have hiN : i < J.d k := by omega
    intro a' ha'
    have e := colsMatR_single (p := p) (N := J.d k) (L ++ rest) hi' hiN
    rw [List.getElem_append_left hi] at e
    rw [← e, Matrix.mulVec_mulVec, hBiB, Matrix.one_mulVec, Pi.single_apply,
      ite_eq_right (fun h => by rw [h] at ha'; simp at ha'; omega)]
  by_cases hab : a < J.d k ∧ b < J.d k
  · rw [mv, dite_eq_left hab, rho1_k]
    have hcol : (Mt[J.d k] colsMatR (J.d k) (L ++ rest)) *ᵥ Pi.single ⟨b, hab.2⟩ 1 ∈
        vecSpan p (J.d k) L := by
      rw [colsMatR_single (L ++ rest) (by simp; omega) hab.2, List.getElem_append_left hb]
      exact mem_vecSpan_of_mem (List.getElem_mem _)
    have hmem := hLS (hinvar g _ hcol) ⟨a, hab.1⟩ ha
    have e : ((Mt[J.d k] Bi) * ρ k g * (Mt[J.d k] colsMatR (J.d k) (L ++ rest))) ⟨a, hab.1⟩
        ⟨b, hab.2⟩ = ((Mt[J.d k] Bi) *ᵥ (ρ k g *ᵥ ((Mt[J.d k] colsMatR (J.d k) (L ++ rest)) *ᵥ
          Pi.single ⟨b, hab.2⟩ 1))) ⟨a, hab.1⟩ := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
      rfl
    rw [e]
    exact hmem
  · unfold mv; rw [dite_eq_right hab]

/-! ### The bottom layer of `N` -/

theorem decMat_colsMatR' (N m : ℕ) (vs : List FVec) (hm : vs.length = m) (y : Fin m → ZMod p) :
    decMat (decFp p) N m (colsMatR N vs) *ᵥ y = ∑ t : Fin vs.length, y (Fin.cast hm t) • V[N] vs[t] := by
  subst hm
  exact decMat_colsMatR N vs y

theorem combo_eq_mulVec {N : ℕ} (c : FVec) (vs : List FVec) :
    (V[N] combo p N c vs) = decMat (decFp p) N vs.length (colsMatR N vs) *ᵥ V[vs.length] c := by
  rw [combo_dec, decMat_colsMatR]

/-- **The bottom layer of `N`**: `fibF` spans the vectors of `N` whose top layer vanishes. -/
theorem span_fibF {I : QTMTInst} (hI : ParOK I p) {k : ℕ} (hk : k < 3) (hl : (subK I k).length ≤ I.d k)
    (B Bi : FMat) :
    spanVecs (decFp p) I.D (fibF I k Bi) =
      I.Nsp (decFp p) ⊓ LinearMap.ker (Phi (off := (subK I k).length)
        (mk := I.d k - (subK I k).length) B Bi hI.shape hk (by omega)) := by
  have hp : I.field.p = p := by rw [hI.field]; rfl
  have hD : I.d 0 * I.d 1 * I.d 2 = I.D := by rw [D_root hI.shape, shapeDim_root]
  set Φ := Phi (p := p) (off := (subK I k).length) (mk := I.d k - (subK I k).length) B Bi
    hI.shape hk (by omega)
  set Ψ := (decMat (decFp p) I.D I.N.length (colsMatR I.D I.N)).mulVecLin
  have hDt : cdim I k (I.d k - (subK I k).length) 0 * cdim I k (I.d k - (subK I k).length) 1 *
      cdim I k (I.d k - (subK I k).length) 2 =
      (childInst I k (subK I k).length (I.d k - (subK I k).length) B Bi).D :=
    (childInst_D _ _ _ _ _ _).symm
  -- the top layers of the listed vectors of `N`
  have hA : ∀ c : Fin I.N.length → ZMod p,
      decMat (decFp p) (childInst I k (subK I k).length (I.d k - (subK I k).length) B Bi).D
        I.N.length
        (colsMatR (childInst I k (subK I k).length (I.d k - (subK I k).length) B Bi).D
          (I.N.map (cvec I k (subK I k).length (I.d k - (subK I k).length) Bi))) *ᵥ c =
        Φ (Ψ c) := by
    intro c
    rw [decMat_colsMatR' _ _ _ (List.length_map _)]
    simp only [Ψ, Matrix.mulVecLin_apply]
    rw [decMat_colsMatR, map_sum]
    rw [← (finCongr (List.length_map _).symm).sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul]
    simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    congr 1
    simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map]
    exact decVec_cvec hp hI.shape hk (by omega) _
  have hN : I.Nsp (decFp p) = LinearMap.range Ψ := by
    unfold QTMTInst.Nsp
    rw [GroupIso.GroupIsoSec.ModAlg.spanVecs_eq_span_range]
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨t, rfl⟩
      refine ⟨Pi.single t 1, ?_⟩
      simp only [Ψ, Matrix.mulVecLin_apply, decMat_colsMatR]
      rw [Finset.sum_eq_single t (fun b _ hb => by simp [hb]) (by simp)]
      simp
    · rintro _ ⟨c, rfl⟩
      simp only [Ψ, Matrix.mulVecLin_apply, decMat_colsMatR]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hF : spanVecs (decFp p) I.D (fibF I k Bi) =
      (LinearMap.ker (Φ ∘ₗ Ψ)).map Ψ := by
    unfold fibF
    rw [hp, hD, hDt]
    rw [spanVecs_map_lin Ψ _ (fun c => by rw [combo_eq_mulVec]; rfl)]
    congr 1
    rw [FpLA.spanVecs_kernel_eq_ker]
    ext c
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearMap.comp_apply]
    rw [← hA]
  rw [hF, hN, LinearMap.ker_comp, Submodule.map_comap_eq]

end GroupIso.W4Deep
