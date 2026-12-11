import GroupIso.MTC.Leaves.W7.SQPairMath
import GroupIso.MTC.Leaves.Restrict

/-!
# Generators of the units of one factor, from `struct:algebra`

For `GroupIso.MTC.Leaves.starq_semisimple` (`lem:semisimple-quotient`): "generators of `S_1^×`, computed by
Lemma `struct:algebra`". The factor `S_1 = Mat(a, K)`, `K = F_p[X]/(g)` of degree `d`, becomes an
algebra of `a d × a d` matrices over `F_p` through the regular representation `regRep`
(`prelim:algebra-structures`):

* `unitsL a d`: the matrices `θ^k E_{rs}`, which span `Mat(a, K)` over `F_p`; `algI`: the instance
  of `struct:algebra` with basis their images `regRep(θ^k E_{rs})` (`basisL`), so that its algebra
  is the image of `regRep` (`algI_E`), and it is valid (`algI_valid`).
* `gL A`, `giL A`: for an element `A` of this algebra, the matrix `g ∈ Mat(a, K)` with
  `regRep g = A` (`regRep_gL`), and, when `A` is a unit, `g⁻¹` (`regRep_giL`); both by linear
  equations over `F_p` in the coefficients of the basis.

All proved.
-/

namespace GroupIso.W7MTC

open GroupIso.MTC.Leaves GroupIso.FqLA

/-! ### Definitions -/

/-- The matrix `θ^k E_{rs}` of size `a`. -/
def unitM (a r s k : ℕ) : FMat :=
  (List.range a).map fun r' => (List.range a).map fun s' =>
    if r' = r then (if s' = s then List.replicate k 0 ++ [1] else []) else []

/-- The matrices `θ^k E_{rs}`, `r, s < a`, `k < d`. -/
def unitsL (a d : ℕ) : List FMat :=
  (List.range a).flatMap fun r => (List.range a).flatMap fun s =>
    (List.range d).map fun k => unitM a r s k

/-- Their regular representations over `F_p`. -/
def basisL (p : ℕ) (poly : List ℕ) (a : ℕ) : List FMat :=
  (unitsL a (poly.length - 1)).map (expandMat ⟨p, poly⟩ a a)

/-- The instance of `struct:algebra` for `Mat(a, K)` over `F_p` (budget `p`). -/
def algI (p : ℕ) (poly : List ℕ) (a : ℕ) : AlgInst :=
  ⟨p, a * (poly.length - 1), basisL p poly a, p⟩

/-- The matrix `g` with `regRep g = A`, by solving for the coefficients of `A` in the basis. -/
def gL (p : ℕ) (poly : List ℕ) (a : ℕ) (A : FMat) : FMat :=
  lcMat p (poly.length - 1) a a
    (coeffs ((eqSolve p (basisL p poly a).length
      (spanEqs (a * (poly.length - 1)) (basisL p poly a) A)).getD []))
    (unitsL a (poly.length - 1))

/-- The matrix `g⁻¹`, by solving `A · Σ_b c_b B_b = 1` for the coefficients `c_b`. -/
def giL (p : ℕ) (poly : List ℕ) (a : ℕ) (A : FMat) : FMat :=
  lcMat p (poly.length - 1) a a
    (coeffs ((eqSolve p (basisL p poly a).length
      (spanEqs (a * (poly.length - 1)) ((basisL p poly a).map (mulF p (a * (poly.length - 1)) A))
        (idF (a * (poly.length - 1))))).getD []))
    (unitsL a (poly.length - 1))

/-! ### The basis -/

section Math

variable {F : FieldPres} (hF : F.Valid) (a : ℕ)

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

theorem decMat_unitM (r s : Fin a) (k : ℕ) :
    decMat F.dec a a (unitM a r s k) = Matrix.single r s (θ ^ k) := by
  ext r' s'
  simp only [decMat, unitM, getD_range_map a _ _ r'.isLt, getD_range_map a _ _ s'.isLt,
    Matrix.single_apply]
  by_cases h1 : (r' : ℕ) = r
  · by_cases h2 : (s' : ℕ) = s
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩,
        dec_replicate_append, dec_one_list, mul_one]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (congrArg Fin.val h.2).symm), dec_nil]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (congrArg Fin.val h.1).symm), dec_nil]

theorem length_le_of_mem_unitsL : ∀ M ∈ unitsL a F.deg, ∀ row ∈ M, ∀ e ∈ row, e.length ≤ F.deg := by
  intro M hM row hrow e he
  simp only [unitsL, List.mem_flatMap, List.mem_map, List.mem_range] at hM
  obtain ⟨r, -, s, -, k, hk, rfl⟩ := hM
  simp only [unitM, List.mem_map, List.mem_range] at hrow
  obtain ⟨r', -, rfl⟩ := hrow
  obtain ⟨s', -, rfl⟩ := List.mem_map.1 he
  split_ifs <;> simp; omega

/-- The regular representation as an `F_p`-linear map. -/
noncomputable def regRepLin :
    Matrix (Fin a) (Fin a) F.K →ₗ[ZMod F.p] Matrix (Fin (a * F.deg)) (Fin (a * F.deg)) (ZMod F.p)
    where
  toFun := regRep hF a
  map_add' := regRep_add hF
  map_smul' := regRep_smul hF

include hF in
/-- **The matrices `θ^k E_{rs}` span `Mat(a, K)` over `F_p`.** -/
theorem span_unitsL : Submodule.span (ZMod F.p)
    {M | ∃ U ∈ unitsL a F.deg, decMat F.dec a a U = M} = ⊤ := by
  refine eq_top_iff.2 fun M _ => ?_
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
  rw [← (powBasis hF).sum_repr (M r s)]
  rw [show Matrix.single r s (∑ k, (powBasis hF).repr (M r s) k • powBasis hF k) =
    Matrix.singleLinearMap (ZMod F.p) r s (∑ k, (powBasis hF).repr (M r s) k • powBasis hF k)
    from rfl, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨unitM a r s k, ?_, ?_⟩)
  · simp only [unitsL, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨r, r.isLt, s, s.isLt, k, k.isLt, rfl⟩
  · rw [decMat_unitM, powBasis_apply]; rfl

/-- The algebra of `algI`, with its types written out. -/
def EA : Submodule (ZMod F.p) (Matrix (Fin (a * F.deg)) (Fin (a * F.deg)) (ZMod F.p)) :=
  Submodule.span (ZMod F.p)
    {y | ∃ A ∈ basisL F.p F.poly a, decMat (decFp F.p) (a * F.deg) (a * F.deg) A = y}

/-- **The algebra of `algI` is the image of the regular representation.** -/
theorem mem_EA {y : Matrix (Fin (a * F.deg)) (Fin (a * F.deg)) (ZMod F.p)} :
    y ∈ EA a ↔ ∃ M, regRep hF a M = y := by
  have hset : {y | ∃ A ∈ basisL F.p F.poly a,
      decMat (decFp F.p) (a * F.deg) (a * F.deg) A = y} =
      (regRepLin hF a) '' {M | ∃ U ∈ unitsL a F.deg, decMat F.dec a a U = M} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hA
      exact ⟨_, ⟨U, hU, rfl⟩, (decMat_expandMat_eq hF U).symm⟩
    · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
      exact ⟨expandMat F a a U, List.mem_map.2 ⟨U, hU, rfl⟩, decMat_expandMat_eq hF U⟩
  rw [EA, hset, Submodule.span_image, span_unitsL hF a, Submodule.map_top, LinearMap.mem_range]
  rfl

include hF in
/-- **`algI` is a valid instance of `struct:algebra`.** -/
theorem algI_valid : (algI F.p F.poly a).Valid := by
  refine ⟨hF.prime, fun A hA => ?_, ?_, fun y hy z hz => ?_, le_rfl⟩
  · obtain ⟨U, -, rfl⟩ := List.mem_map.1 hA
    exact wellFormed_expandMat hF a a U
  · exact (mem_EA hF a).2 ⟨1, regRep_one hF⟩
  · obtain ⟨M, rfl⟩ := (mem_EA hF a).1 hy
    obtain ⟨N, rfl⟩ := (mem_EA hF a).1 hz
    exact (mem_EA hF a).2 ⟨M * N, regRep_mul hF M N⟩

/-! ### Reading back matrices over `K` -/

theorem regRep_lcMat (cs : List ℕ) (hcs : cs.length = (unitsL a F.deg).length) :
    regRep hF a (decMat F.dec a a (lcMat F.p F.deg a a cs (unitsL a F.deg))) =
      ∑ b : Fin (basisL F.p F.poly a).length, ((cs.getD b 0 : ℕ) : ZMod F.p) •
        decMat (decFp F.p) (a * F.deg) (a * F.deg) ((basisL F.p F.poly a).getD b []) := by
  have := Fact.mk hF.prime
  rw [decMat_lcMat hF _ _ (length_le_of_mem_unitsL a)]
  rw [show regRep hF a = regRepLin hF a from rfl, map_sum]
  have hlen : cs.length = (basisL F.p F.poly a).length := by
    rw [hcs, basisL, List.length_map]; rfl
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun b => ?_
  have hb : ((finCongr hlen b : Fin _) : ℕ) = b := rfl
  rw [map_smul, hb]
  congr 1
  have hb' : (b : ℕ) < (unitsL a F.deg).length := hcs ▸ b.isLt
  show _ = decMat (decFp F.p) (a * F.deg) (a * F.deg)
    (((unitsL a F.deg).map (expandMat F a a)).getD b [])
  rw [getD_map_of_lt _ _ _ hb', List.getD_eq_getElem _ _ hb']
  exact (decMat_expandMat_eq hF _).symm

theorem exists_coef {B : Matrix (Fin (a * F.deg)) (Fin (a * F.deg)) (ZMod F.p)} (hB : B ∈ EA a) :
    ∃ y : Fin (basisL F.p F.poly a).length → ZMod F.p,
      ∑ b, y b • decMat (decFp F.p) (a * F.deg) (a * F.deg) ((basisL F.p F.poly a).getD b []) = B := by
  rw [EA, ← range_getElem_eq (fun A => decMat (decFp F.p) (a * F.deg) (a * F.deg) A)] at hB
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod F.p)).1 hB
  refine ⟨y, Eq.trans (Finset.sum_congr rfl fun b _ => ?_) hy⟩
  rw [List.getD_eq_getElem _ _ b.isLt]
  rfl

/-- **`gL` reads back an element of the algebra of `algI`.** -/
theorem regRep_gL {A : FMat} (hA : decMat (decFp F.p) (a * F.deg) (a * F.deg) A ∈ EA a) :
    regRep hF a (decMat F.dec a a (gL F.p F.poly a A)) =
      decMat (decFp F.p) (a * F.deg) (a * F.deg) A := by
  have := Fact.mk hF.prime
  obtain ⟨y, hy⟩ := exists_coef a hA
  obtain ⟨d, hd⟩ := eqSolve_isSome y ((spanEqs_iff (a * F.deg) _ A y).2 hy)
  obtain ⟨hdeqs, hdwf⟩ := eqSolve_some hd
  have hsum := (spanEqs_iff (a * F.deg) _ A _).1 hdeqs
  have hcl : (coeffs d).length = (unitsL a F.deg).length := by
    rw [coeffs, List.length_map, hdwf.1, basisL, List.length_map]; rfl
  have hgL : gL F.p F.poly a A = lcMat F.p F.deg a a (coeffs d) (unitsL a F.deg) := by
    unfold gL
    rw [show eqSolve F.p (basisL F.p F.poly a).length
      (spanEqs (a * (F.poly.length - 1)) (basisL F.p F.poly a) A) = some d from hd]
    rfl
  rw [hgL, regRep_lcMat hF a _ hcl]
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeffs, getD_map_eq d _ [] 0 rfl]
  rfl

/-- **`giL` reads back the inverse of a unit of the algebra of `algI`.** -/
theorem regRep_giL {A : FMat} {B : Matrix (Fin (a * F.deg)) (Fin (a * F.deg)) (ZMod F.p)}
    (hB : B ∈ EA a) (hAB : decMat (decFp F.p) (a * F.deg) (a * F.deg) A * B = 1) :
    decMat (decFp F.p) (a * F.deg) (a * F.deg) A *
      regRep hF a (decMat F.dec a a (giL F.p F.poly a A)) = 1 := by
  have := Fact.mk hF.prime
  have hmap : ∀ b : Fin (basisL F.p F.poly a).length,
      decMat (decFp F.p) (a * F.deg) (a * F.deg)
        (((basisL F.p F.poly a).map (mulF F.p (a * F.deg) A)).getD b []) =
        decMat (decFp F.p) (a * F.deg) (a * F.deg) A *
          decMat (decFp F.p) (a * F.deg) (a * F.deg) ((basisL F.p F.poly a).getD b []) :=
    fun b => by rw [getD_map_of_lt _ _ _ b.isLt, decMat_mulF, List.getD_eq_getElem _ _ b.isLt]
  obtain ⟨y, hy⟩ := exists_coef a hB
  obtain ⟨d, hd⟩ := eqSolve_isSome (L := (basisL F.p F.poly a).length) y
    ((spanEqs_iff (a * F.deg) ((basisL F.p F.poly a).map (mulF F.p (a * F.deg) A))
      (idF (a * F.deg)) y).2 (by
      simp_rw [hmap]
      rw [decMat_idF_fp, ← hAB, ← hy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => (mul_smul_comm _ _ _).symm))
  obtain ⟨hdeqs, hdwf⟩ := eqSolve_some hd
  have hsum := (spanEqs_iff (a * F.deg) ((basisL F.p F.poly a).map (mulF F.p (a * F.deg) A))
    (idF (a * F.deg)) _).1 hdeqs
  simp_rw [hmap] at hsum
  rw [decMat_idF_fp] at hsum
  have hcl : (coeffs d).length = (unitsL a F.deg).length := by
    rw [coeffs, List.length_map, hdwf.1, basisL, List.length_map]; rfl
  have hgiL : giL F.p F.poly a A = lcMat F.p F.deg a a (coeffs d) (unitsL a F.deg) := by
    unfold giL
    rw [show eqSolve F.p (basisL F.p F.poly a).length
      (spanEqs (a * (F.poly.length - 1))
        ((basisL F.p F.poly a).map (mulF F.p (a * (F.poly.length - 1)) A))
        (idF (a * (F.poly.length - 1)))) = some d from hd]
    rfl
  rw [hgiL, regRep_lcMat hF a _ hcl, Finset.mul_sum]
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeffs, getD_map_eq d _ [] 0 rfl, mul_smul_comm]
  rfl

end Math

end GroupIso.W7MTC
