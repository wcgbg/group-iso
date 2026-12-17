import GroupIso.ThreeTensor.Alg3.PairingR

/-!
# Transport modulo pairing insertions: the augmented group of an instance

For a valid `PairingInst` `I` and representations `rp` of `H` with the listed matrices, the data of
`PairingAbs.lean` (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`):

* `Xc i = contra (rp i)`, the action on `T = X₁^* ⊗ X₂^* ⊗ X₃^*` (`L_arr`);
* the computed bases `βs_i` of the spaces `B_{i+1}` of forms, invariant under `H` (`hinv₀`, …), and
  the matrices `Yc i` of the induced contragredient action on them;
* `NA`, the subspace `N` on the coordinates `(a, b, c)`, invariant (`NA_inv`) and contained in the
  image of `φ` (`NA_le_range`).
-/

namespace GroupIso.ThreeTensor.Alg3

open Matrix GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg

section Inst

variable (I : PairingInst) [hp : Fact I.p.Prime]


/-- The computed basis of the forms at position `i`. -/
abbrev Bs (i : ℕ) : List FVec := basL I.p I.base.dims I.forms i

omit hp in
theorem basesL_eq : basesL I = [Bs I 0, Bs I 1, Bs I 2] := rfl

/-- The basis forms of `B₁` (on `X₂ × X₃`). -/
abbrev β₀ : Fin (Bs I 0).length → Matrix (Fin (I.d 1)) (Fin (I.d 2)) (ZMod I.p) :=
  βs₀ (p := I.p) I.base.dims (Bs I 0)

/-- The basis forms of `B₂` (on `X₁ × X₃`). -/
abbrev β₁ : Fin (Bs I 1).length → Matrix (Fin (I.d 0)) (Fin (I.d 2)) (ZMod I.p) :=
  βs₁ (p := I.p) I.base.dims (Bs I 1)

/-- The basis forms of `B₃` (on `X₁ × X₂`). -/
abbrev β₂ : Fin (Bs I 2).length → Matrix (Fin (I.d 0)) (Fin (I.d 1)) (ZMod I.p) :=
  βs₂ (p := I.p) I.base.dims (Bs I 2)

theorem li₀ : LinearIndependent (ZMod I.p) (β₀ I) :=
  li_basForm (I.d 1) (I.d 2) (I.forms.getD 0 [])

theorem li₁ : LinearIndependent (ZMod I.p) (β₁ I) :=
  li_basForm (I.d 0) (I.d 2) (I.forms.getD 1 [])

theorem li₂ : LinearIndependent (ZMod I.p) (β₂ I) :=
  li_basForm (I.d 0) (I.d 1) (I.forms.getD 2 [])

theorem span₀ : Submodule.span (ZMod I.p) (Set.range (β₀ I)) = I.Bsp 0 (I.d 1) (I.d 2) :=
  span_basForm (I.d 1) (I.d 2) (I.forms.getD 0 [])

theorem span₁ : Submodule.span (ZMod I.p) (Set.range (β₁ I)) = I.Bsp 1 (I.d 0) (I.d 2) :=
  span_basForm (I.d 0) (I.d 2) (I.forms.getD 1 [])

theorem span₂ : Submodule.span (ZMod I.p) (Set.range (β₂ I)) = I.Bsp 2 (I.d 0) (I.d 1) :=
  span_basForm (I.d 0) (I.d 1) (I.forms.getD 2 [])

variable (rp : (i : ℕ) → I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) (ZMod I.p))

/-- The contragredient action on the arguments of forms. -/
abbrev Xc (i : ℕ) : I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) (ZMod I.p) := contra (rp i)

variable (hI : I.Valid) (hrp : I.base.RepOK (decFp I.p) rp)

include hI hrp in
theorem hinv₀ : ∀ h l, Xc I rp 1 h * β₀ I l * (Xc I rp 2 h)ᵀ ∈
    Submodule.span (ZMod I.p) (Set.range (β₀ I)) := by
  intro h l
  rw [span₀]
  have hm : β₀ I l ∈ I.Bsp 0 (I.d 1) (I.d 2) := by
    rw [← span₀]; exact Submodule.subset_span ⟨l, rfl⟩
  have := (hI.forms_inv rp hrp h).1 _ hm
  simpa [contra_apply, rho_inv_eq] using this

include hI hrp in
theorem hinv₁ : ∀ h l, Xc I rp 0 h * β₁ I l * (Xc I rp 2 h)ᵀ ∈
    Submodule.span (ZMod I.p) (Set.range (β₁ I)) := by
  intro h l
  rw [span₁]
  have hm : β₁ I l ∈ I.Bsp 1 (I.d 0) (I.d 2) := by
    rw [← span₁]; exact Submodule.subset_span ⟨l, rfl⟩
  have := (hI.forms_inv rp hrp h).2.1 _ hm
  simpa [contra_apply, rho_inv_eq] using this

include hI hrp in
theorem hinv₂ : ∀ h l, Xc I rp 0 h * β₂ I l * (Xc I rp 1 h)ᵀ ∈
    Submodule.span (ZMod I.p) (Set.range (β₂ I)) := by
  intro h l
  rw [span₂]
  have hm : β₂ I l ∈ I.Bsp 2 (I.d 0) (I.d 1) := by
    rw [← span₂]; exact Submodule.subset_span ⟨l, rfl⟩
  have := (hI.forms_inv rp hrp h).2.2 _ hm
  simpa [contra_apply, rho_inv_eq] using this

/-- The contragredient action on `B₁`. -/
noncomputable abbrev Yc₀ : I.base.H →* Matrix (Fin (Bs I 0).length) (Fin (Bs I 0).length) (ZMod I.p) :=
  contra (formHom (Xc I rp 1) (Xc I rp 2) (li₀ I) (hinv₀ I rp hI hrp))

/-- The contragredient action on `B₂`. -/
noncomputable abbrev Yc₁ : I.base.H →* Matrix (Fin (Bs I 1).length) (Fin (Bs I 1).length) (ZMod I.p) :=
  contra (formHom (Xc I rp 0) (Xc I rp 2) (li₁ I) (hinv₁ I rp hI hrp))

/-- The contragredient action on `B₃`. -/
noncomputable abbrev Yc₂ : I.base.H →* Matrix (Fin (Bs I 2).length) (Fin (Bs I 2).length) (ZMod I.p) :=
  contra (formHom (Xc I rp 0) (Xc I rp 1) (li₂ I) (hinv₂ I rp hI hrp))

theorem hβ (h : I.base.H) :
    formAct (Yc₀ I rp hI hrp h) (Xc I rp 1 h) (Xc I rp 2 h) (β₀ I) = β₀ I ∧
      formAct (Yc₁ I rp hI hrp h) (Xc I rp 0 h) (Xc I rp 2 h) (β₁ I) = β₁ I ∧
      formAct (Yc₂ I rp hI hrp h) (Xc I rp 0 h) (Xc I rp 1 h) (β₂ I) = β₂ I :=
  ⟨formAct_contra _ _ _ _ h, formAct_contra _ _ _ _ h, formAct_contra _ _ _ _ h⟩

/-- The diagonal generators `δ(h)`. -/
noncomputable abbrev δI : I.base.H →* Gam (ZMod I.p) (I.d 0 + (Bs I 0).length)
    (I.d 1 + (Bs I 1).length) (I.d 2 + (Bs I 2).length) :=
  delta (Xc I rp 0) (Xc I rp 1) (Xc I rp 2) (Yc₀ I rp hI hrp) (Yc₁ I rp hI hrp) (Yc₂ I rp hI hrp)

end Inst

section TArr

variable (I : PairingInst) [hp : Fact I.p.Prime]

/-- The array of a vector of `T` (coordinates `c + d₂ (b + d₁ a)`). -/
def arrDL : (Fin I.base.D → ZMod I.p) →ₗ[ZMod I.p] Arr3 (ZMod I.p) (I.base.d 0) (I.base.d 1) (I.base.d 2) where
  toFun v := fun a b c => vv v (c + I.base.d 2 * (b + I.base.d 1 * a))
  map_add' v w := by
    funext a b c; simp only [vv, Pi.add_apply]; split_ifs <;> simp
  map_smul' x v := by
    funext a b c; simp only [vv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem arrDL_apply (v : Fin I.base.D → ZMod I.p) (a : Fin (I.base.d 0)) (b : Fin (I.base.d 1))
    (c : Fin (I.base.d 2)) : arrDL I v a b c = vv v (c + I.base.d 2 * (b + I.base.d 1 * a)) := rfl

variable {I} (hI : I.Valid)

include hI in
theorem arrDL_decVec (x : FVec) :
    arrDL I (decVec (decFp I.p) I.base.D x) = tArr (p := I.p) I.base.dims x := by
  funext a b c
  rw [arrDL_apply, vv]
  erw [dite_eq_left (lt_shapeDim I.base.d I.base.shape hI.shape a b c)]
  rfl

include hI in
theorem arrDL_injective : Function.Injective (arrDL I) := fun v w h =>
  eq_of_vv (s := I.base.shape) I.base.d hI.shape fun a b c => by
    have := congrFun (congrFun (congrFun h a) b) c
    rw [arrDL_apply, arrDL_apply] at this
    exact this

theorem factorMat_dual {K : Type*} [Field K] (p' : ℕ) (d : ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (i : ℕ) :
    factorMat p' d M ⟨i, true, 0⟩ = ((M i)⁻¹)ᵀ := by
  simp [factorMat]

include hI in
/-- **The action of `H` on `T` in the coordinates `(a, b, c)`** is `tensorAct` with the
contragredient matrices. -/
theorem arrDL_L (rp : (i : ℕ) → I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) (ZMod I.p))
    (h : I.base.H) (v : Fin I.base.D → ZMod I.p) :
    arrDL I (I.base.L rp h *ᵥ v) =
      tensorAct (Xc I rp 0 h) (Xc I rp 1 h) (Xc I rp 2 h) (arrDL I v) := by
  funext a b c
  rw [arrDL_apply, QTMTInst.L]
  erw [vv_shapeMat_mulVec I.base.d I.base.field.p (fun i => rp i h)
    I.base.shape hI.shape v a b c]
  rw [factorMat_dual, factorMat_dual, factorMat_dual]
  simp only [Xc, contra_apply, rho_inv_eq]
  rfl

include hI in
/-- **`N` on the coordinates `(a, b, c)`.** -/
theorem map_Psp : (I.base.Psp (decFp I.p)).map (arrDL I) = NA (p := I.p) I.base.dims I.base.P := by
  rw [QTMTInst.Psp, spanVecs, Submodule.map_span, NA]
  congr 1
  ext t
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hv
    exact ⟨⟨q, hq⟩, (arrDL_decVec hI _).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, ⟨_, List.getElem_mem q.2, rfl⟩, arrDL_decVec hI _⟩

include hI in
theorem mem_Psp_iff (v : Fin I.base.D → ZMod I.p) :
    v ∈ I.base.Psp (decFp I.p) ↔ arrDL I v ∈ NA (p := I.p) I.base.dims I.base.P := by
  rw [← map_Psp hI]
  constructor
  · intro hv; exact ⟨v, hv, rfl⟩
  · rintro ⟨w, hw, e⟩
    rwa [← arrDL_injective hI e]

include hI in
/-- **`N` is invariant** (`def:QTMT`, `cubic:pairing-transport`). -/
theorem NA_inv (rp : (i : ℕ) → I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) (ZMod I.p))
    (hrp : I.base.RepOK (decFp I.p) rp) (h : I.base.H) :
    ∀ t ∈ NA (p := I.p) I.base.dims I.base.P,
      tensorAct (Xc I rp 0 h) (Xc I rp 1 h) (Xc I rp 2 h) t ∈ NA (p := I.p) I.base.dims I.base.P := by
  rw [← map_Psp hI]
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨I.base.L rp h *ᵥ v, ?_, arrDL_L hI rp h v⟩
  exact (hI.base.2.2.invariant rp hrp h).2 ⟨v, hv, rfl⟩

include hI in
theorem arrDL_triCoord (t : ℕ → ℕ → ℕ → ZMod I.p) :
    arrDL I (triCoord (I.d 1) (I.d 2) I.base.D t) =
      fun (a : Fin (I.base.d 0)) (b : Fin (I.base.d 1)) (c : Fin (I.base.d 2)) => t a b c := by
  funext a b c
  rw [arrDL_apply, vv]
  erw [dite_eq_left (lt_shapeDim I.base.d I.base.shape hI.shape a b c)]
  obtain ⟨hA, hB, hC⟩ := tIdxL_coords I.base.dims (a := a) b.2 c.2
  simp only [tA, tB, tC, tIdxL, dd] at hA hB hC
  simp only [triCoord, PairingInst.d, QTMTInst.d]
  rw [hA, hB, hC]

theorem mem_range₀ (a₀ : ℕ) {B : Matrix (Fin (I.d 1)) (Fin (I.d 2)) (ZMod I.p)}
    (hB : B ∈ Submodule.span (ZMod I.p) (Set.range (β₀ I))) :
    (fun (a : Fin (I.d 0)) (b : Fin (I.d 1)) (c : Fin (I.d 2)) => if (a : ℕ) = a₀ then B b c else 0) ∈
      LinearMap.range (phiLin (β₀ I) (β₁ I) (β₂ I)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hB
  obtain ⟨cf, rfl⟩ := hB
  refine ⟨(Matrix.of fun l x => if (x : ℕ) = a₀ then cf l else 0, 0, 0), ?_⟩
  funext a b c
  simp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk, insT, Matrix.transpose_apply,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  split_ifs with h
  · simp [Matrix.of_apply, h]
  · simp [Matrix.of_apply, h]

theorem mem_range₁ (b₀ : ℕ) {B : Matrix (Fin (I.d 0)) (Fin (I.d 2)) (ZMod I.p)}
    (hB : B ∈ Submodule.span (ZMod I.p) (Set.range (β₁ I))) :
    (fun (a : Fin (I.d 0)) (b : Fin (I.d 1)) (c : Fin (I.d 2)) => if (b : ℕ) = b₀ then B a c else 0) ∈
      LinearMap.range (phiLin (β₀ I) (β₁ I) (β₂ I)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hB
  obtain ⟨cf, rfl⟩ := hB
  refine ⟨(0, Matrix.of fun l x => if (x : ℕ) = b₀ then cf l else 0, 0), ?_⟩
  funext a b c
  simp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk, insT, Matrix.transpose_apply,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  split_ifs with h
  · simp [Matrix.of_apply, h]
  · simp [Matrix.of_apply, h]

theorem mem_range₂ (c₀ : ℕ) {B : Matrix (Fin (I.d 0)) (Fin (I.d 1)) (ZMod I.p)}
    (hB : B ∈ Submodule.span (ZMod I.p) (Set.range (β₂ I))) :
    (fun (a : Fin (I.d 0)) (b : Fin (I.d 1)) (c : Fin (I.d 2)) => if (c : ℕ) = c₀ then B a b else 0) ∈
      LinearMap.range (phiLin (β₀ I) (β₁ I) (β₂ I)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hB
  obtain ⟨cf, rfl⟩ := hB
  refine ⟨(0, 0, Matrix.of fun l x => if (x : ℕ) = c₀ then cf l else 0), ?_⟩
  funext a b c
  simp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk, insT, Matrix.transpose_apply,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  split_ifs with h
  · simp [Matrix.of_apply, h]
  · simp [Matrix.of_apply, h]

include hI in
/-- **`N ≤ im φ`** (`cubic:pairing-transport`), in the coordinates `(a, b, c)`. -/
theorem NA_le_range :
    NA (p := I.p) I.base.dims I.base.P ≤ LinearMap.range (phiLin (β₀ I) (β₁ I) (β₂ I)) := by
  intro t ht
  rw [← map_Psp hI] at ht
  obtain ⟨v, hv, rfl⟩ := ht
  suffices hle : I.base.Psp (decFp I.p) ≤
      Submodule.comap (arrDL I) (LinearMap.range (phiLin (β₀ I) (β₁ I) (β₂ I))) from hle hv
  refine hI.N_le.trans ?_
  rw [PairingInst.pairingImage, Submodule.span_le]
  rintro w ((⟨a₀, -, β, hβ, rfl⟩ | ⟨b₀, -, β, hβ, rfl⟩) | ⟨c₀, -, β, hβ, rfl⟩)
  · rw [SetLike.mem_coe, Submodule.mem_comap, arrDL_triCoord hI]
    have hB : decMat (decFp I.p) (I.d 1) (I.d 2) β ∈ Submodule.span (ZMod I.p) (Set.range (β₀ I)) := by
      rw [span₀]; exact Submodule.subset_span ⟨β, hβ, rfl⟩
    convert mem_range₀ a₀ hB using 1
    rfl
  · rw [SetLike.mem_coe, Submodule.mem_comap, arrDL_triCoord hI]
    have hB : decMat (decFp I.p) (I.d 0) (I.d 2) β ∈ Submodule.span (ZMod I.p) (Set.range (β₁ I)) := by
      rw [span₁]; exact Submodule.subset_span ⟨β, hβ, rfl⟩
    convert mem_range₁ b₀ hB using 1
    rfl
  · rw [SetLike.mem_coe, Submodule.mem_comap, arrDL_triCoord hI]
    have hB : decMat (decFp I.p) (I.d 0) (I.d 1) β ∈ Submodule.span (ZMod I.p) (Set.range (β₂ I)) := by
      rw [span₂]; exact Submodule.subset_span ⟨β, hβ, rfl⟩
    convert mem_range₂ c₀ hB using 1
    rfl

end TArr

end GroupIso.ThreeTensor.Alg3
