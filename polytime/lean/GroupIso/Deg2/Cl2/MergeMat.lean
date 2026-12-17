import GroupIso.Deg2.Cl2.MergeRep

/-!
# The merge of the classical solver: the change of coordinates

For the proof of `Cl2.merge_rewrite` (`sec:deg2-classical`, `app:classical-transporter`). The change of coordinates
of `Z` is the tensor matrix `M` of the factor matrices `A₁ a`: `T` at a removed space `k` (with
`T : V_k → V_i^*`), and the identity elsewhere; a dual factor `V_k^*` uses `T^{-t}`.

* `decMat_chg`: the listed matrix `chg` of the algorithm decodes to `M`;
* `M_inv`: `M` is invertible;
* `intertw`: `M L_h = L^B_h M`, where `B a = A₁ a ρ_a(h) A₁ a⁻¹`;
* `newL_heq`: the action `L'_h` of the merged instance, with the representations `newRep ρ`, is
  `L^B_h` (up to the identification of the equal dimensions `D' = D`): at a kept space it is
  `ρ_a(h)`, and a factor `V_k^{(δ)}` becomes `V_i^{(¬δ)}`, where `T ρ_k(h) T^{-1} = ρ_i(h)^{-t}`
  (`rel_all`).
-/

namespace GroupIso.Deg2.W3Cl

open GroupIso.GroupIsoSec.CohomAlg2 GroupIso.Deg2.Cl2 Matrix

section Mat

variable (I : ClassicalQTMTInst) (md : MergeData)

local notation "pp" => I.qtmt.field.p
local notation "nn" => I.qtmt.dims.length
local notation "dd" => I.qtmt.d

/-- The decoded listed factor matrices of the change of coordinates. -/
noncomputable def A0 (a : ℕ) : Matrix (Fin (dd a)) (Fin (dd a)) (ZMod pp) :=
  decMat (decFp pp) (dd a) (dd a) ((asOf pp I.qtmt.dims md).getD a [])

/-- The factor matrices of the change of coordinates (the identity outside the argument spaces). -/
noncomputable def A1 (a : ℕ) : Matrix (Fin (dd a)) (Fin (dd a)) (ZMod pp) :=
  if a < nn then A0 I md a else 1

/-- The change of coordinates of `Z`. -/
noncomputable def MM : Matrix (Fin I.qtmt.D) (Fin I.qtmt.D) (ZMod pp) :=
  shapeMat pp dd (A1 I md) I.qtmt.shape

variable {I md}

theorem asOf_getD_lt {a : ℕ} (ha : a < nn) :
    (asOf pp I.qtmt.dims md).getD a [] =
      if remB md a then (entOf md a).2.2 else idMatP pp (dd a) :=
  getD_map_range _ _ ha

theorem aisOf_getD_lt {a : ℕ} (ha : a < nn) :
    (aisOf pp I.qtmt.dims md).getD a [] =
      if remB md a then matInvP pp (dd a) (entOf md a).2.2 else idMatP pp (dd a) :=
  getD_map_range _ _ ha

theorem decMat_nil {K : Type*} [CommRing K] (dec : FElt → K) (h0 : dec [] = 0) (m n : ℕ) :
    decMat dec m n [] = 0 := by
  ext i j
  exact h0

theorem entOf_eq (hmd : MergeOK I md) {e : ℕ × ℕ × FMat} (he : e ∈ md) : entOf md e.1 = e := by
  have hr : remB md e.1 = true := remB_iff.2 ⟨e, he, rfl⟩
  obtain ⟨h1, h2⟩ := entOf_spec hr
  exact List.inj_on_of_nodup_map hmd.2.1 h1 he h2

theorem sq_inv {K : Type*} [CommRing K] {m n : ℕ} (e : m = n) (dec : FElt → K) (T : FMat)
    (T' : Matrix (Fin n) (Fin m) K) (h1 : T' * decMat dec m n T = 1)
    (h2 : decMat dec m n T * T' = 1) :
    ∃ B : Matrix (Fin n) (Fin n) K, B * decMat dec n n T = 1 ∧ decMat dec n n T * B = 1 := by
  subst e
  exact ⟨T', h1, h2⟩

/-- At a removed space `k = e.1`, the factor matrix is invertible. -/
theorem rem_inv (hp : Nat.Prime pp) (hmd : MergeOK I md) {e : ℕ × ℕ × FMat} (he : e ∈ md) :
    ∃ B : Matrix (Fin (dd e.1)) (Fin (dd e.1)) (ZMod pp),
      B * decMat (decFp pp) (dd e.1) (dd e.1) e.2.2 = 1 ∧
        decMat (decFp pp) (dd e.1) (dd e.1) e.2.2 * B = 1 := by
  obtain ⟨⟨T', h1, h2⟩, -⟩ := hmd.2.2 e he
  exact sq_inv (dim_partner hp hmd he) _ _ T' h1 h2

variable [hpf : Fact (I.qtmt.field.p).Prime]

theorem A0_kept {a : ℕ} (ha : a < nn) (hr : remB md a = false) : A0 I md a = 1 := by
  rw [A0, asOf_getD_lt ha, hr]
  exact decMat_idMatP _

omit hpf in
theorem A0_rem (hmd : MergeOK I md) {e : ℕ × ℕ × FMat} (he : e ∈ md) :
    A0 I md e.1 = decMat (decFp pp) (dd e.1) (dd e.1) e.2.2 := by
  have hr : remB md e.1 = true := remB_iff.2 ⟨e, he, rfl⟩
  rw [A0, asOf_getD_lt (lt_of_remB hmd hr), hr, entOf_eq hmd he]
  rfl

/-- The listed factor matrices and their listed inverses decode correctly. -/
theorem facOK (hmd : MergeOK I md) :
    FacOK pp I.qtmt.dims (asOf pp I.qtmt.dims md) (aisOf pp I.qtmt.dims md) (A0 I md) := by
  intro k
  refine ⟨rfl, ?_⟩
  change decMat (decFp pp) (dd k) (dd k) ((aisOf pp I.qtmt.dims md).getD k []) = (A0 I md k)⁻¹
  by_cases hk : k < nn
  · rw [aisOf_getD_lt hk]
    by_cases hr : remB md k = true
    · obtain ⟨he, h1⟩ := entOf_spec hr
      have := rem_inv hpf.out hmd he
      rw [h1] at this
      obtain ⟨B, -, hB⟩ := this
      simp only [hr, ↓reduceIte]
      rw [A0, asOf_getD_lt hk]
      simp only [hr, ↓reduceIte]
      exact decMat_matInvP _ _ hB
    · rw [Bool.not_eq_true] at hr
      rw [A0_kept hk hr, inv_one]
      simp only [hr, Bool.false_eq_true, ↓reduceIte]
      exact decMat_idMatP _
  · have hk' : nn ≤ k := Nat.le_of_not_lt hk
    rw [A0, List.getD_eq_default _ _ (by simpa [aisOf] using hk'),
      List.getD_eq_default _ _ (by simpa [asOf] using hk'), decMat_nil _ (by simp [decFp]),
      Matrix.inv_zero]

theorem A1_isUnit (hmd : MergeOK I md) (a : ℕ) : IsUnit (A1 I md a).det := by
  by_cases ha : a < nn
  · rw [A1]
    simp only [ha, ↓reduceIte]
    by_cases hr : remB md a = true
    · obtain ⟨he, h1⟩ := entOf_spec hr
      have key : IsUnit (A0 I md (entOf md a).1).det := by
        obtain ⟨B, hB, -⟩ := rem_inv hpf.out hmd he
        rw [← A0_rem hmd he] at hB
        exact Matrix.isUnit_det_of_left_inverse hB
      rw [h1] at key
      exact key
    · rw [Bool.not_eq_true] at hr
      rw [A0_kept ha hr]
      simp
  · rw [A1]
    simp only [ha, ↓reduceIte]
    simp

omit hpf in
theorem shapeMat_congr {K : Type*} [CommRing K] (p : ℕ) {d : ℕ → ℕ}
    {M M' : (a : ℕ) → Matrix (Fin (d a)) (Fin (d a)) K} (Z : TensorShape)
    (h : ∀ c ∈ Z, ∀ f ∈ c, M f.idx = M' f.idx) : shapeMat p d M Z = shapeMat p d M' Z := by
  induction Z with
  | nil => rfl
  | cons c Z ih =>
    have hc : compMat p d M c = compMat p d M' c := by
      have hc := h c (List.mem_cons_self ..)
      clear h ih
      induction c with
      | nil => rfl
      | cons f c ihc =>
        change kron (factorMat p d M f) (compMat p d M c) =
          kron (factorMat p d M' f) (compMat p d M' c)
        rw [ihc (fun f' hf' => hc f' (List.mem_cons_of_mem _ hf'))]
        congr 1
        unfold factorMat
        rw [hc f (List.mem_cons_self ..)]
    change blockSum (compMat p d M c) (shapeMat p d M Z) =
      blockSum (compMat p d M' c) (shapeMat p d M' Z)
    rw [hc, ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]

/-- **The listed change of coordinates decodes to `M`.** -/
theorem decMat_chg (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md)
    (hx : I.qtmt.x.length = I.qtmt.D) :
    decMat (decFp pp) I.qtmt.D I.qtmt.D (chg I md) = MM I md := by
  rw [chg, chgMat, hx]
  refine (decMat_tensorMatP' (facOK hmd) I.qtmt.shape).trans ?_
  refine shapeMat_congr _ _ fun c hc f hf => ?_
  rw [A1]
  simp only [hv.factors c hc f hf, ↓reduceIte]
  rfl

/-- The inverse of the change of coordinates. -/
noncomputable def MMinv : Matrix (Fin I.qtmt.D) (Fin I.qtmt.D) (ZMod pp) :=
  shapeMat pp dd (fun a => (A1 I md a)⁻¹) I.qtmt.shape

theorem MM_mul_inv (hmd : MergeOK I md) : MM I md * MMinv (I := I) (md := md) = 1 := by
  have := (shapeMat_mul (p := pp) (d := dd) (A1 I md) (fun a => (A1 I md a)⁻¹) I.qtmt.shape).symm
  simp only [Matrix.mul_nonsing_inv _ (A1_isUnit hmd _)] at this
  rw [shapeMat_one] at this
  exact this

theorem inv_mul_MM (hmd : MergeOK I md) : MMinv (I := I) (md := md) * MM I md = 1 := by
  have := (shapeMat_mul (p := pp) (d := dd) (fun a => (A1 I md a)⁻¹) (A1 I md) I.qtmt.shape).symm
  simp only [Matrix.nonsing_inv_mul _ (A1_isUnit hmd _)] at this
  rw [shapeMat_one] at this
  exact this

/-- The conjugated factor matrices `B a = A₁ a ρ_a(h) A₁ a⁻¹`. -/
noncomputable def BB (ρ : Cl.Reps I.qtmt) (h : I.qtmt.H) (a : ℕ) :
    Matrix (Fin (dd a)) (Fin (dd a)) (ZMod pp) :=
  A1 I md a * ρ a h * (A1 I md a)⁻¹

/-- The action `L^B_h` with the conjugated factor matrices. -/
noncomputable def LB (ρ : Cl.Reps I.qtmt) (h : I.qtmt.H) :
    Matrix (Fin I.qtmt.D) (Fin I.qtmt.D) (ZMod pp) :=
  shapeMat pp dd (BB (I := I) (md := md) ρ h) I.qtmt.shape

/-- **The change of coordinates intertwines**: `L^B_h M = M L_h`. -/
theorem intertw (hmd : MergeOK I md) (ρ : Cl.Reps I.qtmt) (h : I.qtmt.H) :
    LB (I := I) (md := md) ρ h * MM I md = MM I md * I.qtmt.L ρ h := by
  have h1 := (shapeMat_mul (p := pp) (d := dd) (BB (I := I) (md := md) ρ h) (A1 I md)
    I.qtmt.shape).symm
  have h2 := (shapeMat_mul (p := pp) (d := dd) (A1 I md) (fun a => ρ a h) I.qtmt.shape).symm
  have e : (fun a => BB (I := I) (md := md) ρ h a * A1 I md a) = fun a => A1 I md a * ρ a h := by
    funext a
    rw [BB, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (A1_isUnit hmd _), Matrix.mul_one]
  rw [e] at h1
  exact h1.trans h2.symm

end Mat

end GroupIso.Deg2.W3Cl
