import GroupIso.ThreeTensor.TTI2.Deep.G2.AltAbs
import GroupIso.ThreeTensor.TTI2.Deep.G2.AltMat

/-!
# Step G2 for an alternating component: the maps `S ⊗ 1 ⊗ 1`, `q`, `Σ ⊗ 1 ⊗ 1`, `K ⊗ 1 ⊗ 1`

`tensor:degree-two-exit`. For a call `I` of the form `Z = V_0 ⊗ V_1 ⊗ V_2`
and the presentation `J = altBase I k o` (`Z' = V_0 ⊗ V_1 ⊗ V_2` with the factor `k` replaced by
`R = F_p^a ⊗ F_p^m`), in the coordinates of triples of indices (`cI`, `cJ`):

* `Sl = S ⊗ 1 ⊗ 1 : Z → Z'`, `ql = E ⊗ 1 ⊗ 1 : Z' → Z`, `Sgl = Σ ⊗ 1 ⊗ 1 : Z' → W` and
  `Kl = K ⊗ 1 ⊗ 1` (all at the position `k`);
* `ql_Sl`, `Sgl_Sl`: `q S = 1` and `Σ S = 0` on the triple products (from `Sm_spec`);
* `Psp_alt`: `P' = ker Σ ∩ ker q` (the computed kernel basis spans `ker E ∩ ker Σ`, and
  `1 = S E + K G + X Σ`, `exists_decomp`);
* `decVec_liftZ`, `Nsp_alt`: the listed lifts decode to `Sl`, and `N' = S(N) + P'`.
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.W4Deep (Tri eG eG_apply eG_val)
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.MatrixGroup (AltRealOut DeletedPresentation GLin Vec tensLin)

section Dims

variable (I : QTMTInst) (k : ℕ) (o : AltRealOut)

/-- The factor dimensions of `Z'`. -/
def nJ : ℕ → ℕ := fun i => (altBase I k o).d (GroupIso.W10DeepG2.sub I.dims.length k i)

/-- The factor dimensions of `W` (the target of `Σ ⊗ 1 ⊗ 1`). -/
def nW : ℕ → ℕ := fun i => if i = k then o.2.1 else I.d i

/-- The factor dimensions of the source of `K ⊗ 1 ⊗ 1`. -/
def nK : ℕ → ℕ := fun i => if i = k then (kerCols I.field.p (I.d k) o).length else I.d i

variable {I k o}

theorem altBase_d_ne {i : ℕ} (hi : i ≠ I.dims.length) : (altBase I k o).d i = I.d i := by
  simp only [QTMTInst.d, altBase]
  rcases lt_or_gt_of_ne hi with h | h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem altBase_d_s : (altBase I k o).d I.dims.length = o.1 * o.2.1 := by
  simp [QTMTInst.d, altBase]

theorem nJ_eq (hs : 3 ≤ I.dims.length) {i : ℕ} (hi : i < 3) :
    nJ I k o i = if i = k then o.1 * o.2.1 else I.d i := by
  unfold nJ GroupIso.W10DeepG2.sub
  split_ifs with h
  · exact altBase_d_s
  · exact altBase_d_ne (by omega)

theorem nJ_k (hs : 3 ≤ I.dims.length) (hk : k < 3) : nJ I k o k = o.1 * o.2.1 := by
  rw [nJ_eq hs hk]; simp

theorem nJ_ne (hs : 3 ≤ I.dims.length) {i : ℕ} (hi : i < 3) (hik : i ≠ k) :
    nJ I k o i = I.d i := by
  rw [nJ_eq hs hi]; simp [hik]

theorem nW_k : nW I k o k = o.2.1 := by simp [nW]

theorem nK_k : nK I k o k = (kerCols I.field.p (I.d k) o).length := by simp [nK]

theorem nW_le (hs : 3 ≤ I.dims.length) {i : ℕ} (hi : i < 3) (hik : i ≠ k) :
    nW I k o i = nJ I k o i := by
  rw [nJ_ne hs hi hik]; simp [nW, hik]

theorem nK_le (hs : 3 ≤ I.dims.length) {i : ℕ} (hi : i < 3) (hik : i ≠ k) :
    nK I k o i = nJ I k o i := by
  rw [nJ_ne hs hi hik]; simp [nK, hik]

end Dims

/-! ### Coordinates -/

section Coord

variable {I : QTMTInst} (hsh : I.shape = rootShape) {k : ℕ} {o : AltRealOut} {F : Type*}
  [CommRing F]

theorem D_root (hsh : I.shape = rootShape) : I.D = shapeDim I.d rootShape := by
  rw [QTMTInst.D, hsh]

/-- The coordinates of `Z`. -/
noncomputable def cI (F : Type*) [CommRing F] (hsh : I.shape = rootShape) :
    (Fin I.D → F) ≃ₗ[F] (Tri I.d → F) :=
  LinearEquiv.funCongrLeft F F ((eG I.d).trans (finCongr (D_root hsh).symm))

/-- The coordinates of `Z'`. -/
noncomputable def cJ (F : Type*) [CommRing F] (I : QTMTInst) (k : ℕ) (o : AltRealOut) :
    (Fin (altBase I k o).D → F) ≃ₗ[F] (Tri (nJ I k o) → F) :=
  LinearEquiv.funCongrLeft F F (eG (nJ I k o))

theorem cJ_apply (u : Fin (altBase I k o).D → F) (c : Tri (nJ I k o)) :
    cJ F I k o u c = u (eG (nJ I k o) c) := rfl

end Coord

/-! ### The maps -/

section Maps

variable {I : QTMTInst} (hsh : I.shape = rootShape) (k : ℕ) (o : AltRealOut)

local notation "Fp" => ZMod I.field.p

/-- `S ⊗ 1 ⊗ 1 : Z → Z'`. -/
noncomputable def Sl : (Fin I.D → Fp) →ₗ[Fp] (Fin (altBase I k o).D → Fp) :=
  (cJ Fp I k o).symm.toLinearMap ∘ₗ
    tmapN (posN k (rv (Sm I.field.p (I.d k) o))) (nJ I k o) I.d ∘ₗ (cI Fp hsh).toLinearMap

/-- `q = E ⊗ 1 ⊗ 1 : Z' → Z`. -/
noncomputable def ql : (Fin (altBase I k o).D → Fp) →ₗ[Fp] (Fin I.D → Fp) :=
  (cI Fp hsh).symm.toLinearMap ∘ₗ
    tmapN (posN k (rv (Em I.field.p (I.d k) o))) I.d (nJ I k o) ∘ₗ (cJ Fp I k o).toLinearMap

/-- `Σ ⊗ 1 ⊗ 1 : Z' → W`. -/
noncomputable def Sgl : (Fin (altBase I k o).D → Fp) →ₗ[Fp] (Tri (nW I k o) → Fp) :=
  tmapN (posN k (rv (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) Fp))) (nW I k o)
    (nJ I k o) ∘ₗ (cJ Fp I k o).toLinearMap

/-- `K ⊗ 1 ⊗ 1`. -/
noncomputable def Kl : (Tri (nK I k o) → Fp) →ₗ[Fp] (Fin (altBase I k o).D → Fp) :=
  (cJ Fp I k o).symm.toLinearMap ∘ₗ
    tmapN (posN k (rv (Km I.field.p (I.d k) o))) (nJ I k o) (nK I k o)

end Maps

/-! ### The identities `q S = 1`, `Σ S = 0`, `q K = 0`, `Σ K = 0` -/

section Ident

variable {I : QTMTInst} (hsh : I.shape = rootShape) {k : ℕ} {o : AltRealOut}
  [Fact I.field.p.Prime] (hs : 3 ≤ I.dims.length) (hk : k < 3)

include hs hk

theorem ql_Sl (hES : Em I.field.p (I.d k) o * Sm I.field.p (I.d k) o = 1) (v : Fin I.D → _) :
    ql hsh k o (Sl hsh k o v) = v := by
  simp only [Sl, ql, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [tmapN_pos_comp hk (fun i hi hik => (nJ_ne hs hi hik).ge) _ _ rfl (nJ_k hs hk) rfl, hES,
    tmapN_pos_one hk rfl, LinearEquiv.symm_apply_apply]

theorem Sgl_Sl (hSS : (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod I.field.p)) *
    Sm I.field.p (I.d k) o = 0) (v : Fin I.D → _) :
    Sgl k o (Sl hsh k o v) = 0 := by
  simp only [Sl, Sgl, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [tmapN_pos_comp hk (fun i hi hik => (nW_le hs hi hik).le) _ _ nW_k (nJ_k hs hk)
    rfl, hSS, tmapN_pos_zero hk]

theorem ql_Kl (hEK : Em I.field.p (I.d k) o * Km I.field.p (I.d k) o = 0) (w : Tri (nK I k o) → _) :
    ql hsh k o (Kl k o w) = 0 := by
  simp only [Kl, ql, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [tmapN_pos_comp hk (fun i hi hik => (nJ_ne hs hi hik).ge) _ _ rfl (nJ_k hs hk)
    nK_k, hEK, tmapN_pos_zero hk, map_zero]

theorem Sgl_Kl (hSK : (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod I.field.p)) *
    Km I.field.p (I.d k) o = 0) (w : Tri (nK I k o) → _) :
    Sgl k o (Kl k o w) = 0 := by
  simp only [Kl, Sgl, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [tmapN_pos_comp hk (fun i hi hik => (nW_le hs hi hik).le) _ _ nW_k (nJ_k hs hk)
    nK_k, hSK, tmapN_pos_zero hk]

/-- **A vector killed by `Σ ⊗ 1 ⊗ 1` and by `q` is in the image of `K ⊗ 1 ⊗ 1`**, from
`1 = S E + K G + X Σ`. -/
theorem exists_Kl {G : Matrix (Fin (kerCols I.field.p (I.d k) o).length) (Fin (o.1 * o.2.1))
      (ZMod I.field.p)} {X : Matrix (Fin (o.1 * o.2.1)) (Fin o.2.1) (ZMod I.field.p)}
    (hdec : Sm I.field.p (I.d k) o * Em I.field.p (I.d k) o + Km I.field.p (I.d k) o * G +
      X * sumMat = 1)
    {u : Fin (altBase I k o).D → ZMod I.field.p} (h1 : Sgl k o u = 0) (h2 : ql hsh k o u = 0) :
    ∃ w, Kl k o w = u := by
  set u' := cJ (ZMod I.field.p) I k o u
  have hE : tmapN (posN k (rv (Em I.field.p (I.d k) o))) I.d (nJ I k o) u' = 0 := by
    have := congrArg (cI (ZMod I.field.p) hsh) h2
    simpa [ql] using this
  have hS : tmapN (posN k (rv (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod I.field.p))))
      (nW I k o) (nJ I k o) u' = 0 := h1
  refine ⟨tmapN (posN k (rv G)) (nK I k o) (nJ I k o) u', ?_⟩
  apply (cJ (ZMod I.field.p) I k o).injective
  simp only [Kl, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have e1 := tmapN_pos_one hk (nJ_k hs hk) u'
  rw [← hdec, tmapN_pos_add hk, tmapN_pos_add hk,
    ← tmapN_pos_comp hk (fun i hi hik => (nJ_ne hs hi hik).le) _ _ (nJ_k hs hk) rfl (nJ_k hs hk),
    ← tmapN_pos_comp hk (fun i hi hik => (nK_le hs hi hik).ge) _ _ (nJ_k hs hk) nK_k
      (nJ_k hs hk),
    ← tmapN_pos_comp hk (fun i hi hik => (nW_le hs hi hik).ge) _ _ (nJ_k hs hk) nW_k
      (nJ_k hs hk), hE, hS, map_zero, map_zero, zero_add, add_zero] at e1
  exact e1

end Ident

end GroupIso.W11DeepG2
