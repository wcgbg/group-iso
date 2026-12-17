import GroupIso.Classical.OddWhole.ExtBase

/-!
# The basic modules of a derived classical group are irreducible

Helpers for `GroupIso.Classical.odd_image_sameFactor` (`family:odd-image`: "the natural
modules of the classical groups are absolutely irreducible"), namespace
`GroupIso.Classical.W4OddR`. A copy of the first part of `Classical/P6bPrSteps/Irred.lean`
(`clForm_irr_cent`, `clForm_twistDual_irr_cent`), which cannot be imported here: that file lies
above `family:odd-image` in the import order. The root-element arguments are
`GroupIso.Deg2.R2bIndex.sl_irreducible`, `sp_irreducible`, `su_irreducible`, `omega_irreducible`
and `GroupIso.MatrixGroup.LCCent.sl_scalar`, `sp_scalar`, `su_scalar`, `omega_scalar`. No
citation is needed.
-/

namespace GroupIso.Classical.W4OddR

open Matrix Module GroupIso.Classical

/-- Every matrix commuting with the family is scalar. -/
def CentFam {K : Type*} [Field K] {n : ℕ} {ι : Type*} (M : ι → Matrix (Fin n) (Fin n) K) :
    Prop :=
  ∀ C : Matrix (Fin n) (Fin n) K, (∀ i, M i * C = C * M i) → ∃ c : K, C = c • 1

/-- The dual family `g ↦ (g⁻¹)ᵀ` of an irreducible group of matrices is irreducible: the
orthogonal complement `{w : w · u = 0 for u ∈ U}` of a dual-invariant `U` is invariant. -/
theorem irredFam_dual {K : Type*} [Field K] {n : ℕ} (T : Subgroup (GL (Fin n) K))
    (hI : P6Ext.IrredFam fun g : T => ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) :
    P6Ext.IrredFam fun g : T =>
      ((((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ := by
  intro U hU
  let Uperp : Submodule K (Fin n → K) :=
    { carrier := {w | ∀ u ∈ U, w ⬝ᵥ u = 0}
      add_mem' := fun {w w'} hw hw' u hu => by rw [add_dotProduct, hw u hu, hw' u hu, add_zero]
      zero_mem' := fun u _ => zero_dotProduct u
      smul_mem' := fun c w hw u hu => by rw [smul_dotProduct, hw u hu, smul_zero] }
  have hperp : ∀ g : T, ∀ w ∈ Uperp,
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w ∈ Uperp := by
    intro g w hw u hu
    have hgu : ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ u ∈ U := by
      have := hU g⁻¹ u hu
      simpa using this
    rw [← vecMul_transpose, ← dotProduct_mulVec]
    exact hw _ hgu
  rcases hI Uperp hperp with h | h
  · right
    by_contra hne
    obtain ⟨f, hf0, hUf⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.2 hne)
    let w : Fin n → K := fun i => f fun j => if i = j then 1 else 0
    have hw : ∀ u, w ⬝ᵥ u = f u := fun u => by
      rw [LinearMap.pi_apply_eq_sum_univ f u, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, mul_comm]
    have hwU : w ∈ Uperp := fun u hu => by rw [hw]; exact hUf hu
    rw [h] at hwU
    have hw0 : w = 0 := (Submodule.mem_bot K).1 hwU
    apply hf0
    apply LinearMap.ext
    intro u
    rw [← hw, hw0, zero_dotProduct, LinearMap.zero_apply]
  · left
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    funext i
    have : (Pi.single i 1 : Fin n → K) ∈ Uperp := h ▸ Submodule.mem_top
    have h1 := this u hu
    rw [single_one_dotProduct] at h1
    exact h1

/-- The dual family of a group of matrices with scalar commutant has scalar commutant. -/
theorem centFam_dual {K : Type*} [Field K] {n : ℕ} (T : Subgroup (GL (Fin n) K))
    (hC : CentFam fun g : T => ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) :
    CentFam fun g : T => ((((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ := by
  intro C hCg
  obtain ⟨c, hc⟩ := hC Cᵀ fun g => by
    have h := congrArg Matrix.transpose (hCg g⁻¹)
    simpa [Matrix.transpose_mul] using h.symm
  refine ⟨c, ?_⟩
  have := congrArg Matrix.transpose hc
  simpa using this

section Classical

variable {K : Type} [Field K]

/-- **The natural module of a valid derived classical group** of natural dimension at least `2`
and Witt index at least `4` is irreducible, with scalar commutant. -/
theorem clForm_irr_cent {n w₀ : ℕ} (F : ClForm K n) (hV : F.Valid) (hn : 2 ≤ n)
    (hw : 4 ≤ w₀) (hW : F.WittGE w₀) :
    P6Ext.IrredFam (fun g : F.derived => ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) ∧
      CentFam (fun g : F.derived => ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
  cases F with
  | linear =>
    have hT : ((ClForm.linear : ClForm K n).derived : Set (GL (Fin n) K)) =
        {g : GL (Fin n) K | (g : Matrix (Fin n) (Fin n) K).det = 1} := by
      ext g
      simp only [ClForm.derived, slG, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq]
      rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
    exact ⟨fun U hU => GroupIso.Deg2.R2bIndex.sl_irreducible hn hT U
        fun g hg v hv => hU ⟨g, hg⟩ v hv,
      fun C hC => GroupIso.MatrixGroup.LCCent.sl_scalar hT fun g hg => hC ⟨g, hg⟩⟩
  | symplectic J =>
    obtain ⟨hskew, hdiag, hdet⟩ := hV
    have hT : ((ClForm.symplectic J : ClForm K n).derived : Set (GL (Fin n) K)) =
        {g : GL (Fin n) K | (g : Matrix (Fin n) (Fin n) K)ᵀ * J * g = J} := by
      ext g
      have e : (g : Matrix (Fin n) (Fin n) K).map (RingHom.id K) = g := by ext; rfl
      change ((g : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J * g = J ↔ _
      rw [e]
      rfl
    exact ⟨fun U hU => GroupIso.Deg2.R2bIndex.sp_irreducible hdet hskew hdiag hT U
        fun g hg v hv => hU ⟨g, hg⟩ v hv,
      fun C hC => GroupIso.MatrixGroup.LCCent.sp_scalar (by omega) hdet hskew hdiag hT
        fun g hg => hC ⟨g, hg⟩⟩
  | unitary σ H =>
    obtain ⟨W, hW', hWa⟩ := hW
    obtain ⟨hσ1, hσ2, hH, hdet⟩ := hV
    have hT : ((ClForm.unitary σ H : ClForm K n).derived : Set (GL (Fin n) K)) =
        {g : GL (Fin n) K | (g : Matrix (Fin n) (Fin n) K).det = 1 ∧
          ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * g = H} := by
      ext g
      simp only [ClForm.derived, suG, uG, slG, SetLike.mem_coe, Subgroup.mem_inf,
        MonoidHom.mem_ker, Set.mem_ofPred_eq]
      rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, and_comm]
      rfl
    have hW2 : 2 ≤ finrank K W := by omega
    exact ⟨fun U hU => GroupIso.Deg2.R2bIndex.su_irreducible hσ1 (RingEquiv.ext hσ2) hdet hH
        (w := 2) (by norm_num) ⟨W, hW2, fun x hx y hy => hWa x hx y hy⟩ hT U
        fun g hg v hv => hU ⟨g, hg⟩ v hv,
      fun C hC => GroupIso.MatrixGroup.LCCent.su_scalar hσ1 (RingEquiv.ext hσ2) hdet hH hW2
        (fun x hx y hy => hWa x hx y hy) hT fun g hg => hC ⟨g, hg⟩⟩
  | orthogonal Q =>
    obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
    set M : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix₂' K B with hM
    have hBM : ∀ x y, x ⬝ᵥ M *ᵥ y = B x y := fun x y => by
      rw [← Matrix.toLinearMap₂'_apply', hM, Matrix.toLinearMap₂'_toMatrix']
    have hQ : ∀ x, GroupIso.MatrixGroup.quadForm M x = Q x := fun x => by
      rw [GroupIso.MatrixGroup.quadForm, hBM, ← hB]
      rfl
    have hpol : ∀ x y, QuadraticMap.polar Q x y = x ⬝ᵥ (M + Mᵀ) *ᵥ y := fun x y => by
      rw [QuadraticMap.polar, ← hQ, ← hQ, ← hQ]
      simp only [GroupIso.MatrixGroup.quadForm, add_mulVec, dotProduct_add, mulVec_add,
        add_dotProduct]
      have : x ⬝ᵥ Mᵀ *ᵥ y = y ⬝ᵥ M *ᵥ x := by
        rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
      rw [this]
      ring
    have hunit : IsUnit (M + Mᵀ).det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
      refine hv (hV.2 v fun w => ?_)
      change QuadraticMap.polar Q w v = 0
      rw [hpol, hMv, dotProduct_zero]
    have horth : oG Q = GroupIso.MatrixGroup.orthSub M := by
      ext g
      change (∀ v, Q _ = Q v) ↔ ∀ x, GroupIso.MatrixGroup.quadForm M _ =
        GroupIso.MatrixGroup.quadForm M x
      simp only [hQ]
    have hT : (ClForm.orthogonal Q : ClForm K n).derived =
        ⁅GroupIso.MatrixGroup.orthSub M, GroupIso.MatrixGroup.orthSub M⁆ := by
      simp only [ClForm.derived, omegaG, horth]
    obtain ⟨W, hW', hWs⟩ := hW
    have hWs' : ∀ x ∈ W, GroupIso.MatrixGroup.quadForm M x = 0 := fun x hx => by
      rw [hQ]; exact hWs x hx
    have hW4 : 4 ≤ finrank K W := by omega
    exact ⟨fun U hU => GroupIso.Deg2.R2bIndex.omega_irreducible hunit ⟨W, by omega, hWs'⟩ hT U
        fun g hg v hv => hU ⟨g, hg⟩ v hv,
      fun C hC => GroupIso.MatrixGroup.LCCent.omega_scalar hunit hW4 hWs' hT
        fun g hg => hC ⟨g, hg⟩⟩

variable [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **The twisted and dual basic modules** of a valid derived classical group of natural
dimension at least `2` and Witt index at least `4` are irreducible, with scalar commutant. -/
theorem clForm_twistDual_irr_cent {n w₀ : ℕ} (F : ClForm K n) (hV : F.Valid) (hn : 2 ≤ n)
    (hw : 4 ≤ w₀) (hW : F.WittGE w₀) (r : ℕ) (d : Bool) :
    P6Ext.IrredFam (fun g : F.derived =>
        ((twistDualHom p n r d (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) ∧
      CentFam (fun g : F.derived =>
        ((twistDualHom p n r d (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
  obtain ⟨hI, hC⟩ := clForm_irr_cent F hV hn hw hW
  set φ := iterateFrobenius K p r
  have hφ : Function.Bijective φ :=
    ⟨φ.injective, Finite.surjective_of_injective φ.injective⟩
  -- the inverse of the twist, entrywise
  let ψ : K → K := fun x => (hφ.2 x).choose
  have hψ : ∀ x, φ (ψ x) = x := fun x => (hφ.2 x).choose_spec
  -- a matrix commuting with a twisted family is the twist of one commuting with the family
  have hCtw : ∀ {ι : Type} (N : ι → Matrix (Fin n) (Fin n) K), CentFam N →
      CentFam fun i => (N i).map φ := by
    intro ι N hN C hCN
    set C' : Matrix (Fin n) (Fin n) K := C.map ψ
    have hCC' : C'.map φ = C := by ext i j; simp [C', hψ]
    obtain ⟨c, hc⟩ := hN C' fun i => by
      apply Matrix.map_injective hφ.1
      show (N i * C').map φ = (C' * N i).map φ
      rw [Matrix.map_mul, Matrix.map_mul, hCC']
      exact hCN i
    refine ⟨φ c, ?_⟩
    rw [← hCC', hc]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  cases d with
  | false =>
    have e : (fun g : F.derived =>
        ((twistDualHom p n r false (g : GL (Fin n) K) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K)) =
        fun g : F.derived => ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map φ := by
      funext g
      rfl
    rw [e]
    exact ⟨P6Ext.irredFam_map hφ hI, hCtw _ hC⟩
  | true =>
    have e : (fun g : F.derived =>
        ((twistDualHom p n r true (g : GL (Fin n) K) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K)) =
        fun g : F.derived => (((((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K))ᵀ).map φ := by
      funext g
      simp only [twistDualHom, ite_true, MonoidHom.coe_comp, Function.comp_apply, dualHom,
        MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk, ← map_inv]
      rw [Matrix.transpose_map]
      rfl
    rw [e]
    exact ⟨P6Ext.irredFam_map hφ (irredFam_dual _ hI), hCtw _ (centFam_dual _ hC)⟩

end Classical

end GroupIso.Classical.W4OddR
