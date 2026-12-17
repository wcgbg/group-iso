import GroupIso.Classical.PrCubB.Witt
import GroupIso.Classical.OddWhole.ExtBase
import GroupIso.MatrixGroup.LC.CentSU
import GroupIso.MatrixGroup.LC.CentOmega
import GroupIso.MatrixGroup.Nonalt.Omega

/-!
# The basic modules of a derived classical group: irreducible with scalar commutant

Helpers for `GroupIso.Classical.binary_pairingMap_injective` (`tensor:binary-cubic-invariants`), namespace
`GroupIso.Classical.P6bPrCubB`. Over a finite field, for a valid form and natural dimension at
least `10` (no Witt-index hypothesis):

* `clForm_irr_cent`: the natural module of `F.derived` is irreducible and every matrix commuting
  with `F.derived` is scalar. The root-element arguments are `GroupIso.Deg2.R2bIndex.sl_irreducible`,
  `sp_irreducible`, `su_irreducible`, `omega_irreducible` and `GroupIso.MatrixGroup.LCCent.sl_scalar`,
  `sp_scalar`, `su_scalar`, `omega_scalar`; their Witt-index hypotheses (at most `4`) hold because a
  finite Hermitian space has Witt index at least `(n - 1)/2` (`unitary_ts_large`) and a finite
  quadratic space at least `(n - 2)/2` (`GroupIso.Deg2.R2b.omega_witt`, Chevalley–Warning).
* `clForm_twistDual_irr_cent`: the same for the Frobenius twists and duals `V^{[r]}`, `V^{[r]*}`
  (`P6Ext.irredFam_map`; a matrix commuting with the twisted family is the twist of one commuting
  with the family, and a matrix commuting with `g^{-T}` has transpose commuting with `g^{-1}`).
-/

namespace GroupIso.Classical.P6bPrCubB

open Matrix Module GroupIso.Classical

/-- Every matrix commuting with the family is scalar. -/
def CentFam {K : Type*} [Field K] {n : ℕ} {ι : Type*} (M : ι → Matrix (Fin n) (Fin n) K) :
    Prop :=
  ∀ C : Matrix (Fin n) (Fin n) K, (∀ i, M i * C = C * M i) → ∃ c : K, C = c • 1

section Classical

variable {K : Type} [Field K] [Fintype K]

/-- **The natural module of a valid derived classical group of dimension `≥ 10`** is irreducible,
with scalar commutant. -/
theorem clForm_irr_cent {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hn : 10 ≤ n) :
    P6Ext.IrredFam (fun g : F.derived => ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) ∧
      CentFam (fun g : F.derived => ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
  cases F with
  | linear =>
    have hT : ((ClForm.linear : ClForm K n).derived : Set (GL (Fin n) K)) =
        {g : GL (Fin n) K | (g : Matrix (Fin n) (Fin n) K).det = 1} := by
      ext g
      simp only [ClForm.derived, slG, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq]
      rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
    exact ⟨fun U hU => GroupIso.Deg2.R2bIndex.sl_irreducible (by omega) hT U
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
    obtain ⟨W, hW, hWa⟩ := unitary_ts_large σ H hV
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
        (w := 2) (by norm_num) ⟨W, hW2, fun x hx y hy => hW x hx y hy⟩ hT U
        fun g hg v hv => hU ⟨g, hg⟩ v hv,
      fun C hC => GroupIso.MatrixGroup.LCCent.su_scalar hσ1 (RingEquiv.ext hσ2) hdet hH hW2
        (fun x hx y hy => hW x hx y hy) hT fun g hg => hC ⟨g, hg⟩⟩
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
    obtain ⟨W, hWs, hWa⟩ := GroupIso.Deg2.R2b.omega_witt M
    have hW4 : 4 ≤ finrank K W := by omega
    exact ⟨fun U hU => GroupIso.Deg2.R2bIndex.omega_irreducible hunit ⟨W, by omega, hWs⟩ hT U
        fun g hg v hv => hU ⟨g, hg⟩ v hv,
      fun C hC => GroupIso.MatrixGroup.LCCent.omega_scalar hunit hW4 hWs hT
        fun g hg => hC ⟨g, hg⟩⟩

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **The twisted and dual basic modules** of a valid derived classical group of dimension
`≥ 10` are irreducible, with scalar commutant. -/
theorem clForm_twistDual_irr_cent {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hn : 10 ≤ n) (r : ℕ)
    (d : Bool) :
    P6Ext.IrredFam (fun g : F.derived =>
        ((twistDualHom p n r d (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) ∧
      CentFam (fun g : F.derived =>
        ((twistDualHom p n r d (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
  obtain ⟨hI, hC⟩ := clForm_irr_cent F hV hn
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
  -- the dual family
  have hIdual : P6Ext.IrredFam fun g : F.derived =>
      ((((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ := by
    intro U hU
    let Uperp : Submodule K (Fin n → K) :=
      { carrier := {w | ∀ u ∈ U, w ⬝ᵥ u = 0}
        add_mem' := fun {w w'} hw hw' u hu => by rw [add_dotProduct, hw u hu, hw' u hu, add_zero]
        zero_mem' := fun u _ => zero_dotProduct u
        smul_mem' := fun c w hw u hu => by rw [smul_dotProduct, hw u hu, smul_zero] }
    have hperp : ∀ g : F.derived, ∀ w ∈ Uperp,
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
  have hCdual : CentFam fun g : F.derived =>
      ((((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ := by
    intro C hCg
    obtain ⟨c, hc⟩ := hC Cᵀ fun g => by
      have h := congrArg Matrix.transpose (hCg g⁻¹)
      simpa [Matrix.transpose_mul] using h.symm
    refine ⟨c, ?_⟩
    have := congrArg Matrix.transpose hc
    simpa using this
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
    exact ⟨P6Ext.irredFam_map hφ hIdual, hCtw _ hCdual⟩

end Classical

end GroupIso.Classical.P6bPrCubB
