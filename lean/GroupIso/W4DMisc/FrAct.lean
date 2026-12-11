import GroupIso.W4DMisc.FrRep

/-!
# `transport:frames`: the action on `Hom(E, V ⊗ C₀)`

`transport:frames`: `H × GL(E)` acts on `Hom(E, V ⊗ C₀) ≅ ⊕_τ E^* ⊗ V ⊗ C_τ` by
`(h, a) f = h f a⁻¹`. In the coordinates `frPsi` (`psiZ` for the shape `frShape`), the matrix of
`(h, a)` on the ambient module of `frBase` maps `X` to `act(h) X a⁻¹` (`frL_psi`), for every
representation with the listed values.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b Matrix

/-- The matrix of a tensor module depends only on the matrices of the arguments that occur. -/
theorem shapeMat_congr' {K : Type*} [CommRing K] (p : ℕ) (d : ℕ → ℕ)
    (M M' : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (Z : TensorShape) (h : ∀ c ∈ Z, ∀ f ∈ c, M f.idx = M' f.idx) :
    shapeMat p d M Z = shapeMat p d M' Z := by
  induction Z with
  | nil => rfl
  | cons c Z ih =>
    have hc : compMat p d M c = compMat p d M' c := by
      have := h c (List.mem_cons_self ..)
      clear h ih
      induction c with
      | nil => rfl
      | cons f c ihc =>
        simp only [compMat, factorMat, this f (List.mem_cons_self ..),
          ihc fun g hg => this g (List.mem_cons_of_mem _ hg)]
        rfl
    simp only [shapeMat, hc, ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]
    rfl

/-- A family of matrices at two equal indices (one side transported). -/
theorem family_eq_castM {K : Type*} [CommRing K] {D : ℕ → ℕ}
    (F : (k : ℕ) → Matrix (Fin (D k)) (Fin (D k)) K) {k k' : ℕ} (h : k = k') :
    F k' = castM (congrArg D h) (F k) := by
  subst h; simp

section Act

variable (r c : ℕ) (I : FramesInst) [Fact I.p.Prime] (hb : I.p ^ I.e ≤ frNB c I)
  (hperms : PermsOK I.m I.gens) (hs : I.s ≤ I.dims.length) (hvs : I.vIdx < I.s)

theorem shiftIdx_of_lt {s i : ℕ} (h : i < s) : shiftIdx s i = i := by simp [shiftIdx, h]

omit [Fact I.p.Prime] in
include hs hvs in
theorem frD_v : (frBase r c I).d I.vIdx = I.d I.vIdx := by
  have := frD_shift r c I hs I.vIdx
  rwa [shiftIdx_of_lt hvs] at this

/-- **The coordinates of `X : E → V ⊗ C₀` in the ambient module of `frBase`.** -/
noncomputable def frPsi : Matrix (Fin (I.d I.vIdx * I.D₀)) (Fin I.e) (ZMod I.p) →ₗ[ZMod I.p]
    (Fin (frBase r c I).D → ZMod I.p) :=
  psiZL (shiftIdx I.s) (frD_shift r c I hs) ⟨I.s, true, 0⟩ ⟨I.vIdx, false, 0⟩ (frD_s r c I hs)
    (frD_v r c I hs hvs) I.C₀

theorem frPsi_injective : Function.Injective (frPsi r c I hs hvs) :=
  psiZ_injective _ _ _ _ _ _ I.C₀

/-- **The action in the coordinates `frPsi`** (`transport:frames`): `(h, a)` maps `X` to
`act(h) X a⁻¹`. -/
theorem frL_psi (hrl : I.reps.length = I.gens.length)
    (hrw : ∀ row ∈ I.reps, row.length = I.dims.length)
    (hfac : ∀ cc ∈ I.C₀, ∀ f ∈ cc, f.idx < I.dims.length)
    (ρ' : (i : ℕ) → (frBase r c I).H →*
      Matrix (Fin ((frBase r c I).d i)) (Fin ((frBase r c I).d i)) (ZMod I.p))
    (hρ' : (frBase r c I).RepOK (decFp (frBase r c I).field.p) ρ') (h : (frBase r c I).H)
    (X : Matrix (Fin (I.d I.vIdx * I.D₀)) (Fin I.e) (ZMod I.p)) :
    (frBase r c I).L ρ' h *ᵥ frPsi r c I hs hvs X =
      frPsi r c I hs hvs (I.act (restrictRho r c I hb hperms hs ρ') (hsnd r c I hb hperms h) * X *
        ((hfst r c I hb hperms h).val)⁻¹) := by
  set ρ := restrictRho r c I hb hperms hs ρ'
  set M'' : (i : ℕ) → Matrix (Fin ((frBase r c I).d i)) (Fin ((frBase r c I).d i)) (ZMod I.p) :=
    fun i => rhoN r c I hb hperms hs ρ i h
  have hL : (frBase r c I).L ρ' h = shapeMat I.p (frBase r c I).d M'' (frShape I) := by
    refine shapeMat_congr' _ _ _ _ _ fun cc hcc f hf => ?_
    have hlt : f.idx < (frBase r c I).dims.length := by
      rw [frDims_length r c I hs]
      change cc ∈ frShape I at hcc
      simp only [frShape, List.mem_map] at hcc
      obtain ⟨cc', hcc', rfl⟩ := hcc
      simp only [List.mem_cons, List.mem_map] at hf
      rcases hf with rfl | rfl | ⟨g, hg, rfl⟩
      · show I.s < _; omega
      · show I.vIdx < _; omega
      · exact shiftIdx_lt (hfac cc' hcc' g hg)
    exact congrFun (congrArg DFunLike.coe (rho_eq_rhoN r c I hb hperms hs hrl hrw ρ' hρ' hlt)) h
  rw [hL]
  have hM : ∀ i, M'' (shiftIdx I.s i) = castM (frD_shift r c I hs i).symm (ρ i (hsnd r c I hb hperms h)) :=
    fun i => rhoN_shift r c I hb hperms hs ρ i h
  have hFE : factorMat I.p (frBase r c I).d M'' ⟨I.s, true, 0⟩ =
      castM (frD_s r c I hs).symm (((hfst r c I hb hperms h).val)⁻¹ᵀ) := by
    simp only [factorMat, pow_zero, pow_one, Matrix.map_id', ite_true, M'', rhoN_s]
    rw [castM_transpose, castM_inv]
  have hFV : factorMat I.p (frBase r c I).d M'' ⟨I.vIdx, false, 0⟩ =
      castM (frD_v r c I hs hvs).symm (ρ I.vIdx (hsnd r c I hb hperms h)) := by
    simp only [factorMat, pow_zero, pow_one, Matrix.map_id', Bool.false_eq_true, ite_false]
    rw [family_eq_castM M'' (shiftIdx_of_lt hvs), hM, castM_trans]
  have := psiZ_mulVec I.p (shiftIdx I.s) (frD_shift r c I hs) ⟨I.s, true, 0⟩ ⟨I.vIdx, false, 0⟩
    (frD_s r c I hs) (frD_v r c I hs hvs) (fun i => ρ i (hsnd r c I hb hperms h)) M''
    (ρ I.vIdx (hsnd r c I hb hperms h)) (((hfst r c I hb hperms h).val)⁻¹ᵀ) hM hFE hFV I.C₀ X
  rw [transpose_transpose] at this
  exact this

end Act

end GroupIso.W4DMisc
