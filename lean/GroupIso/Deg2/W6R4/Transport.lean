import GroupIso.MatrixGroup.LC.CoordsTransport

/-!
# Transport of classical groups with their Witt index

`family:classical-groups-over-finite-fields` (the stable range), `matrix:local-structural-input-its-construction` (natural coordinates are unique up to a
semilinear change). `W3Coords.classical_transport` carries a classical group in natural
coordinates along `g ↦ N σ(g) N⁻¹` (`σ` a field isomorphism, `N` invertible), without the Witt
index, which `W3Coords.classical_witt` recovers only in natural dimension at least `2 w + 4`. In
the stable range (dimension at least `64`, Witt index at least `32`) the index is needed itself:
`transport_classical_w` transports it with the forms (the image of a totally isotropic, resp.
totally singular, subspace under `v ↦ N σ(v)`). Not a numbered environment; all proved.
-/

namespace GroupIso.W6R4

open Matrix GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Coords Module

variable {K K' : Type*} [Field K] [Field K'] {a : ℕ}

/-- The semilinear map `v ↦ N σ(v)`. -/
def semiMap (σ : K' ≃+* K) (N : Matrix (Fin a) (Fin a) K) (v : Fin a → K') : Fin a → K :=
  N *ᵥ fun i => σ (v i)

theorem semiMap_add (σ : K' ≃+* K) (N : Matrix (Fin a) (Fin a) K) (u v : Fin a → K') :
    semiMap σ N (u + v) = semiMap σ N u + semiMap σ N v := by
  unfold semiMap
  rw [← mulVec_add]
  congr 1
  funext i
  simp

theorem semiMap_smul (σ : K' ≃+* K) (N : Matrix (Fin a) (Fin a) K) (c : K') (v : Fin a → K') :
    semiMap σ N (c • v) = σ c • semiMap σ N v := by
  unfold semiMap
  rw [← mulVec_smul]
  congr 1
  funext i
  simp

theorem semiMap_zero (σ : K' ≃+* K) (N : Matrix (Fin a) (Fin a) K) :
    semiMap σ N 0 = 0 := by
  unfold semiMap
  have : (fun i => σ ((0 : Fin a → K') i)) = 0 := by funext i; simp
  rw [this, mulVec_zero]

theorem semiMap_injective (σ : K' ≃+* K) (N : GL (Fin a) K) :
    Function.Injective (semiMap σ (N : Matrix (Fin a) (Fin a) K)) := by
  intro u v h
  unfold semiMap at h
  have h2 := congrArg (fun w => ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ w) h
  simp only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at h2
  funext i
  exact σ.injective (congrFun h2 i)

/-- **The image of a subspace under `v ↦ N σ(v)`**: a subspace of at least the same dimension,
all of whose vectors are images of vectors of the subspace. -/
theorem exists_image_sub (σ : K' ≃+* K) (N : GL (Fin a) K) (U : Submodule K' (Fin a → K')) :
    ∃ U' : Submodule K (Fin a → K), finrank K' U ≤ finrank K U' ∧
      ∀ y ∈ U', ∃ u ∈ U, y = semiMap σ (N : Matrix (Fin a) (Fin a) K) u := by
  let U' : Submodule K (Fin a → K) := Submodule.span K (semiMap σ (N : Matrix (Fin a) (Fin a) K) '' U)
  have hmem : ∀ y ∈ U', ∃ u ∈ U, y = semiMap σ (N : Matrix (Fin a) (Fin a) K) u := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨u, hu, rfl⟩ := hy; exact ⟨u, hu, rfl⟩
    | zero => exact ⟨0, U.zero_mem, (semiMap_zero σ _).symm⟩
    | add y z _ _ hy hz =>
      obtain ⟨u, hu, rfl⟩ := hy
      obtain ⟨v, hv, rfl⟩ := hz
      exact ⟨u + v, U.add_mem hu hv, (semiMap_add σ _ u v).symm⟩
    | smul c y _ hy =>
      obtain ⟨u, hu, rfl⟩ := hy
      refine ⟨σ.symm c • u, U.smul_mem _ hu, ?_⟩
      rw [semiMap_smul, RingEquiv.apply_symm_apply]
  refine ⟨U', ?_, hmem⟩
  let b := Module.finBasis K' U
  have hli : LinearIndependent K (fun i => (⟨semiMap σ (N : Matrix (Fin a) (Fin a) K) (b i), Submodule.subset_span ⟨_, (b i).2, rfl⟩⟩ : U')) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : ∑ j, c j • semiMap σ (N : Matrix (Fin a) (Fin a) K) (b j) = 0 := by
      have := congrArg Subtype.val hc
      simpa using this
    have hsum : semiMap σ (N : Matrix (Fin a) (Fin a) K) (∑ j, σ.symm (c j) • ((b j : U) : Fin a → K')) = 0 := by
      have e : ∀ s : Finset (Fin (finrank K' U)),
          semiMap σ (N : Matrix (Fin a) (Fin a) K) (∑ j ∈ s, σ.symm (c j) • ((b j : U) : Fin a → K')) = ∑ j ∈ s, c j • semiMap σ (N : Matrix (Fin a) (Fin a) K) (b j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [semiMap_zero]
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, semiMap_add, ih, semiMap_smul,
            RingEquiv.apply_symm_apply]
      rw [e, hc']
    have h0 : ∑ j, σ.symm (c j) • ((b j : U) : Fin a → K') = 0 := by
      apply semiMap_injective σ N
      rw [hsum, semiMap_zero]
    have h0' : ∑ j, σ.symm (c j) • b j = 0 := by
      apply Subtype.ext
      simpa using h0
    have := (Fintype.linearIndependent_iff.1 b.linearIndependent) _ h0' i
    simpa using this
  have := hli.fintype_card_le_finrank
  simpa using this

/-! ### The transport -/

variable (σ : K' ≃+* K) (N : GL (Fin a) K)

theorem mulVec_inv_semiMap (u : Fin a → K') :
    ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ semiMap σ (N : Matrix (Fin a) (Fin a) K) u =
      fun i => σ (u i) := by
  unfold semiMap
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

omit N in
theorem dot_map (B : Matrix (Fin a) (Fin a) K') (u v : Fin a → K') :
    (fun i => σ (u i)) ⬝ᵥ B.map σ *ᵥ (fun i => σ (v i)) = σ (u ⬝ᵥ B *ᵥ v) := by
  rw [show σ (u ⬝ᵥ B *ᵥ v) = (σ : K' →+* K) (u ⬝ᵥ B *ᵥ v) from rfl, RingHom.map_dotProduct]
  congr 1
  funext i
  exact (RingHom.map_mulVec (σ : K' →+* K) B v i).symm

omit [Field K'] in
theorem dot_congr_semi (τ : K ≃+* K) (A C : Matrix (Fin a) (Fin a) K) (x y : Fin a → K) :
    (fun i => τ (x i)) ⬝ᵥ ((A.map τ)ᵀ * C * A) *ᵥ y =
      (fun i => τ ((A *ᵥ x) i)) ⬝ᵥ C *ᵥ (A *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  congr 1
  funext i
  show _ = (τ : K →+* K) ((A *ᵥ x) i)
  rw [RingHom.map_mulVec]
  rfl

/-- **Transport of classical groups with their Witt index** along `g ↦ N σ(g) N⁻¹`: the proof of
`W3Coords.classical_transport`, with the image of the isotropic (resp. singular) subspace. -/
theorem transport_classical_w {a₀ w : ℕ} {T' : Subgroup (GL (Fin a) K')}
    (hT : IsClassicalMatrixGroup a₀ w T') :
    IsClassicalMatrixGroup a₀ w (T'.map ((MulAut.conj N).toMonoidHom.comp
      (Units.map (RingEquiv.mapMatrix σ :
        Matrix (Fin a) (Fin a) K' ≃+* Matrix (Fin a) (Fin a) K).toMonoidHom))) := by
  obtain ⟨ha, hcases⟩ := hT
  refine ⟨ha, ?_⟩
  set Mi := ((N⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) with hMi
  rcases hcases with h | ⟨B, hBu, hskew, hdiag, ⟨U, hU, hUi⟩, h⟩ |
    ⟨τ, hτ1, hτ2, B, hBu, hBh, ⟨U, hU, hUi⟩, h⟩ | ⟨Q, hQu, ⟨U, hU, hUs⟩, h⟩
  · -- `SL`
    refine Or.inl (Set.ext fun g => ?_)
    rw [SetLike.mem_coe, mem_map_transE, ← SetLike.mem_coe, h]
    exact det_transE_symm g
  · -- `Sp`
    have hskewC : (B.map σ)ᵀ = -(B.map σ) := by rw [← transpose_map, hskew]; ext; simp
    have hdiagC : ∀ i, (B.map σ) i i = 0 := fun i => by simp [hdiag i]
    obtain ⟨U', hU', hU'm⟩ := exists_image_sub σ N U
    refine Or.inr (Or.inl ⟨Miᵀ * B.map σ * Mi,
      isUnit_congr_det_id (B.map σ) (map_det_isUnit B hBu), ?_, fun i => ?_,
      ⟨U', le_trans hU hU', fun x hx y hy => ?_⟩, Set.ext fun g => ?_⟩)
    · rw [transpose_mul, transpose_mul, transpose_transpose, hskewC]
      simp [Matrix.mul_assoc]
    · rw [diag_eq_dot (Miᵀ * B.map σ * Mi) i, dot_congr]
      exact LCCent.dot_self_alt hskewC hdiagC _
    · obtain ⟨u, hu, rfl⟩ := hU'm x hx
      obtain ⟨v, hv, rfl⟩ := hU'm y hy
      have e : (fun i => (RingHom.id K) (semiMap σ (N : Matrix (Fin a) (Fin a) K) u i)) =
          semiMap σ (N : Matrix (Fin a) (Fin a) K) u := rfl
      rw [e, dot_congr, mulVec_inv_semiMap, mulVec_inv_semiMap, dot_map]
      have := hUi u hu v hv
      have e2 : (fun i => (RingHom.id K') (u i)) = u := rfl
      rw [e2] at this
      rw [this, map_zero]
    · rw [SetLike.mem_coe, mem_map_transE, ← SetLike.mem_coe, h, Set.mem_ofPred_eq,
        Set.mem_ofPred_eq, transE_symm_val]
      have h1 := congr_transport (σ := σ) id id (fun _ => rfl) B
        (Mi * (g : Matrix (Fin a) (Fin a) K) * (N : Matrix (Fin a) (Fin a) K))
      simp only [Matrix.map_id] at h1
      have h2 := congr_ident (N := N) (RingHom.id K) g (B.map σ)
      have h3 := congr_cancel (N := N) (RingHom.id K) (P := (Mi * (g : Matrix (Fin a) (Fin a) K) *
        (N : Matrix (Fin a) (Fin a) K))ᵀ * B.map σ * (Mi * (g : Matrix (Fin a) (Fin a) K) *
          (N : Matrix (Fin a) (Fin a) K))) (R := B.map σ)
      simp only [map_ringHom_id] at h2 h3
      rw [h1, ← h3, ← h2]
  · -- `SU`
    set τ₁ : K ≃+* K := (σ.symm.trans τ).trans σ with hτ₁
    have hτ₁a : ∀ c, σ (τ c) = τ₁ (σ c) := fun c => by simp [hτ₁]
    have hinv : ∀ c, τ₁ (τ₁ c) = c := fun c => by
      have := congrArg (fun e : K' ≃+* K' => e (σ.symm c)) hτ2
      simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at this
      simp [hτ₁, this]
    obtain ⟨U', hU', hU'm⟩ := exists_image_sub σ N U
    refine Or.inr (Or.inr (Or.inl ⟨τ₁, ?_, ?_, (Mi.map τ₁)ᵀ * B.map σ * Mi,
      isUnit_congr_det (B.map σ) (map_det_isUnit B hBu) τ₁, ?_,
      ⟨U', le_trans hU hU', fun x hx y hy => ?_⟩, Set.ext fun g => ?_⟩))
    · intro h1
      apply hτ1
      ext c
      have := congrArg (fun e : K ≃+* K => e (σ c)) h1
      simpa [hτ₁] using this
    · ext c
      simp [hinv]
    · have hB' : ((B.map σ).map τ₁)ᵀ = B.map σ := by
        ext i j
        simp only [transpose_apply, Matrix.map_apply]
        rw [← hτ₁a]
        congr 1
        have := congrFun (congrFun hBh i) j
        simpa using this
      have hMi : (Mi.map τ₁).map τ₁ = Mi := by ext i j; simp [hinv]
      calc (((Mi.map τ₁)ᵀ * B.map σ * Mi).map τ₁)ᵀ
          = (((Mi.map τ₁).map τ₁)ᵀ * (B.map σ).map τ₁ * Mi.map τ₁)ᵀ := by
            rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
        _ = (Mi.map τ₁)ᵀ * ((B.map σ).map τ₁)ᵀ * Mi := by
            rw [hMi, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
        _ = (Mi.map τ₁)ᵀ * B.map σ * Mi := by rw [hB']
    · obtain ⟨u, hu, rfl⟩ := hU'm x hx
      obtain ⟨v, hv, rfl⟩ := hU'm y hy
      show (fun i => τ₁ (semiMap σ (N : Matrix (Fin a) (Fin a) K) u i)) ⬝ᵥ _ = 0
      rw [dot_congr_semi, mulVec_inv_semiMap, mulVec_inv_semiMap]
      have e : (fun i => τ₁ ((fun i => σ (u i)) i)) = fun i => σ (τ (u i)) := by
        funext i; exact (hτ₁a (u i)).symm
      rw [e, dot_map (u := fun i => τ (u i))]
      have := hUi u hu v hv
      rw [show (fun i => (τ : K' →+* K') (u i)) = fun i => τ (u i) from rfl] at this
      rw [this, map_zero]
    · rw [SetLike.mem_coe, mem_map_transE, ← SetLike.mem_coe, h, Set.mem_ofPred_eq,
        Set.mem_ofPred_eq, det_transE_symm, transE_symm_val]
      refine and_congr Iff.rfl ?_
      rw [congr_transport (σ := σ) τ τ₁ hτ₁a B, ← congr_cancel (N := N) τ₁,
        ← congr_ident (N := N) τ₁ g]
  · -- `Ω`
    obtain ⟨U', hU', hU'm⟩ := exists_image_sub σ N U
    refine Or.inr (Or.inr (Or.inr ⟨Miᵀ * Q.map σ * Mi, ?_, ⟨U', le_trans hU hU', fun x hx => ?_⟩,
      ?_⟩))
    · have heq : Miᵀ * Q.map σ * Mi + (Miᵀ * Q.map σ * Mi)ᵀ = Miᵀ * (Q + Qᵀ).map σ * Mi := by
        rw [Matrix.map_add σ (map_add σ), transpose_map, Matrix.mul_add, Matrix.add_mul,
          transpose_mul, transpose_mul, transpose_transpose]
        simp only [Matrix.mul_assoc]
      rw [heq]
      exact isUnit_congr_det_id _ (map_det_isUnit _ hQu)
    · obtain ⟨u, hu, rfl⟩ := hU'm x hx
      unfold quadForm
      rw [dot_congr, mulVec_inv_semiMap]
      have := congrArg σ (hUs u hu)
      rw [map_zero, quadForm_map] at this
      exact this
    · rw [h, Subgroup.map_commutator, orthSub_map]

end GroupIso.W6R4
