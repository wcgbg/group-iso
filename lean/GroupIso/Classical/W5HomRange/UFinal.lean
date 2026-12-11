import GroupIso.Classical.W5HomRange.UMats

/-!
# Maps from a basic module into a cubic module of one special unitary factor

The unitary case of `GroupIso.Classical.odd_same_factor_hom_range` (`tensor:insertion-support`),
namespace `GroupIso.W5HomRange`: `same_factor_hom_range_unitary`.

Let `D_k = SU(σ, H)`, `p` odd, `n ≥ 5`, and `φ : S → T₁ ⊗ T₂ ⊗ T₃` a `D`-map, all four modules
natural, dual or twisted modules of the factor `k`. Choose an orthonormal frame `P` of `H`
(`P6bDerTr.unit_frame`), so that `P M P⁻¹ ∈ SU(σ, H)` for every `M ∈ SU_n = {(M^σ)ᵀ M = 1,
det M = 1}`, and write `φ` in the frames `tw(P)` (`conjMap`). Its coordinates satisfy the
coordinate equations at every `M ∈ SU_n` (`conj_coefEq`). The sign elements and signed swaps lie
in `SU_n`, so the closed form of the special linear case holds (`closed_form`); the unitary blocks
`uGL a b` give the pairing conditions (`u_alpha_cond`) and kill the diagonal term
(`u_delta_zero`). Hence the conjugated map is `α ι_A + β ι_B + γ ι_C`, and each nonzero
coefficient pairs a module twisted by `τ` with one twisted by `τ ∘ σ`, whose frame pairing tensor
is invariant (`frame_range`).

A coordinate computation in place of the paper's currying argument (`tensor:insertion-support`); no
citation. It divides only by two.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical
open scoped TensorProduct

section Models

variable {K : Type} [Field K] {n : ℕ} {p : ℕ} [Fact p.Prime] [CharP K p]
  {r₀ r₁ r₂ r₃ : ℕ} {d₀ d₁ d₂ d₃ : Bool}

/-- `F_A` satisfies the equation of `g` when the source and position `1` act alike on `g` and
positions `2, 3` are paired on `g`. -/
theorem coefEq_FA_of (g : GL (Fin n) K) (hM : tw p r₀ d₀ g = tw p r₁ d₁ g)
    (hN : tw p r₂ d₂ g * (tw p r₃ d₃ g)ᵀ = 1) :
    CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ (model 1 0 0 0) g := by
  intro a i j l
  simp only [model_FA]
  have lhs : ∑ a', tw p r₀ d₀ g a' a * (if i = a' ∧ j = l then (1 : K) else 0) =
      if j = l then tw p r₁ d₁ g i a else 0 := by
    rw [hM]
    by_cases hjl : j = l
    · simp [hjl, Finset.sum_ite_eq]
    · simp [hjl]
  have rhs : ∀ i', ∑ j', tw p r₂ d₂ g j j' * ∑ l', tw p r₃ d₃ g l l' *
      (if i' = a ∧ j' = l' then (1 : K) else 0) =
      if i' = a then (tw p r₂ d₂ g * (tw p r₃ d₃ g)ᵀ) j l else 0 := fun i' => by
    by_cases hi : i' = a
    · simp [hi, Matrix.mul_apply]
    · simp [hi]
  rw [lhs]
  simp only [rhs]
  simp only [hN, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hjl : j = l
  · subst hjl; simp
  · simp [hjl, Matrix.one_apply_ne hjl]

theorem coefEq_FB_of (g : GL (Fin n) K) (hM : tw p r₀ d₀ g = tw p r₂ d₂ g)
    (hN : tw p r₁ d₁ g * (tw p r₃ d₃ g)ᵀ = 1) :
    CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ (model 0 1 0 0) g :=
  coefEq_congr (fun a i j l => model_swap12 1 0 0 0 a i j l)
    (coefEq_FA_of (r₁ := r₂) (r₂ := r₁) (d₁ := d₂) (d₂ := d₁) g hM hN).swap12

theorem coefEq_FC_of (g : GL (Fin n) K) (hM : tw p r₀ d₀ g = tw p r₃ d₃ g)
    (hN : tw p r₂ d₂ g * (tw p r₁ d₁ g)ᵀ = 1) :
    CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ (model 0 0 1 0) g :=
  coefEq_congr (fun a i j l => model_swap13 1 0 0 0 a i j l)
    (coefEq_FA_of (r₁ := r₃) (r₃ := r₁) (d₁ := d₃) (d₃ := d₁) g hM hN).swap13

end Models

section UnitaryMats

variable {K : Type} [Field K] {n : ℕ} {σ : K ≃+* K}

/-- Unitary for the identity form: `(M^σ)ᵀ M = 1`. -/
def IsUnitaryI (σ : K ≃+* K) (M : GL (Fin n) K) : Prop :=
  ((M : Matrix (Fin n) (Fin n) K).map σ)ᵀ * M = 1

theorem isUnitaryI_sGL (x y : Fin n) : IsUnitaryI σ (sGL (K := K) x y) := by
  have hs : ∀ i, σ (sgn (K := K) x y i) = sgn x y i := fun i => by
    unfold sgn; split_ifs <;> simp
  unfold IsUnitaryI
  rw [sGL_val, Matrix.diagonal_map (map_zero σ), diagonal_transpose, diagonal_mul_diagonal]
  simp only [hs, sgn_mul_self, diagonal_one]

theorem isUnitaryI_wGL {x y : Fin n} (hxy : x ≠ y) : IsUnitaryI σ (wGL (K := K) hxy) := by
  have hw : (wMat (K := K) x y).map σ = wMat x y := by
    ext i j
    simp only [wMat, map_apply, of_apply]
    split_ifs <;> simp
  unfold IsUnitaryI
  rw [wGL_val, hw, wMat_transpose hxy, wMat_mul (Ne.symm hxy)]

theorem isUnitaryI_uGL (hσ : ∀ c, σ (σ c) = c) {x y : Fin n} (hxy : x ≠ y) (a b : K)
    (h : a * σ a + b * σ b = 1) : IsUnitaryI σ (uGL σ hσ hxy a b h) :=
  uGL_unitary hσ hxy a b h

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Two positions acting by the same automorphism act alike on a unitary matrix. -/
theorem tw_eq_of_tau {M : GL (Fin n) K} (hM : IsUnitaryI σ M) {r r' : ℕ} {d d' : Bool}
    (h : ∀ c, tauR p σ r d c = tauR p σ r' d' c) : tw p r d M = tw p r' d' M := by
  rw [tw_unitary r d M hM, tw_unitary r' d' M hM]
  ext i j
  exact h _

/-- A module twisted by `τ` and one twisted by `τ ∘ σ` are paired on a unitary matrix. -/
theorem tw_pair_of_tau (_hσ : ∀ c, σ (σ c) = c) {M : GL (Fin n) K} (hM : IsUnitaryI σ M)
    {r r' : ℕ} {d d' : Bool} (h : ∀ c, tauR p σ r' d' c = tauR p σ r d (σ c)) :
    tw p r d M * (tw p r' d' M)ᵀ = 1 := by
  have h1 : (M : Matrix (Fin n) (Fin n) K) * ((M : Matrix (Fin n) (Fin n) K).map σ)ᵀ = 1 :=
    mul_eq_one_comm.1 hM
  rw [tw_unitary r d M hM, tw_unitary r' d' M hM]
  have h2 : (M : Matrix (Fin n) (Fin n) K).map (tauR p σ r' d') =
      ((M : Matrix (Fin n) (Fin n) K).map σ).map (tauR p σ r d) := by
    ext i j; simp [h]
  rw [h2, ← Matrix.transpose_map, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]

theorem tw_pair_of_tau' (hσ : ∀ c, σ (σ c) = c) {M : GL (Fin n) K} (hM : IsUnitaryI σ M)
    {r r' : ℕ} {d d' : Bool} (h : ∀ c, tauR p σ r' d' c = tauR p σ r d (σ c)) :
    tw p r' d' M * (tw p r d M)ᵀ = 1 := by
  have := congrArg Matrix.transpose (tw_pair_of_tau p hσ hM h)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this

end UnitaryMats

section Frame

variable {K : Type} [Field K] {n : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

theorem map_mul_σ (X Y : Matrix (Fin n) (Fin n) K) :
    (X * Y).map σ = X.map σ * Y.map σ := Matrix.map_mul (f := (σ : K →+* K))

/-- In an orthonormal frame, `P M P⁻¹ ∈ SU(σ, H)` for `M ∈ SU_n`. -/
theorem conj_mem_suG (P : GL (Fin n) K)
    (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1) {M : GL (Fin n) K}
    (hM : IsUnitaryI σ M) (hd : Matrix.GeneralLinearGroup.det M = 1) :
    P * M * P⁻¹ ∈ suG σ H := by
  set Pm := (P : Matrix (Fin n) (Fin n) K)
  set Qm := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  set Mm := (M : Matrix (Fin n) (Fin n) K)
  have hPQ : Pm * Qm = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hQP : Qm * Pm = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hHe : H = (Qm.map σ)ᵀ * Qm := by
    calc H = ((Pm * Qm).map σ)ᵀ * H * (Pm * Qm) := by
          rw [hPQ, Matrix.map_one _ (map_zero σ) (map_one σ)]; simp
      _ = (Qm.map σ)ᵀ * (((Pm.map σ)ᵀ * H * Pm) * Qm) := by
          rw [map_mul_σ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Qm.map σ)ᵀ * Qm := by rw [hP, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · show ((((P * M * P⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H *
      ((P * M * P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = H
    simp only [Units.val_mul]
    rw [map_mul_σ, map_mul_σ, Matrix.transpose_mul, Matrix.transpose_mul, hHe]
    calc (Qm.map σ)ᵀ * ((Mm.map σ)ᵀ * (Pm.map σ)ᵀ) * ((Qm.map σ)ᵀ * Qm) * (Pm * Mm * Qm)
        = (Qm.map σ)ᵀ * (Mm.map σ)ᵀ * (((Qm * Pm).map σ)ᵀ) * ((Qm * Pm) * Mm * Qm) := by
          rw [map_mul_σ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Qm.map σ)ᵀ * ((Mm.map σ)ᵀ * Mm) * Qm := by
          rw [hQP, Matrix.map_one _ (map_zero σ) (map_one σ)]; simp [Matrix.mul_assoc]
      _ = (Qm.map σ)ᵀ * Qm := by rw [show (Mm.map σ)ᵀ * Mm = 1 from hM, Matrix.mul_one]
  · show Matrix.GeneralLinearGroup.det (P * M * P⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hd, mul_one, mul_inv_cancel]

/-- In an orthonormal frame, `P⁻¹ g P ∈ U_n` for `g ∈ U(σ, H)`. -/
theorem conj_unitaryI (P : GL (Fin n) K)
    (hP : ((P : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * P = 1) {g : GL (Fin n) K}
    (hg : g ∈ suG σ H) : IsUnitaryI σ (P⁻¹ * g * P) := by
  have hg' : ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H * g = H := hg.1
  set Pm := (P : Matrix (Fin n) (Fin n) K)
  set Qm := ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  set gm := (g : Matrix (Fin n) (Fin n) K)
  have hPQ : Pm * Qm = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hHe : H = (Qm.map σ)ᵀ * Qm := by
    calc H = ((Pm * Qm).map σ)ᵀ * H * (Pm * Qm) := by
          rw [hPQ, Matrix.map_one _ (map_zero σ) (map_one σ)]; simp
      _ = (Qm.map σ)ᵀ * (((Pm.map σ)ᵀ * H * Pm) * Qm) := by
          rw [map_mul_σ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Qm.map σ)ᵀ * Qm := by rw [hP, Matrix.one_mul]
  unfold IsUnitaryI
  simp only [Units.val_mul]
  rw [map_mul_σ, map_mul_σ, Matrix.transpose_mul, Matrix.transpose_mul]
  calc (Pm.map σ)ᵀ * ((gm.map σ)ᵀ * (Qm.map σ)ᵀ) * (Qm * gm * Pm)
      = (Pm.map σ)ᵀ * ((gm.map σ)ᵀ * ((Qm.map σ)ᵀ * Qm) * gm) * Pm := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [← hHe, hg', hP]

end Frame

section Main

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {t : ℕ}
  {ns : Fin t → ℕ} {Fm : ∀ i, ClForm K (ns i)}

/-- **Maps from a basic module into a cubic module of one special unitary factor** (the unitary
case of `tensor:insertion-support`). In odd characteristic, if the factor `k` is `SU(σ, H)` with at
least five dimensions, every `D`-map `φ : V_{d₀}^{[r₀]} → T₁ ⊗ T₂ ⊗ T₃` from a basic module of the
factor `k` into a cubic module of three basic modules of the factor `k` has image in `J(T)`. -/
theorem same_factor_hom_range_unitary (hp : p ≠ 2) (k : Fin t) (hn : 5 ≤ ns k)
    (σ : K ≃+* K) (H : Matrix (Fin (ns k)) (Fin (ns k)) K) (hk : Fm k = .unitary σ H)
    (hV : (ClForm.unitary σ H : ClForm K (ns k)).Valid) (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (φ : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K))))
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p (k, r₀, d₀) g =
      cubeRep (sRep (Fm := Fm) p (k, r₁, d₁)) (sRep (Fm := Fm) p (k, r₂, d₂))
        (sRep (Fm := Fm) p (k, r₃, d₃)) g ∘ₗ φ) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p (k, r₁, d₁))
      (sRep (Fm := Fm) p (k, r₂, d₂)) (sRep (Fm := Fm) p (k, r₃, d₃)) := by
  have h2 := two_ne_zero_of_ne (K := K) hp
  obtain ⟨P, hP⟩ := P6bDerTr.unit_frame σ H hV
  obtain ⟨hσ1, hσ2, -, -⟩ := hV
  have hsub : ∀ x : GL (Fin (ns k)) K, x ∈ suG σ H → x ∈ (Fm k).derived := fun x hx => by
    rw [hk]; exact hx
  have hsub' : ∀ x : GL (Fin (ns k)) K, x ∈ (Fm k).derived → x ∈ suG σ H := fun x hx => by
    rw [hk] at hx; exact hx
  -- the coordinate equations in the frame
  set F : Fin (ns k) → Fin (ns k) → Fin (ns k) → Fin (ns k) → K := fun a i j l =>
    cf i j l (conjMap p P r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ (ev a)) with hFdef
  have hE : ∀ M : GL (Fin (ns k)) K, IsUnitaryI σ M → Matrix.GeneralLinearGroup.det M = 1 →
      CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F M := fun M hu hd =>
    conj_coefEq k P M (hsub _ (conj_mem_suG P hP hu hd)) r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ hφ
  have hS : ∀ x y : Fin (ns k), CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (sGL x y) :=
    fun x y => hE _ (isUnitaryI_sGL x y) (sGL_mem x y)
  have hW : ∀ (x y : Fin (ns k)) (hxy : x ≠ y), CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (wGL hxy) :=
    fun x y hxy => hE _ (isUnitaryI_wGL hxy) (wGL_mem hxy)
  have hU : ∀ {x y : Fin (ns k)} (hxy : x ≠ y) (a b : K) (h : a * σ a + b * σ b = 1),
      CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (uGL σ hσ2 hxy a b h) := fun hxy a b h =>
    hE _ (isUnitaryI_uGL hσ2 hxy a b h) (uGL_det hσ2 hxy a b h)
  -- three distinct indices
  set x₀ : Fin (ns k) := ⟨0, by omega⟩
  set y₀ : Fin (ns k) := ⟨1, by omega⟩
  set z₀ : Fin (ns k) := ⟨2, by omega⟩
  have hxy : x₀ ≠ y₀ := by simp [x₀, y₀, Fin.ext_iff]
  have hxz : x₀ ≠ z₀ := by simp [x₀, z₀, Fin.ext_iff]
  have hyz : y₀ ≠ z₀ := by simp [y₀, z₀, Fin.ext_iff]
  -- the closed form
  set α := F x₀ x₀ y₀ y₀
  set β := F x₀ y₀ x₀ y₀
  set γ := F x₀ y₀ y₀ x₀
  set δ' := F x₀ x₀ x₀ x₀ - α - β - γ
  have hcf : ∀ a i j l, F a i j l = model α β γ δ' a i j l :=
    closed_form h2 hn hS hW hxy
  have hα := fun h => u_alpha_cond hσ1 hσ2 h2 hcf hxy hxz hyz (hU hxy) h
  have hβ := fun h => u_beta_cond hσ1 hσ2 h2 hcf hxy hxz hyz (hU hxy) h
  have hγ := fun h => u_gamma_cond hσ1 hσ2 h2 hcf hxy hxz hyz (hU hxy) h
  -- the diagonal term vanishes
  have hG : ∀ a b (h : a * σ a + b * σ b = 1), CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃
      (fun a i j l => F a i j l - α * model 1 0 0 0 a i j l - β * model 0 1 0 0 a i j l -
        γ * model 0 0 1 0 a i j l) (uGL σ hσ2 hxy a b h) := by
    intro a b h
    have hu := isUnitaryI_uGL hσ2 hxy a b h
    refine CoefEq.sub_smul (F' := model 0 0 1 0) γ (CoefEq.sub_smul (F' := model 0 1 0 0) β
      (CoefEq.sub_smul (F' := model 1 0 0 0) α (hU hxy a b h) fun h' => ?_) fun h' => ?_)
      fun h' => ?_
    · exact coefEq_FA_of _ (tw_eq_of_tau p hu (hα h').1)
        (tw_pair_of_tau p hσ2 hu (hα h').2)
    · exact coefEq_FB_of _ (tw_eq_of_tau p hu (hβ h').1)
        (tw_pair_of_tau p hσ2 hu (hβ h').2)
    · exact coefEq_FC_of _ (tw_eq_of_tau p hu (hγ h').1)
        (tw_pair_of_tau p hσ2 hu (hγ h').2)
  have hδ : δ' = 0 := u_delta_zero hσ1 hσ2 h2 hxy fun a b h =>
    coefEq_congr (fun a i j l => by simp only [hcf, model]; split_ifs <;> ring) (hG a b h)
  have hF : ∀ a i j l, F a i j l = α * model 1 0 0 0 a i j l + β * model 0 1 0 0 a i j l +
      γ * model 0 0 1 0 a i j l := fun a i j l => by
    rw [hcf, hδ]; simp only [model]; split_ifs <;> ring
  -- hence the conjugated map is `α ι_A + β ι_B + γ ι_C`
  have hψ : conjMap p P r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ =
      α • insA K (ns k) + β • insB K (ns k) + γ • insC K (ns k) := by
    refine (Pi.basisFun K (Fin (ns k))).ext fun a => ?_
    rw [Pi.basisFun_apply]
    refine cf_ext fun i j l => ?_
    have := hF a i j l
    simp only [hFdef] at this
    rw [this]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul,
      insA_apply, insB_apply, insC_apply, cf_tmul_pairT, cf_kappa₂_pairT, cf_kappa₃_pairT,
      model]
    simp
  have hun : ∀ g : KProd K ns Fm,
      IsUnitaryI σ (P⁻¹ * ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P) := fun g =>
    conj_unitaryI P hP (hsub' _ (g k).2)
  exact frame_range k P r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ α β γ hψ
    (fun h g => tw_pair_of_tau' p hσ2 (hun g) (hα h).2)
    (fun h g => tw_pair_of_tau' p hσ2 (hun g) (hβ h).2)
    (fun h g => tw_pair_of_tau p hσ2 (hun g) (hγ h).2)

end Main

end GroupIso.W5HomRange
