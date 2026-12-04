import GroupIso.Classical.C2BA.SUAdjHom

/-!
# Additive equivariant maps for the odd-dimensional special unitary group in characteristic two

Helpers for `GroupIso.Classical.P6bC2BA.su_adjoint_h1_odd` (`family:binary-acyclic`), namespace `GroupIso.W4AdjR`. In odd dimension the radical has, besides the Hermitian
center, the vector part `X ∈ Hom_K(K t, E)`, and the blocks of `End_K(V)` joining `K t` with `E`,
`E^{\bar *}` are vectors. The "Hom matching" of the paper (`family:binary-acyclic`, "the same proof
as in Lemma family:finite-gl excludes it", "No later first grade is allowed by the same Hom
matching") then needs, besides `herm_dual_zero₂` and `herm_nat₂`:

* `dual_vec_hom_zero`: `G`-maps from a tensor product of twisted natural modules to a twisted dual
  module `E^{[a]*}` vanish (tensor duality, as `dual_left_hom_zero`);
* `herm_vec_zero₂`, `herm_triv_zero₂`: additive `SL_m(K)`-maps from the Hermitian matrices to
  `E^{[a]}`, `E^{[a]*}` or `K` vanish;
* `vec_add_zero`: an additive `SL_m(K)`-map from `K^m` vanishes when every `K`-linear map from
  every twist `E^{[s]}` does; `vec_triv_zero`, `vec_mat_zero`, `vec_matDual_zero`: to `K`,
  `E^{[a]} ⊗ E^{[b]}` and `E ⊗ E^*`.

All proved.
-/

namespace GroupIso.W4AdjR

open Matrix GroupIso.Classical
open GroupIso.Classical.P6Unit (cT cT_apply cT_mul cT_add cT_smul cT_cT glTwistF_self
  exists_semilinear_decomp iterateFrobenius_comp_apply iterateFrobenius_log pow_pow_log)
open scoped TensorProduct

/-! ## Tensor duality for a dual vector target -/

section Dual

variable {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime]
  [CharP K p]

/-- Moving the dual target `E^{[a]*}` (`v ↦ A^{-T} v`) to the source: a `G`-map from a tensor
product of `r` twisted natural modules to it is zero, since `v ↦ (w ↦ w ⬝ v)` turns it into an
invariant linear form on a tensor product of length `r + 1` (`family:parabolic-hom`). -/
theorem dual_vec_hom_zero {n r : ℕ} (hn : r + 3 ≤ n) (s : Fin r → ℕ) (a : ℕ)
    (G : Subgroup (GL (Fin n) K)) (hG : slG K n ≤ G)
    (φ : (⨂[F] _ : Fin r, Fin n → F) →ₗ[F] (Fin n → F))
    (hφ : ∀ g ∈ G, ∀ z, φ (twistTensorAct (K := K) p n r s g z) =
      ((glTwistF p n a g)⁻¹)ᵀ *ᵥ φ z) : φ = 0 := by
  classical
  let B : (Fin n → F) →ₗ[F] ((Fin n → F) →ₗ[F] F) :=
    LinearMap.mk₂ F (fun v w => w ⬝ᵥ v) (fun v v' w => dotProduct_add w v v')
      (fun c v w => dotProduct_smul c w v) (fun v w w' => add_dotProduct w w' v)
      (fun c v w => smul_dotProduct c w v)
  have hB : ∀ v w, B v w = w ⬝ᵥ v := fun v w => rfl
  let μ : (Fin (r + 1) → Fin n → F) →ₘₗ[F] F :=
    ((B ∘ₗ φ).compMultilinearMap (PiTensorProduct.tprod F)).uncurryRight
  have hμ : ∀ v, μ v = v (Fin.last r) ⬝ᵥ φ (PiTensorProduct.tprod F (Fin.init v)) := fun v => by
    simp [μ, MultilinearMap.uncurryRight_apply, hB]
  let e0 := PiTensorProduct.isEmptyEquiv (R := F) (s := fun _ : Fin 0 => Fin n → F) (Fin 0)
  let Ψ := PiTensorProduct.lift (e0.symm.toLinearMap.compMultilinearMap μ)
  have hΨ : ∀ v, Ψ (PiTensorProduct.tprod F v) = e0.symm (μ v) := fun v => by simp [Ψ]
  have hΨ0 : Ψ = 0 := tensor_hom_zero_of_ne (by omega) (by omega)
    (Fin.snoc (α := fun _ => ℕ) s a) Fin.elim0 G hG Ψ
    fun g hg => PiTensorProduct.ext (MultilinearMap.ext fun v => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, twistTensorAct_tprod',
        hΨ, twistTensorAct_zero]
      congr 1
      rw [hμ, hμ]
      have hinit : Fin.init (fun k => glTwistF (K := K) (F := F) p n
            (Fin.snoc (α := fun _ => ℕ) s a k) g *ᵥ v k) =
          fun i => glTwistF (K := K) (F := F) p n (s i) g *ᵥ Fin.init v i := by
        funext i
        simp [Fin.init]
      rw [hinit, ← twistTensorAct_tprod', hφ g hg, Fin.snoc_last, dotProduct_mulVec_left,
        Matrix.mulVec_mulVec, ← Matrix.transpose_mul, glTwistF_inv_mul, Matrix.transpose_one,
        Matrix.one_mulVec])
  refine eq_zero_of_tprod φ fun w => ?_
  funext j
  have h1 := LinearMap.congr_fun hΨ0 (PiTensorProduct.tprod F (Fin.snoc w (Pi.single j 1)))
  rw [hΨ, LinearMap.zero_apply, ← map_zero e0.symm] at h1
  have h2 := e0.symm.injective h1
  rw [hμ, Fin.init_snoc, Fin.snoc_last, single_one_dotProduct] at h2
  simpa using h2

end Dual

/-! ## Additive maps from the Hermitian matrices -/

section Herm

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

/-- **Vector targets** for the Hermitian parameter in characteristic `2` (`family:binary-acyclic`):
an additive map `φ` of the Hermitian matrices to `K^m` with `φ(A B Aᴴ) = L(A) φ(B)` for
`A ∈ SL_m(K)`, `L` a twisted natural or twisted dual action, vanishes (`m ≥ 5`): its
prime-field components are `K`-linear maps from `E^{[s]} ⊗ E^{[s+f]}` (`herm_components₂`), zero
by `tensor_hom_zero_of_ne` (lengths `2`, `1`) or `dual_vec_hom_zero` (lengths `3`, `0`). -/
theorem herm_vec_zero₂ (hm : 5 ≤ m) (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K 2 f x) (a : ℕ)
    (L : GL (Fin m) K → Matrix (Fin m) (Fin m) K)
    (hL : L = (fun g => glTwistF (K := K) (F := K) 2 m a g) ∨
      L = fun g => ((glTwistF (K := K) (F := K) 2 m a g)⁻¹)ᵀ)
    (φ : Matrix (Fin m) (Fin m) K → (Fin m → K))
    (hadd : ∀ B B', cT σ B = B → cT σ B' = B' → φ (B + B') = φ B + φ B')
    (heq : ∀ A ∈ slG K m, ∀ B, cT σ B = B →
      φ ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K)) =
        L A *ᵥ φ B) :
    ∀ B, cT σ B = B → φ B = 0 := by
  obtain ⟨χ, hsum, hχ⟩ := P6bC2BA.herm_components₂ σ hσ hσ1 hf
    (slG K m : Set (GL (Fin m) K)) (fun A => Matrix.toLin' (L A)) φ hadd
    (fun A hA B hB => heq A hA B hB)
  intro B hB
  rw [hsum B hB]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs' := Finset.mem_range.1 hs
  have hχ' : ∀ g ∈ slG K m, ∀ Y, χ s (glTwistF (K := K) (F := K) 2 m s g * Y *
      (glTwistF (K := K) (F := K) 2 m (s + f) g)ᵀ) = L g *ᵥ χ s Y := by
    intro g hg Y
    rw [glTwistF_self, glTwistF_self]
    exact hχ s hs' g hg Y
  have hzero : χ s = 0 := by
    set Ψ := χ s ∘ₗ (matTensor (F := K) m).symm.toLinearMap with hΨ
    rcases hL with rfl | rfl
    · have h0 : (vecTensor (F := K) m).toLinearMap ∘ₗ Ψ = 0 :=
        tensor_hom_zero_of_ne (by omega) (by omega) ![s, s + f] ![a] (slG K m) le_rfl _
          fun g hg => LinearMap.ext fun z => by
            obtain ⟨Y, rfl⟩ := (matTensor (F := K) m).surjective z
            simp only [hΨ, LinearMap.comp_apply, LinearEquiv.coe_coe,
              LinearEquiv.symm_apply_apply, ← matTensor_act, hχ' g hg, vecTensor_act]
      refine LinearMap.ext fun Y => ?_
      have := LinearMap.congr_fun h0 (matTensor m Y)
      simpa [hΨ] using this
    · have h0 : Ψ = 0 := dual_vec_hom_zero (p := 2) (by omega) ![s, s + f] a (slG K m) le_rfl Ψ
        fun g hg z => by
          obtain ⟨Y, rfl⟩ := (matTensor (F := K) m).surjective z
          simp only [hΨ, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearEquiv.symm_apply_apply, ← matTensor_act, hχ' g hg]
      refine LinearMap.ext fun Y => ?_
      have := LinearMap.congr_fun h0 (matTensor m Y)
      simpa [hΨ] using this
  rw [hzero]
  rfl

/-- An additive `SL_m(K)`-invariant function of the Hermitian matrices vanishes in
characteristic `2` (`m ≥ 4`; `family:binary-acyclic`, the block `End_K(K t)`). -/
theorem herm_triv_zero₂ (hm : 4 ≤ m) (σ : K ≃+* K) (hσ : ∀ x, σ (σ x) = x)
    (hσ1 : σ ≠ RingEquiv.refl K) {f : ℕ} (hf : ∀ x, σ x = iterateFrobenius K 2 f x)
    (φ : Matrix (Fin m) (Fin m) K → K)
    (hadd : ∀ B B', cT σ B = B → cT σ B' = B' → φ (B + B') = φ B + φ B')
    (heq : ∀ A ∈ slG K m, ∀ B, cT σ B = B →
      φ ((A : Matrix (Fin m) (Fin m) K) * B * cT σ (A : Matrix (Fin m) (Fin m) K)) = φ B) :
    ∀ B, cT σ B = B → φ B = 0 := by
  obtain ⟨χ, hsum, hχ⟩ := P6bC2BA.herm_components₂ σ hσ hσ1 hf
    (slG K m : Set (GL (Fin m) K)) (fun _ => LinearMap.id) φ hadd
    (fun A hA B hB => heq A hA B hB)
  intro B hB
  rw [hsum B hB]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs' := Finset.mem_range.1 hs
  rw [P6Unit.mat_triv_hom_zero (p := 2) hm (slG K m) le_rfl s (s + f) (χ s) fun g hg Y => by
    rw [glTwistF_self, glTwistF_self]
    exact hχ s hs' g hg Y]
  rfl

/-! ## Additive maps from vectors -/

/-- **Additive maps from `K^m`** (`family:binary-acyclic`): an additive map `φ : K^m → W` with
`φ(A v) = L(A) φ(v)` for `A ∈ SL_m(K)` vanishes if, for every `s`, every `K`-linear map `χ` with
`χ(A^{[s]} v) = L(A) χ(v)` vanishes (the semilinear components `exists_semilinear_decomp`, as in
`P6Unit.vec_nat`). -/
theorem vec_add_zero {W : Type*} [AddCommGroup W] [Module K W]
    (L : GL (Fin m) K → W →ₗ[K] W) (φ : (Fin m → K) → W)
    (hadd : ∀ v w, φ (v + w) = φ v + φ w)
    (heq : ∀ A ∈ slG K m, ∀ v, φ ((A : Matrix (Fin m) (Fin m) K) *ᵥ v) = L A (φ v))
    (hlin : ∀ s (χ : (Fin m → K) →ₗ[K] W),
      (∀ A ∈ slG K m, ∀ v, χ ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 s) *ᵥ v) =
        L A (χ v)) → χ = 0) :
    ∀ v, φ v = 0 := by
  classical
  set e := Nat.log 2 (Fintype.card K) with he
  obtain ⟨ψ, hsum, hsemi, heqv⟩ :=
    exists_semilinear_decomp (K := K) (p := 2) (AddMonoidHom.mk' φ hadd)
  have hfv : ∀ (t : ℕ) (M : Matrix (Fin m) (Fin m) K) (v : Fin m → K),
      (fun i => iterateFrobenius K 2 t ((M *ᵥ v) i)) =
        M.map (iterateFrobenius K 2 t) *ᵥ fun i => iterateFrobenius K 2 t (v i) := by
    intro t M v
    funext i
    exact RingHom.map_mulVec (iterateFrobenius K 2 t) M v i
  have hlin' : ∀ s, s ≤ e → ∀ (c : K) (v : Fin m → K),
      ψ s (fun i => iterateFrobenius K 2 (e - s) ((c • v) i)) =
        c • ψ s (fun i => iterateFrobenius K 2 (e - s) (v i)) := by
    intro s hs c v
    have : (fun i => iterateFrobenius K 2 (e - s) ((c • v) i)) =
        iterateFrobenius K 2 (e - s) c • fun i => iterateFrobenius K 2 (e - s) (v i) := by
      funext i
      simp
    rw [this, hsemi, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hs,
      pow_pow_log]
  have hid : ∀ (s : ℕ), s ≤ e → ∀ x : K, iterateFrobenius K 2 (s + (e - s)) x = x := by
    intro s hs x
    rw [Nat.add_sub_cancel' hs]
    exact iterateFrobenius_log x
  have hψ0 : ∀ s ∈ Finset.range e, ∀ v, ψ s v = 0 := by
    intro s hs v
    have hs' : s ≤ e := (Finset.mem_range.1 hs).le
    let χ : (Fin m → K) →ₗ[K] W :=
      { toFun := fun v => ψ s (fun i => iterateFrobenius K 2 (e - s) (v i))
        map_add' := fun v w => by
          rw [← map_add]
          congr 1
          funext i
          simp
        map_smul' := fun c v => hlin' s hs' c v }
    have hχ0 : χ = 0 := hlin s χ fun g hg v => by
      change ψ s (fun i => iterateFrobenius K 2 (e - s)
        (((g : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 s) *ᵥ v) i)) =
          L g (ψ s (fun i => iterateFrobenius K 2 (e - s) (v i)))
      rw [hfv, Matrix.map_map]
      have e1 : (g : Matrix (Fin m) (Fin m) K).map
          (iterateFrobenius K 2 (e - s) ∘ iterateFrobenius K 2 s) = g := by
        ext i j
        simp only [Matrix.map_apply, Function.comp_apply, iterateFrobenius_comp_apply]
        exact hid s hs' _
      rw [e1]
      exact heqv (Matrix.toLin' (g : Matrix (Fin m) (Fin m) K)) (L g) (fun v => heq g hg v) s _
    have hvv : v = fun i => iterateFrobenius K 2 (e - s) (iterateFrobenius K 2 s (v i)) := by
      funext i
      rw [iterateFrobenius_comp_apply, hid s hs']
    have h1 : ψ s v = χ (fun i => iterateFrobenius K 2 s (v i)) := congrArg (ψ s) hvv
    rw [h1, hχ0, LinearMap.zero_apply]
  intro v
  have hv : φ v = ∑ s ∈ Finset.range e, ψ s v := hsum v
  rw [hv]
  exact Finset.sum_eq_zero fun s hs => hψ0 s hs v

/-- An additive `SL_m(K)`-invariant function of `K^m` vanishes (`m ≥ 3`). -/
theorem vec_triv_zero (hm : 3 ≤ m) (φ : (Fin m → K) → K) (hadd : ∀ v w, φ (v + w) = φ v + φ w)
    (heq : ∀ A ∈ slG K m, ∀ v, φ ((A : Matrix (Fin m) (Fin m) K) *ᵥ v) = φ v) :
    ∀ v, φ v = 0 := by
  refine vec_add_zero (fun _ => LinearMap.id) φ hadd heq fun s χ hχ => ?_
  let e0 := PiTensorProduct.isEmptyEquiv (R := K) (s := fun _ : Fin 0 => Fin m → K) (Fin 0)
  set Ψ := e0.symm.toLinearMap ∘ₗ χ ∘ₗ (vecTensor (F := K) m).symm.toLinearMap with hΨ
  have hΨ0 : Ψ = 0 := tensor_hom_zero_of_ne (K := K) (F := K) (p := 2) (by omega) (by omega)
    ![s] Fin.elim0 (slG K m) le_rfl Ψ (fun g hg => LinearMap.ext fun z => by
      obtain ⟨v, rfl⟩ := (vecTensor (F := K) m).surjective z
      simp only [hΨ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        ← vecTensor_act, glTwistF_self, twistTensorAct_zero]
      rw [hχ g hg]
      rfl)
  refine LinearMap.ext fun v => ?_
  have := LinearMap.congr_fun hΨ0 (vecTensor m v)
  simpa [hΨ] using this

/-- An additive map `φ : K^m → Mat_m(K)` with `φ(A v) = A^{[a]} φ(v) (A^{[b]})ᵀ` for
`A ∈ SL_m(K)` vanishes (`m ≥ 5`). -/
theorem vec_mat_zero (hm : 5 ≤ m) (a b : ℕ) (φ : (Fin m → K) → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ v w, φ (v + w) = φ v + φ w)
    (heq : ∀ A ∈ slG K m, ∀ v, φ ((A : Matrix (Fin m) (Fin m) K) *ᵥ v) =
      (A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 a) * φ v *
        ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 b))ᵀ) :
    ∀ v, φ v = 0 := by
  refine vec_add_zero (fun A => P6Unit.sandLin ((A : Matrix (Fin m) (Fin m) K).map
    (iterateFrobenius K 2 a)) ((A : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K 2 b)))
    φ hadd (fun A hA v => by rw [heq A hA v]; rfl) fun s χ hχ => ?_
  exact vec_mat_hom_zero (K := K) (F := K) (p := 2) hm (slG K m) le_rfl s a b χ fun g hg v => by
    rw [glTwistF_self, glTwistF_self, glTwistF_self, hχ g hg]
    rfl

/-- An additive map `φ : K^m → Mat_m(K)` with `φ(A v) = A φ(v) A⁻¹` for `A ∈ SL_m(K)` vanishes
(`m ≥ 5`; the target `E ⊗ E^*`, `dual_right_hom_zero`). -/
theorem vec_matDual_zero (hm : 5 ≤ m) (φ : (Fin m → K) → Matrix (Fin m) (Fin m) K)
    (hadd : ∀ v w, φ (v + w) = φ v + φ w)
    (heq : ∀ A ∈ slG K m, ∀ v, φ ((A : Matrix (Fin m) (Fin m) K) *ᵥ v) =
      (A : Matrix (Fin m) (Fin m) K) * φ v * ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) :
    ∀ v, φ v = 0 := by
  refine vec_add_zero (fun A => P6Unit.sandLin (A : Matrix (Fin m) (Fin m) K)
    ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) φ hadd
    (fun A hA v => by rw [heq A hA v, P6Unit.sandLin_apply, Matrix.transpose_transpose])
    fun s χ hχ => ?_
  have h0 := dual_right_hom_zero (K := K) (F := K) (p := 2) (le_refl 1) (by omega) ![s] 0 0
    (slG K m) le_rfl (χ ∘ₗ (vecTensor (F := K) m).symm.toLinearMap) fun g hg z => by
      obtain ⟨v, rfl⟩ := (vecTensor (F := K) m).surjective z
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        ← vecTensor_act, glTwistF_self]
      rw [hχ g hg, P6Unit.sandLin_apply, Matrix.transpose_transpose, Matrix.transpose_transpose,
        P6bC2BA.map_frob_zero, Matrix.coe_units_inv]
  refine LinearMap.ext fun v => ?_
  have := LinearMap.congr_fun h0 (vecTensor m v)
  simpa using this

end Herm

end GroupIso.W4AdjR
