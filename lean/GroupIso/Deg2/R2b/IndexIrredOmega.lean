import GroupIso.Deg2.R2b.IndexIrredBasic
import GroupIso.Deg2.R2b.Omega

/-!
# Irreducibility of the natural module: `Ω`

The case `Ω_a(K, Q) = [O(Q), O(Q)]` of `GroupIso.Deg2.R2bIndex.classical_natural_irreducible`
(`thm:large-component`: "The natural modules are absolutely irreducible"; used in the proof of
`lem:multiplicity-bound`), for a quadratic form `Q(x) = xᵀ Q x` with
nondegenerate polar form `β(x, y) = xᵀ (Q + Qᵀ) y` and a totally singular subspace of dimension
at least `3`. Nothing here depends on the characteristic.

* `omega_root_mem`: for a totally singular family `e_1, …, e_w`, `w ≥ 3`, with a singular dual
  family, the Siegel transformation `x ↦ x + β(e_j, x) e_i - β(e_i, x) e_j` (`i ≠ j`) lies in `Ω`
  (`GroupIso.Deg2.R2b.omega_elem_mem`: it is a commutator in `O(Q)`). So an invariant subspace
  `U` contains `β(e_j, x) e_i - β(e_i, x) e_j` for `x ∈ U` (`RootClosed`).
* Fix a hyperbolic family `e_j`, `f_j` of singular vectors. If `e_k ∈ U`, the Siegel
  transformations of the families `(e_j)` and `(f_j)` put every `e_j` and `f_j` into `U`
  (`all_of_e`). For `z` orthogonal to the family, `v = f_0 - Q(z) e_0 + z` is singular, and
  `(e_1, v, e_2)` is a totally singular family with the singular dual family `(f_1, e_0, f_2)`; its
  Siegel transformation moves `f_1` to `f_1 - v`, so `v ∈ U` and `z ∈ U`. Hence `U = K^a`.
* If `0 ≠ u ∈ U`: if `β(e_j, u) ≠ 0`, the Siegel transformations give
  `β(e_j, u) e_i - β(e_i, u) e_j ∈ U` and then some `f_k ∈ U` (`caseB`); symmetrically if
  `β(f_j, u) ≠ 0`; otherwise `u` is orthogonal to the family, `β(z, u) ≠ 0` for the projection `z`
  of some vector, and the Siegel transformation of `(e_1, v, e_2)` moves `u` by `β(z, u) e_1`.

All proved.
-/

namespace GroupIso.Deg2.R2bIndex

open Matrix Module GroupIso.MatrixGroup GroupIso.Deg2.R2b

variable {K : Type*} [Field K] {a : ℕ}

section Omega

variable {Q : Matrix (Fin a) (Fin a) K} {U : Submodule K (Fin a → K)} {w : ℕ}
  {e f : Fin w → Fin a → K}

/-- `U` contains `β(e_j, x) e_i - β(e_i, x) e_j` for every `x ∈ U` and `i ≠ j`. -/
def RootClosed (Q : Matrix (Fin a) (Fin a) K) (U : Submodule K (Fin a → K)) {w : ℕ}
    (e : Fin w → Fin a → K) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ U, pol Q (e j) x • e i - pol Q (e i) x • e j ∈ U

/-- **Siegel transformations of a totally singular family lie in `Ω`**, so a subspace invariant
under `Ω` is `RootClosed` for every totally singular family of size at least `3` with a singular
dual family. -/
theorem omega_root_mem (hw : 3 ≤ w) (he : IsoFam (RingHom.id K) (Q + Qᵀ) e)
    (hd : IsDual (RingHom.id K) (Q + Qᵀ) e f) (hQe : ∀ i, quadForm Q (e i) = 0)
    (hQf : ∀ i, quadForm Q (f i) = 0) {T : Subgroup (GL (Fin a) K)}
    (hT : T = ⁅orthSub Q, orthSub Q⁆)
    (hU : ∀ g ∈ T, ∀ v ∈ U, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ U) : RootClosed Q U e := by
  intro i j hij x hx
  have hmem := omega_elem_mem hw he hd hQe hQf 1 hij
  rw [← hT] at hmem
  have h1 := hU _ hmem x hx
  rw [radX_elem_mulVec Q he 1 hij x] at h1
  have := U.sub_mem h1 hx
  convert this using 1
  simp only [one_mul]
  abel

/-- From `e_l ∈ U`, every `f_m`, `m ≠ l`, lies in `U`. -/
theorem stepF (hXf : RootClosed Q U f)
    (hfe : ∀ i j, pol Q (f i) (e j) = if i = j then 1 else 0) {l m : Fin w} (hl : e l ∈ U)
    (hml : m ≠ l) : f m ∈ U := by
  have := hXf m l hml (e l) hl
  rwa [hfe l l, hfe m l, ite_eq_left rfl, ite_eq_right hml, one_smul, zero_smul, sub_zero]
    at this

/-- From `e_k ∈ U` (`w ≥ 3`), every `e_j` and every `f_j` lies in `U`. -/
theorem all_of_e (hw : 3 ≤ w) (hXe : RootClosed Q U e) (hXf : RootClosed Q U f)
    (hd : ∀ i j, pol Q (e i) (f j) = if i = j then 1 else 0)
    (hfe : ∀ i j, pol Q (f i) (e j) = if i = j then 1 else 0) {k : Fin w} (hk : e k ∈ U) :
    (∀ j, e j ∈ U) ∧ ∀ j, f j ∈ U := by
  have hf' : ∀ m, m ≠ k → f m ∈ U := fun m hm => stepF hXf hfe hk hm
  have hE : ∀ l, e l ∈ U := fun l => by
    obtain ⟨m, hkm, hlm⟩ := exists_third hw k l
    exact stepF hXe hd (hf' m (Ne.symm hkm)) hlm
  refine ⟨hE, fun m => ?_⟩
  obtain ⟨l, hml, -⟩ := exists_third hw m m
  exact stepF hXf hfe (hE l) hml

/-- If `β(e_j, u) ≠ 0` for some `u ∈ U` (`w ≥ 3`), some `f_k` lies in `U`. -/
theorem caseB (hw : 3 ≤ w) (hXe : RootClosed Q U e) (hXf : RootClosed Q U f)
    (hfe : ∀ i j, pol Q (f i) (e j) = if i = j then 1 else 0) {u : Fin a → K} (hu : u ∈ U)
    {j : Fin w} (hj : pol Q (e j) u ≠ 0) : ∃ k, f k ∈ U := by
  obtain ⟨i, hji, -⟩ := exists_third hw j j
  have hy := hXe i j (Ne.symm hji) u hu
  obtain ⟨k, hik, hjk⟩ := exists_third hw i j
  have h2 := hXf k i (Ne.symm hik) _ hy
  have hfi : pol Q (f i) (pol Q (e j) u • e i - pol Q (e i) u • e j) = pol Q (e j) u := by
    have h1 : pol Q (f i) (e i) = 1 := by rw [hfe]; simp
    have h2 : pol Q (f i) (e j) = 0 := by rw [hfe]; simp [Ne.symm hji]
    simp only [pol] at h1 h2 ⊢
    simp only [hf_sub_right, hf_smul_right, h1, h2]
    ring
  have hfk : pol Q (f k) (pol Q (e j) u • e i - pol Q (e i) u • e j) = 0 := by
    have h1 : pol Q (f k) (e i) = 0 := by rw [hfe]; simp [Ne.symm hik]
    have h2 : pol Q (f k) (e j) = 0 := by rw [hfe]; simp [Ne.symm hjk]
    simp only [pol] at h1 h2 ⊢
    simp only [hf_sub_right, hf_smul_right, h1, h2]
    ring
  rw [hfi, hfk, zero_smul, sub_zero] at h2
  refine ⟨k, ?_⟩
  have := U.smul_mem (pol Q (e j) u)⁻¹ h2
  rwa [smul_smul, inv_mul_cancel₀ hj, one_smul] at this

end Omega

/-- **The natural module of `Ω_a(K, Q)` is irreducible** (`Q + Qᵀ` invertible, a totally
singular subspace of dimension at least `3`). -/
theorem omega_irreducible {Q : Matrix (Fin a) (Fin a) K} (hQu : IsUnit (Q + Qᵀ).det)
    (hW : ∃ W : Submodule K (Fin a → K), 3 ≤ finrank K W ∧ ∀ x ∈ W, quadForm Q x = 0)
    {T : Subgroup (GL (Fin a) K)} (hT : T = ⁅orthSub Q, orthSub Q⁆)
    (U : Submodule K (Fin a → K))
    (hU : ∀ g ∈ T, ∀ v ∈ U, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨W, hW3, hWQ⟩ := hW
  obtain ⟨e, f, he, hfi, hd, hQe, hQf⟩ := omega_family Q hQu W hWQ
  have hsym : ∀ x y, pol Q y x = 1 * (RingHom.id K) (pol Q x y) := pol_comm
  have hfe : ∀ i j, pol Q (f i) (e j) = if i = j then 1 else 0 := fun i j => by
    show hf (RingHom.id K) (Q + Qᵀ) (f i) (e j) = _
    rw [hf_f_e hsym hd i j]
    simp only [eq_comm]
  have hdf : IsDual (RingHom.id K) (Q + Qᵀ) f e := hfe
  have hXe : RootClosed Q U e := omega_root_mem hW3 he hd hQe hQf hT hU
  have hXf : RootClosed Q U f := omega_root_mem hW3 hfi hdf hQf hQe hT hU
  set i₀ : Fin (finrank K W) := ⟨0, by omega⟩
  set i₁ : Fin (finrank K W) := ⟨1, by omega⟩
  set i₂ : Fin (finrank K W) := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  -- values of the form on the family
  have hee : ∀ i j, pol Q (e i) (e j) = 0 := he
  have hff : ∀ i j, pol Q (f i) (f j) = 0 := hfi
  have hef : ∀ i j, pol Q (e i) (f j) = if i = j then 1 else 0 := hd
  have hz_e : ∀ z, (∀ j, pol Q (e j) z = 0) → ∀ j, pol Q z (e j) = 0 := fun z hz j => by
    rw [hsym (e j) z, hz j]; simp
  have hz_f : ∀ z, (∀ j, pol Q (f j) z = 0) → ∀ j, pol Q z (f j) = 0 := fun z hz j => by
    rw [hsym (f j) z, hz j]; simp
  -- the Siegel transformation of `(e_1, v, e_2)` for `v = f_0 - Q(z) e_0 + z`
  have hR : ∀ z, (∀ j, pol Q (e j) z = 0) → (∀ j, pol Q (f j) z = 0) → ∀ x ∈ U,
      pol Q (f i₀ - quadForm Q z • e i₀ + z) x • e i₁ -
        pol Q (e i₁) x • (f i₀ - quadForm Q z • e i₀ + z) ∈ U := by
    intro z hz1 hz2 x hx
    set v := f i₀ - quadForm Q z • e i₀ + z with hv
    have hz1' := hz_e z hz1
    have hz2' := hz_f z hz2
    -- `v` is singular
    have hfe₀ : pol Q (f i₀) (e i₀) = 1 := by rw [hfe]; simp
    have hQv : quadForm Q v = 0 := by
      rw [hv, quad_add, quad_sub, quad_smul, hQf, hQe]
      have h2 := hz2 i₀
      have h3 := hz1 i₀
      simp only [pol] at hfe₀ h2 h3 ⊢
      simp only [hf_smul_right, hf_sub_left, hf_smul_left, RingHom.id_apply, hfe₀, h2, h3]
      ring
    -- `β(e_i, v) = 0` and `β(v, e_i) = 0` for `i ≠ 0`
    have hev : ∀ i, i ≠ i₀ → pol Q (e i) v = 0 := fun i hi => by
      have h1 := hef i i₀
      have h2 := hee i i₀
      have h3 := hz1 i
      simp only [pol] at h1 h2 h3 ⊢
      simp only [hv, hf_add_right, hf_sub_right, hf_smul_right, h1, h2, h3, ite_eq_right hi]
      ring
    have hve : ∀ i, i ≠ i₀ → pol Q v (e i) = 0 := fun i hi => by
      rw [hsym (e i) v, hev i hi]; simp
    have hvv : pol Q v v = 0 := by rw [pol_self, hQv, mul_zero]
    have hvf : ∀ i, i ≠ i₀ → pol Q v (f i) = 0 := fun i hi => by
      have h1 := hff i₀ i
      have h2 := hef i₀ i
      have h3 := hz2' i
      simp only [pol] at h1 h2 h3 ⊢
      simp only [hv, hf_add_left, hf_sub_left, hf_smul_left, h1, h2, h3, ite_eq_right hi.symm,
        RingHom.id_apply]
      ring
    have hve₀ : pol Q v (e i₀) = 1 := by
      have h2 := hee i₀ i₀
      have h3 := hz1' i₀
      simp only [pol] at hfe₀ h2 h3 ⊢
      simp only [hv, hf_add_left, hf_sub_left, hf_smul_left, hfe₀, h2, h3, RingHom.id_apply]
      ring
    -- the family `(e_1, v, e_2)` with dual `(f_1, e_0, f_2)`
    let e' : Fin 3 → Fin a → K := ![e i₁, v, e i₂]
    let f' : Fin 3 → Fin a → K := ![f i₁, e i₀, f i₂]
    have he' : IsoFam (RingHom.id K) (Q + Qᵀ) e' := by
      have a1 := hee i₁ i₁
      have a2 := hee i₁ i₂
      have a3 := hee i₂ i₁
      have a4 := hee i₂ i₂
      have a5 := hev i₁ h01.symm
      have a6 := hev i₂ h02.symm
      have a7 := hve i₁ h01.symm
      have a8 := hve i₂ h02.symm
      simp only [pol] at a1 a2 a3 a4 a5 a6 a7 a8 hvv
      intro r s
      fin_cases r <;> fin_cases s <;> simp [e', a1, a2, a3, a4, a5, a6, a7, a8, hvv]
    have hd' : IsDual (RingHom.id K) (Q + Qᵀ) e' f' := by
      have a1 := hef i₁ i₁
      have a2 := hee i₁ i₀
      have a3 := hef i₁ i₂
      have a4 := hvf i₁ h01.symm
      have a5 := hvf i₂ h02.symm
      have a6 := hef i₂ i₁
      have a7 := hee i₂ i₀
      have a8 := hef i₂ i₂
      simp only [pol] at a1 a2 a3 a4 a5 a6 a7 a8 hve₀
      intro r s
      fin_cases r <;> fin_cases s <;>
        simp [e', f', a1, a2, a3, a4, a5, a6, a7, a8, hve₀, h12, h12.symm]
    have hQe' : ∀ r, quadForm Q (e' r) = 0 := fun r => by
      fin_cases r <;> simp [e', hQe, hQv]
    have hQf' : ∀ r, quadForm Q (f' r) = 0 := fun r => by
      fin_cases r <;> simp [f', hQe, hQf]
    have := omega_root_mem (le_refl 3) he' hd' hQe' hQf' hT hU 0 1 (by decide) x hx
    simpa [e'] using this
  -- Step A: all of the family in `U` gives everything
  have stepA : (∀ j, e j ∈ U) → (∀ j, f j ∈ U) → U = ⊤ := by
    intro hE hF
    refine eq_top_of_hyp hsym he hfi hd hE hF fun z hz1 hz2 => ?_
    have h1 := hR z hz1 hz2 (f i₁) (hF i₁)
    have hvf : pol Q (f i₀ - quadForm Q z • e i₀ + z) (f i₁) = 0 := by
      have a1 := hff i₀ i₁
      have a2 := hef i₀ i₁
      have a3 := hz_f z hz2 i₁
      simp only [pol] at a1 a2 a3 ⊢
      simp only [hf_add_left, hf_sub_left, hf_smul_left, a1, a2, a3, ite_eq_right h01,
        RingHom.id_apply]
      ring
    have hef1 : pol Q (e i₁) (f i₁) = 1 := by rw [hef, ite_eq_left rfl]
    rw [hvf, hef1, zero_smul, one_smul, zero_sub] at h1
    have hv := U.neg_mem h1
    rw [neg_neg] at hv
    have := U.sub_mem hv (U.sub_mem (hF i₀) (U.smul_mem (quadForm Q z) (hE i₀)))
    rwa [add_sub_cancel_left] at this
  have fromE : ∀ k, e k ∈ U → U = ⊤ := fun k hk => by
    obtain ⟨hE, hF⟩ := all_of_e hW3 hXe hXf hef hfe hk
    exact stepA hE hF
  have fromF : ∀ k, f k ∈ U → U = ⊤ := fun k hk => by
    obtain ⟨hF, hE⟩ := all_of_e hW3 hXf hXe hfe hef hk
    exact stepA hE hF
  -- Step B: a nonzero vector of `U`
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  by_cases h1 : ∃ j, pol Q (e j) u ≠ 0
  · obtain ⟨j, hj⟩ := h1
    obtain ⟨k, hk⟩ := caseB hW3 hXe hXf hfe huU hj
    exact fromF k hk
  by_cases h2 : ∃ j, pol Q (f j) u ≠ 0
  · obtain ⟨j, hj⟩ := h2
    obtain ⟨k, hk⟩ := caseB hW3 hXf hXe hef huU hj
    exact fromE k hk
  push Not at h1 h2
  obtain ⟨y, hy⟩ := exists_hf_ne_zero (σ := RingHom.id K) hQu hu0
  set z := hproj (RingHom.id K) (Q + Qᵀ) e f y
  have hz1 : ∀ j, pol Q (e j) z = 0 := hf_e_hproj he hd y
  have hz2 : ∀ j, pol Q (f j) z = 0 := hf_f_hproj hsym hfi hd y
  have hzu : pol Q z u = pol Q y u := hf_hproj_left h1 h2 y
  have h3 := hR z hz1 hz2 u huU
  have hvu : pol Q (f i₀ - quadForm Q z • e i₀ + z) u = pol Q y u := by
    have a1 := h1 i₀
    have a2 := h2 i₀
    simp only [pol] at a1 a2 hzu ⊢
    simp only [hf_add_left, hf_sub_left, hf_smul_left, a1, a2, hzu, RingHom.id_apply]
    ring
  rw [hvu, h1 i₁, zero_smul, sub_zero] at h3
  have := U.smul_mem (pol Q y u)⁻¹ h3
  rw [smul_smul, inv_mul_cancel₀ hy, one_smul] at this
  exact fromE i₁ this

end GroupIso.Deg2.R2bIndex
