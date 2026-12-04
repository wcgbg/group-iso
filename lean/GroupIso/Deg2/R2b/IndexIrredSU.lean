import GroupIso.Deg2.R2b.IndexIrredBasic
import GroupIso.Deg2.R2b.SU

/-!
# Irreducibility of the natural module: `SU`

The case `SU_a(K, B)` of `GroupIso.Deg2.R2bIndex.classical_natural_irreducible` (`thm:large-component`:
"The natural modules are absolutely irreducible"; used in the proof of `lem:multiplicity-bound`). The form is `h(x, y) = σ(x)ᵀ B y` with `h(y, x) = σ(h(x, y))`.

* The unitary transvections `x ↦ x + c h(v, x) v`, `v` isotropic, `c = d - σ(d) ≠ 0` (so
  `σ(c) = -c`), are radical elements of the one-vector family `(v)`, so they lie in `SU`. Hence
  an invariant subspace `U` contains every isotropic `v` with `h(v, x) ≠ 0` for some `x ∈ U`.
* Fix a hyperbolic family `e_j`, `f_j` (`Witt index ≥ 1`). If `e_k ∈ U`, then `f_k ∈ U`, every
  `e_j + f_k` (`j ≠ k`, isotropic) and so every `e_j` and `f_j` lies in `U`; and for `z`
  orthogonal to the family, `f_k + t e_k + z` is isotropic for a suitable `t` (`t + σ(t) =
  -h(z, z)`), so it lies in `U`, and so does `z`. Hence `U = K^a` (`eq_top_of_hyp`).
* If `0 ≠ u ∈ U`, then `h(e_j, u) ≠ 0` or `h(f_j, u) ≠ 0` for some `j` (then `e_j ∈ U`), or `u` is
  orthogonal to the family; then `h(z, u) ≠ 0` for the projection `z` of some vector, and
  `f_k + t e_k + z ∈ U`, which puts `e_k` into `U`.

All proved.
-/

namespace GroupIso.Deg2.R2bIndex

open Matrix Module GroupIso.MatrixGroup GroupIso.Deg2.R2b

variable {K : Type*} [Field K] {a : ℕ}

/-- The unitary transvection `x ↦ x + c h(v, x) v`, a radical element of the one-vector family
`(v)`. -/
theorem su_transv_mulVec {σ : K →+* K} {B : Matrix (Fin a) (Fin a) K} {v : Fin a → K}
    (hv : IsoFam σ B ![v]) (c : K) (x : Fin a → K) :
    ((radX σ B ![v] hv !![c] : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ x =
      x + (c * hf σ B v x) • v := by
  rw [radX_mulVec]
  simp

/-- **The natural module of `SU_a(K, B)` is irreducible** (Witt index at least `w ≥ 1`). -/
theorem su_irreducible {σ : K ≃+* K} (hσ1 : σ ≠ RingEquiv.refl K)
    (hσ2 : σ.trans σ = RingEquiv.refl K) {B : Matrix (Fin a) (Fin a) K} (hBu : IsUnit B.det)
    (hBh : (B.map σ)ᵀ = B) {w : ℕ} (hw : 1 ≤ w) (hiso : HasIsotropic (σ : K →+* K) B w)
    {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1 ∧
      ((g : Matrix (Fin a) (Fin a) K).map σ)ᵀ * B * g = B})
    (U : Submodule K (Fin a → K))
    (hU : ∀ g ∈ T, ∀ v ∈ U, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  right
  set τ : K →+* K := (σ : K →+* K) with hτ
  have hσσ : ∀ c, τ (τ c) = c := fun c => congrArg (fun e : K ≃+* K => e c) hσ2
  have hε : (1 : K) * 1 = 1 := mul_one 1
  have hσε : τ 1 = 1 := map_one τ
  have hBh' : (B.map τ)ᵀ = B := hBh
  have hsym := su_hsym hσσ hBh'
  -- a nonzero `c` with `σ(c) = -c`
  obtain ⟨d, hd⟩ : ∃ d : K, τ d ≠ d := by
    by_contra h
    push Not at h
    exact hσ1 (RingEquiv.ext fun x => h x)
  set c₀ := d - τ d with hc₀
  have hc₀0 : c₀ ≠ 0 := sub_ne_zero.2 (Ne.symm hd)
  have hτc₀ : τ c₀ = -c₀ := by rw [hc₀, map_sub, hσσ]; ring
  -- `t + σ(t)` takes every value `h(v, v)`
  obtain ⟨θ, hθ⟩ : ∃ θ : K, θ + τ θ ≠ 0 := by
    by_cases h2 : (2 : K) = 0
    · refine ⟨d, fun h => hd ?_⟩
      have h' : τ d = -d := eq_neg_of_add_eq_zero_right h
      rw [h']
      have : (2 : K) * d = 0 := by rw [h2, zero_mul]
      linear_combination -this
    · exact ⟨1, by rw [map_one]; norm_num; exact h2⟩
  have hdiag : ∀ v, ∃ c, hf τ B v v = 1 * c + τ c := fun v => by
    have hfix : τ (hf τ B v v) = hf τ B v v := by
      have h := hsym v v
      rw [one_mul] at h
      exact h.symm
    refine ⟨θ * hf τ B v v / (θ + τ θ), ?_⟩
    have hτc : τ (θ * hf τ B v v / (θ + τ θ)) = τ θ * hf τ B v v / (θ + τ θ) := by
      rw [map_div₀, map_mul, map_add, hσσ, hfix, add_comm (τ θ) θ]
    rw [one_mul, hτc, ← add_div, ← add_mul, mul_div_cancel_left₀ _ hθ]
  -- the hyperbolic family
  obtain ⟨W, hWw, hW⟩ := hiso
  obtain ⟨e, f, he, hfi, hd'⟩ := exists_hyp_family hσσ hBu hε hσε hsym hdiag W hW
  have hfe : ∀ k j, hf τ B (f k) (e j) = if j = k then 1 else 0 := hf_f_e hsym hd'
  set k₀ : Fin (finrank K W) := ⟨0, by omega⟩
  -- unitary transvections
  have hiso1 : ∀ v, hf τ B v v = 0 → IsoFam τ B ![v] := fun v hv i j => by
    fin_cases i; fin_cases j; exact hv
  have hskS : IsSkew τ 1 (!![c₀] : Matrix (Fin 1) (Fin 1) K) := fun i j => by
    fin_cases i; fin_cases j; simp [hτc₀]
  have hshift : ∀ v (hv : hf τ B v v = 0), ∀ x ∈ U, hf τ B v x ≠ 0 → v ∈ U := by
    intro v hv x hx hvx
    have hmem : radX τ B ![v] (hiso1 v hv) !![c₀] ∈ T := by
      rw [← SetLike.mem_coe, hT]
      exact ⟨det_radX _ _, radX_isometry_mat hε hsym (hiso1 v hv) hskS⟩
    exact mem_of_shift hx (hU _ hmem x hx) (su_transv_mulVec (hiso1 v hv) c₀ x)
      (mul_ne_zero hc₀0 hvx)
  -- `h(z, ·)` vanishes on the family when `z` is orthogonal to it
  have hz_e : ∀ z, (∀ j, hf τ B (e j) z = 0) → ∀ j, hf τ B z (e j) = 0 := fun z hz j => by
    rw [hsym (e j) z, hz j, map_zero, mul_zero]
  have hz_f : ∀ z, (∀ j, hf τ B (f j) z = 0) → ∀ j, hf τ B z (f j) = 0 := fun z hz j => by
    rw [hsym (f j) z, hz j, map_zero, mul_zero]
  -- the isotropic vector `f_k + t e_k + z`
  have hvz : ∀ k z, (∀ j, hf τ B (e j) z = 0) → (∀ j, hf τ B (f j) z = 0) → ∀ c,
      hf τ B z z = 1 * c + τ c → hf τ B (f k + (-c) • e k + z) (f k + (-c) • e k + z) = 0 := by
    intro k z hz1 hz2 c hc
    have h1 := hz_e z hz1 k
    have h2 := hz_f z hz2 k
    simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, hfi k k, he k k, hfe k k,
      hd' k k, hz1 k, hz2 k, h1, h2, hc, ite_true, map_neg]
    ring
  -- Step A: one `e_k` in `U` gives everything
  have stepA : ∀ k, e k ∈ U → U = ⊤ := by
    intro k hk
    have hfk : f k ∈ U := hshift (f k) (hfi k k) (e k) hk (by rw [hfe k k, ite_eq_left rfl]; simp)
    have hE : ∀ j, e j ∈ U := fun j => by
      by_cases hjk : j = k
      · rw [hjk]; exact hk
      have hiso' : hf τ B (e j + f k) (e j + f k) = 0 := by
        have h1 := hd' j k
        have h2 := hfe k j
        rw [ite_eq_right hjk] at h1 h2
        simp only [hf_add_left, hf_add_right, he j j, hfi k k, h1, h2, add_zero]
      have hjU := hshift (e j + f k) hiso' (e k) hk (by
        rw [hf_add_left, he j k, hfe k k, ite_eq_left rfl, zero_add]; exact one_ne_zero)
      have := U.sub_mem hjU hfk
      rwa [add_sub_cancel_right] at this
    have hF : ∀ j, f j ∈ U := fun j =>
      hshift (f j) (hfi j j) (e j) (hE j) (by rw [hfe j j, ite_eq_left rfl]; exact one_ne_zero)
    refine eq_top_of_hyp hsym he hfi hd' hE hF fun z hz1 hz2 => ?_
    obtain ⟨c, hc⟩ := hdiag z
    have hvU := hshift _ (hvz k z hz1 hz2 c hc) (e k) hk (by
      simp only [hf_add_left, hf_smul_left, hfe k k, he k k, hz_e z hz1 k, ite_true, mul_zero,
        add_zero]
      exact one_ne_zero)
    have := U.sub_mem hvU (U.add_mem hfk (U.smul_mem (-c) hk))
    rwa [add_sub_cancel_left] at this
  -- Step B: a nonzero `u ∈ U` gives some `e_k ∈ U`
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  by_cases h1 : ∃ j, hf τ B (e j) u ≠ 0
  · obtain ⟨j, hj⟩ := h1
    exact stepA j (hshift (e j) (he j j) u huU hj)
  by_cases h2 : ∃ j, hf τ B (f j) u ≠ 0
  · obtain ⟨j, hj⟩ := h2
    have hfj := hshift (f j) (hfi j j) u huU hj
    exact stepA j (hshift (e j) (he j j) (f j) hfj (by rw [hd' j j, ite_eq_left rfl]; exact one_ne_zero))
  push Not at h1 h2
  obtain ⟨y, hy⟩ := exists_hf_ne_zero (σ := τ) hBu hu0
  set z := hproj τ B e f y
  have hz1 : ∀ j, hf τ B (e j) z = 0 := hf_e_hproj he hd' y
  have hz2 : ∀ j, hf τ B (f j) z = 0 := hf_f_hproj hsym hfi hd' y
  have hzu : hf τ B z u = hf τ B y u := hf_hproj_left h1 h2 y
  obtain ⟨c, hc⟩ := hdiag z
  have hvU := hshift _ (hvz k₀ z hz1 hz2 c hc) u huU (by
    simp only [hf_add_left, hf_smul_left, h1 k₀, h2 k₀, hzu, mul_zero, zero_add]
    exact hy)
  refine stepA k₀ (hshift (e k₀) (he k₀ k₀) _ hvU ?_)
  simp only [hf_add_right, hf_smul_right, hd' k₀ k₀, he k₀ k₀, hz1 k₀, ite_true, mul_zero,
    add_zero]
  exact one_ne_zero

end GroupIso.Deg2.R2bIndex
