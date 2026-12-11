import GroupIso.Classical.CharTwo.DensityAux.Siegel

/-!
# Opposite radicals give every Siegel transformation (helpers for `family:orthogonal-density`)

The paper's commutator step at `family:orthogonal-density` ("The opposite radical and commutators
generate all connected type-`D` root subgroups"), in the form used by
`siegel_subset_closure_unipRad` (`GroupIso/Classical/CharTwo/Density.lean`). Let `Q` be a quadratic
form on `L^n` with nondegenerate polar form `β`, and `W`, `W'` totally singular subspaces of equal
dimension `k ≥ 1` in perfect polar duality. Let `G₀` be a group of isometries that contains the
Siegel transformations `ρ_{w,y}` with `w ∈ W`, `y ∈ W^⊥` (these lie in the unipotent radical of
the stabilizer of `W`), and the `ρ_{w',y'}` with `w' ∈ W'`, `y' ∈ W'^⊥`. Then `G₀` contains every
Siegel transformation (`siegel_mem_of_radicals`).

* `siegel_mem_of_line`: if `w₀`, `w₀'` are singular with `β(w₀, w₀') = 1` and `G₀` contains all
  `ρ_{w₀, y}`, `y ∈ ⟨w₀⟩^⊥`, and all `ρ_{w₀', y}`, `y ∈ ⟨w₀'⟩^⊥`, then `G₀` contains every Siegel
  transformation. `ρ_{w₀, w₀' - x}` maps `w₀'` to any singular `x` with `β(x, w₀) = 1`; so every
  nonzero singular vector is a multiple of `g w₀` or of `g w₀'` with `g ∈ G₀` (a vector orthogonal
  to both is first moved by some `ρ_{w₀, y}`), and `ρ_{u,v} = g ρ_{w₀, c g⁻¹ v} g⁻¹` for
  `u = c g w₀` ([Taylor92, Thm 11.19 (iii)]).
* `siegel_line_of_radicals`: `G₀` contains `ρ_{w₀, y}` for every `y ∈ ⟨w₀⟩^⊥`. Write
  `y = f + y₁` with `f ∈ W'`, `y₁ ∈ W^⊥` (`V = W' ⊕ W^⊥`); for `ρ_{w₀, f}` choose `a ∈ W^⊥ ∩ f^⊥`
  and `z ∈ W'^⊥ ∩ w₀^⊥` with `β(a, z) = 1` (a dimension count, `n ≥ 6`); then
  `ρ_{f,z} ρ_{w₀,a} ρ_{f,z}⁻¹ = ρ_{w₀, a + f} = ρ_{w₀,a} ρ_{w₀,f}`.

The argument needs neither an algebraically closed field nor characteristic 2. All proved.
-/

namespace GroupIso.Classical.P6bC2Dens

open Matrix Module QuadraticMap

variable {L : Type} [Field L] {n : ℕ} {Q : QuadraticForm L (Fin n → L)}

variable (Q) in
/-- The polar form as a bilinear form. -/
abbrev pB : LinearMap.BilinForm L (Fin n → L) := polarBilin Q

theorem pB_apply (x y : Fin n → L) : pB Q x y = polar Q x y := rfl

theorem polarBilin_isRefl : (pB Q).IsRefl := fun x y h => by
  rw [polarBilin_apply_apply] at h ⊢; rw [polar_comm, h]

theorem polar_sub_self_left {x y : Fin n → L} (hx : Q x = 0) : polar Q x (x - y) = -polar Q x y := by
  rw [polar_sub_right, polar_self_eq_zero hx, zero_sub]

/-- `ρ_{w₀, w₀' - x}` maps `w₀'` to a singular `x` with `β(x, w₀) = 1`. -/
theorem orbit_step {w0 w0' x : Fin n → L} (hw0' : Q w0' = 0) (hx : Q x = 0)
    (h1 : polar Q w0 w0' = 1) (hxw : polar Q x w0 = 1) :
    polar Q w0 (w0' - x) = 0 ∧ ∀ g, IsSieg Q w0 (w0' - x) g →
      (g : Matrix (Fin n) (Fin n) L) *ᵥ w0' = x := by
  have h1' : polar Q w0' w0 = 1 := by rw [polar_comm, h1]
  have hxw' : polar Q w0 x = 1 := by rw [polar_comm, hxw]
  refine ⟨by rw [polar_sub_right, h1, hxw', sub_self], fun g hg => ?_⟩
  have hq : Q (w0' - x) = -polar Q w0' x := by
    rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg, polar_neg_right, hw0', hx]
    ring
  rw [hg, siegLin_apply, polar_sub_self_left hw0', h1', hq]
  module

/-- If `G₀` contains the conjugates of `ρ_{w,y}` (all `y ∈ ⟨w⟩^⊥`) and `u = c k w` with `k ∈ G₀`,
then `G₀` contains every `ρ_{u,v}`. -/
theorem siegel_mem_of_conj {w u : Fin n → L} (G : Subgroup (GL (Fin n) L)) (hG : G ≤ oG Q)
    (hw : Q w = 0) (hX : ∀ y g, polar Q w y = 0 → IsSieg Q w y g → g ∈ G) {k : GL (Fin n) L}
    (hk : k ∈ G) (c : L) (hu : u = c • ((k : Matrix (Fin n) (Fin n) L) *ᵥ w)) :
    ∀ v g, polar Q u v = 0 → IsSieg Q u v g → g ∈ G := by
  intro v g huv hg
  set Ki := ((k⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)
  have hKK : (k : Matrix (Fin n) (Fin n) L) *ᵥ (Ki *ᵥ v) = v := by
    simp only [Ki, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  set v' := c • (Ki *ᵥ v)
  have hv' : polar Q w v' = 0 := by
    rw [polar_smul_right, ← polar_mulVec_of_mem_oG (hG hk), hKK, smul_eq_mul, ← smul_eq_mul,
      ← polar_smul_left, ← hu, huv]
  obtain ⟨g', hg'⟩ := isSieg_exists hw hv'
  have hc := hg'.conj (hG hk)
  have hkv : (k : Matrix (Fin n) (Fin n) L) *ᵥ v' = c • v := by
    rw [Matrix.mulVec_smul, hKK]
  rw [hkv, ← IsSieg.smul_left, ← hu] at hc
  rw [isSieg_unique hg hc]
  exact G.mul_mem (G.mul_mem hk (hX _ _ hv' hg')) (G.inv_mem hk)

/-- **The line case.** If `G₀` contains `ρ_{w₀,y}` for all `y ∈ ⟨w₀⟩^⊥` and `ρ_{w₀',y}` for all
`y ∈ ⟨w₀'⟩^⊥`, with `w₀, w₀'` singular and `β(w₀, w₀') = 1`, it contains every Siegel
transformation. -/
theorem siegel_mem_of_line (hQ : (polarBilin Q).Nondegenerate) {w0 w0' : Fin n → L}
    (hw0 : Q w0 = 0) (hw0' : Q w0' = 0) (h1 : polar Q w0 w0' = 1) (G : Subgroup (GL (Fin n) L))
    (hG : G ≤ oG Q) (hX : ∀ y g, polar Q w0 y = 0 → IsSieg Q w0 y g → g ∈ G)
    (hX' : ∀ y g, polar Q w0' y = 0 → IsSieg Q w0' y g → g ∈ G) :
    ∀ u v g, Q u = 0 → polar Q u v = 0 → IsSieg Q u v g → g ∈ G := by
  have h1' : polar Q w0' w0 = 1 := by rw [polar_comm, h1]
  -- a singular `u` with `β(u, w₀') ≠ 0` is a multiple of `g w₀`
  have case1 : ∀ u, Q u = 0 → polar Q u w0' ≠ 0 →
      ∃ k ∈ G, ∃ c : L, u = c • ((k : Matrix (Fin n) (Fin n) L) *ᵥ w0) := by
    intro u hu ha
    set x := (polar Q u w0')⁻¹ • u
    have hx : Q x = 0 := by rw [QuadraticMap.map_smul, hu, smul_zero]
    have hxw : polar Q x w0' = 1 := by
      rw [polar_smul_left, smul_eq_mul, inv_mul_cancel₀ ha]
    obtain ⟨hp, hk⟩ := orbit_step (w0 := w0') (w0' := w0) hw0 hx h1' hxw
    obtain ⟨k, hks⟩ := isSieg_exists hw0' hp
    refine ⟨k, hX' _ _ hp hks, polar Q u w0', ?_⟩
    rw [hk k hks, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have case2 : ∀ u, Q u = 0 → polar Q u w0 ≠ 0 →
      ∃ k ∈ G, ∃ c : L, u = c • ((k : Matrix (Fin n) (Fin n) L) *ᵥ w0') := by
    intro u hu ha
    set x := (polar Q u w0)⁻¹ • u
    have hx : Q x = 0 := by rw [QuadraticMap.map_smul, hu, smul_zero]
    have hxw : polar Q x w0 = 1 := by
      rw [polar_smul_left, smul_eq_mul, inv_mul_cancel₀ ha]
    obtain ⟨hp, hk⟩ := orbit_step hw0' hx h1 hxw
    obtain ⟨k, hks⟩ := isSieg_exists hw0 hp
    refine ⟨k, hX _ _ hp hks, polar Q u w0, ?_⟩
    rw [hk k hks, smul_smul, mul_inv_cancel₀ ha, one_smul]
  intro u v g hu huv hg
  by_cases hu0 : u = 0
  · subst hu0
    have : g = 1 := isSieg_unique hg (fun x => by simp [siegLin_apply])
    rw [this]; exact G.one_mem
  by_cases ha : polar Q u w0' ≠ 0
  · obtain ⟨k, hk, c, hc⟩ := case1 u hu ha
    exact siegel_mem_of_conj G hG hw0 hX hk c hc v g huv hg
  by_cases hb : polar Q u w0 ≠ 0
  · obtain ⟨k, hk, c, hc⟩ := case2 u hu hb
    exact siegel_mem_of_conj G hG hw0' hX' hk c hc v g huv hg
  push Not at ha hb
  -- `u ⊥ w₀, w₀'`: move it by some `ρ_{w₀, y}`
  obtain ⟨x, hx⟩ : ∃ x, polar Q u x ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (hQ.1 u fun y => by rw [polarBilin_apply_apply]; exact h y)
  set y := x - polar Q x w0' • w0 - polar Q x w0 • w0'
  have hy : polar Q w0 y = 0 := by
    simp only [y, polar_sub_right, polar_smul_right, polar_self_eq_zero hw0, h1, smul_eq_mul]
    rw [polar_comm]; ring
  have huy : polar Q u y = polar Q u x := by
    simp only [y, polar_sub_right, polar_smul_right, ha, hb, smul_eq_mul]; ring
  obtain ⟨r, hr⟩ := isSieg_exists hw0 hy
  have hrG : r ∈ G := hX _ _ hy hr
  set u' := (r : Matrix (Fin n) (Fin n) L) *ᵥ u
  have hu'e : u' = u + polar Q u y • w0 := by
    show (r : Matrix (Fin n) (Fin n) L) *ᵥ u = _
    rw [hr u, siegLin_apply, hb]
    simp
  have hu' : Q u' = 0 := by rw [show Q u' = Q u from hG hrG u, hu]
  have ha' : polar Q u' w0' ≠ 0 := by
    rw [hu'e, polar_add_left, polar_smul_left, ha, h1, huy, smul_eq_mul]; simpa using hx
  obtain ⟨k, hk, c, hc⟩ := case1 u' hu' ha'
  have hu_eq : u = c • (((r⁻¹ * k : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) *ᵥ w0) := by
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ← hc]
    simp only [u', Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  exact siegel_mem_of_conj G hG hw0 hX (G.mul_mem (G.inv_mem hrG) hk) c hu_eq v g huv hg

/-! ### Dimension counts -/

theorem finrank_span_singleton_le' (v : Fin n → L) : finrank L ↥(L ∙ v) ≤ 1 := by
  by_cases hv : v = 0
  · rw [hv, Submodule.span_singleton_eq_bot.2 rfl, finrank_bot]; exact zero_le_one
  · rw [finrank_span_singleton hv]

variable (hQ : (pB Q).Nondegenerate)
include hQ

theorem finrank_orth (S : Submodule L (Fin n → L)) :
    finrank L ((pB Q).orthogonal S) = n - finrank L S := by
  rw [LinearMap.BilinForm.finrank_orthogonal hQ, finrank_fin_fun]

/-- A totally singular subspace has dimension at most `n / 2`. -/
theorem two_mul_finrank_le {W : Submodule L (Fin n → L)} (hW : ∀ w ∈ W, Q w = 0) :
    2 * finrank L W ≤ n := by
  have hle : W ≤ (pB Q).orthogonal W := fun x hx y hy => by
    rw [polarBilin_apply_apply]
    simp [polar, hW _ (W.add_mem hy hx), hW _ hx, hW _ hy]
  have := Submodule.finrank_mono hle
  rw [finrank_orth hQ] at this
  have := Submodule.finrank_le W
  rw [finrank_fin_fun] at this
  omega

/-- Perfect duality is symmetric: `W ∩ W'^⊥ = 0` and `dim W = dim W'` give `W' ∩ W^⊥ = 0`. -/
theorem pair_symm {W W' : Submodule L (Fin n → L)}
    (hdim : finrank L W' = finrank L W)
    (hpair : ∀ w ∈ W, (∀ w' ∈ W', polar Q w' w = 0) → w = 0) :
    ∀ w' ∈ W', (∀ w ∈ W, polar Q w w' = 0) → w' = 0 := by
  set B := pB Q
  have hinf : W ⊓ B.orthogonal W' = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    exact hpair x hx fun w' hw' => by simpa [B] using hx' w' hw'
  have hsup : W ⊔ B.orthogonal W' = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_sup_add_finrank_inf_eq W (B.orthogonal W')
    rw [hinf, finrank_bot, finrank_orth hQ, hdim] at this
    have hk := Submodule.finrank_le W'
    rw [finrank_fin_fun] at hk ⊢
    omega
  intro w' hw' hw
  refine hQ.1 w' fun x => ?_
  have hx : x ∈ W ⊔ B.orthogonal W' := hsup ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  have hb' : polar Q w' b = 0 := by simpa [B] using hb w' hw'
  have ha' : polar Q w' a = 0 := by rw [polar_comm]; exact hw a ha
  change polar Q w' (a + b) = 0
  rw [polar_add_right, ha', hb', add_zero]

/-- `V = W' ⊕ W^⊥`: every vector is `f + y` with `f ∈ W'` and `y ∈ W^⊥`. -/
theorem exists_decomp {W W' : Submodule L (Fin n → L)} (hdim : finrank L W' = finrank L W)
    (hpair' : ∀ w' ∈ W', (∀ w ∈ W, polar Q w w' = 0) → w' = 0) (x : Fin n → L) :
    ∃ f ∈ W', ∃ y ∈ (pB Q).orthogonal W, x = f + y := by
  set B := pB Q
  have hinf : W' ⊓ B.orthogonal W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    exact hpair' x hx fun w hw => by simpa [B] using hx' w hw
  have hsup : W' ⊔ B.orthogonal W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_sup_add_finrank_inf_eq W' (B.orthogonal W)
    rw [hinf, finrank_bot, finrank_orth hQ, hdim] at this
    have hk := Submodule.finrank_le W
    rw [finrank_fin_fun] at hk ⊢
    omega
  have hx : x ∈ W' ⊔ B.orthogonal W := hsup ▸ Submodule.mem_top
  obtain ⟨f, hf, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
  exact ⟨f, hf, y, hy, rfl⟩

/-- The vectors `a ∈ W^⊥ ∩ f^⊥` and `z ∈ W'^⊥ ∩ w₀^⊥` with `β(a, z) = 1`, for `w₀ ∈ W`, `f ∈ W'`
(`n ≥ 6`; `f` arbitrary). -/
theorem exists_pair {W W' : Submodule L (Fin n → L)} (hn : 6 ≤ n) (hW : ∀ w ∈ W, Q w = 0)
    (hpair' : ∀ w' ∈ W', (∀ w ∈ W, polar Q w w' = 0) → w' = 0) {w0 : Fin n → L}
    (hw0 : w0 ∈ W) (f : Fin n → L) :
    ∃ a ∈ (pB Q).orthogonal W, polar Q f a = 0 ∧
      ∃ z ∈ (pB Q).orthogonal W', polar Q w0 z = 0 ∧ polar Q a z = 1 := by
  set B := pB Q
  set A := B.orthogonal (W ⊔ (L ∙ f))
  set C := B.orthogonal (W' ⊔ (L ∙ w0))
  suffices h : ∃ a ∈ A, ∃ z ∈ C, polar Q a z ≠ 0 by
    obtain ⟨a, ha, z, hz, haz⟩ := h
    have hA : ∀ x ∈ W ⊔ (L ∙ f), polar Q x a = 0 := fun x hx => by simpa [B] using ha x hx
    have hC : ∀ x ∈ W' ⊔ (L ∙ w0), polar Q x z = 0 := fun x hx => by simpa [B] using hz x hx
    refine ⟨a, fun w hw => by simpa [B] using hA w (Submodule.mem_sup_left hw),
      hA f (Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)),
      (polar Q a z)⁻¹ • z, fun w hw => ?_, ?_, ?_⟩
    · simp only [B, polarBilin_apply_apply, polar_smul_right, hC w (Submodule.mem_sup_left hw),
        smul_zero]
    · rw [polar_smul_right, hC w0 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w0)),
        smul_zero]
    · rw [polar_smul_right, smul_eq_mul, inv_mul_cancel₀ haz]
  by_contra h
  push Not at h
  -- then `A ≤ C^⊥ ∩ W^⊥ = (W' + L w₀) ∩ W^⊥ ≤ L w₀`
  have hAC : A ≤ B.orthogonal C := fun a ha z hz => by
    rw [polarBilin_apply_apply, polar_comm]; exact h a ha z hz
  rw [LinearMap.BilinForm.orthogonal_orthogonal hQ polarBilin_isRefl] at hAC
  have hAw : A ≤ L ∙ w0 := by
    intro a ha
    obtain ⟨f', hf', c, hc, rfl⟩ := Submodule.mem_sup.1 (hAC ha)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
    have hf'0 : f' = 0 := by
      refine hpair' f' hf' fun w hw => ?_
      have h1 : polar Q w (f' + t • w0) = 0 := by
        have := ha w (Submodule.mem_sup_left hw); simpa [B] using this
      have h2 : polar Q w (t • w0) = 0 := by
        rw [polar_smul_right]
        simp [polar, hW _ (W.add_mem hw hw0), hW _ hw, hW _ hw0]
      rw [polar_add_right, h2, add_zero] at h1
      exact h1
    rw [hf'0, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w0)
  have h1 := Submodule.finrank_mono hAw
  have h2 : finrank L ↥(L ∙ w0) ≤ 1 := finrank_span_singleton_le' w0
  have h3 : finrank L ↥(W ⊔ (L ∙ f)) ≤ finrank L W + 1 :=
    (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add_left (finrank_span_singleton_le' f) _)
  have h4 := two_mul_finrank_le hQ hW
  have h5 : finrank L A = n - finrank L ↥(W ⊔ (L ∙ f)) := finrank_orth hQ _
  omega

/-- **From the radicals to the line.** `G₀` contains `ρ_{w₀, y}` for every `w₀ ∈ W` and
`y ∈ ⟨w₀⟩^⊥`. -/
theorem siegel_line_of_radicals (hn : 6 ≤ n) {W W' : Submodule L (Fin n → L)}
    (hW : ∀ w ∈ W, Q w = 0) (hW' : ∀ w ∈ W', Q w = 0) (hdim : finrank L W' = finrank L W)
    (hpair' : ∀ w' ∈ W', (∀ w ∈ W, polar Q w w' = 0) → w' = 0) (G : Subgroup (GL (Fin n) L))
    (hrad : ∀ w ∈ W, ∀ y ∈ (pB Q).orthogonal W, ∀ g, IsSieg Q w y g → g ∈ G)
    (hrad' : ∀ w ∈ W', ∀ y ∈ (pB Q).orthogonal W', ∀ g, IsSieg Q w y g → g ∈ G)
    (hG : G ≤ oG Q) {w0 : Fin n → L} (hw0 : w0 ∈ W) :
    ∀ y g, polar Q w0 y = 0 → IsSieg Q w0 y g → g ∈ G := by
  intro y g hy hg
  have hq0 : Q w0 = 0 := hW w0 hw0
  obtain ⟨f, hf, y1, hy1, rfl⟩ := exists_decomp hQ hdim hpair' y
  have hy1w : polar Q w0 y1 = 0 := hy1 w0 hw0
  have hfw : polar Q w0 f = 0 := by rw [polar_add_right, hy1w, add_zero] at hy; exact hy
  obtain ⟨g1, hg1⟩ := isSieg_exists hq0 hy1w
  have hg1G : g1 ∈ G := hrad w0 hw0 y1 hy1 g1 hg1
  -- `ρ_{w₀, f}` by conjugation
  obtain ⟨a, ha, hfa, z, hz, hwz, haz⟩ := exists_pair hQ hn hW hpair' hw0 f
  have hfz : polar Q f z = 0 := hz f hf
  have hwa : polar Q w0 a = 0 := ha w0 hw0
  obtain ⟨k, hk⟩ := isSieg_exists (hW' f hf) hfz
  have hkG : k ∈ G := hrad' f hf z hz k hk
  obtain ⟨ra, hra⟩ := isSieg_exists hq0 hwa
  have hraG : ra ∈ G := hrad w0 hw0 a ha ra hra
  have hkw : (k : Matrix (Fin n) (Fin n) L) *ᵥ w0 = w0 := by
    rw [hk, siegLin_apply, hfw, hwz]; simp
  have hka : (k : Matrix (Fin n) (Fin n) L) *ᵥ a = a + f := by
    rw [hk, siegLin_apply, haz, polar_comm _ a f, hfa]; simp
  have hc := hra.conj (hG hkG)
  rw [hkw, hka] at hc
  obtain ⟨rf, hrf⟩ := isSieg_exists hq0 hfw
  have hprod := hra.mul hrf hq0 hwa hfw
  have heq : k * ra * k⁻¹ = ra * rf := isSieg_unique hc hprod
  have hrfG : rf ∈ G := by
    have : rf = ra⁻¹ * (k * ra * k⁻¹) := by rw [heq, inv_mul_cancel_left]
    rw [this]
    exact G.mul_mem (G.inv_mem hraG) (G.mul_mem (G.mul_mem hkG hraG) (G.inv_mem hkG))
  rw [isSieg_unique hg (hrf.mul hg1 hq0 hfw hy1w)]
  exact G.mul_mem hrfG hg1G

/-- **Opposite radicals give every Siegel transformation** (`family:orthogonal-density`). -/
theorem siegel_mem_of_radicals (hn : 6 ≤ n) {W W' : Submodule L (Fin n → L)}
    (hW : ∀ w ∈ W, Q w = 0) (hW' : ∀ w ∈ W', Q w = 0) (hW0 : W ≠ ⊥)
    (hdim : finrank L W' = finrank L W)
    (hpair : ∀ w ∈ W, (∀ w' ∈ W', polar Q w' w = 0) → w = 0) (G : Subgroup (GL (Fin n) L))
    (hG : G ≤ oG Q)
    (hrad : ∀ w ∈ W, ∀ y ∈ (pB Q).orthogonal W, ∀ g, IsSieg Q w y g → g ∈ G)
    (hrad' : ∀ w ∈ W', ∀ y ∈ (pB Q).orthogonal W', ∀ g, IsSieg Q w y g → g ∈ G) :
    ∀ u v g, Q u = 0 → polar Q u v = 0 → IsSieg Q u v g → g ∈ G := by
  have hpair' := pair_symm hQ hdim hpair
  obtain ⟨w0, hw0, hw00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  obtain ⟨f, hf, hfw⟩ : ∃ f ∈ W', polar Q f w0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hw00 (hpair w0 hw0 h)
  set w0' := (polar Q f w0)⁻¹ • f
  have hw0' : w0' ∈ W' := W'.smul_mem _ hf
  have h1 : polar Q w0 w0' = 1 := by
    rw [polar_smul_right, polar_comm _ w0 f, smul_eq_mul, inv_mul_cancel₀ hfw]
  exact siegel_mem_of_line hQ (hW w0 hw0) (hW' w0' hw0') h1 G hG
    (siegel_line_of_radicals hQ hn hW hW' hdim hpair' G hrad hrad' hG hw0)
    (siegel_line_of_radicals hQ hn hW' hW hdim.symm hpair G hrad' hrad hG hw0')

end GroupIso.Classical.P6bC2Dens
