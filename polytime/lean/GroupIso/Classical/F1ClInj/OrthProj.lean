import GroupIso.Classical.CharTwo.OrthImage
import GroupIso.Classical.CharTwo.Squares

/-!
# The kernels of the orthogonal projections

The identifications in `family:orthogonal-projection` that
`family_orthogonal_projection` records only as dimension counts:

* `family_orthogonal_projection_twisted`: the kernel `(Γ + K X)/(A + K X)` of
  `I_W → I_H`, `[Y] ↦ x Y + Kω`, is `≅ Γ/A ≅ V^{[1]}`: an equivariant isomorphism onto `K^n` with
  `g` acting by `g^{[1]}` (entries squared), given by the diagonal on `Γ` and `0` on `X`.
* `family_orthogonal_projection_trivial`: the kernels of `I_0 → I_H` (`m` odd) and
  `I_0 → I_H²` (`m` even), which are lines by `family_orthogonal_projection`, are trivial modules:
  `Ω(Q)` acts trivially on them.

The clause "these maps kill the full scalar socle" is `family_orthogonal_projection_socle`
(`OrthTypes.lean`).
-/

namespace GroupIso.Classical

open Matrix GroupIso.Classical.P6bC2Img

section OrthProj

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

omit [Fintype K] in
theorem symSub_conj (g : GL (Fin n) K) {s : Matrix (Fin n) (Fin n) K}
    (hs : s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K))) :
    (g : Matrix (Fin n) (Fin n) K) * s * (g : Matrix (Fin n) (Fin n) K)ᵀ ∈
      (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
  have hsT : sᵀ = s := transpose_eq_of_sqX_eq_zero hs
  rw [symSub, LinearMap.mem_ker]
  change (g : Matrix (Fin n) (Fin n) K) * s * (g : Matrix (Fin n) (Fin n) K)ᵀ +
    ((g : Matrix (Fin n) (Fin n) K) * s * (g : Matrix (Fin n) (Fin n) K)ᵀ)ᵀ = 0
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsT,
    ← Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.zero_apply]
  exact CharTwo.add_self_eq_zero _

omit [Fintype K] in
/-- **The second kernel is `Γ/A ≅ V^{[1]}`** (`family:orthogonal-projection`): there is a linear map
`f : T → K^n` that maps `Γ + K X` onto `K^n` with kernel exactly `A + K X` there, and intertwines
the action `Y ↦ g Y gᵀ` of `Ω(Q)` with the Frobenius-twisted natural action `v ↦ g^{[1]} v`
(`g^{[1]}` = entries squared). Thus `(Γ + K X)/(A + K X)`, the kernel of `I_W → I_H`, is
isomorphic to `V^{[1]}`. -/
theorem family_orthogonal_projection_twisted (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) :
    let X := qRepX Q
    ∃ f : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin n → K),
      (∀ Y ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ X,
        f Y = 0 ↔ Y ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ X) ∧
      (∀ v : Fin n → K, ∃ Y ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ X,
        f Y = v) ∧
      ∀ g : omegaG Q, ∀ Y ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ X,
        f (sqRep (omegaG Q) g Y) =
          (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (· ^ 2)).mulVec (f Y) := by
  intro X
  have hn : 0 < n := by have := hS.1; omega
  have hxX : sqX X = omegaMat (polarMat Q) := sqX_qRepX Q hV
  have hXΓ : X ∉ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := fun h =>
    omegaMat_ne_zero Q hV hn (by rw [← hxX]; exact h)
  obtain ⟨lam0, hlam0, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hXΓ inferInstance
  set lam := (lam0 X)⁻¹ • lam0
  have hlamX : lam X = 1 := by simp [lam, inv_mul_cancel₀ hlam0]
  have hlamΓ : ∀ s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)), lam s = 0 := by
    intro s hs
    have : lam0 s ∈ (symSub : Submodule K _).map lam0 := ⟨s, hs, rfl⟩
    rw [hmap, Submodule.mem_bot] at this
    simp [lam, this]
  let d := Matrix.diagLinearMap (Fin n) K K
  let f : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin n → K) :=
    d - (LinearMap.toSpanSingleton K _ (d X)).comp lam
  have hfΓ : ∀ s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)), f s = d s := by
    intro s hs
    simp [f, hlamΓ s hs]
  have hfX : f X = 0 := by simp [f, hlamX]
  have hfsum : ∀ (s : Matrix (Fin n) (Fin n) K) (c : K),
      s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) → f (s + c • X) = d s := by
    intro s c hs
    rw [map_add, map_smul, hfX, smul_zero, add_zero, hfΓ s hs]
  have hdA : ∀ s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)),
      d s = 0 ↔ s ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
    intro s hs
    rw [mem_altSub_iff]
    constructor
    · intro h
      exact ⟨transpose_eq_of_sqX_eq_zero hs, fun i => congrFun h i⟩
    · rintro ⟨-, h⟩
      funext i
      exact h i
  refine ⟨f, ?_, ?_, ?_⟩
  · intro Y hY
    obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 hY
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [hfsum s c hs, hdA s hs]
    constructor
    · intro ha
      exact Submodule.add_mem_sup ha (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · intro hY'
      obtain ⟨a, ha, z', hz', he⟩ := Submodule.mem_sup.1 hY'
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hz'
      -- `s - a = (c' - c) X ∈ Γ`, so `c' = c`
      have hmem : (c' - c) • X ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
        have : (c' - c) • X = s - a := by
          rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm, he]
        rw [this]
        exact Submodule.sub_mem _ hs (altSub_le_symSub ha)
      have hcc : c' - c = 0 := by
        by_contra hne
        exact hXΓ ((Submodule.smul_mem_iff _ hne).1 hmem)
      have hc : c' = c := sub_eq_zero.1 hcc
      subst hc
      have : s = a := by
        have := congrArg (· - c' • X) he
        simpa using this.symm
      rw [this]; exact ha
  · intro v
    have hdv : Matrix.diagonal v ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
      show Matrix.diagonal v + (Matrix.diagonal v)ᵀ = 0
      rw [Matrix.diagonal_transpose]
      ext i j
      simp only [Matrix.add_apply, Matrix.zero_apply]
      exact CharTwo.add_self_eq_zero _
    refine ⟨Matrix.diagonal v, Submodule.mem_sup_left hdv, ?_⟩
    rw [hfΓ _ hdv]
    ext i
    simp [d]
  · intro g Y hY
    obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 hY
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    set G := ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have hgO : (g : GL (Fin n) K) ∈ oG Q := ClForm.derived_le_full (.orthogonal Q) g.2
    have ha := dickson_mem_altSub Q hV hgO
    have hconj : sqRep (omegaG Q) g (s + c • X) =
        G * s * Gᵀ + c • X + c • (G * X * Gᵀ - X) := by
      show G * (s + c • X) * Gᵀ = _
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [hconj, map_add, map_smul, hfsum _ c (symSub_conj g hs), hfsum s c hs,
      hfΓ _ (altSub_le_symSub ha), (hdA _ (altSub_le_symSub ha)).2 ha, smul_zero, add_zero]
    have hsT : sᵀ = s := transpose_eq_of_sqX_eq_zero hs
    exact gammaModA_equiv g s hsT

/-- **The scalar kernels are trivial modules** (`family:orthogonal-projection`): `Ω(Q)` acts trivially on
the line `(Γ + K X)/((Γ ∩ ker f_Q) + K X)`, the kernel of `I_0 → I_H` for `m` odd, and on the line
`((Γ + K X) ⊕ Kω)/{(s + c X, f_Q(s) ω)}`, the kernel of `I_0 → I_H²` for `m` even. -/
theorem family_orthogonal_projection_trivial (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) :
    let J := polarMat Q
    let X := qRepX Q
    (Odd (n / 2) → ∀ g : omegaG Q, ∀ Y ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ X,
      sqRep (omegaG Q) g Y - Y ∈
        ((symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊓ LinearMap.ker (fQ J X)) ⊔ K ∙ X) ∧
    (Even (n / 2) → ∀ g : omegaG Q,
      ∀ z ∈ ((symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ X).prod (K ∙ omegaMat J),
        sqRep2 (omegaG Q) g z - z ∈ evenDen J X) := by
  intro J X
  have h := od_of Q hV
  have hn : 0 < n := by have := hS.1; omega
  have hB := (family_orthogonal_image Q hV hS).1
  -- the action of `g` fixes `ω`, moves `X` within `ker ℓ`, and preserves `f_Q` on `Γ`
  have key : ∀ g : omegaG Q, ∀ Y ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ⊔ K ∙ X,
      sqRep (omegaG Q) g Y - Y ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) ∧
        fQ J X (sqRep (omegaG Q) g Y - Y) = 0 := by
    intro g Y hY
    set b := sqRep (omegaG Q) g
    have hb : b ∈ orthAlg Q := by
      rw [← hB]; exact Submodule.subset_span ⟨g, rfl⟩
    obtain ⟨hbx, c, b', hbω, hadj, hX, hX'⟩ := orthAlg_props Q hb
    have hgO : (g : GL (Fin n) K) ∈ oG Q := ClForm.derived_le_full (.orthogonal Q) g.2
    have hc : c = 1 := by
      have h1 : b (omegaMat J) = omegaMat J := oG_inv_gram Q hV hgO
      rw [hbω] at h1
      have h2 : (c - 1) • omegaMat J = 0 := by rw [sub_smul, one_smul, h1, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (omegaMat_ne_zero Q hV hn))
    subst hc
    rw [one_smul] at hX hX'
    have hΓ : ∀ s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)), b s ∈ symSub := by
      intro s hs
      show sqX (b s) = 0
      rw [← hbx, show sqX s = 0 from hs, map_zero]
    have hf : ∀ s ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)), fQ J X (b s) = fQ J X s := by
      intro s hs
      change pp J X (b s) = pp J X s
      have hb'X : b' X = (b' X - X) + X := by abel
      rw [pp_comm h, hadj, hb'X, map_add, pp_sym_alt h ((mem_ellKer h _).1 hX').1 hs, zero_add,
        pp_comm h]
    have hXe : fQ J X (b X - X) = 0 := by
      change pp J X _ = 0
      rw [pp_comm h]; exact ((mem_ellKer h _).1 hX).2
    obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.1 hY
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hdec : b (s + d • X) - (s + d • X) = (b s - s) + d • (b X - X) := by
      rw [map_add, map_smul, smul_sub]; abel
    rw [hdec]
    refine ⟨Submodule.add_mem _ (Submodule.sub_mem _ (hΓ s hs) hs)
      (Submodule.smul_mem _ _ (ellKer_le_sym h hX)), ?_⟩
    rw [map_add, map_sub, map_smul, hf s hs, sub_self, hXe, smul_zero, add_zero]
  refine ⟨fun _ g Y hY => ?_, fun _ g z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := key g Y hY
    exact Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨h1, h2⟩)
  · obtain ⟨Y, w⟩ := z
    obtain ⟨hz1, hz2⟩ := Submodule.mem_prod.1 hz
    obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.1 hz2
    have hgO : (g : GL (Fin n) K) ∈ oG Q := ClForm.derived_le_full (.orthogonal Q) g.2
    have hω : sqRep (omegaG Q) g (omegaMat J) = omegaMat J := oG_inv_gram Q hV hgO
    obtain ⟨h1, h2⟩ := key g Y hz1
    rw [mem_evenDen]
    refine ⟨sqRep (omegaG Q) g Y - Y, h1, 0, ?_⟩
    have h2' : pp J X (sqRep (omegaG Q) g Y - Y) = 0 := h2
    refine Prod.ext ?_ ?_
    · show sqRep (omegaG Q) g Y - Y = _ + 0 • X
      rw [zero_smul, add_zero]
    · show sqRep (omegaG Q) g (e • omegaMat J) - e • omegaMat J =
        pp J X (sqRep (omegaG Q) g Y - Y) • omegaMat J
      rw [h2', zero_smul, map_smul, hω, sub_self]

end OrthProj

end GroupIso.Classical
