import GroupIso.Classical.Alg.Cogen.W21SU.SquareG
import GroupIso.Classical.Alg.Cogen.W20.SLPieces

/-!
# The square of a special unitary group has no trivial composition factor

A helper for `W21CogenSU.su_std_models` (`family:binary-images`: the square block has no trivial
composition factor, so it separates from the adjoint block, which has the trivial type), namespace
`GroupIso.W21CogenSU`.

Let `SU(σ, H)` be a stable special unitary group in characteristic two acting on `T = V ⊗ V`
(`X ↦ g X gᵀ`). Every simple `K`-subquotient of `T` is a nontrivial module (`sq_nontriv`). The
invariant subspaces of `T` for `SU` are invariant for `U(σ, H)` (`envFp_uG_le`), so by
`family_su_square` and `sqX_injective_models` every nonzero one contains `A = im(1 + τ)` and every
one strictly above `A` contains `Γ = ker(1 + τ)`. A trivial simple subquotient `N/P` is a line
modulo `P`; the cases `P = 0`, `P = A` and `A < P` contradict, respectively, that `A` is not a line,
that `Γ/A` is not a line, and (after applying `1 + τ`, which maps `T/Γ` into `A`) again that `A` is
not a line.

All proved; the cited inputs are those of `family_su_square`.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

omit [Fintype K] in
theorem altSub_diag {Y : Matrix (Fin n) (Fin n) K} (hY : Y ∈ (altSub : Submodule K _)) (i : Fin n) :
    Y i i = 0 := by
  obtain ⟨Z, rfl⟩ := hY
  change (Z + Zᵀ) i i = 0
  rw [Matrix.add_apply, Matrix.transpose_apply, CharTwo.add_self_eq_zero]

omit [Fintype K] [CharP K 2] in
/-- `A` is not contained in a line (`n ≥ 3`). -/
theorem altSub_not_le_span (hn : 3 ≤ n) (v : Matrix (Fin n) (Fin n) K) :
    ¬(altSub : Submodule K _) ≤ Submodule.span K {v} := by
  intro hsoc
  set i₀ : Fin n := ⟨0, by omega⟩
  set i₁ : Fin n := ⟨1, by omega⟩
  set i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.1
    (hsoc (LinearMap.mem_range_self sqX (Matrix.single i₀ i₁ (1 : K))))
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.1
    (hsoc (LinearMap.mem_range_self sqX (Matrix.single i₀ i₂ (1 : K))))
  have e1 := congrFun (congrFun hc₁ i₀) i₁
  have e2 := congrFun (congrFun hc₁ i₀) i₂
  have e3 := congrFun (congrFun hc₂ i₀) i₂
  have hsq : ∀ X : Matrix (Fin n) (Fin n) K, sqX X = X + Xᵀ := fun _ => rfl
  rw [hsq] at e1 e2 e3
  simp [h01, h02, h12, h01.symm, h02.symm] at e1 e2 e3
  rcases e2 with h | h
  · rw [h, zero_mul] at e1
    exact zero_ne_one e1
  · rw [h, mul_zero] at e3
    exact zero_ne_one e3

omit [Fintype K] in
/-- `Γ` is not contained in `A` plus a line (`n ≥ 2`). -/
theorem symSub_not_le (hn : 2 ≤ n) (x : Matrix (Fin n) (Fin n) K) :
    ¬(symSub : Submodule K _) ≤ altSub ⊔ Submodule.span K {x} := by
  intro hle
  set i₀ : Fin n := ⟨0, by omega⟩
  set i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hdiag : ∀ i : Fin n, Matrix.single i i (1 : K) ∈ (symSub : Submodule K _) := by
    intro i
    change Matrix.single i i (1 : K) + (Matrix.single i i (1 : K))ᵀ = 0
    rw [Matrix.transpose_single]
    ext a b
    rw [Matrix.add_apply, CharTwo.add_self_eq_zero, Matrix.zero_apply]
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hle (hdiag i₀))
  obtain ⟨a', ha', b', hb', hab'⟩ := Submodule.mem_sup.1 (hle (hdiag i₁))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
  obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hb'
  -- diagonal entries
  have d00 := congrFun (congrFun hab i₀) i₀
  have d01 := congrFun (congrFun hab i₁) i₁
  have d10 := congrFun (congrFun hab' i₀) i₀
  have d11 := congrFun (congrFun hab' i₁) i₁
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, altSub_diag ha, altSub_diag ha',
    zero_add, Matrix.single_apply, h01, h01.symm, and_self, ite_true, ite_false] at d00 d01 d10 d11
  -- `c x₀₀ = 1`, `c x₁₁ = 0`, `c' x₀₀ = 0`, `c' x₁₁ = 1`
  have h1 : c * x i₀ i₀ * (c' * x i₁ i₁) = 1 := by rw [d00, d11, one_mul]
  have h2 : c * x i₁ i₁ * (c' * x i₀ i₀) = 0 := by rw [d01, zero_mul]
  have : c * x i₀ i₀ * (c' * x i₁ i₁) = c * x i₁ i₁ * (c' * x i₀ i₀) := by ring
  rw [h1, h2] at this
  exact one_ne_zero this

variable {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}

omit [Fintype K] in
theorem clPairRep_sq_apply (g : (ClForm.unitary σ H).derived) (Y : Matrix (Fin n) (Fin n) K) :
    Cited.clPairRep 2 (ClForm.unitary σ H) 0 false 0 false g Y =
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Y *
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := by
  change ((twistHom 2 n 0 (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Y *
      ((twistHom 2 n 0 (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = _
  rw [W20CogenSL.twistHom_zero]

/-- Subspaces of `T` invariant under `SU(σ, H)` are invariant under `U(σ, H)`. -/
theorem uInv_of_suInv (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable)
    (X : Submodule K (Matrix (Fin n) (Fin n) K))
    (hX : ∀ g, ∀ x ∈ X, Cited.clPairRep 2 (ClForm.unitary σ H) 0 false 0 false g x ∈ X) :
    ∀ u : uG σ H, ∀ x ∈ X, sqRep (uG σ H) u x ∈ X := by
  let ρ : (suG σ H) →* GL (Fin n) K := (suG σ H).subtype
  have hρ : ∀ g, ρ g ∈ suG σ H := fun g => g.2
  have hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  intro u x hx
  have hA : ∀ A ∈ envFp ((toIntRep (sqRep (uG σ H))).comp (toUG σ H ρ hρ)), A x ∈ X := by
    intro A hA
    induction hA using AddSubgroup.closure_induction with
    | mem A hA =>
      obtain ⟨g, rfl⟩ := hA
      let g' : (ClForm.unitary σ H).derived := g
      have := hX g' x hx
      rw [clPairRep_sq_apply] at this
      exact this
    | zero => rw [LinearMap.zero_apply]; exact X.zero_mem
    | add A B _ _ hA hB => rw [LinearMap.add_apply]; exact X.add_mem hA hB
    | neg A _ hA => rw [LinearMap.neg_apply]; exact X.neg_mem hA
  exact hA _ (envFp_uG_le hV hS ρ hρ hρs u)

/-- **Every simple subquotient of `T` is nontrivial** for a stable special unitary group in
characteristic two. -/
theorem sq_nontriv (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable)
    {N P : Submodule K (Matrix (Fin n) (Fin n) K)}
    (hs : IsSimpleSubquot (Cited.clPairRep 2 (ClForm.unitary σ H) 0 false 0 false) N P) :
    Cited.IsNontrivSubquot (Cited.clPairRep 2 (ClForm.unitary σ H) 0 false 0 false) N P := by
  have hn : 64 ≤ n := hS.1
  set ρ := Cited.clPairRep 2 (ClForm.unitary σ H) 0 false 0 false with hρdef
  by_contra hcon
  have htriv : ∀ g, ∀ x ∈ N, ρ g x - x ∈ P := by
    intro g x hx
    by_contra h
    exact hcon ⟨g, x, hx, h⟩
  have henv := (family_su_square σ H hV hS).1
  obtain ⟨-, -, -, -, hsoc1, hsoc2⟩ := sqX_injective_models (sqRep (uG σ H)) (by omega) henv
  have hsocS1 : ∀ X : Submodule K _, (∀ g, ∀ x ∈ X, ρ g x ∈ X) → X ≠ ⊥ → altSub ≤ X :=
    fun X hX hX0 => hsoc1 X (uInv_of_suInv hV hS X hX) hX0
  have hsocS2 : ∀ X : Submodule K _, (∀ g, ∀ x ∈ X, ρ g x ∈ X) → altSub < X → symSub ≤ X :=
    fun X hX hX0 => hsoc2 X (uInv_of_suInv hV hS X hX) hX0
  obtain ⟨x, hxN, hxP⟩ := IsConcreteLE.exists_of_lt hs.le
  -- `N = P + K x`
  set L := P ⊔ Submodule.span K {x} with hLdef
  have hLinv : ∀ g, ∀ y ∈ L, ρ g y ∈ L := by
    intro g y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [map_add, map_smul]
    have e : ρ g a + c • ρ g x = (ρ g a + c • (ρ g x - x)) + c • x := by
      rw [smul_sub]; abel
    rw [e]
    refine Submodule.add_mem_sup (P.add_mem (hs.invP g a ha) (P.smul_mem c (htriv g x hxN)))
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x))
  have hLN : L ≤ N := sup_le hs.le.le ((Submodule.span_singleton_le_iff_mem _ _).2 hxN)
  have hL : L = N := by
    rcases hs.simple L le_sup_left hLN hLinv with h | h
    · exact absurd (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)) hxP
    · exact h
  -- the equivariance of `1 + τ`
  have hsqX : ∀ g Y, sqX (ρ g Y) = ρ g (sqX Y) := by
    intro g Y
    change ρ g Y + (ρ g Y)ᵀ = ρ g (Y + Yᵀ)
    rw [hρdef, clPairRep_sq_apply, clPairRep_sq_apply]
    simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hmapInv : ∀ X : Submodule K _, (∀ g, ∀ y ∈ X, ρ g y ∈ X) →
      ∀ g, ∀ y ∈ X.map sqX, ρ g y ∈ X.map sqX := by
    rintro X hX g _ ⟨y, hy, rfl⟩
    exact ⟨ρ g y, hX g y hy, hsqX g y⟩
  rcases eq_or_ne P ⊥ with hP0 | hP0
  · -- `N` is a line
    have hN0 : N ≠ ⊥ := fun h => hxP (by rw [hP0]; exact h ▸ hxN)
    have := hsocS1 N hs.invN hN0
    rw [← hL, hLdef, hP0, bot_sup_eq] at this
    exact altSub_not_le_span (by omega) x this
  · have hA : altSub ≤ P := hsocS1 P hs.invP hP0
    rcases eq_or_lt_of_le hA with hPA | hPA
    · -- `P = A`
      have := hsocS2 N hs.invN (hPA ▸ hs.le)
      rw [← hL, hLdef, ← hPA] at this
      exact symSub_not_le (by omega) x this
    · -- `A < P`
      have hΓ : symSub ≤ P := hsocS2 P hs.invP hPA
      have hP' : P.map sqX = ⊥ := by
        by_contra hne
        have hAP' : altSub ≤ P.map sqX := hsocS1 _ (hmapInv P hs.invP) hne
        obtain ⟨y, hy, hyx⟩ := hAP' (LinearMap.mem_range_self sqX x)
        apply hxP
        have hker : x - y ∈ (symSub : Submodule K _) := by
          change sqX (x - y) = 0
          rw [map_sub, hyx, sub_self]
        have := P.add_mem (hΓ hker) hy
        rwa [sub_add_cancel] at this
      have hN' : N.map sqX ≠ ⊥ := by
        intro h0
        have : sqX x ∈ N.map sqX := ⟨x, hxN, rfl⟩
        rw [h0, Submodule.mem_bot] at this
        exact hxP (hΓ this)
      have hle : N.map sqX ≤ Submodule.span K {sqX x} := by
        rintro _ ⟨y, hy, rfl⟩
        rw [← hL] at hy
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
        have ha0 : sqX a = 0 := by
          have : sqX a ∈ P.map sqX := ⟨a, ha, rfl⟩
          rwa [hP', Submodule.mem_bot] at this
        rw [map_add, map_smul, ha0, zero_add]
        exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
      exact altSub_not_le_span (by omega) _ ((hsocS1 _ (hmapInv N hs.invN) hN').trans hle)

end GroupIso.W21CogenSU
