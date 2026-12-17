import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupMath

/-!
# Existence of admissible marks from the structure of the insertions

The choice of the marks of `tensor:projected-pairing-contractions` (`tensor:removing-pairing-terms-from-marked-contractions`: "If
`b(x,x) ≠ 0`, use `E = 𝔽 x`. Otherwise choose `y` with `b(x,y) ≠ 0` and use `E = ⟨x, y⟩_𝔽`. The
Gram determinant is nonzero in the latter case") in the abstract setting of
`TTI2/Deep/W18Paired/TupMath.lean`, from the following properties of the subspaces `U_ζ` (columns
of the contractions of the insertions `Jl`) and `X_ζ = N₀ W_ζ` (`W_ζ` the common kernel of the
contractions of `Jj`): `U_ζ` and `X_ζ` are stable under `𝕂 = End_D(V_j)`, `dim U_ζ ≤ f` and
`codim X_ζ ≤ f` (`f = [𝕂 : F_p]`), `U_ξ ≠ 0` and `X_ξ ≠ V_j` for the given `ξ ≠ 0`, every proper
subspace misses some `U_η`, and every nonzero vector lies outside some `X_η`.

* `KStab`: stability under `𝕂`;
* `finrank_ge_of_stab`, `line_dich`: a nonzero `𝕂`-stable subspace has dimension at least `f`, so a
  `𝕂`-stable subspace of dimension at most `f` meets a `𝕂`-stable subspace not containing it in
  zero (the paper's `𝔽`-lines);
* `exists_not_mem_two`: a vector space is not the union of two proper subspaces;
* `exists_adm`: the existence of an admissible mark `(ξ, η)`: `η = ξ` when `U_ξ ⊄ X_ξ` (the paper's
  `E = 𝔽 x`), otherwise `η` with `U_η ⊄ X_ξ` and `U_ξ ⊄ X_η` (the paper's `E = ⟨x, y⟩`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W20PNoFail

open Matrix Module
open GroupIso.W16Jz (commSub IrrOn isUnit_of_mem_comm)
open GroupIso.W17Bal (Ten con con_add_left con_smul_left)
open GroupIso.W18Paired (MP Uv Wv Xv Adm Uof Wof mem_Wof)

variable {K : Type*} [Field K] {G : Type*} [Group G] {m a b : ℕ}
  {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) K}
  {Jl Jj : Set (Ten K m a b)} {N₀ : Matrix (Fin a) (Fin b) K}

/-- **Stability under `𝕂 = End_D(V)`.** -/
def KStab (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (S : Submodule K (Fin a → K)) :
    Prop :=
  ∀ c ∈ commSub D A, ∀ u ∈ S, c *ᵥ u ∈ S

/-- **A nonzero `𝕂`-stable subspace has dimension at least `[𝕂 : F_p]`.** -/
theorem finrank_ge_of_stab (hA : IrrOn D A) {S : Submodule K (Fin a → K)} (hS : KStab D A S)
    (h0 : S ≠ ⊥) : finrank K (commSub D A) ≤ finrank K S := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  let φ : (commSub D A) →ₗ[K] S :=
    { toFun := fun c => ⟨(c : Matrix (Fin a) (Fin a) K) *ᵥ w, hS _ c.2 w hw⟩
      map_add' := fun c c' => Subtype.ext (by simp [Matrix.add_mulVec])
      map_smul' := fun r c => Subtype.ext (by simp [Matrix.smul_mulVec]) }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra hne
    obtain ⟨u, hu⟩ := isUnit_of_mem_comm hA c hne
    have e : ((c : Matrix (Fin a) (Fin a) K)) *ᵥ w = 0 := congrArg Subtype.val hc
    have hu' : IsUnit (c : Matrix (Fin a) (Fin a) K) := hu ▸ (u.isUnit.map (commSub D A).val)
    obtain ⟨u', hu''⟩ := hu'
    have : w = ((u'⁻¹ : (Matrix (Fin a) (Fin a) K)ˣ) : Matrix (Fin a) (Fin a) K) *ᵥ
        ((c : Matrix (Fin a) (Fin a) K) *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, ← hu'', Units.inv_mul, Matrix.one_mulVec]
    rw [e, Matrix.mulVec_zero] at this
    exact hw0 this
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- **The `𝔽`-line dichotomy**: a `𝕂`-stable subspace `U` of dimension at most `[𝕂 : F_p]` that
is not contained in a `𝕂`-stable subspace `X` meets it in zero. -/
theorem line_dich (hA : IrrOn D A) {U X : Submodule K (Fin a → K)} (hU : KStab D A U)
    (hUf : finrank K U ≤ finrank K (commSub D A)) (hX : KStab D A X) (h : ¬ U ≤ X) :
    U ⊓ X = ⊥ := by
  by_contra hne
  have hS : KStab D A (U ⊓ X) := fun c hc u hu => ⟨hU c hc u hu.1, hX c hc u hu.2⟩
  have h1 := finrank_ge_of_stab hA hS hne
  have h2 := Submodule.finrank_mono (inf_le_left : U ⊓ X ≤ U)
  have heq : U ⊓ X = U := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  exact h (heq ▸ inf_le_right)

/-- **A module is not the union of two proper submodules.** -/
theorem exists_not_mem_two {V : Type*} [AddCommGroup V] [Module K V] (S₁ S₂ : Submodule K V)
    (h₁ : S₁ ≠ ⊤) (h₂ : S₂ ≠ ⊤) : ∃ x, x ∉ S₁ ∧ x ∉ S₂ := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S₁ := by
    by_contra h; push Not at h; exact h₁ (eq_top_iff.2 fun x _ => h x)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S₂ := by
    by_contra h; push Not at h; exact h₂ (eq_top_iff.2 fun x _ => h x)
  by_cases hx2 : x ∈ S₂
  · by_cases hy1 : y ∈ S₁
    · refine ⟨x + y, fun h => hx ?_, fun h => hy ?_⟩
      · have := S₁.sub_mem h hy1; rwa [add_sub_cancel_right] at this
      · have := S₂.sub_mem h hx2; rwa [add_sub_cancel_left] at this
    · exact ⟨y, hy1, hy⟩
  · exact ⟨x, hx, hx2⟩

/-- `U_ζ` is subadditive in `ζ`. -/
theorem uof_add_le (ζ ζ' : Fin m → K) : Uof Jl (ζ + ζ') ≤ Uof Jl ζ ⊔ Uof Jl ζ' := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨T, hT, v, rfl⟩
  rw [SetLike.mem_coe, con_add_left, Matrix.add_mulVec]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨T, hT, v, rfl⟩)
    (Submodule.subset_span ⟨T, hT, v, rfl⟩)

theorem uof_smul_le (r : K) (ζ : Fin m → K) : Uof Jl (r • ζ) ≤ Uof Jl ζ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨T, hT, v, rfl⟩
  rw [SetLike.mem_coe, con_smul_left, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, hT, v, rfl⟩)

theorem uof_zero' : Uof Jl (0 : Fin m → K) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨T, -, v, rfl⟩
  have : con T 0 = 0 := by simp [con]
  rw [this, Matrix.zero_mulVec]
  exact Submodule.zero_mem _

/-- **The marks whose columns lie in a given subspace form a subspace.** -/
def sU (Jl : Set (Ten K m a b)) (X : Submodule K (Fin a → K)) : Submodule K (Fin m → K) where
  carrier := {η | Uof Jl η ≤ X}
  add_mem' := fun {η η'} h h' => (uof_add_le η η').trans (sup_le h h')
  zero_mem' := by show Uof Jl 0 ≤ X; rw [uof_zero']; exact bot_le
  smul_mem' := fun r η h => (uof_smul_le r η).trans h

/-- **The marks whose kernels contain a given subspace form a subspace.** -/
def sW (Jj : Set (Ten K m a b)) (Y : Submodule K (Fin b → K)) : Submodule K (Fin m → K) where
  carrier := {η | Y ≤ Wof Jj η}
  add_mem' := fun {η η'} h h' w hw T hT => by
    rw [con_add_left, Matrix.add_mulVec, h hw T hT, h' hw T hT, add_zero]
  zero_mem' := fun w _ T _ => by
    have : con T 0 = 0 := by simp [con]
    rw [this, Matrix.zero_mulVec]
  smul_mem' := fun r η h w hw T hT => by
    rw [con_smul_left, Matrix.smul_mulVec, h hw T hT, smul_zero]

/-- **An admissible mark above a nonzero mark** (`tensor:removing-pairing-terms-from-marked-contractions`). -/
theorem exists_adm (hA : IrrOn D A) (hNi : Function.Injective N₀.mulVecLin)
    (hNs : LinearMap.range N₀.mulVecLin = ⊤) {ξ : Fin m → K}
    (hU1 : ∀ ζ, KStab D A (Uof Jl ζ)) (hU2 : ∀ ζ, finrank K (Uof Jl ζ) ≤ finrank K (commSub D A))
    (hU3 : Uof Jl ξ ≠ ⊥) (hU4 : ∀ X : Submodule K (Fin a → K), X ≠ ⊤ → ∃ η, ¬ Uof Jl η ≤ X)
    (hW1 : ∀ ζ, KStab D A ((Wof Jj ζ).map N₀.mulVecLin))
    (hW2 : ∀ ζ, a ≤ finrank K ((Wof Jj ζ).map N₀.mulVecLin) + finrank K (commSub D A))
    (hW3 : ∀ z : Fin a → K, z ≠ 0 → ∃ η, z ∉ (Wof Jj η).map N₀.mulVecLin)
    (hW4 : (Wof Jj ξ).map N₀.mulVecLin ≠ ⊤) : ∃ η, Adm D A Jl Jj N₀ (ξ, η) := by
  set f := finrank K (commSub D A)
  set X : (Fin m → K) → Submodule K (Fin a → K) := fun ζ => (Wof Jj ζ).map N₀.mulVecLin with hXdef
  have hXv : ∀ η, Xv Jj N₀ (ξ, η) = X ξ ⊓ X η := fun η => by
    rw [Xv, Wv, Submodule.map_inf _ hNi]
  have hUv : ∀ η, Uv Jl (ξ, η) = Uof Jl ξ ⊔ Uof Jl η := fun η => rfl
  have hfa : ∀ S : Submodule K (Fin a → K), finrank K S ≤ a := fun S => by
    have := Submodule.finrank_le S; rwa [finrank_fin_fun] at this
  by_cases hA1 : Uof Jl ξ ≤ X ξ
  · -- two marks
    have hS1 : sU Jl (X ξ) ≠ ⊤ := by
      intro htop
      obtain ⟨η, hη⟩ := hU4 (X ξ) hW4
      exact hη (show η ∈ sU Jl (X ξ) by rw [htop]; trivial)
    have hS2 : sW Jj ((Uof Jl ξ).comap N₀.mulVecLin) ≠ ⊤ := by
      intro htop
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU3
      obtain ⟨η, hη⟩ := hW3 u hu0
      obtain ⟨w, hw⟩ : u ∈ LinearMap.range N₀.mulVecLin := by rw [hNs]; trivial
      have hmem : η ∈ sW Jj ((Uof Jl ξ).comap N₀.mulVecLin) := by rw [htop]; trivial
      refine hη ⟨w, hmem (show w ∈ (Uof Jl ξ).comap N₀.mulVecLin from ?_), hw⟩
      show N₀.mulVecLin w ∈ Uof Jl ξ
      rw [hw]; exact hu
    obtain ⟨η, hη1, hη2⟩ := exists_not_mem_two _ _ hS1 hS2
    have hη1' : ¬ Uof Jl η ≤ X ξ := hη1
    have hη2' : ¬ Uof Jl ξ ≤ X η := by
      intro hle
      refine hη2 fun w hw => ?_
      obtain ⟨w', hw', e⟩ := hle hw
      have : w' = w := hNi e
      rw [← this]; exact hw'
    have hd1 := line_dich hA (hU1 η) (hU2 η) (hW1 ξ) hη1'
    have hd2 := line_dich hA (hU1 ξ) (hU2 ξ) (hW1 η) hη2'
    have hne : Uof Jl η ≠ ⊥ := fun h => hη1' (h ▸ bot_le)
    have hfη := finrank_ge_of_stab hA (hU1 η) hne
    have hfξ := finrank_ge_of_stab hA (hU1 ξ) hU3
    have hdisj : (Uof Jl ξ ⊔ Uof Jl η) ⊓ (X ξ ⊓ X η) = ⊥ := by
      refine eq_bot_iff.2 fun w hw => ?_
      have hw1 := (Submodule.mem_inf.1 hw).1
      have hw2 := Submodule.mem_inf.1 (Submodule.mem_inf.1 hw).2
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hw1
      have h2X : u₂ ∈ X ξ := by
        have := (X ξ).sub_mem hw2.1 (hA1 hu₁)
        rwa [add_sub_cancel_left] at this
      have hu₂0 : u₂ = 0 := by
        have : u₂ ∈ Uof Jl η ⊓ X ξ := ⟨hu₂, h2X⟩
        rwa [hd1, Submodule.mem_bot] at this
      subst hu₂0
      rw [add_zero] at hw2 ⊢
      have : u₁ ∈ Uof Jl ξ ⊓ X η := ⟨hu₁, hw2.2⟩
      rwa [hd2] at this
    have hUU : Uof Jl ξ ⊓ Uof Jl η = ⊥ :=
      eq_bot_iff.2 fun w hw => by
        have : w ∈ Uof Jl η ⊓ X ξ := ⟨hw.2, hA1 hw.1⟩
        rwa [hd1] at this
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq (Uof Jl ξ) (Uof Jl η)
    rw [hUU, finrank_bot] at e1
    have e2 := Submodule.finrank_sup_add_finrank_inf_eq (X ξ) (X η)
    have e3 := hfa (X ξ ⊔ X η)
    have hW2ξ : a ≤ finrank K (X ξ) + f := hW2 ξ
    have hW2η : a ≤ finrank K (X η) + f := hW2 η
    have e4 := Submodule.finrank_sup_add_finrank_inf_eq (Uof Jl ξ ⊔ Uof Jl η) (X ξ ⊓ X η)
    rw [hdisj, finrank_bot] at e4
    have hsup : (Uof Jl ξ ⊔ Uof Jl η) ⊔ (X ξ ⊓ X η) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      rw [finrank_fin_fun]
      omega
    refine ⟨η, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hUv, hXv]; exact hdisj
    · rw [hUv, hXv]; exact hsup
    · rw [hUv]
      intro c hc u hu
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
      rw [Matrix.mulVec_add]
      exact Submodule.add_mem_sup (hU1 ξ c hc u₁ hu₁) (hU1 η c hc u₂ hu₂)
    · rw [hXv]
      intro c hc x hx
      exact ⟨hW1 ξ c hc x hx.1, hW1 η c hc x hx.2⟩
  · -- one mark
    have hd := line_dich hA (hU1 ξ) (hU2 ξ) (hW1 ξ) hA1
    have hfξ := finrank_ge_of_stab hA (hU1 ξ) hU3
    have e4 := Submodule.finrank_sup_add_finrank_inf_eq (Uof Jl ξ) (X ξ)
    rw [hd, finrank_bot] at e4
    have hW2ξ : a ≤ finrank K (X ξ) + f := hW2 ξ
    have hsup : Uof Jl ξ ⊔ X ξ = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      rw [finrank_fin_fun]
      omega
    have hUv' : Uv Jl (ξ, ξ) = Uof Jl ξ := by rw [hUv, sup_idem]
    have hXv' : Xv Jj N₀ (ξ, ξ) = X ξ := by rw [hXv, inf_idem]
    refine ⟨ξ, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hUv', hXv']; exact hd
    · rw [hUv', hXv']; exact hsup
    · rw [hUv']; exact hU1 ξ
    · rw [hXv']; exact hW1 ξ

end GroupIso.W20PNoFail
