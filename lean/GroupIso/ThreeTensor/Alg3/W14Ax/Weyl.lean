import GroupIso.ThreeTensor.Alg3.W14Ax.Equivar
import GroupIso.ThreeTensor.Alg3.W14Ax.Reach4

/-!
# Signed permutation matrices in the symplectic group

A permutation `τ` of the classes and a set of flipped classes give a signed permutation matrix
`wm τ f` in `Sp` (`isSp_wm`): `e_{(i, s)} ↦ ± e_{(τ i, s xor f i)}`. Any three letters of distinct
classes can be carried to any three others, up to signs (`exists_weyl3`); this moves the basis
tensors of the cube between all triples of the same pattern (`weyl_bv`).

These are the Weyl group elements that let the highest-weight argument (`cubic:weight-multiplicities`)
treat the displayed weights `a, b, c` only for the first coordinates. All proved.
-/

namespace GroupIso.W14Ax

open Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- The letter map of a class permutation with flips. -/
def wσ (τ : Equiv.Perm (Fin m)) (f : Fin m → Bool) (y : Lt m) : Lt m := (τ y.1, xor y.2 (f y.1))

/-- The sign of the image of a letter. -/
def wsg (f : Fin m → Bool) (y : Lt m) : K := if f y.1 && y.2 then -1 else 1

/-- The signed permutation matrix: `e_y ↦ wsg y • e_{wσ y}`. -/
def wm (τ : Equiv.Perm (Fin m)) (f : Fin m → Bool) : Matrix (Lt m) (Lt m) K :=
  Matrix.of fun x y => if x = wσ τ f y then (wsg f y : K) else 0

theorem wm_ev (τ : Equiv.Perm (Fin m)) (f : Fin m → Bool) (y : Lt m) :
    (wm τ f : Matrix (Lt m) (Lt m) K) *ᵥ ev y = (wsg f y : K) • ev (wσ τ f y) := by
  rw [mulVec_ev]
  funext x
  simp [wm, Pi.single_apply]

theorem wσ_pt (τ : Equiv.Perm (Fin m)) (f : Fin m → Bool) (y : Lt m) :
    wσ τ f (pt y) = pt (wσ τ f y) := by
  simp [wσ, pt]

theorem wσ_inj (τ : Equiv.Perm (Fin m)) (f : Fin m → Bool) : Function.Injective (wσ τ f) := by
  intro x y h
  obtain ⟨i, s⟩ := x; obtain ⟨j, t⟩ := y
  simp only [wσ, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hij := τ.injective h1
  subst hij
  cases s <;> cases t <;> cases f i <;> simp_all

theorem entry_eq_dot (A : Matrix (Lt m) (Lt m) K) (y y' : Lt m) :
    A y y' = ev y ⬝ᵥ (A *ᵥ ev y') := by
  rw [mulVec_ev]; simp

theorem om_ev (u v : Lt m) : om (ev u : Lt m → K) (ev v) = if v = pt u then sg u else 0 := by
  rw [om, Finset.sum_eq_single u]
  · by_cases h : v = pt u
    · subst h; simp
    · have : pt u ≠ v := fun e => h e.symm
      simp [h, this]
  · intro b _ hb; simp [hb]
  · simp

theorem isSp_of_om {W : Matrix (Lt m) (Lt m) K}
    (h : ∀ y y', om (W *ᵥ ev y) (W *ᵥ ev y') = om (ev y : Lt m → K) (ev y')) : IsSp W := by
  ext y y'
  rw [entry_eq_dot (Wᵀ * Jm * W) y y', entry_eq_dot Jm y y', ← dot_mulVec_mulVec, ← om_eq,
    ← om_eq, h]

theorem wsg_mul (f : Fin m → Bool) (y : Lt m) :
    (wsg f y : K) * wsg f (pt y) * sg (wσ (1 : Equiv.Perm (Fin m)) f y) = sg y := by
  obtain ⟨i, s⟩ := y
  cases s <;> cases hf : f i <;> simp [wsg, wσ, pt, sg, hf]

theorem sg_wσ (τ : Equiv.Perm (Fin m)) (f : Fin m → Bool) (y : Lt m) :
    (sg (wσ τ f y) : K) = sg (wσ 1 f y) := by
  simp [sg, wσ]

theorem isSp_wm (τ : Equiv.Perm (Fin m)) (f : Fin m → Bool) :
    IsSp (wm τ f : Matrix (Lt m) (Lt m) K) := by
  refine isSp_of_om fun y y' => ?_
  rw [wm_ev, wm_ev]
  simp only [om, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (wσ τ f y)]
  · rw [← wσ_pt]
    simp only [Pi.single_apply, ite_true]
    rw [Finset.sum_eq_single y]
    · by_cases h : y' = pt y
      · subst h
        simp only [ite_true]
        have := wsg_mul (K := K) f y
        rw [sg_wσ]
        linear_combination this
      · have h' : wσ τ f (pt y) ≠ wσ τ f y' := fun e => h ((wσ_inj τ f e).symm)
        have h'' : pt y ≠ y' := fun e => h e.symm
        simp [h', h'']
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

/-! ## Moving triples of letters -/

theorem exists_perm_ext {k : ℕ} (u v : Fin k → Fin m) (hu : Function.Injective u)
    (hv : Function.Injective v) : ∃ τ : Equiv.Perm (Fin m), ∀ i, τ (u i) = v i := by
  classical
  let f₁ : Fin k ↪ Fin m := ⟨u, hu⟩
  let f₂ : Fin k ↪ Fin m := ⟨v, hv⟩
  let e : Set.range f₁ ≃ Set.range f₂ := f₁.toEquivRange.symm.trans f₂.toEquivRange
  refine ⟨Equiv.extendSubtype (p := (· ∈ Set.range f₁)) (q := (· ∈ Set.range f₂)) e,
    fun i => ?_⟩
  have := Equiv.extendSubtype_apply_of_mem (p := (· ∈ Set.range f₁))
    (q := (· ∈ Set.range f₂)) e (u i) ⟨i, rfl⟩
  rw [this]
  have h3 : (⟨u i, ⟨i, rfl⟩⟩ : Set.range f₁) = ⟨f₁ i, Set.mem_range_self i⟩ := rfl
  rw [h3]
  simp [e, f₂]
  rfl

theorem inj3' {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [eq_comm]

/-- **Three letters of distinct classes can be carried to any three others, up to signs.** -/
theorem exists_weyl3 {a₁ a₂ a₃ b₁ b₂ b₃ : Lt m} (h₁₂ : a₁.1 ≠ a₂.1) (h₁₃ : a₁.1 ≠ a₃.1)
    (h₂₃ : a₂.1 ≠ a₃.1) (h₁₂' : b₁.1 ≠ b₂.1) (h₁₃' : b₁.1 ≠ b₃.1) (h₂₃' : b₂.1 ≠ b₃.1) :
    ∃ W : Matrix (Lt m) (Lt m) K, IsSp W ∧ ∃ s₁ s₂ s₃ : K, s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₃ ≠ 0 ∧
      W *ᵥ ev a₁ = s₁ • ev b₁ ∧ W *ᵥ ev a₂ = s₂ • ev b₂ ∧ W *ᵥ ev a₃ = s₃ • ev b₃ := by
  obtain ⟨τ, hτ⟩ := exists_perm_ext ![a₁.1, a₂.1, a₃.1] ![b₁.1, b₂.1, b₃.1]
    (inj3' h₁₂ h₁₃ h₂₃) (inj3' h₁₂' h₁₃' h₂₃')
  have t1 : τ a₁.1 = b₁.1 := hτ 0
  have t2 : τ a₂.1 = b₂.1 := hτ 1
  have t3 : τ a₃.1 = b₃.1 := hτ 2
  let f : Fin m → Bool := fun i => if i = a₁.1 then xor a₁.2 b₁.2 else
    if i = a₂.1 then xor a₂.2 b₂.2 else if i = a₃.1 then xor a₃.2 b₃.2 else false
  have hw : ∀ (a b : Lt m), τ a.1 = b.1 → f a.1 = xor a.2 b.2 → wσ τ f a = b := by
    intro a b h1 h2
    obtain ⟨i, s⟩ := a; obtain ⟨j, t⟩ := b
    simp only [wσ] at h1 h2 ⊢
    rw [h1, h2]
    cases s <;> cases t <;> rfl
  have hs : ∀ y : Lt m, (wsg f y : K) ≠ 0 := fun y => by
    unfold wsg; split_ifs <;> norm_num
  refine ⟨wm τ f, isSp_wm τ f, wsg f a₁, wsg f a₂, wsg f a₃, hs _, hs _, hs _, ?_, ?_, ?_⟩
  · rw [wm_ev, hw a₁ b₁ t1 (by simp [f])]
  · rw [wm_ev, hw a₂ b₂ t2 (by simp [f, Ne.symm h₁₂])]
  · rw [wm_ev, hw a₃ b₃ t3 (by simp [f, Ne.symm h₁₃, Ne.symm h₂₃])]

/-- A signed permutation matrix on a basis tensor. -/
theorem weyl_bv {W : Matrix (Lt m) (Lt m) K} {x y z x' y' z' : Lt m} {s₁ s₂ s₃ : K}
    (h₁ : W *ᵥ ev x = s₁ • ev x') (h₂ : W *ᵥ ev y = s₂ • ev y') (h₃ : W *ᵥ ev z = s₃ • ev z') :
    kr W W W *ᵥ bv (x, y, z) = (s₁ * s₂ * s₃) • bv (x', y', z') := by
  rw [bv_eq_t3, kr_t3, h₁, h₂, h₃, bv_eq_t3]
  simp only [t3_smul_left, t3_smul_mid, t3_smul_right, smul_smul]
  ring_nf

end GroupIso.W14Ax
