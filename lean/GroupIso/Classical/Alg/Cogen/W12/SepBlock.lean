import GroupIso.Classical.Alg.Cogen.W12.SepNat

/-!
# The block of one factor is separated from the rest of the shape

A helper for `W11Cogen.twoEnvCover_alg_same` (`family:binary-images`), namespace
`GroupIso.W12Cogen`. Let `a` be a factor index. The *block* of `a` consists of the nonempty
components all of whose factors have index `a` (`blockB a`). The remaining components either do not
involve the factor `a` (so the part `g_a` of `g` in the factor `a` acts trivially on them), or are
products `V_a^{(∗)} ⊗ V_b^{(∗)}` with a factor `b ≠ a` (on which the killer `x_b` of
`exists_killer` acts as `0`, while it acts as `1` on the block). So
`x = (g_a - 1) ∏_{b ≠ a} x_b ∈ F_p[D]` acts as `g - 1` on the block and as `0` on the rest
(`matSep_block`): the paper's "their annihilator sums are the augmentation ideal" (`family:binary-images`).

* `compRep_congr`, `compRep_eq_one`: components depend only on the natural modules of their
  factors.
* `actM_of_lin`, `actM_eq_aug`: the action of elements supported on one factor.
* `blockB`, `matSep_block`.
-/

namespace GroupIso.W12Cogen

open GroupIso.Classical GroupIso.W9Cogen GroupIso.W11Cogen Matrix

variable {I : ReprRedInst} [Fact I.p.Prime]

/-! ### Components and factors -/

theorem compRep_cons (f : Factor) (c : Component) (g : I.grp) :
    compRep I (f :: c) g = kron ((I.kerTypeRep (some (f.idx, f.dual)) g : GL _ _) :
      Matrix _ _ (ZMod I.p)) (compRep I c g) := by
  change kron _ (compMat I.p I.d (fun i => ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p))) c) = _
  rw [W10Cogen.factorMat_eq]
  rfl

theorem kerTypeRep_congr {g g' : I.grp} {i : ℕ} (δ : Bool) (h : I.natGL i g = I.natGL i g') :
    I.kerTypeRep (some (i, δ)) g = I.kerTypeRep (some (i, δ)) g' := by
  cases δ <;> simp [ReprRedInst.kerTypeRep, h]

/-- A component depends only on the natural modules of its factors. -/
theorem compRep_congr {g g' : I.grp} :
    ∀ c : Component, (∀ f ∈ c, I.natGL f.idx g = I.natGL f.idx g') → compRep I c g = compRep I c g'
  | [], _ => rfl
  | f :: c, h => by
    rw [compRep_cons, compRep_cons, kerTypeRep_congr f.dual (h f (by simp)),
      compRep_congr c fun f' hf' => h f' (by simp [hf'])]

theorem compRep_eq_one {b : ℕ} {h : I.grp} (hh : OnlyB b h) :
    ∀ c : Component, (∀ f ∈ c, f.idx ≠ b) → compRep I c h = 1
  | [], _ => rfl
  | f :: c, hc => by
    rw [compRep_cons, kerTypeRep_congr (g' := 1) f.dual
        (by rw [hh _ (hc f (by simp)), map_one]),
      compRep_eq_one hh c fun f' hf' => hc f' (by simp [hf']), map_one, Units.val_one]
    exact GroupIso.kron_one

/-! ### Elements supported on one factor -/

/-- The action of an element supported where `ρ = L ∘ σ`, for a linear `L`. -/
theorem actM_of_lin {m n : ℕ} (ρ : I.grp →* Matrix (Fin n) (Fin n) (ZMod I.p))
    (σ : I.grp →* Matrix (Fin m) (Fin m) (ZMod I.p))
    (L : Matrix (Fin m) (Fin m) (ZMod I.p) →ₗ[ZMod I.p] Matrix (Fin n) (Fin n) (ZMod I.p))
    (S : I.grp → Prop) (hL : ∀ h, S h → ρ h = L (σ h)) (x : kD I)
    (hx : ∀ h ∈ x.coeff.support, S h) : actM I ρ x = L (actM I σ x) := by
  rw [actM_apply, actM_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun h hh => ?_
  rw [hL h (hx h hh), map_smul]

/-- An element supported on the factor `b` acts on a component without the factor `b` by its
augmentation. -/
theorem actM_eq_aug {b : ℕ} (c : Component) (hc : ∀ f ∈ c, f.idx ≠ b) (x : kD I)
    (hx : ∀ h ∈ x.coeff.support, OnlyB b h) :
    actM I (compRep I c) x = augmentation (ZMod I.p) I.grp x • 1 := by
  rw [actM_apply, augmentation_apply, Finsupp.sum, Finsupp.sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [compRep_eq_one (hx h hh) c hc]

/-! ### Linearity of Kronecker products -/

section Kron

variable {R : Type*} [CommRing R]

theorem kron_add_left {a b : ℕ} (M N : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    kron (M + N) B = kron M B + kron N B := by
  ext i j
  simp [kron, add_mul]

theorem kron_add_right {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (M N : Matrix (Fin b) (Fin b) R) :
    kron A (M + N) = kron A M + kron A N := by
  ext i j
  simp [kron, mul_add]

theorem kron_smul_left {a b : ℕ} (r : R) (M : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    kron (r • M) B = r • kron M B := by
  ext i j
  simp [kron, mul_assoc]

theorem kron_smul_right {a b : ℕ} (r : R) (A : Matrix (Fin a) (Fin a) R) (M : Matrix (Fin b) (Fin b) R) :
    kron A (r • M) = r • kron A M := by
  ext i j
  simp [kron, mul_left_comm]

theorem kron_zero_left {a b : ℕ} (B : Matrix (Fin b) (Fin b) R) :
    kron (0 : Matrix (Fin a) (Fin a) R) B = 0 := by
  ext i j
  simp [kron]

/-- `M ↦ A ⊗ (M ⊗ B)`, linearly. -/
noncomputable def kronMid {a m b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin m) (Fin m) R →ₗ[R] Matrix (Fin (a * (m * b))) (Fin (a * (m * b))) R where
  toFun M := kron A (kron M B)
  map_add' M N := by rw [kron_add_left, kron_add_right]
  map_smul' r M := by rw [kron_smul_left, kron_smul_right]; rfl

/-- `M ↦ M ⊗ B`, linearly. -/
noncomputable def kronLeft {m b : ℕ} (B : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin m) (Fin m) R →ₗ[R] Matrix (Fin (m * b)) (Fin (m * b)) R where
  toFun M := kron M B
  map_add' M N := kron_add_left M N B
  map_smul' r M := kron_smul_left r M B

end Kron

/-! ### Components with one factor `b` and one other factor -/

/-- An element supported on the factor `b` killing `V_b` and `V_b^*` kills every component
`V_c^{(∗)} ⊗ V_b^{(∗)}` and `V_b^{(∗)} ⊗ V_c^{(∗)}` with `c ≠ b`. -/
theorem actM_cross_zero {b : ℕ} (x : kD I) (hx : ∀ h ∈ x.coeff.support, OnlyB b h)
    (hk : ∀ δ : Bool, actM I ((Units.coeHom _).comp (I.kerTypeRep (some (b, δ)))) x = 0)
    (f₁ f₂ : Factor) (h12 : (f₁.idx ≠ b ∧ f₂.idx = b) ∨ (f₁.idx = b ∧ f₂.idx ≠ b)) :
    actM I (compRep I [f₁, f₂]) x = 0 := by
  have hone : ∀ (f : Factor), f.idx ≠ b → ∀ h, OnlyB b h →
      ((I.kerTypeRep (some (f.idx, f.dual)) h : GL (Fin (I.udim (some (f.idx, f.dual)))) (ZMod I.p)) :
        Matrix (Fin (I.udim (some (f.idx, f.dual)))) (Fin (I.udim (some (f.idx, f.dual))))
          (ZMod I.p)) = 1 := by
    intro f hf h hh
    rw [kerTypeRep_congr (g' := 1) f.dual (by rw [hh _ hf, map_one]), map_one, Units.val_one]
  rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨i, δ, tw⟩ := f₂
    simp only at h2
    subst h2
    rw [actM_of_lin (compRep I [f₁, ⟨i, δ, tw⟩]) ((Units.coeHom _).comp (I.kerTypeRep (some (i, δ))))
      (kronMid (1 : Matrix (Fin (I.d f₁.idx)) (Fin (I.d f₁.idx)) (ZMod I.p))
        (1 : Matrix (Fin 1) (Fin 1) (ZMod I.p))) (OnlyB i) (fun h hh => ?_) x hx, hk δ]
    · show kron _ (kron (0 : Matrix (Fin (I.udim (some (i, δ)))) (Fin (I.udim (some (i, δ))))
        (ZMod I.p)) _) = 0
      ext a c
      simp only [kron, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply]
      exact mul_eq_zero_of_right _ (zero_mul (M₀ := ZMod I.p) _)
    rw [compRep_cons, compRep_cons, hone f₁ h1 h hh]
    rfl
  · obtain ⟨i, δ, tw⟩ := f₁
    simp only at h1
    subst h1
    rw [actM_of_lin (compRep I [⟨i, δ, tw⟩, f₂]) ((Units.coeHom _).comp (I.kerTypeRep (some (i, δ))))
      (kronLeft (kron (1 : Matrix (Fin (I.d f₂.idx)) (Fin (I.d f₂.idx)) (ZMod I.p))
        (1 : Matrix (Fin 1) (Fin 1) (ZMod I.p)))) (OnlyB i) (fun h hh => ?_) x hx, hk δ]
    · show kron (0 : Matrix (Fin (I.udim (some (i, δ)))) (Fin (I.udim (some (i, δ))))
        (ZMod I.p)) _ = 0
      ext a c
      simp only [kron, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply]
      exact zero_mul (M₀ := ZMod I.p) _
    rw [compRep_cons, compRep_cons, hone f₂ h2 h hh]
    rfl

/-! ### The block of a factor -/

/-- **The block of the factor `a`**: the nonempty components all of whose factors have index
`a`. -/
def blockB (a : ℕ) (c : Component) : Bool := !c.isEmpty && c.all fun f => f.idx == a

theorem blockB_iff (a : ℕ) (c : Component) :
    blockB a c = true ↔ c ≠ [] ∧ ∀ f ∈ c, f.idx = a := by
  simp [blockB]

/-- **The block of a factor is separated from the rest of the shape by the augmentation ideal**
(`family:binary-images`): for every `g ∈ D`, `x = (g_a - 1) ∏_{b ≠ a} x_b` acts as `g - 1` on the
block of `a` and as `0` on the other components. -/
theorem matSep_block (hI : I.Valid) (a : ℕ) (Z : TensorShape)
    (hZ : ∀ c ∈ Z, c.length ≤ 2 ∧ ∀ f ∈ c, f.idx < I.t) :
    MatSep I (Z.filter (blockB a)) (Z.filter fun c => !blockB a c) := by
  intro g
  obtain ⟨ga, hga, hgag⟩ := exists_onlyB hI a g
  choose X hXs hXa hXk using fun b : Fin I.t => exists_killer hI b.2
  let bs : List (Fin I.t) := (List.finRange I.t).filter fun b => (b : ℕ) ≠ a
  refine ⟨(MonoidAlgebra.of (ZMod I.p) I.grp ga - 1) * (bs.map X).prod, ?_, ?_⟩
  · refine act_shape_sub_one I g _ _ fun c hc => ?_
    obtain ⟨-, hca⟩ := (blockB_iff a c).1 (List.mem_filter.1 hc).2
    rw [map_mul, map_sub, map_one, actM_of, map_list_prod, List.map_map]
    have h1 : (bs.map (actM I (compRep I c) ∘ X)) = bs.map fun _ => 1 := by
      refine List.map_congr_left fun b hb => ?_
      have hba : (b : ℕ) ≠ a := by simpa [bs] using hb
      rw [Function.comp_apply, actM_eq_aug c (fun f hf => by rw [hca f hf]; exact Ne.symm hba)
        (X b) (hXs b), hXa b, one_smul]
    rw [h1, List.map_const', List.prod_replicate, one_pow, mul_one,
      compRep_congr (g := ga) (g' := g) c fun f hf => by rw [hca f hf, hgag]]
  · refine act_shape_zero I _ _ fun c hc => ?_
    have hcZ := List.mem_filter.1 hc
    have hnb : ¬ (c ≠ [] ∧ ∀ f ∈ c, f.idx = a) := by
      rw [← blockB_iff]; simpa using hcZ.2
    obtain ⟨hlen, hidx⟩ := hZ c hcZ.1
    rw [map_mul, map_sub, map_one, actM_of, map_list_prod]
    by_cases hna : ∀ f ∈ c, f.idx ≠ a
    · rw [compRep_eq_one hga c hna, sub_self, zero_mul]
    · push Not at hna
      obtain ⟨f, hf, hfa⟩ := hna
      have hne : c ≠ [] := List.ne_nil_of_mem hf
      push Not at hnb
      obtain ⟨f', hf', hf'a⟩ := hnb hne
      -- `c = [f₁, f₂]` with the indices `a` and `b ≠ a`
      obtain ⟨f₁, f₂, rfl, b, hb, h12⟩ : ∃ f₁ f₂ : Factor, c = [f₁, f₂] ∧ ∃ b, b ≠ a ∧
          ((f₁.idx ≠ b ∧ f₂.idx = b) ∨ (f₁.idx = b ∧ f₂.idx ≠ b)) := by
        match c, hlen, hf, hf' with
        | [f₀], _, hf, hf' =>
          simp only [List.mem_singleton] at hf hf'
          subst hf hf'
          exact absurd hfa hf'a
        | [f₁, f₂], _, hf, hf' =>
          refine ⟨f₁, f₂, rfl, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hf'
          rcases hf with rfl | rfl <;> rcases hf' with rfl | rfl
          · exact absurd hfa hf'a
          · exact ⟨f'.idx, hf'a, Or.inl ⟨fun h => hf'a (h ▸ hfa), rfl⟩⟩
          · exact ⟨f'.idx, hf'a, Or.inr ⟨rfl, fun h => hf'a (h ▸ hfa)⟩⟩
          · exact absurd hfa hf'a
      have hbt : b < I.t := by
        rcases h12 with ⟨-, h⟩ | ⟨h, -⟩
        · exact h ▸ hidx f₂ (by simp)
        · exact h ▸ hidx f₁ (by simp)
      have hmem : (0 : Matrix _ _ (ZMod I.p)) ∈ bs.map (actM I (compRep I [f₁, f₂]) ∘ X) := by
        refine List.mem_map.2 ⟨⟨b, hbt⟩, ?_, ?_⟩
        · simp [bs, hb]
        · exact actM_cross_zero (X ⟨b, hbt⟩) (hXs _) (hXk _) f₁ f₂ h12
      rw [List.map_map, List.prod_eq_zero hmem, mul_zero]

end GroupIso.W12Cogen
