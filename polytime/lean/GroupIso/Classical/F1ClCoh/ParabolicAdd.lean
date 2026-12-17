import GroupIso.Classical.OddWhole.Sym.Semilinear

/-!
# `family:parabolic-hom` for additive prime-field maps

`family:parabolic-hom`, the last sentence of the lemma: "These statements also determine all additive
prime-field maps from matrix parameter spaces, by taking the direct sum over `s`"; proof of `family:parabolic-hom`:
"the prime-field maps split over `F` into the conjugates indexed by `s`". The `K`-linear statements
are `family_parabolic_hom` and its parts in `TensorMaps.lean`. Here `K = F_{p^f}`, the matrix
parameter spaces are the symmetric matrices `Γ²(K^m)` (`gammaSq`) and the alternating matrices
`Λ²(K^m)` (`antiSub`) with `g ∈ G` acting by `X ↦ g X gᵀ`, and the maps are only additive.

* `frobP`, `conjP`: the entrywise Frobenius `X ↦ X^{[k]}` and the sandwich `X ↦ A X Aᵀ` on a
  parameter space.
* `semilinear_untwist`: an additive equivariant map `φ` is `Σ_{s < f} ψ_s(X^{[s]})` with `ψ_s`
  `K`-linear and equivariant for the action of `g^{[s]}` on the source (from
  `P6Sym.exists_semilinear_decomp`, through a trace-dual basis of `K/F_p`; this is the splitting of
  `F ⊗_{F_p} K` into its `f` factors, done over `K`).
* **`family_parabolic_hom_additive`**: the five assertions of `family:parabolic-hom` for additive
  maps, for every `SL_m(K) ≤ G ≤ GL(m, K)` and `m ≥ 10`.

All proved; the `K`-linear inputs are `parabolic_alt_iff`, `parabolic_gamma_iff`,
`parabolic_hom_dual_targets`, `parabolic_alt_vec`, `parabolic_gamma_vec`,
`parabolic_hom_sym_target` and `parabolic_hom_dual_sym`, used with `F = K`.
-/

namespace GroupIso.F1ClCoh

open GroupIso.Classical GroupIso.Classical.P6Sym Matrix

variable {K : Type} [Field K] [Fintype K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {m : ℕ}

section Untwist

variable (P : Submodule K (Matrix (Fin m) (Fin m) K))

/-- The entrywise Frobenius `X ↦ X^{[k]}` on a parameter space closed under it. -/
noncomputable def frobP (p : ℕ) [Fact p.Prime] [CharP K p]
    (hF : ∀ (k : ℕ) (X : Matrix (Fin m) (Fin m) K), X ∈ P → X.map (iterateFrobenius K p k) ∈ P)
    (k : ℕ) : P →+ P where
  toFun X := ⟨(X : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p k), hF k X X.2⟩
  map_zero' := by ext; simp
  map_add' X Y := by ext; simp

/-- The sandwich `X ↦ A X Aᵀ` on a parameter space closed under it. -/
noncomputable def conjP (hS : ∀ A X : Matrix (Fin m) (Fin m) K, X ∈ P → A * X * Aᵀ ∈ P)
    (A : Matrix (Fin m) (Fin m) K) : P →ₗ[K] P where
  toFun X := ⟨A * X * Aᵀ, hS A X X.2⟩
  map_add' X Y := by ext1; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by ext1; simp

variable {P}
variable (hF : ∀ (k : ℕ) (X : Matrix (Fin m) (Fin m) K), X ∈ P → X.map (iterateFrobenius K p k) ∈ P)
  (hS : ∀ A X : Matrix (Fin m) (Fin m) K, X ∈ P → A * X * Aᵀ ∈ P)

omit [Fintype K] in
@[simp] theorem frobP_coe (k : ℕ) (X : P) :
    ((frobP P p hF k X : P) : Matrix (Fin m) (Fin m) K) =
      (X : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p k) := rfl

omit [Fintype K] [Fact p.Prime] [CharP K p] in
@[simp] theorem conjP_coe (A : Matrix (Fin m) (Fin m) K) (X : P) :
    ((conjP P hS A X : P) : Matrix (Fin m) (Fin m) K) = A * X * Aᵀ := rfl

omit [Fintype K] in
theorem frobP_frobP (r s : ℕ) (X : P) :
    frobP P p hF r (frobP P p hF s X) = frobP P p hF (s + r) X := by
  ext i j
  simp [iterateFrobenius_comp_apply]

theorem frobP_log (X : P) : frobP P p hF (Nat.log p (Fintype.card K)) X = X := by
  ext i j
  simp [iterateFrobenius_log]

omit [Fintype K] in
theorem frobP_smul (k : ℕ) (c : K) (X : P) :
    frobP P p hF k (c • X) = (c ^ p ^ k) • frobP P p hF k X := by
  ext i j
  simp [iterateFrobenius_def, mul_pow]

omit [Fintype K] in
theorem frobP_conjP (k : ℕ) (A : Matrix (Fin m) (Fin m) K) (X : P) :
    frobP P p hF k (conjP P hS A X) =
      conjP P hS (A.map (iterateFrobenius K p k)) (frobP P p hF k X) := by
  apply Subtype.ext
  simp only [frobP_coe, conjP_coe, Matrix.map_mul, Matrix.transpose_map]

/-- **Untwisting the semilinear components** (`family:parabolic-hom`): an additive map
`φ : P → W` intertwining `X ↦ g X gᵀ` with `K`-linear maps `T g` is `Σ_{s < f} ψ_s(X^{[s]})`, where
each `ψ_s` is `K`-linear and intertwines `X ↦ g^{[s]} X (g^{[s]})ᵀ` with `T g`. -/
theorem semilinear_untwist (G : Subgroup (GL (Fin m) K)) {W : Type} [AddCommGroup W] [Module K W]
    (T : G → W →ₗ[K] W) (φ : P →+ W)
    (hφ : ∀ (g : G) (X : P), φ (conjP P hS ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) X) =
      T g (φ X)) :
    ∃ ψ : ℕ → P →ₗ[K] W,
      (∀ X, φ X = ∑ s ∈ Finset.range (Nat.log p (Fintype.card K)), ψ s (frobP P p hF s X)) ∧
      ∀ s, s < Nat.log p (Fintype.card K) → ∀ (g : G) (X : P),
        ψ s (conjP P hS (glTwistF (F := K) p m s (g : GL (Fin m) K)) X) = T g (ψ s X) := by
  set e := Nat.log p (Fintype.card K) with he
  obtain ⟨χ, hsum, hsemi, heq⟩ := exists_semilinear_decomp (K := K) (p := p) φ
  have heqg : ∀ (g : G) s X, χ s (conjP P hS ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) X) =
      T g (χ s X) := fun g s X => heq _ (T g) (fun X => hφ g X) s X
  have hlin : ∀ s, s ≤ e → ∀ (c : K) (X : P),
      χ s (frobP P p hF (e - s) (c • X)) = c • χ s (frobP P p hF (e - s) X) := by
    intro s hs c X
    rw [frobP_smul, hsemi, ← pow_mul, ← pow_add, Nat.sub_add_cancel hs, pow_pow_log]
  let ψ : ℕ → P →ₗ[K] W := fun s =>
    if hs : s ≤ e then
      { toFun := fun X => χ s (frobP P p hF (e - s) X)
        map_add' := fun X Y => by simp
        map_smul' := fun c X => hlin s hs c X }
    else 0
  have hψ : ∀ s, s ≤ e → ∀ X, ψ s X = χ s (frobP P p hF (e - s) X) := by
    intro s hs X
    simp only [ψ, hs, ↓reduceDIte]
    rfl
  refine ⟨ψ, fun X => ?_, fun s hs g X => ?_⟩
  · rw [hsum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s ≤ e := (Finset.mem_range.1 hs).le
    rw [hψ s hs', frobP_frobP, Nat.add_sub_cancel' hs', frobP_log]
  · rw [hψ s hs.le, hψ s hs.le, frobP_conjP]
    have hse : s + (e - s) = e := Nat.add_sub_cancel' hs.le
    have hid : (glTwistF (F := K) p m s (g : GL (Fin m) K)).map (iterateFrobenius K p (e - s)) =
        ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
      rw [glTwistF_self]
      ext k l
      simp only [Matrix.map_apply, iterateFrobenius_comp_apply, hse]
      exact iterateFrobenius_log _
    rw [hid, heqg]

/-- If every untwisted component vanishes, the additive map vanishes. -/
theorem eq_zero_of_components {W : Type} [AddCommGroup W] [Module K W] (φ : P →+ W)
    (ψ : ℕ → P →ₗ[K] W)
    (hsum : ∀ X, φ X = ∑ s ∈ Finset.range (Nat.log p (Fintype.card K)), ψ s (frobP P p hF s X))
    (h0 : ∀ s, s < Nat.log p (Fintype.card K) → ψ s = 0) : φ = 0 := by
  ext X
  rw [hsum]
  exact Finset.sum_eq_zero fun s hs => by rw [h0 s (Finset.mem_range.1 hs)]; rfl

/-- If the untwisted components are classified as `ψ_s = c • (inclusion)` for `s = a`, and `0`
otherwise, the additive map is `X ↦ κ X^{[a]}`. -/
theorem eq_smul_frob_of_components {W : Type} [AddCommGroup W] [Module K W] (ι : P →ₗ[K] W)
    (φ : P →+ W) (ψ : ℕ → P →ₗ[K] W) (a : ℕ) (ha : a < Nat.log p (Fintype.card K))
    (hsum : ∀ X, φ X = ∑ s ∈ Finset.range (Nat.log p (Fintype.card K)), ψ s (frobP P p hF s X))
    (hc : ∀ s, s < Nat.log p (Fintype.card K) → s ≠ a → ψ s = 0) (κ : K) (hκ : ψ a = κ • ι) :
    ∀ X, φ X = κ • ι (frobP P p hF a X) := by
  intro X
  rw [hsum, Finset.sum_eq_single a]
  · rw [hκ]
    rfl
  · intro s hs hsa
    rw [hc s (Finset.mem_range.1 hs) hsa]
    rfl
  · intro h
    exact absurd (Finset.mem_range.2 ha) h

end Untwist

/-! ## The two parameter spaces -/

omit [Fintype K] in
theorem gammaSq_frob (k : ℕ) (X : Matrix (Fin m) (Fin m) K) (hX : X ∈ gammaSq (F := K) m) :
    X.map (iterateFrobenius K p k) ∈ gammaSq (F := K) m := by
  change (X.map _)ᵀ = _
  rw [← Matrix.transpose_map, show Xᵀ = X from hX]

omit [Fintype K] in
theorem antiSub_frob (k : ℕ) (X : Matrix (Fin m) (Fin m) K) (hX : X ∈ antiSub (F := K) m) :
    X.map (iterateFrobenius K p k) ∈ antiSub (F := K) m := by
  obtain ⟨Z, rfl⟩ := hX
  refine ⟨Z.map (iterateFrobenius K p k), ?_⟩
  ext i j
  simp [Matrix.transpose_apply]

end GroupIso.F1ClCoh

namespace GroupIso.Classical

open GroupIso.F1ClCoh GroupIso.Classical.P6Sym Matrix

variable {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fintype K] in
/-- The parameter spaces of `family:parabolic-hom` are closed under the entrywise Frobenius and
under sandwiches. -/
theorem paramSpace_closed {m : ℕ} (P : Submodule K (Matrix (Fin m) (Fin m) K))
    (hP : P ∈ ({gammaSq (F := K) m, antiSub m} : Set (Submodule K (Matrix (Fin m) (Fin m) K)))) :
    (∀ (k : ℕ) (X : Matrix (Fin m) (Fin m) K), X ∈ P → X.map (iterateFrobenius K p k) ∈ P) ∧
      ∀ A X : Matrix (Fin m) (Fin m) K, X ∈ P → A * X * Aᵀ ∈ P := by
  rcases hP with rfl | hP
  · exact ⟨gammaSq_frob, mem_gammaSq_sandwich⟩
  · rw [Set.mem_singleton_iff] at hP
    subst hP
    exact ⟨antiSub_frob, mem_antiSub_sandwich⟩

/-- **`family:parabolic-hom` for additive maps** (`family:parabolic-hom`, the last sentence; proof of `family:parabolic-hom`). Let `K = F_{p^f}`, `m ≥ 10` and `SL_m(K) ≤ G ≤ GL(m, K)`, acting on the symmetric
matrices `Γ²(K^m)` and the alternating matrices `Λ²(K^m)` by `X ↦ g X gᵀ`, and write `X^{[a]}`,
`g^{[a]}` for the entrywise `p^a`-th powers. For `a, b < f`, the additive (prime-field linear)
`G`-maps are:

1. from `P ∈ {Γ², Λ²}` to `Mat_m(K)` with `Y ↦ g^{[a]} Y (g^{[b]})ᵀ` (that is,
   `E^{[a]} ⊗ E^{[b]}`): exactly the maps `X ↦ κ X^{[a]}`, with `κ = 0` unless `a = b`;
2. the same with one or both target factors dualized (`g^{[a]}` replaced by `(g^{[a]})^{-t}`):
   only `0`;
3. from `Λ²` to `K^m` with `g^{[a]}`: only `0`; in odd characteristic also from `Γ²`;
4. in characteristic 2, from `Γ²` to `Sym²(E^{[a]}) = Mat_m(K)/Λ²`: exactly the maps
   `X ↦ κ δ(X^{[a]})`, `δ(Y)` the class of the diagonal part of `Y`;
5. in characteristic 2, from `Γ²` to the dual of `Sym²(E^{[a]})`: only `0`.

Proved: an additive map is `Σ_{s < f} ψ_s(X^{[s]})` with `ψ_s` `K`-linear from `P(E^{[s]})`
(`semilinear_untwist`), and the `K`-linear parts of `family:parabolic-hom` (with `F = K`) classify
each `ψ_s`; the converses in (1) and (4) are direct. -/
theorem family_parabolic_hom_additive (m : ℕ) (hm : 10 ≤ m) (G : Subgroup (GL (Fin m) K))
    (hG : slG K m ≤ G) :
    let f := Nat.log p (Fintype.card K)
    let M : ℕ → G → Matrix (Fin m) (Fin m) K := fun s g => glTwistF (F := K) p m s (g : GL (Fin m) K)
    let Mdual : ℕ → G → Matrix (Fin m) (Fin m) K := fun s g => ((M s g)⁻¹)ᵀ
    let alt : Submodule K (Matrix (Fin m) (Fin m) K) := antiSub m
    ∀ a b : ℕ, a < f → b < f →
      -- (1)
      (∀ P ∈ ({gammaSq (F := K) m, alt} : Set (Submodule K (Matrix (Fin m) (Fin m) K))),
        ∀ φ : P →+ Matrix (Fin m) (Fin m) K,
          (∀ (g : G) (X : P) (hX : ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
              (X : Matrix (Fin m) (Fin m) K) * ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ ∈ P),
            φ ⟨_, hX⟩ = M a g * φ X * (M b g)ᵀ) ↔
          ∃ κ : K, (a ≠ b → κ = 0) ∧
            ∀ X : P, φ X = κ • (X : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p a)) ∧
      -- (2)
      (∀ P ∈ ({gammaSq (F := K) m, alt} : Set (Submodule K (Matrix (Fin m) (Fin m) K))),
        ∀ (φ : P →+ Matrix (Fin m) (Fin m) K) (L R : G → Matrix (Fin m) (Fin m) K),
          ((L = Mdual a ∧ R = M b) ∨ (L = M a ∧ R = Mdual b) ∨ (L = Mdual a ∧ R = Mdual b)) →
          (∀ (g : G) (X : P) (hX : ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
              (X : Matrix (Fin m) (Fin m) K) * ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ ∈ P),
            φ ⟨_, hX⟩ = L g * φ X * (R g)ᵀ) → φ = 0) ∧
      -- (3)
      (∀ φ : alt →+ (Fin m → K),
        (∀ (g : G) (X : alt) (hX : ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
            (X : Matrix (Fin m) (Fin m) K) * ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ ∈ alt),
          φ ⟨_, hX⟩ = M a g *ᵥ φ X) → φ = 0) ∧
      (p ≠ 2 → ∀ φ : gammaSq (F := K) m →+ (Fin m → K),
        (∀ (g : G) (X : gammaSq (F := K) m) (hX : ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
            (X : Matrix (Fin m) (Fin m) K) * ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ ∈
              gammaSq (F := K) m),
          φ ⟨_, hX⟩ = M a g *ᵥ φ X) → φ = 0) ∧
      -- (4)
      (p = 2 → ∀ φ : gammaSq (F := K) m →+ (Matrix (Fin m) (Fin m) K ⧸ alt),
        (∀ (g : G) (X : gammaSq (F := K) m) (hX : ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
            (X : Matrix (Fin m) (Fin m) K) * ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ ∈
              gammaSq (F := K) m),
          φ ⟨_, hX⟩ = symSqRep (K := K) (F := K) p m a (g : GL (Fin m) K) (φ X)) ↔
        ∃ κ : K, ∀ X : gammaSq (F := K) m, φ X = κ • Submodule.Quotient.mk
          (Matrix.diagonal fun i => (X : Matrix (Fin m) (Fin m) K) i i ^ p ^ a)) ∧
      -- (5)
      (p = 2 → ∀ φ : gammaSq (F := K) m →+ Module.Dual K (Matrix (Fin m) (Fin m) K ⧸ alt),
        (∀ (g : G) (X : gammaSq (F := K) m) (hX : ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
            (X : Matrix (Fin m) (Fin m) K) * ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ ∈
              gammaSq (F := K) m),
          φ ⟨_, hX⟩ = (symSqRep (K := K) (F := K) p m a).dual (g : GL (Fin m) K) (φ X)) →
        φ = 0) := by
  intro f M Mdual alt a b ha hb
  -- matrices of the untwisted action
  have hM : ∀ (s : ℕ) (g : G), M s g =
      ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).map (iterateFrobenius K p s) :=
    fun s g => glTwistF_self (p := p) m s (g : GL (Fin m) K)
  refine ⟨fun P hP φ => ?_, fun P hP φ L R hLR hφ => ?_, fun φ hφ => ?_, fun hp2 φ hφ => ?_,
    fun hp2 φ => ?_, fun hp2 φ hφ => ?_⟩
  · -- (1)
    obtain ⟨hF, hS⟩ := paramSpace_closed (p := p) P hP
    constructor
    · intro hφ
      obtain ⟨ψ, hsum, heq⟩ := semilinear_untwist hF hS G
        (fun g => sandLin m (M a g) (M b g)) φ (fun g X => hφ g X _)
      have hclass : ∀ s, s < f → if a = s ∧ b = s then ∃ c : K, ψ s = c • P.subtype
          else ψ s = 0 := by
        intro s hs
        have hTS : TwoSidedEquivariant P (fun g : G => glTwistF (F := K) p m s (g : GL (Fin m) K))
            (fun g : G => glTwistF p m a (g : GL (Fin m) K))
            (fun g : G => glTwistF p m b (g : GL (Fin m) K)) (ψ s) := fun g X _ => heq s hs g X
        have ha' : a < Nat.log p (Fintype.card K) := ha
        have hb' : b < Nat.log p (Fintype.card K) := hb
        have hs' : s < Nat.log p (Fintype.card K) := hs
        rcases hP with rfl | hP
        · have := (parabolic_gamma_iff (K := K) (F := K) (p := p) (by omega) G hG s a b (ψ s)).1
            hTS
          rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hs'] at this
        · rw [Set.mem_singleton_iff] at hP
          subst hP
          have := (parabolic_alt_iff (K := K) (F := K) (p := p) (by omega) G hG s a b (ψ s)).1 hTS
          rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hs'] at this
      by_cases hab : a = b
      · subst hab
        have hca := hclass a ha
        rw [ite_eq_left ⟨rfl, rfl⟩] at hca
        obtain ⟨κ, hκ⟩ := hca
        refine ⟨κ, fun h => absurd rfl h, fun X => ?_⟩
        rw [eq_smul_frob_of_components hF P.subtype φ ψ a ha hsum (fun s hs hsa => by
          have := hclass s hs
          rwa [ite_eq_right (fun h => hsa h.1.symm)] at this) κ hκ X]
        rfl
      · refine ⟨0, fun _ => rfl, fun X => ?_⟩
        rw [zero_smul]
        exact DFunLike.congr_fun (eq_zero_of_components hF φ ψ hsum fun s hs => by
          have := hclass s hs
          rwa [ite_eq_right (fun h => hab (h.1.trans h.2.symm))] at this) X
    · rintro ⟨κ, hκ0, hκ⟩ g X hX
      by_cases hab : a = b
      · subst hab
        rw [hκ, hκ]
        simp only [Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul, hM, Matrix.transpose_map]
      · rw [hκ, hκ, hκ0 hab]
        simp
  · -- (2)
    obtain ⟨hF, hS⟩ := paramSpace_closed (p := p) P hP
    obtain ⟨ψ, hsum, heq⟩ := semilinear_untwist hF hS G (fun g => sandLin m (L g) (R g)) φ
      (fun g X => hφ g X _)
    refine eq_zero_of_components hF φ ψ hsum fun s hs => ?_
    have hP' : P = gammaSq m ∨ P = antiSub m := by
      rcases hP with h | h
      · exact Or.inl h
      · exact Or.inr (Set.mem_singleton_iff.1 h)
    refine parabolic_hom_dual_targets (K := K) (F := K) (p := p) m hm G hG s a b hs ha hb P hP'
      (ψ s) ?_
    have hTS : TwoSidedEquivariant P (fun g : G => glTwistF (F := K) p m s (g : GL (Fin m) K))
        L R (ψ s) := fun g X _ => heq s hs g X
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hTS
    · exact Or.inr (Or.inl hTS)
    · exact Or.inr (Or.inr hTS)
  · -- (3), alternating source
    obtain ⟨hF, hS⟩ := paramSpace_closed (p := p) (antiSub (F := K) m) (Or.inr rfl)
    obtain ⟨ψ, hsum, heq⟩ := semilinear_untwist hF hS G (fun g => Matrix.toLin' (M a g)) φ
      (fun g X => hφ g X _)
    exact eq_zero_of_components hF φ ψ hsum fun s hs =>
      parabolic_alt_vec (K := K) (F := K) (p := p) (by omega) G hG s a (ψ s)
        fun g X _ => heq s hs g X
  · -- (3), symmetric source, odd characteristic
    obtain ⟨hF, hS⟩ := paramSpace_closed (p := p) (gammaSq (F := K) m) (Or.inl rfl)
    obtain ⟨ψ, hsum, heq⟩ := semilinear_untwist hF hS G (fun g => Matrix.toLin' (M a g)) φ
      (fun g X => hφ g X _)
    exact eq_zero_of_components hF φ ψ hsum fun s hs =>
      parabolic_gamma_vec (K := K) (F := K) (p := p) hp2 (by omega) G hG s a (ψ s)
        fun g X _ => heq s hs g X
  · -- (4)
    obtain ⟨hF, hS⟩ := paramSpace_closed (p := p) (gammaSq (F := K) m) (Or.inl rfl)
    -- `δ` as a `K`-linear map
    let δ : gammaSq (F := K) m →ₗ[K] (Matrix (Fin m) (Fin m) K ⧸ alt) :=
      alt.mkQ ∘ₗ (Matrix.diagonalLinearMap (Fin m) K K) ∘ₗ
        (Matrix.diagLinearMap (Fin m) K K) ∘ₗ (gammaSq (F := K) m).subtype
    have hδ : ∀ X : gammaSq (F := K) m, δ X =
        Submodule.Quotient.mk (Matrix.diagonal fun i => (X : Matrix (Fin m) (Fin m) K) i i) :=
      fun X => rfl
    have hfrobδ : ∀ X : gammaSq (F := K) m, δ (frobP _ p hF a X) =
        Submodule.Quotient.mk (Matrix.diagonal fun i => (X : Matrix (Fin m) (Fin m) K) i i ^ p ^ a) :=
      fun X => by rw [hδ]; simp [iterateFrobenius_def]
    constructor
    · intro hφ
      obtain ⟨ψ, hsum, heq⟩ := semilinear_untwist hF hS G
        (fun g => symSqRep (K := K) (F := K) p m a (g : GL (Fin m) K)) φ (fun g X => hφ g X _)
      have hclass : ∀ s, s < f → if a = s then ∃ c : K, ∀ X : gammaSq (F := K) m,
          ψ s X = c • δ X else ψ s = 0 := fun s hs =>
        (parabolic_hom_sym_target (K := K) (F := K) (p := p) m hm G hG s a hs ha hp2 (ψ s)).1
          fun g X _ => heq s hs g X
      have hca := hclass a ha
      rw [ite_eq_left rfl] at hca
      obtain ⟨κ, hκ⟩ := hca
      refine ⟨κ, fun X => ?_⟩
      rw [eq_smul_frob_of_components hF δ φ ψ a ha hsum (fun s hs hsa => by
        have := hclass s hs
        rwa [ite_eq_right (Ne.symm hsa)] at this) κ (LinearMap.ext hκ) X, hfrobδ]
    · rintro ⟨κ, hκ⟩ g X hX
      -- `κ δ` is equivariant for the action of `g^{[a]}` on the source
      have hχ := (parabolic_hom_sym_target (K := K) (F := K) (p := p) m hm G hG a a ha ha hp2
        (κ • δ)).2 (by rw [ite_eq_left rfl]; exact ⟨κ, fun X => rfl⟩)
      have e1 : ∀ Y : gammaSq (F := K) m, φ Y = (κ • δ) (frobP _ p hF a Y) := fun Y => by
        rw [hκ, LinearMap.smul_apply, hfrobδ]
      rw [e1, e1]
      have e2 : frobP _ p hF a ⟨_, hX⟩ = conjP _ hS (glTwistF (F := K) p m a (g : GL (Fin m) K))
          (frobP _ p hF a X) := by
        have := frobP_conjP hF hS a ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) X
        rw [← hM a g] at this
        exact this
      rw [e2]
      exact hχ g _ _
  · -- (5)
    obtain ⟨hF, hS⟩ := paramSpace_closed (p := p) (gammaSq (F := K) m) (Or.inl rfl)
    obtain ⟨ψ, hsum, heq⟩ := semilinear_untwist hF hS G
      (fun g => (symSqRep (K := K) (F := K) p m a).dual (g : GL (Fin m) K)) φ
      (fun g X => hφ g X _)
    exact eq_zero_of_components hF φ ψ hsum fun s hs =>
      parabolic_hom_dual_sym (K := K) (F := K) (p := p) m hm G hG s a hs ha (ψ s)
        fun g X _ => heq s hs g X

end GroupIso.Classical
