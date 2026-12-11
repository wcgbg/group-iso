import GroupIso.Classical.P6bPrCubA.SpCoordB

/-!
# The symplectic coordinate argument: assembly

The coordinate argument for one symplectic factor (`tensor:binary-insertion-support`), in the namespace
`GroupIso.Classical.P6bPrCubA`: `same_symplectic_coord`. For `u ∈ P`, the form `triF … u` is
additive and vanishes on plane triples (`sp_planes_vanish`), so in a hyperbolic basis its values
are three pairing terms (`pt_coord`); these are the coordinates of `u` in the slot bases
(`slotBasis_coord`). The hyperbolic scalings force the eligible twists for every nonzero term
(`twist_core`), and then the pairing tensors are invariant (`pairT_mem`). So `u` is the sum of
three insertions of invariant pairings (`sep_coord3`).
-/

namespace GroupIso.Classical.P6bPrCubA

open Matrix GroupIso.Classical
open scoped TensorProduct

/-! ## Coordinates of insertions -/

section Ins

variable {K : Type} [Field K] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]

theorem ev3_tmul_ev2 (f₁ : V₁ →ₗ[K] K) (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K) (x : V₁)
    (s : V₂ ⊗[K] V₃) : ev3 f₁ f₂ f₃ (x ⊗ₜ s) = f₁ x * ev2 f₂ f₃ s := by
  induction s using TensorProduct.inductionOn with
  | tmul y z => rw [ev3_tmul, ev2_tmul]
  | add a b ha hb => rw [TensorProduct.tmul_add, map_add, ha, hb, map_add, mul_add]

theorem ev3_kappa₂ (f₁ : V₁ →ₗ[K] K) (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K) (s : V₁ ⊗[K] V₃)
    (y : V₂) : ev3 f₁ f₂ f₃ (kappa₂ (s ⊗ₜ y)) = ev2 f₁ f₃ s * f₂ y := by
  induction s using TensorProduct.inductionOn with
  | tmul x z => simp [kappa₂, ev3_tmul, ev2_tmul]; ring
  | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb, map_add, add_mul]

theorem ev3_kappa₃ (f₁ : V₁ →ₗ[K] K) (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K) (s : V₁ ⊗[K] V₂)
    (z : V₃) : ev3 f₁ f₂ f₃ (kappa₃ (s ⊗ₜ z)) = ev2 f₁ f₂ s * f₃ z := by
  induction s using TensorProduct.inductionOn with
  | tmul x y => simp [kappa₃, ev3_tmul, ev2_tmul]; ring
  | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb, map_add, add_mul]

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

theorem coord_sum (β : Module.Basis ι₁ K V₁) (α : ι₁ → K) (a : ι₁) :
    β.coord a (∑ a', α a' • β a') = α a := by
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

/-- The pairing tensor `Σ_{b,c} γ(b, c) β₂(b) ⊗ β₃(c)`. -/
noncomputable def pairT (β₂ : Module.Basis ι₁ K V₂) (β₃ : Module.Basis ι₂ K V₃)
    (γ : ι₁ → ι₂ → K) : V₂ ⊗[K] V₃ :=
  ∑ b, ∑ c, γ b c • (β₂ b ⊗ₜ β₃ c)

omit [DecidableEq ι₁] [DecidableEq ι₂] in
theorem ev2_pairT (β₂ : Module.Basis ι₁ K V₂) (β₃ : Module.Basis ι₂ K V₃) (γ : ι₁ → ι₂ → K)
    (f₂ : V₂ →ₗ[K] K) (f₃ : V₃ →ₗ[K] K) :
    ev2 f₂ f₃ (pairT β₂ β₃ γ) = ∑ b, ∑ c, γ b c * (f₂ (β₂ b) * f₃ (β₃ c)) := by
  simp [pairT, map_sum, ev2_tmul]

theorem ev2_coord_pairT (β₂ : Module.Basis ι₁ K V₂) (β₃ : Module.Basis ι₂ K V₃)
    (γ : ι₁ → ι₂ → K) (b : ι₁) (c : ι₂) :
    ev2 (β₂.coord b) (β₃.coord c) (pairT β₂ β₃ γ) = γ b c := by
  rw [ev2_pairT]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

end Ins

/-! ## The symplectic case -/

section Symp

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

omit [Fintype K] in
theorem basicRep_apply_eq (i : Fin t) (r : ℕ) (d : Bool) (x : KProd K ns Fm) :
    basicRep (Fm := Fm) 2 i r d x =
      Matrix.toLinAlgEquiv' (twistDualHom 2 (ns i) r d (x i : GL (Fin (ns i)) K) :
        Matrix (Fin (ns i)) (Fin (ns i)) K) := rfl

omit [Fintype K] in
theorem triF_smul {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (a b c : K) (x y z : Fin n → K) :
    triF J r₁ d₁ r₂ d₂ r₃ d₃ u (a • x) (b • y) (c • z) =
      iterateFrobenius K 2 r₁ a * (iterateFrobenius K 2 r₂ b *
        (iterateFrobenius K 2 r₃ c * triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y z)) := by
  simp only [triF, slotL_smul, ev3_smul_left, ev3_smul_mid, ev3_smul_right]
  ring

omit [Fintype K] in
theorem triF_ptForm {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (hpt : ∀ x y z w₁ w₂ w₃, PlaneTriple (bJ J) x y z w₁ w₂ w₃ →
      triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y z = 0) :
    PTForm (bJ J) (triF J r₁ d₁ r₂ d₂ r₃ d₃ u) :=
  ⟨fun x x' y z => by simp only [triF, slotL_add, ev3_add_left],
    fun x y y' z => by simp only [triF, slotL_add, ev3_add_mid],
    fun x y z z' => by simp only [triF, slotL_add, ev3_add_right], hpt⟩

/-- The form of a transformed tensor: `F_{g u}(x, y, z) = F_u(g⁻¹ x, g⁻¹ y, g⁻¹ z)`. -/
theorem triF_cube (i : Fin t) (J : Matrix (Fin (ns i)) (Fin (ns i)) K) (r₁ : ℕ) (d₁ : Bool)
    (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (x : KProd K ns Fm)
    (hx : (x i : GL (Fin (ns i)) K) ∈ spG J)
    (u : (Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K)))
    (y₁ y₂ y₃ : Fin (ns i) → K) :
    triF J r₁ d₁ r₂ d₂ r₃ d₃ (cubeRep (sRep (Fm := Fm) 2 (i, r₁, d₁))
        (sRep (Fm := Fm) 2 (i, r₂, d₂)) (sRep (Fm := Fm) 2 (i, r₃, d₃)) x u) y₁ y₂ y₃ =
      triF J r₁ d₁ r₂ d₂ r₃ d₃ u
        ((((x i : GL (Fin (ns i)) K))⁻¹ : GL (Fin (ns i)) K) *ᵥ y₁)
        ((((x i : GL (Fin (ns i)) K))⁻¹ : GL (Fin (ns i)) K) *ᵥ y₂)
        ((((x i : GL (Fin (ns i)) K))⁻¹ : GL (Fin (ns i)) K) *ᵥ y₃) := by
  unfold triF
  rw [cube_apply_eq, ev3_map]
  simp only [sRep, basicRep_apply_eq, slotL_comp J _ _ hx]

omit [Fintype K] [CharP K 2] in
theorem bJ_sp {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {g : GL (Fin n) K} (hg : g ∈ spG J)
    (y z : Fin n → K) :
    bJ J ((g : Matrix (Fin n) (Fin n) K) *ᵥ y) ((g : Matrix (Fin n) (Fin n) K) *ᵥ z) =
      bJ J y z := by
  have hsp : (g : Matrix (Fin n) (Fin n) K)ᵀ * J * g = J := by
    simpa [spG, formStab, Matrix.map_id] using hg
  rw [bJ_apply, bJ_apply, dot_mulVec_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hsp]

omit [Fintype K] [CharP K 2] in
theorem bJ_expand {n m : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (bs : Module.Basis (Fin m × Bool) K (Fin n → K))
    (hgram : ∀ p q, bJ J (bs p) (bs q) = hypGram p q) (y z : Fin n → K) :
    bJ J y z = ∑ b, ∑ c, hypGram b c * (bs.repr y b * bs.repr z c) := by
  rw [← LinearMap.sum_repr_mul_repr_mul bs bs (B := bJ J) y z, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hgram, smul_eq_mul, smul_eq_mul]
  ring

omit [Fintype K] in
theorem frob_hypGram {m : ℕ} (r : ℕ) (b c : Fin m × Bool) :
    iterateFrobenius K 2 r (hypGram b c) = hypGram b c := by
  rw [hypGram_two]; split_ifs <;> simp

omit [Fintype K] in
/-- The values of the slot functional of `y` on the slot basis are the twisted coordinates. -/
theorem slotL_basis {n m : ℕ} (J : Matrix (Fin n) (Fin n) K) (hJu : IsUnit J.det)
    (hm2 : 2 * m = n) (r : ℕ) (d : Bool) (bs : Module.Basis (Fin m × Bool) K (Fin n → K))
    (y : Fin n → K) (b : Fin m × Bool) :
    slotL J r d y (slotBasis J hJu hm2 r d bs b) = iterateFrobenius K 2 r (bs.repr y b) := by
  rw [slotL_expand J r d bs y, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, ← slotBasis_coord J hJu hm2 r d bs, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Invariance of the pairing tensors** for the eligible twists: when the two positions have
the same Frobenius twist on `K`, the pairing tensor `Σ_{b,c} g(b, c) β_A(b) ⊗ β_B(c)` is fixed by
`Sp(J)`, because its form is `φ(B(y, z))`. -/
theorem pairT_mem (i : Fin t) (J : Matrix (Fin (ns i)) (Fin (ns i)) K) (hJ : Fm i = .symplectic J)
    (hJu : IsUnit J.det) {m : ℕ} (hm2 : 2 * m = ns i)
    (bs : Module.Basis (Fin m × Bool) K (Fin (ns i) → K))
    (hgram : ∀ p q, bJ J (bs p) (bs q) = hypGram p q) (rA : ℕ) (dA : Bool) (rB : ℕ) (dB : Bool)
    (hφ : ∀ s : K, iterateFrobenius K 2 rA s = iterateFrobenius K 2 rB s) (x : KProd K ns Fm) :
    ((sRep (Fm := Fm) 2 (i, rA, dA)).tprod (sRep (Fm := Fm) 2 (i, rB, dB))) x
        (pairT (slotBasis J hJu hm2 rA dA bs) (slotBasis J hJu hm2 rB dB bs) hypGram) =
      pairT (slotBasis J hJu hm2 rA dA bs) (slotBasis J hJu hm2 rB dB bs) hypGram := by
  set βA := slotBasis J hJu hm2 rA dA bs
  set βB := slotBasis J hJu hm2 rB dB bs
  have hx : (x i : GL (Fin (ns i)) K) ∈ spG J := by
    have hsub : ∀ g : GL (Fin (ns i)) K, g ∈ (Fm i).derived → g ∈ spG J := fun g hg => by
      rw [hJ] at hg; exact hg
    exact hsub _ (x i).2
  have key : ∀ y z : Fin (ns i) → K,
      ev2 (slotL J rA dA y) (slotL J rB dB z) (pairT βA βB hypGram) =
        iterateFrobenius K 2 rA (bJ J y z) := by
    intro y z
    rw [ev2_pairT, bJ_expand J bs hgram y z, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [slotL_basis, slotL_basis, map_mul, map_mul, frob_hypGram, ← hφ]
  rw [← sub_eq_zero]
  apply sep_coord2 βA βB
  intro b c
  rw [map_sub, sub_eq_zero, Representation.tprod_apply, ev2_map]
  simp only [sRep, basicRep_apply_eq, βA, βB, slotBasis_coord, slotL_comp J _ _ hx]
  rw [key, key, bJ_sp ((spG J).inv_mem hx)]

omit [Fintype K] in
theorem ev3_slotBasis {n m : ℕ} (J : Matrix (Fin n) (Fin n) K) (hJu : IsUnit J.det)
    (hm2 : 2 * m = n) (bs : Module.Basis (Fin m × Bool) K (Fin n → K)) (r₁ : ℕ) (d₁ : Bool)
    (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) (a b c : Fin m × Bool) :
    ev3 ((slotBasis J hJu hm2 r₁ d₁ bs).coord a) ((slotBasis J hJu hm2 r₂ d₂ bs).coord b)
        ((slotBasis J hJu hm2 r₃ d₃ bs).coord c) u =
      triF J r₁ d₁ r₂ d₂ r₃ d₃ u (bs a) (bs b) (bs c) := by
  rw [slotBasis_coord, slotBasis_coord, slotBasis_coord, triF]

/-- **The coordinate argument for one symplectic factor** (`tensor:binary-insertion-support`): if every
admissible triple kills the invariant subspace `P`, then `P ≤ J(T)`. -/
theorem same_symplectic_coord (hF : KProd.InRange Fm 36 12) (i : Fin t) (r₁ : ℕ) (d₁ : Bool)
    (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (J : Matrix (Fin (ns i)) (Fin (ns i)) K)
    (hJ : Fm i = .symplectic J)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hP : ∀ g, ∀ x ∈ P, cubeRep (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) g x ∈ P)
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) := by
  intro u hu
  have hV : (ClForm.symplectic J : ClForm K (ns i)).Valid := by
    have h := (hF i).1
    rw [hJ] at h
    exact h
  obtain ⟨hJt, hJd, hJu⟩ := hV
  obtain ⟨m, bs, hm2, hgramM⟩ := exists_hyp_basis J hJt hJd hJu
  have hm : 4 ≤ m := by have := (hF i).2.1; omega
  have hm3 : 3 ≤ m := by omega
  have hgram : ∀ p q, bJ J (bs p) (bs q) = hypGram p q := fun p q => by
    rw [bJ_apply]; exact hgramM p q
  have hPT : ∀ v ∈ P, PTForm (bJ J) (triF J r₁ d₁ r₂ d₂ r₃ d₃ v) := fun v hv =>
    triF_ptForm J r₁ d₁ r₂ d₂ r₃ d₃ v fun _ _ _ _ _ _ h =>
      sp_planes_vanish i J hJ ⟨hJt, hJd, hJu⟩ r₁ d₁ r₂ d₂ r₃ d₃ P hW h hv
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, hℓ⟩ := pt_coord hm hgram (hPT u hu)
  -- the hyperbolic scalings
  have hsub : ∀ g : GL (Fin (ns i)) K, g ∈ spG J → g ∈ (Fm i).derived := fun g hg => by
    rw [hJ]; exact hg
  let xd : Fin m → (s : K) → s ≠ 0 → KProd K ns Fm := fun j s hs =>
    Pi.mulSingle i ⟨sclGL bs j hs, hsub _ (sclGL_mem J bs hgramM j hs)⟩
  have hxd : ∀ (j : Fin m) (s : K) (hs : s ≠ 0),
      ((xd j s hs) i : GL (Fin (ns i)) K) = sclGL bs j hs := by
    intro j s hs; simp [xd]
  set ρ₁ := sRep (Fm := Fm) 2 (i, r₁, d₁)
  set ρ₂ := sRep (Fm := Fm) 2 (i, r₂, d₂)
  set ρ₃ := sRep (Fm := Fm) 2 (i, r₃, d₃)
  have hscale : ∀ (j : Fin m) (s : K) (hs : s ≠ 0) (a b c : Fin m × Bool),
      triF J r₁ d₁ r₂ d₂ r₃ d₃ (cubeRep ρ₁ ρ₂ ρ₃ (xd j s hs) u) (bs a) (bs b) (bs c) =
        iterateFrobenius K 2 r₁ (scl j s⁻¹ a) * (iterateFrobenius K 2 r₂ (scl j s⁻¹ b) *
          (iterateFrobenius K 2 r₃ (scl j s⁻¹ c) *
            triF J r₁ d₁ r₂ d₂ r₃ d₃ u (bs a) (bs b) (bs c))) := by
    intro j s hs a b c
    have hmem : ((xd j s hs) i : GL (Fin (ns i)) K) ∈ spG J := by
      rw [hxd]; exact sclGL_mem J bs hgramM j hs
    rw [triF_cube i J r₁ d₁ r₂ d₂ r₃ d₃ (xd j s hs) hmem u, hxd, sclGL_inv_mulVec,
      sclGL_inv_mulVec, sclGL_inv_mulVec, sclMap_basis, sclMap_basis, sclMap_basis, triF_smul]
  have hinv : ∀ (r : ℕ) (s : K), iterateFrobenius K 2 r s⁻¹ = (iterateFrobenius K 2 r s)⁻¹ :=
    fun r s => map_inv₀ _ s
  have hne0 : ∀ (r : ℕ) {s : K}, s ≠ 0 → iterateFrobenius K 2 r s ≠ 0 := fun r s hs =>
    (map_ne_zero _).2 hs
  -- the eligible twists
  have tw₁ : ∀ a, ℓ₁ a ≠ 0 → ∀ s : K, iterateFrobenius K 2 r₂ s = iterateFrobenius K 2 r₃ s := by
    intro a ha s
    by_cases hs : s = 0
    · simp [hs]
    obtain ⟨j, hj, -⟩ := hyp_third_plane hm3 a.1 a.1
    obtain ⟨l, hla, hlj⟩ := hyp_third_plane hm3 a.1 j
    have hu' := hP (xd j s hs) u hu
    have hc := twist_core hgram (hPT u hu) (hPT _ hu')
      (iterateFrobenius K 2 r₂ s⁻¹ * iterateFrobenius K 2 r₃ s) (a := a) (j := j) (l := l)
      (Ne.symm hj) hla hlj (by rw [hscale]; simp [scl, Ne.symm hj]; ring)
      (by rw [hscale]; simp [scl, hlj, Ne.symm hj])
      (by rw [hℓ]; simpa [hypGram_two, Ne.symm hj] using ha)
    rw [hinv] at hc
    exact ((inv_mul_eq_one₀ (hne0 r₂ hs)).1 hc)
  have tw₂ : ∀ b, ℓ₂ b ≠ 0 → ∀ s : K, iterateFrobenius K 2 r₁ s = iterateFrobenius K 2 r₃ s := by
    intro b hb s
    by_cases hs : s = 0
    · simp [hs]
    obtain ⟨j, hj, -⟩ := hyp_third_plane hm3 b.1 b.1
    obtain ⟨l, hla, hlj⟩ := hyp_third_plane hm3 b.1 j
    have hu' := hP (xd j s hs) u hu
    have hc := twist_core hgram (hPT u hu).rot.rot (hPT _ hu').rot.rot
      (iterateFrobenius K 2 r₁ s * iterateFrobenius K 2 r₃ s⁻¹) (a := b) (j := j) (l := l)
      (Ne.symm hj) hla hlj (by simp only [frot]; rw [hscale]; simp [scl, Ne.symm hj]; ring)
      (by simp only [frot]; rw [hscale]; simp [scl, hlj, Ne.symm hj])
      (by simp only [frot]; rw [hℓ]; simpa [hypGram_two, hj, Ne.symm hj] using hb)
    rw [hinv] at hc
    exact ((mul_inv_eq_one₀ (hne0 r₃ hs)).1 hc)
  have tw₃ : ∀ c, ℓ₃ c ≠ 0 → ∀ s : K, iterateFrobenius K 2 r₁ s = iterateFrobenius K 2 r₂ s := by
    intro c hc0 s
    by_cases hs : s = 0
    · simp [hs]
    obtain ⟨j, hj, -⟩ := hyp_third_plane hm3 c.1 c.1
    obtain ⟨l, hla, hlj⟩ := hyp_third_plane hm3 c.1 j
    have hu' := hP (xd j s hs) u hu
    have hc := twist_core hgram (hPT u hu).rot (hPT _ hu').rot
      (iterateFrobenius K 2 r₁ s⁻¹ * iterateFrobenius K 2 r₂ s) (a := c) (j := j) (l := l)
      (Ne.symm hj) hla hlj (by simp only [frot]; rw [hscale]; simp [scl, Ne.symm hj]; ring)
      (by simp only [frot]; rw [hscale]; simp [scl, hlj, Ne.symm hj])
      (by simp only [frot]; rw [hℓ]; simpa [hypGram_two, hj, Ne.symm hj] using hc0)
    rw [hinv] at hc
    exact ((inv_mul_eq_one₀ (hne0 r₁ hs)).1 hc)
  -- assembly
  have hu_eq : u =
      (∑ a, ℓ₁ a • slotBasis J hJu hm2 r₁ d₁ bs a) ⊗ₜ
          pairT (slotBasis J hJu hm2 r₂ d₂ bs) (slotBasis J hJu hm2 r₃ d₃ bs) hypGram +
        kappa₂ (pairT (slotBasis J hJu hm2 r₁ d₁ bs) (slotBasis J hJu hm2 r₃ d₃ bs) hypGram ⊗ₜ
          (∑ b, ℓ₂ b • slotBasis J hJu hm2 r₂ d₂ bs b)) +
        kappa₃ (pairT (slotBasis J hJu hm2 r₁ d₁ bs) (slotBasis J hJu hm2 r₂ d₂ bs) hypGram ⊗ₜ
          (∑ c, ℓ₃ c • slotBasis J hJu hm2 r₃ d₃ bs c)) := by
    rw [← sub_eq_zero]
    apply sep_coord3 (slotBasis J hJu hm2 r₁ d₁ bs) (slotBasis J hJu hm2 r₂ d₂ bs)
      (slotBasis J hJu hm2 r₃ d₃ bs)
    intro a b c
    rw [map_sub, sub_eq_zero, map_add, map_add, ev3_tmul_ev2, ev3_kappa₂, ev3_kappa₃, coord_sum,
      coord_sum, coord_sum, ev2_coord_pairT, ev2_coord_pairT, ev2_coord_pairT, ev3_slotBasis,
      hℓ]
    ring
  rw [hu_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · by_cases h : ∃ a, ℓ₁ a ≠ 0
    · obtain ⟨a, ha⟩ := h
      have hmem : pairT (slotBasis J hJu hm2 r₂ d₂ bs) (slotBasis J hJu hm2 r₃ d₃ bs) hypGram ∈
          pB₁ ρ₂ ρ₃ :=
        (Representation.mem_invariants _ _).2 fun x =>
          pairT_mem i J hJ hJu hm2 bs hgram r₂ d₂ r₃ d₃ (tw₁ a ha) x
      refine ⟨((∑ a, ℓ₁ a • slotBasis J hJu hm2 r₁ d₁ bs a) ⊗ₜ ⟨_, hmem⟩, 0, 0), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.lTensor_tmul,
        Submodule.subtype_apply, LinearMap.map_zero, add_zero]
    · push Not at h
      have h0 : (∑ a, ℓ₁ a • slotBasis J hJu hm2 r₁ d₁ bs a) = 0 := by simp [h]
      rw [h0, TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
  · by_cases h : ∃ b, ℓ₂ b ≠ 0
    · obtain ⟨b, hb⟩ := h
      have hmem : pairT (slotBasis J hJu hm2 r₁ d₁ bs) (slotBasis J hJu hm2 r₃ d₃ bs) hypGram ∈
          pB₂ ρ₁ ρ₃ :=
        (Representation.mem_invariants _ _).2 fun x =>
          pairT_mem i J hJ hJu hm2 bs hgram r₁ d₁ r₃ d₃ (tw₂ b hb) x
      refine ⟨(0, ⟨_, hmem⟩ ⊗ₜ (∑ b, ℓ₂ b • slotBasis J hJu hm2 r₂ d₂ bs b), 0), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.map_zero, zero_add, add_zero]
    · push Not at h
      have h0 : (∑ b, ℓ₂ b • slotBasis J hJu hm2 r₂ d₂ bs b) = 0 := by simp [h]
      rw [h0, TensorProduct.tmul_zero, LinearMap.map_zero]
      exact Submodule.zero_mem _
  · by_cases h : ∃ c, ℓ₃ c ≠ 0
    · obtain ⟨c, hc⟩ := h
      have hmem : pairT (slotBasis J hJu hm2 r₁ d₁ bs) (slotBasis J hJu hm2 r₂ d₂ bs) hypGram ∈
          pB₃ ρ₁ ρ₂ :=
        (Representation.mem_invariants _ _).2 fun x =>
          pairT_mem i J hJ hJu hm2 bs hgram r₁ d₁ r₂ d₂ (tw₃ c hc) x
      refine ⟨(0, 0, ⟨_, hmem⟩ ⊗ₜ (∑ c, ℓ₃ c • slotBasis J hJu hm2 r₃ d₃ bs c)), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.map_zero, zero_add]
    · push Not at h
      have h0 : (∑ c, ℓ₃ c • slotBasis J hJu hm2 r₃ d₃ bs c) = 0 := by simp [h]
      rw [h0, TensorProduct.tmul_zero, LinearMap.map_zero]
      exact Submodule.zero_mem _

end Symp

end GroupIso.Classical.P6bPrCubA
