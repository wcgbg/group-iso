import GroupIso.Classical.W4PrA.Pair2
import GroupIso.Classical.W4PrA.TwoGlue

/-!
# Two positions in one factor: symplectic factors

Helpers for `GroupIso.Classical.binary_two_factors_tri` (`tensor:binary-insertion-support`), in the namespace
`GroupIso.W4PrA`, characteristic 2.

* `pairF J rA dA rB dB v y z`: the form of a tensor `v` of two positions of one factor, through
  the slot functionals `P6bPrCubA.slotL J` (the polar identifications).
* `pair_inv_core`: if this form vanishes on plane pairs (`PT2Form`), then `v` is a multiple of
  the pairing tensor in the slot bases (`pt2_coord`), the twists agree when the multiple is nonzero
  (`twist2`), and so `v` is invariant whenever the pairing tensor of equal twists is.
* `pair_inv_sp`: the two-position statement `PairInvStmt` for a symplectic factor: the
  symplectic transvection pairs of two orthogonal planes form admissible pairs.
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section Ev2

variable {K : Type} [Field K] {V₂ V₃ : Type} [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃]

theorem ev2_add_left (f f' : V₂ →ₗ[K] K) (g : V₃ →ₗ[K] K) (s : V₂ ⊗[K] V₃) :
    ev2 (f + f') g s = ev2 f g s + ev2 f' g s := by
  simp [ev2, TensorProduct.map_add_left]

theorem ev2_add_right (f : V₂ →ₗ[K] K) (g g' : V₃ →ₗ[K] K) (s : V₂ ⊗[K] V₃) :
    ev2 f (g + g') s = ev2 f g s + ev2 f g' s := by
  simp [ev2, TensorProduct.map_add_right]

theorem ev2_smul_left (a : K) (f : V₂ →ₗ[K] K) (g : V₃ →ₗ[K] K) (s : V₂ ⊗[K] V₃) :
    ev2 (a • f) g s = a * ev2 f g s := by
  simp [ev2, TensorProduct.map_smul_left]

theorem ev2_smul_right (a : K) (f : V₂ →ₗ[K] K) (g : V₃ →ₗ[K] K) (s : V₂ ⊗[K] V₃) :
    ev2 f (a • g) s = a * ev2 f g s := by
  simp [ev2, TensorProduct.map_smul_right]

end Ev2

section Core

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- The form of a tensor of two positions of one factor. -/
noncomputable def pairF {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (rA : ℕ) (dA : Bool) (rB : ℕ)
    (dB : Bool) (v : (Fin n → K) ⊗[K] (Fin n → K)) (y z : Fin n → K) : K :=
  ev2 (slotL J rA dA y) (slotL J rB dB z) v

omit [Fintype K] in
theorem pairF_add₁ {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (rA : ℕ) (dA : Bool) (rB : ℕ)
    (dB : Bool) (v : (Fin n → K) ⊗[K] (Fin n → K)) (y y' z : Fin n → K) :
    pairF J rA dA rB dB v (y + y') z = pairF J rA dA rB dB v y z + pairF J rA dA rB dB v y' z := by
  simp only [pairF, slotL_add, ev2_add_left]

omit [Fintype K] in
theorem pairF_add₂ {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (rA : ℕ) (dA : Bool) (rB : ℕ)
    (dB : Bool) (v : (Fin n → K) ⊗[K] (Fin n → K)) (y z z' : Fin n → K) :
    pairF J rA dA rB dB v y (z + z') = pairF J rA dA rB dB v y z + pairF J rA dA rB dB v y z' := by
  simp only [pairF, slotL_add, ev2_add_right]

omit [Fintype K] [CharP K 2] in
theorem bJ_symm {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (hJt : Jᵀ = -J) [CharP K 2]
    (x x' : Fin n → K) : bJ J x x' = bJ J x' x := by
  rw [bJ_apply, bJ_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJt,
    Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm, CharTwo.neg_eq]

omit [Fintype K] in
/-- **The coordinate argument in two positions, assembled**: if the form of `v` vanishes on plane
pairs, then `v` is invariant, provided that the pairing tensor of equal twists is invariant. -/
theorem pair_inv_core (i : Fin t) (J : Matrix (Fin (ns i)) (Fin (ns i)) K) (hJt : Jᵀ = -J)
    (hJu : IsUnit J.det) {m : ℕ} (hm : 3 ≤ m) (hm2 : 2 * m = ns i)
    (bs : Module.Basis (Fin m × Bool) K (Fin (ns i) → K))
    (hgram : ∀ p q, bJ J (bs p) (bs q) = hypGram p q) (rA : ℕ) (dA : Bool) (rB : ℕ) (dB : Bool)
    (hinv : (∀ s : K, iterateFrobenius K 2 rA s = iterateFrobenius K 2 rB s) →
      ∀ x : KProd K ns Fm,
        ((sRep (Fm := Fm) 2 (i, rA, dA)).tprod (sRep (Fm := Fm) 2 (i, rB, dB))) x
          (pairT (slotBasis J hJu hm2 rA dA bs) (slotBasis J hJu hm2 rB dB bs) hypGram) =
        pairT (slotBasis J hJu hm2 rA dA bs) (slotBasis J hJu hm2 rB dB bs) hypGram)
    (v : (Fin (ns i) → K) ⊗[K] (Fin (ns i) → K)) (hv : PT2Form (bJ J) (pairF J rA dA rB dB v)) :
    v ∈ ((sRep (Fm := Fm) 2 (i, rA, dA)).tprod (sRep (Fm := Fm) 2 (i, rB, dB))).invariants := by
  set βA := slotBasis J hJu hm2 rA dA bs
  set βB := slotBasis J hJu hm2 rB dB bs
  obtain ⟨c, hc⟩ := pt2_coord hm hgram (bJ_symm J hJt) hv
  have hv_eq : v = c • pairT βA βB hypGram := by
    rw [← sub_eq_zero]
    apply sep_coord2 βA βB
    intro b b'
    rw [map_sub, map_smul, ev2_coord_pairT, sub_eq_zero, smul_eq_mul, slotBasis_coord,
      slotBasis_coord]
    exact hc b b'
  by_cases hc0 : c = 0
  · rw [hv_eq, hc0, zero_smul]
    exact Submodule.zero_mem _
  have hφ := twist2 hm hgram (bJ_symm J hJt) hv (iterateFrobenius K 2 rA)
    (iterateFrobenius K 2 rB) (fun y z s => by simp only [pairF, slotL_smul, ev2_smul_left])
    (fun y z s => by simp only [pairF, slotL_smul, ev2_smul_right]) hc0 hc
  refine (Representation.mem_invariants _ _).2 fun x => ?_
  rw [hv_eq, map_smul, hinv hφ x]

/-- The form of `v` vanishes on vectors moved by an admissible pair of `Sp(J) ∩ derived`. -/
theorem pairF_van (i : Fin t) (J : Matrix (Fin (ns i)) (Fin (ns i)) K) (rA : ℕ) (dA : Bool)
    (rB : ℕ) (dB : Bool) (v : (Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))
    (hk : PairKilled (Fm := Fm) i rA dA rB dB v) (g₀ g₁ : (Fm i).derived)
    (hs₀ : (g₀ : GL (Fin (ns i)) K) ∈ spG J) (hs₁ : (g₁ : GL (Fin (ns i)) K) ∈ spG J)
    (h0 : g₀ ^ 3 = 1) (h1 : g₁ ^ 3 = 1)
    (h01 : (((g₀ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
      (((g₁ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0)
    (h10 : (((g₁ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
      (((g₀ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0)
    {y z : Fin (ns i) → K}
    (hy : ((g₀ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ y +
      ((g₀ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
        (((g₀ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ y) = y)
    (hz : ((g₁ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ z +
      ((g₁ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
        (((g₁ : GL (Fin (ns i)) K) : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ z) = z) :
    pairF J rA dA rB dB v y z = 0 := by
  have hk' := hk g₀ g₁ h0 h1 h01 h10
  have h3 : ∀ g : (Fm i).derived, g ^ 3 = 1 → (g : GL (Fin (ns i)) K) ^ 3 = 1 := fun g hg => by
    rw [← Subgroup.coe_pow, hg, Subgroup.coe_one]
  have hr : ∀ (r : ℕ) (d : Bool) (g : (Fm i).derived),
      sRep (Fm := Fm) 2 (i, r, d) (Pi.mulSingle i g) =
        Matrix.toLinAlgEquiv' (twistDualHom 2 (ns i) r d (g : GL (Fin (ns i)) K) :
          Matrix (Fin (ns i)) (Fin (ns i)) K) := fun r d g => basicRep_mulSingle_eq i r d g
  rw [hr, hr] at hk'
  have e₀ := slotL_comp_eP' J rA dA hs₀ (h3 g₀ h0) hy
  have e₁ := slotL_comp_eP' J rB dB hs₁ (h3 g₁ h1) hz
  unfold pairF
  rw [← e₀, ← e₁, ← ev2_map, hk', map_zero]

/-- **The two-position statement for a symplectic factor**. -/
theorem pair_inv_sp (hF : KProd.InRange Fm 36 12) (i : Fin t)
    (J : Matrix (Fin (ns i)) (Fin (ns i)) K) (hJ : Fm i = .symplectic J) (rA : ℕ) (dA : Bool)
    (rB : ℕ) (dB : Bool) : PairInvStmt (Fm := Fm) i rA dA rB dB := by
  intro S _ hSkill v hv
  have hV : (ClForm.symplectic J : ClForm K (ns i)).Valid := by
    have h := (hF i).1
    rw [hJ] at h
    exact h
  obtain ⟨hJt, hJd, hJu⟩ := hV
  obtain ⟨m, bs, hm2, hgramM⟩ := exists_hyp_basis J hJt hJd hJu
  have hm : 3 ≤ m := by have := (hF i).2.1; omega
  have hgram : ∀ p q, bJ J (bs p) (bs q) = hypGram p q := fun p q => by
    rw [bJ_apply]; exact hgramM p q
  refine pair_inv_core i J hJt hJu hm hm2 bs hgram rA dA rB dB
    (fun hφ x => pairT_mem i J hJ hJu hm2 bs hgram rA dA rB dB hφ x) v ⟨fun y y' z =>
      pairF_add₁ J rA dA rB dB v y y' z, fun y z z' => pairF_add₂ J rA dA rB dB v y z z', ?_⟩
  intro y z w₁ w₂ hpp
  obtain ⟨h1, h2, hx⟩ := hpp
  have o : ∀ a ∈ ({y, w₁} : Set (Fin (ns i) → K)), ∀ b ∈ ({z, w₂} : Set (Fin (ns i) → K)),
      (J *ᵥ a) ⬝ᵥ b = 0 ∧ (J *ᵥ b) ⬝ᵥ a = 0 := fun a ha b hb => by
    rw [dotProduct_comm, ← bJ_apply, dotProduct_comm, ← bJ_apply]
    exact ⟨(hx a ha b hb).2, (hx a ha b hb).1⟩
  have hy : y ∈ ({y, w₁} : Set (Fin (ns i) → K)) := by simp
  have hw₁ : w₁ ∈ ({y, w₁} : Set (Fin (ns i) → K)) := by simp
  have hz : z ∈ ({z, w₂} : Set (Fin (ns i) → K)) := by simp
  have hw₂ : w₂ ∈ ({z, w₂} : Set (Fin (ns i) → K)) := by simp
  have hT₀ := tq_sympl J hJt hJd (by rw [← bJ_apply]; exact h1)
  have hT₁ := tq_sympl J hJt hJd (by rw [← bJ_apply]; exact h2)
  have hD : ∀ g : GL (Fin (ns i)) K, g ∈ spG J → g ∈ (Fm i).derived := fun g hg => by
    rw [hJ]; exact hg
  refine pairF_van i J rA dA rB dB v (hSkill v hv) ⟨_, hD _ (tpairGL_mem_spG J hJt hJd hT₀)⟩
    ⟨_, hD _ (tpairGL_mem_spG J hJt hJd hT₁)⟩ (tpairGL_mem_spG J hJt hJd hT₀)
    (tpairGL_mem_spG J hJt hJd hT₁) (Subtype.ext (tpairGL_pow_three hT₀))
    (Subtype.ext (tpairGL_pow_three hT₁)) ?_ ?_ ?_ ?_
  · show ((tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
      ((tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0
    rw [tpairGL_coe, tpairGL_coe]
    exact tpair_sub_mul (o y hy z hz).1 (o y hy w₂ hw₂).1 (o w₁ hw₁ z hz).1 (o w₁ hw₁ w₂ hw₂).1
  · show ((tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) *
      ((tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) - 1) = 0
    rw [tpairGL_coe, tpairGL_coe]
    exact tpair_sub_mul (o y hy z hz).2 (o w₁ hw₁ z hz).2 (o y hy w₂ hw₂).2 (o w₁ hw₁ w₂ hw₂).2
  · show (tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ y +
      (tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
        ((tpairGL hT₀ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ y) = y
    rw [tpairGL_coe]; exact tpair_add_sq hT₀
  · show (tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ z +
      (tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ
        ((tpairGL hT₁ : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ z) = z
    rw [tpairGL_coe]; exact tpair_add_sq hT₁

end Core

end GroupIso.W4PrA
