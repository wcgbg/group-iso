import GroupIso.Classical.W5HomRange.SpVanish
import GroupIso.Classical.W5HomRange.SpPT

/-!
# Maps from a basic module into a cubic module of one symplectic factor

The symplectic case of `GroupIso.Classical.odd_same_factor_hom_range` (`tensor:insertion-support`),
namespace `GroupIso.W5HomRange`: `same_factor_hom_range_symplectic`.

Let `D_k = Sp(J)`, `p` odd, and `φ : S → T₁ ⊗ T₂ ⊗ T₃` a `D`-map, all four modules natural, dual
or twisted modules of the factor `k`. For `u = φ(s)`, the form `triFP u` (the tensor evaluated on
the slot functionals of three vectors) is additive and vanishes on triples in three mutually
orthogonal hyperbolic planes (`sp_plane_vanish`, from the plane involutions). In a hyperbolic
basis its values are therefore three pairing terms (`pt_coord_any`); these are the coordinates of
`u` in the slot bases. The hyperbolic scalings (`u` stays in the image of `φ`) force equal twists
at the two positions of every nonzero pairing term, so the pairing tensors are invariant
(`pairTP_mem`) and `u` is a sum of three insertions of invariant pairings.

This is the characteristic-two coordinate argument of `tensor:binary-insertion-support` (Lean
`P6bPrCubA.same_symplectic_coord`), with the odd-order torus replaced by the plane involutions; it
replaces the paper's currying argument (`tensor:insertion-support`) and uses no citation.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical
open scoped TensorProduct

section TwistCore

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {m : ℕ}
  {B : V →ₗ[K] V →ₗ[K] K} {e : Fin m × Bool → V}

/-- **The eligible-twist computation** (`tensor:binary-insertion-support`), any characteristic: a nonzero
pairing coefficient multiplied by `c` under a scaling of its plane, while unchanged in another
plane, forces `c = 1`. -/
theorem twist_core_any (hgram : ∀ p q, B (e p) (e q) = hypGram p q) {G H : V → V → V → K}
    (hG : P6bPrCubA.PTForm B G) (hH : P6bPrCubA.PTForm B H) (c : K) {a : Fin m × Bool}
    {j l : Fin m} (haj : a.1 ≠ j) (hla : l ≠ a.1) (hlj : l ≠ j)
    (hj : H (e a) (e (j, false)) (e (j, true)) = c * G (e a) (e (j, false)) (e (j, true)))
    (hl : H (e a) (e (l, false)) (e (l, true)) = G (e a) (e (l, false)) (e (l, true)))
    (hne : G (e a) (e (j, false)) (e (j, true)) ≠ 0) : c = 1 := by
  have h1 := ptA_rel hgram hH (p := a) (q := (j, false)) (l := l) haj (Ne.symm hla)
    (Ne.symm hlj)
  have h2 := ptA_rel hgram hG (p := a) (q := (j, false)) (l := l) haj (Ne.symm hla)
    (Ne.symm hlj)
  simp only [hypPt, hypSn, Bool.not_false, Bool.false_eq_true, ↓reduceIte, one_mul] at h1 h2
  rw [hj, hl, ← h2] at h1
  have : (c - 1) * G (e a) (e (j, false)) (e (j, true)) = 0 := by
    rw [sub_mul, h1, one_mul, sub_self]
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)

end TwistCore

section Symp

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

theorem triFP_ptForm {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (hpt : ∀ x y z w₁ w₂ w₃, P6bPrCubA.PlaneTriple (P6bPrCubA.bJ J) x y z w₁ w₂ w₃ →
      triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u x y z = 0) :
    P6bPrCubA.PTForm (P6bPrCubA.bJ J) (triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u) :=
  ⟨triFP_add₁ p J r₁ d₁ r₂ d₂ r₃ d₃ u, triFP_add₂ p J r₁ d₁ r₂ d₂ r₃ d₃ u,
    triFP_add₃ p J r₁ d₁ r₂ d₂ r₃ d₃ u, hpt⟩

/-- **Maps from a basic module into a cubic module of one symplectic factor** (the symplectic
case of `tensor:insertion-support`). In odd characteristic, if the factor `k` is `Sp(J)` with at least
eight dimensions, every `D`-map `φ : V_{d₀}^{[r₀]} → T₁ ⊗ T₂ ⊗ T₃` from a basic module of the
factor `k` into a cubic module of three basic modules of the factor `k` has image in `J(T)`. -/
theorem same_factor_hom_range_symplectic (hp : p ≠ 2) (k : Fin t) (hn : 8 ≤ ns k)
    (J : Matrix (Fin (ns k)) (Fin (ns k)) K) (hJ : Fm k = .symplectic J)
    (hV : (ClForm.symplectic J : ClForm K (ns k)).Valid) (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (φ : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K))))
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p (k, r₀, d₀) g =
      cubeRep (sRep (Fm := Fm) p (k, r₁, d₁)) (sRep (Fm := Fm) p (k, r₂, d₂))
        (sRep (Fm := Fm) p (k, r₃, d₃)) g ∘ₗ φ) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p (k, r₁, d₁))
      (sRep (Fm := Fm) p (k, r₂, d₂)) (sRep (Fm := Fm) p (k, r₃, d₃)) := by
  rintro u ⟨s₀, rfl⟩
  obtain ⟨hJt, hJd, hJu⟩ := hV
  obtain ⟨m, bs, hm2, hgramM⟩ := exists_hyp_basis J hJt hJd hJu
  have hm : 4 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hgram : ∀ p q, P6bPrCubA.bJ J (bs p) (bs q) = hypGram p q := fun p q => by
    rw [P6bPrCubA.bJ_apply]; exact hgramM p q
  have hPT : ∀ s, P6bPrCubA.PTForm (P6bPrCubA.bJ J) (triFP p J r₁ d₁ r₂ d₂ r₃ d₃ (φ s)) :=
    fun s => triFP_ptForm J r₁ d₁ r₂ d₂ r₃ d₃ (φ s) fun _ _ _ _ _ _ h =>
      sp_plane_vanish hp k J hJ hJt r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ φ hφ s h
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, hℓ⟩ := pt_coord_any hm hgram (hPT s₀)
  -- the hyperbolic scalings
  have hsub : ∀ g : GL (Fin (ns k)) K, g ∈ spG J → g ∈ (Fm k).derived := fun g hg => by
    rw [hJ]; exact hg
  let xd : Fin m → (s : K) → s ≠ 0 → KProd K ns Fm := fun j s hs =>
    Pi.mulSingle k ⟨P6bPrCubA.sclGL bs j hs, hsub _ (sclGL_mem_sp J bs hgramM j hs)⟩
  have hxd : ∀ (j : Fin m) (s : K) (hs : s ≠ 0),
      ((xd j s hs) k : GL (Fin (ns k)) K) = P6bPrCubA.sclGL bs j hs := by
    intro j s hs; simp [xd]
  set ρ₁ := sRep (Fm := Fm) p (k, r₁, d₁)
  set ρ₂ := sRep (Fm := Fm) p (k, r₂, d₂)
  set ρ₃ := sRep (Fm := Fm) p (k, r₃, d₃)
  set u := φ s₀
  have hPTu : P6bPrCubA.PTForm (P6bPrCubA.bJ J) (triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u) := hPT s₀
  have hmove : ∀ g, ∃ s, cubeRep ρ₁ ρ₂ ρ₃ g u = φ s := fun g =>
    ⟨sRep (Fm := Fm) p (k, r₀, d₀) g s₀, by
      rw [← LinearMap.comp_apply φ, hφ, LinearMap.comp_apply]⟩
  have hPT' : ∀ g, P6bPrCubA.PTForm (P6bPrCubA.bJ J)
      (triFP p J r₁ d₁ r₂ d₂ r₃ d₃ (cubeRep ρ₁ ρ₂ ρ₃ g u)) := fun g => by
    obtain ⟨s, hs⟩ := hmove g
    rw [hs]; exact hPT s
  have hscale : ∀ (j : Fin m) (s : K) (hs : s ≠ 0) (a b c : Fin m × Bool),
      triFP p J r₁ d₁ r₂ d₂ r₃ d₃ (cubeRep ρ₁ ρ₂ ρ₃ (xd j s hs) u) (bs a) (bs b) (bs c) =
        iterateFrobenius K p r₁ (P6bPrCubA.scl j s⁻¹ a) *
          (iterateFrobenius K p r₂ (P6bPrCubA.scl j s⁻¹ b) *
          (iterateFrobenius K p r₃ (P6bPrCubA.scl j s⁻¹ c) *
            triFP p J r₁ d₁ r₂ d₂ r₃ d₃ u (bs a) (bs b) (bs c))) := by
    intro j s hs a b c
    have hmem : ((xd j s hs) k : GL (Fin (ns k)) K) ∈ spG J := by
      rw [hxd]; exact sclGL_mem_sp J bs hgramM j hs
    rw [triFP_cube k J r₁ d₁ r₂ d₂ r₃ d₃ (xd j s hs) hmem u, hxd,
      P6bPrCubA.sclGL_inv_mulVec, P6bPrCubA.sclGL_inv_mulVec, P6bPrCubA.sclGL_inv_mulVec,
      P6bPrCubA.sclMap_basis, P6bPrCubA.sclMap_basis, P6bPrCubA.sclMap_basis, triFP_smul]
  have hinv : ∀ (r : ℕ) (s : K), iterateFrobenius K p r s⁻¹ = (iterateFrobenius K p r s)⁻¹ :=
    fun r s => map_inv₀ _ s
  have hne0 : ∀ (r : ℕ) {s : K}, s ≠ 0 → iterateFrobenius K p r s ≠ 0 := fun r s hs =>
    (map_ne_zero _).2 hs
  -- the eligible twists
  have tw₁ : ∀ a, ℓ₁ a ≠ 0 → ∀ s : K, iterateFrobenius K p r₂ s = iterateFrobenius K p r₃ s := by
    intro a ha s
    by_cases hs : s = 0
    · simp [hs]
    obtain ⟨j, hj, -⟩ := hyp_third_plane hm3 a.1 a.1
    obtain ⟨l, hla, hlj⟩ := hyp_third_plane hm3 a.1 j
    have hc := twist_core_any hgram hPTu (hPT' (xd j s hs))
      (iterateFrobenius K p r₂ s⁻¹ * iterateFrobenius K p r₃ s) (a := a) (j := j) (l := l)
      (Ne.symm hj) hla hlj (by rw [hscale]; simp [P6bPrCubA.scl, Ne.symm hj]; ring)
      (by rw [hscale]; simp [P6bPrCubA.scl, hlj, Ne.symm hj])
      (by rw [hℓ]; simpa [hypGram, Ne.symm hj] using ha)
    rw [hinv] at hc
    exact ((inv_mul_eq_one₀ (hne0 r₂ hs)).1 hc)
  have tw₂ : ∀ b, ℓ₂ b ≠ 0 → ∀ s : K, iterateFrobenius K p r₁ s = iterateFrobenius K p r₃ s := by
    intro b hb s
    by_cases hs : s = 0
    · simp [hs]
    obtain ⟨j, hj, -⟩ := hyp_third_plane hm3 b.1 b.1
    obtain ⟨l, hla, hlj⟩ := hyp_third_plane hm3 b.1 j
    have hc := twist_core_any hgram hPTu.rot.rot (hPT' (xd j s hs)).rot.rot
      (iterateFrobenius K p r₁ s * iterateFrobenius K p r₃ s⁻¹) (a := b) (j := j) (l := l)
      (Ne.symm hj) hla hlj
      (by simp only [P6bPrCubA.frot]; rw [hscale]; simp [P6bPrCubA.scl, Ne.symm hj]; ring)
      (by simp only [P6bPrCubA.frot]; rw [hscale]; simp [P6bPrCubA.scl, hlj, Ne.symm hj])
      (by simp only [P6bPrCubA.frot]; rw [hℓ]; simpa [hypGram, hj, Ne.symm hj] using hb)
    rw [hinv] at hc
    exact ((mul_inv_eq_one₀ (hne0 r₃ hs)).1 hc)
  have tw₃ : ∀ c, ℓ₃ c ≠ 0 → ∀ s : K, iterateFrobenius K p r₁ s = iterateFrobenius K p r₂ s := by
    intro c hc0 s
    by_cases hs : s = 0
    · simp [hs]
    obtain ⟨j, hj, -⟩ := hyp_third_plane hm3 c.1 c.1
    obtain ⟨l, hla, hlj⟩ := hyp_third_plane hm3 c.1 j
    have hc := twist_core_any hgram hPTu.rot (hPT' (xd j s hs)).rot
      (iterateFrobenius K p r₁ s⁻¹ * iterateFrobenius K p r₂ s) (a := c) (j := j) (l := l)
      (Ne.symm hj) hla hlj
      (by simp only [P6bPrCubA.frot]; rw [hscale]; simp [P6bPrCubA.scl, Ne.symm hj]; ring)
      (by simp only [P6bPrCubA.frot]; rw [hscale]; simp [P6bPrCubA.scl, hlj, Ne.symm hj])
      (by simp only [P6bPrCubA.frot]; rw [hℓ]; simpa [hypGram, hj, Ne.symm hj] using hc0)
    rw [hinv] at hc
    exact ((inv_mul_eq_one₀ (hne0 r₁ hs)).1 hc)
  -- assembly
  set β₁ := slotBasisP p J hJu hm2 r₁ d₁ bs
  set β₂ := slotBasisP p J hJu hm2 r₂ d₂ bs
  set β₃ := slotBasisP p J hJu hm2 r₃ d₃ bs
  have hu_eq : u =
      (∑ a, ℓ₁ a • β₁ a) ⊗ₜ P6bPrCubA.pairT β₂ β₃ hypGram +
        kappa₂ (P6bPrCubA.pairT β₁ β₃ hypGram ⊗ₜ (∑ b, ℓ₂ b • β₂ b)) +
        kappa₃ (P6bPrCubA.pairT β₁ β₂ hypGram ⊗ₜ (∑ c, ℓ₃ c • β₃ c)) := by
    rw [← sub_eq_zero]
    apply P6bPrCubA.sep_coord3 β₁ β₂ β₃
    intro a b c
    rw [map_sub, sub_eq_zero, map_add, map_add, P6bPrCubA.ev3_tmul_ev2, P6bPrCubA.ev3_kappa₂,
      P6bPrCubA.ev3_kappa₃, P6bPrCubA.coord_sum, P6bPrCubA.coord_sum, P6bPrCubA.coord_sum,
      P6bPrCubA.ev2_coord_pairT, P6bPrCubA.ev2_coord_pairT, P6bPrCubA.ev2_coord_pairT,
      ev3_slotBasisP, hℓ]
    ring
  rw [hu_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · by_cases h : ∃ a, ℓ₁ a ≠ 0
    · obtain ⟨a, ha⟩ := h
      have hmem : P6bPrCubA.pairT β₂ β₃ hypGram ∈ pB₁ ρ₂ ρ₃ :=
        (Representation.mem_invariants _ _).2 fun x =>
          pairTP_mem k J hJ hJu hm2 bs hgram r₂ d₂ r₃ d₃ (tw₁ a ha) x
      refine ⟨((∑ a, ℓ₁ a • β₁ a) ⊗ₜ ⟨_, hmem⟩, 0, 0), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.lTensor_tmul,
        Submodule.subtype_apply, LinearMap.map_zero, add_zero]
    · push Not at h
      have h0 : (∑ a, ℓ₁ a • β₁ a) = 0 := by simp [h]
      rw [h0, TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
  · by_cases h : ∃ b, ℓ₂ b ≠ 0
    · obtain ⟨b, hb⟩ := h
      have hmem : P6bPrCubA.pairT β₁ β₃ hypGram ∈ pB₂ ρ₁ ρ₃ :=
        (Representation.mem_invariants _ _).2 fun x =>
          pairTP_mem k J hJ hJu hm2 bs hgram r₁ d₁ r₃ d₃ (tw₂ b hb) x
      refine ⟨(0, ⟨_, hmem⟩ ⊗ₜ (∑ b, ℓ₂ b • β₂ b), 0), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.map_zero, zero_add, add_zero]
    · push Not at h
      have h0 : (∑ b, ℓ₂ b • β₂ b) = 0 := by simp [h]
      rw [h0, TensorProduct.tmul_zero, LinearMap.map_zero]
      exact Submodule.zero_mem _
  · by_cases h : ∃ c, ℓ₃ c ≠ 0
    · obtain ⟨c, hc⟩ := h
      have hmem : P6bPrCubA.pairT β₁ β₂ hypGram ∈ pB₃ ρ₁ ρ₂ :=
        (Representation.mem_invariants _ _).2 fun x =>
          pairTP_mem k J hJ hJu hm2 bs hgram r₁ d₁ r₂ d₂ (tw₃ c hc) x
      refine ⟨(0, 0, ⟨_, hmem⟩ ⊗ₜ (∑ c, ℓ₃ c • β₃ c)), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.map_zero, zero_add]
    · push Not at h
      have h0 : (∑ c, ℓ₃ c • β₃ c) = 0 := by simp [h]
      rw [h0, TensorProduct.tmul_zero, LinearMap.map_zero]
      exact Submodule.zero_mem _

end Symp

end GroupIso.W5HomRange
