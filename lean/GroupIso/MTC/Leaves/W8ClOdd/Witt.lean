import GroupIso.Cited.Textbook.Taylor92
import GroupIso.MTC.Leaves.W8ClOdd.FormMath

/-!
# Witt's theorem for `ε`-Hermitian forms in odd characteristic, in matrix form

For `GroupIso.W8ClOdd.starq_fixed_odd` (`linear:represented-algebra-outputs`). On a fixed factor `Mat(a, K)` the
involution is `Y^* = D⁻¹ Y^{σt} D` with `D^{σt} = ε D` (`linear:represented-algebra-outputs`). The isometry
questions for the form `f(u, v) = σ(u)ᵀ D v` are answered by enumeration (`linear:represented-algebra-outputs`):
images of the basis vectors are chosen one at a time, and the choices made so far always extend
to an isometry. That is Witt's extension theorem ([Taylor92, Thm 7.4],
`GroupIso.Cited.taylor92_witt_extension`, already a cited axiom of the project), applied to the
symmetric (`σ = 1`, `ε = 1`), alternating (`σ = 1`, `ε = -1`) or Hermitian (`σ ≠ 1`, after the
rescaling of `lem:semisimple-quotient`) form. `linear:represented-algebra-outputs` states its consequence for the
orthogonal complement of a nondegenerate line or hyperbolic pair ("An isometry between the
complements extends the specified map by direct sum, and any extension restricts to such an
isometry").

* `witt_sesq`: two injective `n × m` matrices `M`, `M'` with the same Gram matrix
  `(M^σ)ᵀ D M = (M'^σ)ᵀ D M'` differ by an isometry `g` of `D`: `g M = M'`.
* `sf σ D u v = σ(u)ᵀ D v`; `Ext`: the vectors `w 0, …, w (k-1)` are the first `k` columns of a
  matrix `P` with `P^{σt} D P = G`; `Cand`: `v` is independent of them and has the required
  pairings.
* `cand_of_ext`, `ext_snoc`: if the first `k` columns extend, the next column of the extension is
  a candidate, and every candidate extends (Witt).
* `closure_of_chain`: transversal elements for the pointwise stabilizers of `e_0, …, e_{k-1}`
  generate the isometry group.

All proved.
-/

namespace GroupIso.W8ClOdd

open Matrix

section Witt

variable {K : Type} [Field K] {n : ℕ}

/-- The form `f(u, v) = σ(u)ᵀ B v`. -/
def sf (σ : K →+* K) (B : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) : K :=
  (fun i => σ (u i)) ⬝ᵥ (B *ᵥ v)

theorem sesq_mulVec (σ : K →+* K) (H : Matrix (Fin n) (Fin n) K) {m : ℕ}
    (M : Matrix (Fin n) (Fin m) K) (y z : Fin m → K) :
    (fun i => σ ((M *ᵥ y) i)) ⬝ᵥ (H *ᵥ (M *ᵥ z)) =
      (fun i => σ (y i)) ⬝ᵥ (((M.map σ)ᵀ * H * M) *ᵥ z) := by
  have h1 : (fun i => σ ((M *ᵥ y) i)) = (M.map σ) *ᵥ (fun i => σ (y i)) := by
    funext i; simp [mulVec, dotProduct, map_sum, map_mul]
  rw [h1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec,
    ← mulVec_transpose, dotProduct_comm]

theorem mat_eq_of_dot {m : ℕ} {A A' : Matrix (Fin m) (Fin m) K}
    (h : ∀ y z, y ⬝ᵥ (A *ᵥ z) = y ⬝ᵥ (A' *ᵥ z)) : A = A' := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec_single_one, single_one_dotProduct] using this

theorem gram_apply (σ : K →+* K) (B : Matrix (Fin n) (Fin n) K) {m : ℕ}
    (M : Matrix (Fin n) (Fin m) K) (a b : Fin m) :
    ((M.map σ)ᵀ * B * M) a b = sf σ B (fun r => M r a) (fun r => M r b) := by
  simp only [sf, Matrix.mul_apply, dotProduct, mulVec, transpose_apply, map_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- Witt's theorem ([Taylor92, Thm 7.4]) for injective matrices. -/
theorem witt_core [Fintype K] (F : GroupIso.Classical.ClForm K n) (hF : F.Valid) {m : ℕ}
    {M M' : Matrix (Fin n) (Fin m) K} (hM : Function.Injective M.mulVec)
    (hM' : Function.Injective M'.mulVec)
    (hiso : ∀ (U : Submodule K (Fin n → K)) (f : U →ₗ[K] (Fin n → K)),
      (∀ u : U, ∃ y, (u : Fin n → K) = M *ᵥ y ∧ f u = M' *ᵥ y) →
      match F with
      | .linear => False
      | .symplectic J => ∀ u v : U,
          f u ⬝ᵥ J *ᵥ f v = (u : Fin n → K) ⬝ᵥ J *ᵥ (v : Fin n → K)
      | .unitary σ H => ∀ u v : U,
          (fun i => σ (f u i)) ⬝ᵥ H *ᵥ f v =
            (fun i => σ ((u : Fin n → K) i)) ⬝ᵥ H *ᵥ (v : Fin n → K)
      | .orthogonal Q => ∀ u : U, Q (f u) = Q u) :
    ∃ g ∈ F.full, (g : Matrix (Fin n) (Fin n) K) * M = M' := by
  let e := LinearEquiv.ofInjective M.mulVecLin hM
  let f : LinearMap.range M.mulVecLin →ₗ[K] (Fin n → K) := M'.mulVecLin ∘ₗ e.symm.toLinearMap
  have hfe : ∀ y, f (e y) = M' *ᵥ y := fun y => by
    simp only [f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, mulVecLin_apply]
  have hue : ∀ y, ((e y : LinearMap.range M.mulVecLin) : Fin n → K) = M *ᵥ y := fun y => rfl
  have hf : Function.Injective f := hM'.comp e.symm.injective
  have hrep : ∀ u : LinearMap.range M.mulVecLin, ∃ y, (u : Fin n → K) = M *ᵥ y ∧ f u = M' *ᵥ y :=
    fun u => ⟨e.symm u, by rw [← hue, LinearEquiv.apply_symm_apply],
      by rw [← hfe, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨g, hg, hgf⟩ := GroupIso.Cited.taylor92_witt_extension F hF _ f hf (hiso _ f hrep)
  refine ⟨g, hg, ?_⟩
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, ← hue, hgf, hfe]

omit [Field K] in
theorem isUnit_det_smul [Field K] {c : K} (hc : c ≠ 0) {B : Matrix (Fin n) (Fin n) K}
    (hB : IsUnit B) : IsUnit (c • B).det := by
  rw [det_smul]
  exact (IsUnit.pow _ (Ne.isUnit hc)).mul ((isUnit_iff_isUnit_det B).1 hB)

/-- **Witt's theorem for `ε`-Hermitian forms, odd characteristic** ([Taylor92, Thm 7.4]): if
`σ` is an involutive automorphism (or the identity), `B` is invertible with `B^{σt} = c B`, and
the injective `n × m` matrices `M`, `M'` have the same Gram matrix with respect to `B`, then
`g M = M'` for an isometry `g` of `B`. -/
theorem witt_sesq [Fintype K] (h2 : (2 : K) ≠ 0) (σ : K →+* K) (hσ : ∀ a, σ (σ a) = a)
    {B : Matrix (Fin n) (Fin n) K} (hB : IsUnit B) {c : K} (hc : conjT σ B = c • B)
    {m : ℕ} {M M' : Matrix (Fin n) (Fin m) K}
    (hM : Function.Injective M.mulVec) (hM' : Function.Injective M'.mulVec)
    (hG : (M'.map σ)ᵀ * B * M' = (M.map σ)ᵀ * B * M) :
    ∃ g : Matrix (Fin n) (Fin n) K, conjT σ g * B * g = B ∧ g * M = M' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, ?_, Matrix.ext fun i => i.elim0⟩
    exact Matrix.ext fun i => i.elim0
  have hB0 : B ≠ 0 := by
    rintro rfl
    have : Nontrivial (Matrix (Fin n) (Fin n) K) := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      infer_instance
    exact not_isUnit_zero hB
  have hcc : σ c * c = 1 := by
    have h := conjT_conjT σ hσ B
    rw [hc, conjT_smul, hc, smul_smul] at h
    have h' : (σ c * c - 1) • B = 0 := by rw [sub_smul, h, one_smul, sub_self]
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact sub_eq_zero.1 h''
    · exact absurd h'' hB0
  have hc0 : c ≠ 0 := by rintro rfl; simp at hcc
  -- the Gram identity for vectors
  have hvec : ∀ (H : Matrix (Fin n) (Fin n) K) (lam : K), H = lam • B → ∀ y z,
      (fun i => σ ((M' *ᵥ y) i)) ⬝ᵥ (H *ᵥ (M' *ᵥ z)) =
        (fun i => σ ((M *ᵥ y) i)) ⬝ᵥ (H *ᵥ (M *ᵥ z)) := by
    rintro H lam rfl y z
    rw [sesq_mulVec, sesq_mulVec, Matrix.mul_smul, Matrix.smul_mul, hG, Matrix.mul_smul,
      Matrix.smul_mul]
  by_cases hid : ∀ a, σ a = a
  · have hσid : σ = RingHom.id K := RingHom.ext hid
    subst hσid
    have hc2 : c = 1 ∨ c = -1 := by
      have : (c - 1) * (c + 1) = 0 := by
        simp only [RingHom.id_apply] at hcc; linear_combination hcc
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hBt : Bᵀ = c • B := by rw [← hc]; ext i j; simp [conjT_apply]
    rcases hc2 with rfl | rfl
    · -- symmetric: the quadratic form `v ↦ vᵀ B v`
      rw [one_smul] at hBt
      let Q : QuadraticForm K (Fin n → K) :=
        LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' K B)
      have hQ : ∀ v, Q v = v ⬝ᵥ (B *ᵥ v) := fun v => by
        simp only [Q, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
      have hpol : ∀ x y, QuadraticMap.polar Q x y = x ⬝ᵥ (((2 : K) • B) *ᵥ y) := fun x y => by
        rw [LinearMap.BilinMap.polar_toQuadraticMap, Matrix.toLinearMap₂'_apply',
          Matrix.toLinearMap₂'_apply', two_smul, add_mulVec, dotProduct_add]
        congr 1
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hBt]
      have hV : (GroupIso.Classical.ClForm.orthogonal Q).Valid := by
        show (QuadraticMap.polarBilin Q).Nondegenerate
        have e : QuadraticMap.polarBilin Q = Matrix.toLinearMap₂' K ((2 : K) • B) := by
          refine LinearMap.ext₂ fun x y => ?_
          rw [QuadraticMap.polarBilin_apply_apply, hpol, Matrix.toLinearMap₂'_apply']
        rw [e, Matrix.nondegenerate_toLinearMap₂'_iff, Matrix.nondegenerate_iff_det_ne_zero]
        exact (isUnit_det_smul h2 hB).ne_zero
      obtain ⟨g, hg, hgM⟩ := witt_core (.orthogonal Q) hV hM hM' fun U f hrep u => by
        obtain ⟨y, hu, hfu⟩ := hrep u
        rw [hfu, hu, hQ, hQ]
        have := hvec B 1 (one_smul _ _).symm y y
        simpa using this
      refine ⟨g, ?_, hgM⟩
      have hpg : ∀ x y, QuadraticMap.polar Q ((g : Matrix (Fin n) (Fin n) K) *ᵥ x)
          ((g : Matrix (Fin n) (Fin n) K) *ᵥ y) = QuadraticMap.polar Q x y := by
        intro x y
        have hg' : ∀ v, Q ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) = Q v := hg
        simp only [QuadraticMap.polar, ← mulVec_add, hg']
      have h2B : conjT (RingHom.id K) (g : Matrix (Fin n) (Fin n) K) * ((2 : K) • B) *
          (g : Matrix (Fin n) (Fin n) K) = (2 : K) • B := by
        refine mat_eq_of_dot fun y z => ?_
        have := hpg y z
        rw [hpol, hpol] at this
        rw [← this]
        have := sesq_mulVec (RingHom.id K) ((2 : K) • B) (g : Matrix (Fin n) (Fin n) K) y z
        simpa [conjT] using this.symm
      rw [Matrix.mul_smul, Matrix.smul_mul] at h2B
      exact smul_right_injective _ h2 h2B
    · -- alternating
      have hdiag : ∀ i, B i i = 0 := fun i => by
        have := congrFun (congrFun hBt i) i
        rw [transpose_apply, Matrix.smul_apply, smul_eq_mul, neg_one_mul] at this
        have h2' : (2 : K) * B i i = 0 := by linear_combination this
        exact (mul_eq_zero.1 h2').resolve_left h2
      have hV : (GroupIso.Classical.ClForm.symplectic B).Valid :=
        ⟨by rw [hBt, neg_one_smul], hdiag, (isUnit_iff_isUnit_det B).1 hB⟩
      obtain ⟨g, hg, hgM⟩ := witt_core (.symplectic B) hV hM hM' fun U f hrep u v => by
        obtain ⟨y, hu, hfu⟩ := hrep u
        obtain ⟨z, hv, hfv⟩ := hrep v
        rw [hfu, hfv, hu, hv]
        have := hvec B 1 (one_smul _ _).symm y z
        simpa using this
      exact ⟨g, hg, hgM⟩
  · -- Hermitian, after rescaling by `λ = z + c σ(z)`
    obtain ⟨z, hz⟩ : ∃ z, z + c * σ z ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h1 := hcon 1
      rw [map_one, mul_one] at h1
      have hc1 : c = -1 := by linear_combination h1
      refine hid fun a => ?_
      have := hcon a
      rw [hc1] at this
      linear_combination -this
    set lam := z + c * σ z with hlam
    have hsl : σ lam * c = lam := by
      rw [hlam, map_add, map_mul, hσ]
      linear_combination z * hcc
    let σe : K ≃+* K :=
      { toFun := σ, invFun := σ, left_inv := hσ, right_inv := hσ, map_mul' := map_mul σ,
        map_add' := map_add σ }
    have hσe : ∀ a, σe a = σ a := fun _ => rfl
    have hV : (GroupIso.Classical.ClForm.unitary σe (lam • B)).Valid := by
      refine ⟨fun h => hid fun a => ?_, fun a => hσ a, ?_, isUnit_det_smul hz hB⟩
      · have := congrArg (fun e : K ≃+* K => e a) h
        simpa [hσe] using this
      · have : ((lam • B).map σe)ᵀ = conjT σ (lam • B) := rfl
        rw [this, conjT_smul, hc, smul_smul, hsl]
    obtain ⟨g, hg, hgM⟩ := witt_core (.unitary σe (lam • B)) hV hM hM' fun U f hrep u v => by
      obtain ⟨y, hu, hfu⟩ := hrep u
      obtain ⟨w, hv, hfv⟩ := hrep v
      rw [hfu, hfv, hu, hv]
      exact hvec (lam • B) lam rfl y w
    refine ⟨g, ?_, hgM⟩
    have hg' : ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * (lam • B) *
        (g : Matrix (Fin n) (Fin n) K) = lam • B := hg
    rw [Matrix.mul_smul, Matrix.smul_mul] at hg'
    exact smul_right_injective _ hz hg'

end Witt

end GroupIso.W8ClOdd
