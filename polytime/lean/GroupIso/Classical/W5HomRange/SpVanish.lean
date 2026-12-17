import GroupIso.Classical.W5HomRange.SpSlot

/-!
# Vanishing on mutually orthogonal hyperbolic planes, odd characteristic

Helpers for the symplectic case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`.

For a hyperbolic plane spanned by `x, w` (`B(x, w) = 1`) of a nondegenerate alternating form,
`plGL` is the involution `-1` on the plane and `1` on its orthogonal complement; it lies in
`Sp(J)` (`plGL_mem`). If `φ : S → T₁ ⊗ T₂ ⊗ T₃` is a `D`-map of basic modules of a symplectic
factor and `p` is odd, the form `triFP (φ s)` vanishes on every triple `x, y, z` in three mutually
orthogonal hyperbolic planes (`sp_plane_vanish`): the involutions `g₁`, `g₂` of the planes of `x`
and `y` negate the functional `λ(s) = triFP (φ s) x y z`, and `(g₁ - 1)(g₂ - 1) = 0` on `S`, so
`4 λ = λ ∘ (g₁ - 1)(g₂ - 1) = 0`. This replaces the odd-order torus of the characteristic-two
argument (`tensor:binary-insertion-support`).
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical
open scoped TensorProduct

/-! ## A functional negated by two commuting-type operators vanishes -/

section Lam

variable {K : Type} [Field K] {M : Type} [AddCommGroup M] [Module K M]

theorem lam_eq_zero (h2 : (2 : K) ≠ 0) (lam : M →ₗ[K] K) (X Y : M →ₗ[K] M)
    (hX : ∀ s, lam (X s) = -lam s) (hY : ∀ s, lam (Y s) = -lam s)
    (hXY : ∀ s, X (Y s) - X s - Y s + s = 0) : lam = 0 := by
  refine LinearMap.ext fun s => ?_
  have h := congrArg lam (hXY s)
  rw [map_add, map_sub, map_sub, hX, hY, hX, map_zero] at h
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have : (4 : K) * lam s = 0 := by linear_combination h
  simpa [h4] using this

end Lam

/-! ## The involution of a hyperbolic plane -/

section Plane

variable {K : Type} [Field K] {n : ℕ}

/-- The projection `v ↦ B(v, w) x - B(v, x) w` onto the plane of `x, w`. -/
noncomputable def plProj (B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K) (x w : Fin n → K) :
    (Fin n → K) →ₗ[K] (Fin n → K) :=
  (B.flip w).smulRight x - (B.flip x).smulRight w

theorem plProj_apply (B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K) (x w v : Fin n → K) :
    plProj B x w v = B v w • x - B v x • w := by
  simp [plProj]

variable {B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K} {x w : Fin n → K}

theorem plProj_idem (hxw : B x w = 1) (hwx : B w x = -1) (hxx : B x x = 0) (hww : B w w = 0) :
    plProj B x w ∘ₗ plProj B x w = plProj B x w := by
  refine LinearMap.ext fun v => ?_
  simp [plProj_apply, map_sub, map_smul, hxw, hwx, hxx, hww]

/-- The involution `1 - 2π` of the plane. -/
noncomputable def plMat (B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K) (x w : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  1 - (2 : K) • LinearMap.toMatrix' (plProj B x w)

theorem plMat_mulVec (v : Fin n → K) :
    plMat B x w *ᵥ v = v - (2 : K) • plProj B x w v := by
  rw [plMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    LinearMap.toMatrix'_mulVec]

theorem plMat_mul_self (hxw : B x w = 1) (hwx : B w x = -1) (hxx : B x x = 0)
    (hww : B w w = 0) : plMat B x w * plMat B x w = 1 := by
  have hP : LinearMap.toMatrix' (plProj B x w) * LinearMap.toMatrix' (plProj B x w) =
      LinearMap.toMatrix' (plProj B x w) := by
    rw [← LinearMap.toMatrix'_comp, plProj_idem hxw hwx hxx hww]
  simp only [plMat, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hP]
  module

/-- The involution as an element of `GL`. -/
noncomputable def plGL (hxw : B x w = 1) (hwx : B w x = -1) (hxx : B x x = 0)
    (hww : B w w = 0) : GL (Fin n) K :=
  ⟨plMat B x w, plMat B x w, plMat_mul_self hxw hwx hxx hww, plMat_mul_self hxw hwx hxx hww⟩

theorem plGL_val (hxw : B x w = 1) (hwx : B w x = -1) (hxx : B x x = 0) (hww : B w w = 0) :
    ((plGL hxw hwx hxx hww : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = plMat B x w := rfl

theorem plGL_inv_val (hxw : B x w = 1) (hwx : B w x = -1) (hxx : B x x = 0) (hww : B w w = 0) :
    (((plGL hxw hwx hxx hww)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = plMat B x w := rfl

/-- The involution is an isometry of an antisymmetric form. -/
theorem plMat_isom (hanti : ∀ a b, B a b = -B b a) (hxw : B x w = 1) (hxx : B x x = 0)
    (hww : B w w = 0) (a b : Fin n → K) :
    B (plMat B x w *ᵥ a) (plMat B x w *ᵥ b) = B a b := by
  have hwx : B w x = -1 := by rw [hanti, hxw]
  have h1 := hanti x b
  have h2 := hanti w b
  simp only [plMat_mulVec, plProj_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hxw, hwx, hxx, hww, h1, h2]
  ring

theorem plProj_comp_eq_zero {y v : Fin n → K} (h1 : B y w = 0) (h2 : B v w = 0) (h3 : B y x = 0)
    (h4 : B v x = 0) : plProj B x w ∘ₗ plProj B y v = 0 := by
  refine LinearMap.ext fun u => ?_
  simp [plProj_apply, h1, h2, h3, h4]

end Plane

/-! ## The symplectic case -/

section Symp

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

theorem bJ_anti {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJt : Jᵀ = -J) (a b : Fin n → K) :
    P6bPrCubA.bJ J a b = -P6bPrCubA.bJ J b a := by
  rw [P6bPrCubA.bJ_apply, P6bPrCubA.bJ_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hJt, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem bJ_self {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (h2 : (2 : K) ≠ 0) (hJt : Jᵀ = -J)
    (a : Fin n → K) : P6bPrCubA.bJ J a a = 0 := by
  have h := bJ_anti hJt a a
  have : (2 : K) * P6bPrCubA.bJ J a a = 0 := by linear_combination h
  simpa [h2] using this

theorem plGL_mem {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJt : Jᵀ = -J) {x w : Fin n → K}
    (hxw : P6bPrCubA.bJ J x w = 1) (hwx : P6bPrCubA.bJ J w x = -1)
    (hxx : P6bPrCubA.bJ J x x = 0) (hww : P6bPrCubA.bJ J w w = 0) :
    plGL hxw hwx hxx hww ∈ spG J := by
  refine P6bPrCubA.mem_formStab_of _ J _ fun a b => ?_
  have := plMat_isom (bJ_anti hJt) hxw hxx hww a b
  simpa [P6bPrCubA.bJ_apply, plGL_val] using this

/-- The matrices of two plane involutions on a basic module multiply as on the natural module:
`(ρ(g₁) - 1)(ρ(g₂) - 1) = 0` when the planes are orthogonal. -/
theorem tw_plMat_sub_mul (r : ℕ) (d : Bool) {n : ℕ} {B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K}
    {x w y v : Fin n → K}
    (hxw : B x w = 1) (hwx : B w x = -1) (hxx : B x x = 0) (hww : B w w = 0)
    (hyv : B y v = 1) (hvy : B v y = -1) (hyy : B y y = 0) (hvv : B v v = 0)
    (h12 : plProj B x w ∘ₗ plProj B y v = 0) (h21 : plProj B y v ∘ₗ plProj B x w = 0) :
    (tw p r d (plGL hxw hwx hxx hww) - 1) * (tw p r d (plGL hyv hvy hyy hvv) - 1) = 0 := by
  have hm : ∀ {P Q : (Fin n → K) →ₗ[K] (Fin n → K)}, P ∘ₗ Q = 0 →
      (1 - (2 : K) • LinearMap.toMatrix' P - 1) * (1 - (2 : K) • LinearMap.toMatrix' Q - 1) = 0 := by
    intro P Q h
    have : LinearMap.toMatrix' P * LinearMap.toMatrix' Q = 0 := by
      rw [← LinearMap.toMatrix'_comp, h]; exact map_zero _
    simp only [sub_sub_cancel_left, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
      Matrix.mul_smul, this, smul_zero, neg_zero]
  set f := iterateFrobenius K p r
  cases d with
  | false =>
    rw [tw_false, tw_false, plGL_val, plGL_val]
    have e : ∀ A : Matrix (Fin n) (Fin n) K, A.map f - 1 = (A - 1).map f := fun A => by
      rw [Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f)]
    rw [e, e, ← Matrix.map_mul, plMat, plMat, hm h12]
    exact Matrix.map_zero _ (map_zero f)
  | true =>
    rw [tw_true, tw_true, ← map_inv, ← map_inv, twistHom_val, twistHom_val, plGL_inv_val,
      plGL_inv_val]
    have e : ∀ A : Matrix (Fin n) (Fin n) K, (A.map f)ᵀ - 1 = ((A - 1).map f)ᵀ := fun A => by
      rw [Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f),
        Matrix.transpose_sub,
        Matrix.transpose_one]
    rw [e, e, ← Matrix.transpose_mul, ← Matrix.map_mul, plMat, plMat, hm h21]
    rw [Matrix.map_zero _ (map_zero f), Matrix.transpose_zero]

/-- **Vanishing on mutually orthogonal hyperbolic planes**, odd characteristic: for a `D`-map
`φ : S → T` of basic modules of a symplectic factor, the form of `φ(s)` vanishes on `x, y, z` in
three mutually orthogonal hyperbolic planes. -/
theorem sp_plane_vanish (hp : p ≠ 2) (k : Fin t) (J : Matrix (Fin (ns k)) (Fin (ns k)) K)
    (hJ : Fm k = .symplectic J) (hJt : Jᵀ = -J) (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (φ : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K))))
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p (k, r₀, d₀) g =
      cubeRep (sRep (Fm := Fm) p (k, r₁, d₁)) (sRep (Fm := Fm) p (k, r₂, d₂))
        (sRep (Fm := Fm) p (k, r₃, d₃)) g ∘ₗ φ)
    (s : Fin (ns k) → K) {x y z w₁ w₂ w₃ : Fin (ns k) → K}
    (hPT : P6bPrCubA.PlaneTriple (P6bPrCubA.bJ J) x y z w₁ w₂ w₃) :
    triFP p J r₁ d₁ r₂ d₂ r₃ d₃ (φ s) x y z = 0 := by
  have h2 := two_ne_zero_of_ne (K := K) hp
  set B := P6bPrCubA.bJ J
  obtain ⟨hxw, hyw, -, h12, h13, h23⟩ := hPT
  have hwx : B w₁ x = -1 := by rw [bJ_anti hJt, hxw]
  have hwy : B w₂ y = -1 := by rw [bJ_anti hJt, hyw]
  have hxx := bJ_self h2 hJt x
  have hww := bJ_self h2 hJt w₁
  have hyy := bJ_self h2 hJt y
  have hvv := bJ_self h2 hJt w₂
  have hsub : ∀ g : GL (Fin (ns k)) K, g ∈ spG J → g ∈ (Fm k).derived := fun g hg => by
    rw [hJ]; exact hg
  set G₁ := plGL hxw hwx hxx hww
  set G₂ := plGL hyw hwy hyy hvv
  have hG₁ : G₁ ∈ spG J := plGL_mem hJt hxw hwx hxx hww
  have hG₂ : G₂ ∈ spG J := plGL_mem hJt hyw hwy hyy hvv
  let g₁ : KProd K ns Fm := Pi.mulSingle k ⟨G₁, hsub _ hG₁⟩
  let g₂ : KProd K ns Fm := Pi.mulSingle k ⟨G₂, hsub _ hG₂⟩
  have hg₁ : ((g₁ k : (Fm k).derived) : GL (Fin (ns k)) K) = G₁ := by simp [g₁]
  have hg₂ : ((g₂ k : (Fm k).derived) : GL (Fin (ns k)) K) = G₂ := by simp [g₂]
  -- membership facts from the plane triple
  have mx : x ∈ ({x, w₁} : Set (Fin (ns k) → K)) := by simp
  have mw₁ : w₁ ∈ ({x, w₁} : Set (Fin (ns k) → K)) := by simp
  have my : y ∈ ({y, w₂} : Set (Fin (ns k) → K)) := by simp
  have mw₂ : w₂ ∈ ({y, w₂} : Set (Fin (ns k) → K)) := by simp
  have mz : z ∈ ({z, w₃} : Set (Fin (ns k) → K)) := by simp
  -- the action of the involutions on `x, y, z`
  have act₁x : plMat B x w₁ *ᵥ x = -x := by
    rw [plMat_mulVec, plProj_apply, hxw, hxx]; module
  have act₁y : plMat B x w₁ *ᵥ y = y := by
    rw [plMat_mulVec, plProj_apply, (h12 _ mw₁ _ my).2, (h12 _ mx _ my).2]; simp
  have act₁z : plMat B x w₁ *ᵥ z = z := by
    rw [plMat_mulVec, plProj_apply, (h13 _ mw₁ _ mz).2, (h13 _ mx _ mz).2]; simp
  have act₂x : plMat B y w₂ *ᵥ x = x := by
    rw [plMat_mulVec, plProj_apply, (h12 _ mx _ mw₂).1, (h12 _ mx _ my).1]; simp
  have act₂y : plMat B y w₂ *ᵥ y = -y := by
    rw [plMat_mulVec, plProj_apply, hyw, hyy]; module
  have act₂z : plMat B y w₂ *ᵥ z = z := by
    rw [plMat_mulVec, plProj_apply, (h23 _ mw₂ _ mz).2, (h23 _ my _ mz).2]; simp
  -- the functional
  set lam : (Fin (ns k) → K) →ₗ[K] K :=
    P6bPrCubA.ev3 (slotLP p J r₁ d₁ x) (slotLP p J r₂ d₂ y) (slotLP p J r₃ d₃ z) ∘ₗ φ
  have hlam : ∀ s', lam s' = triFP p J r₁ d₁ r₂ d₂ r₃ d₃ (φ s') x y z := fun _ => rfl
  have hneg : ∀ v : Fin (ns k) → K, -v = (-1 : K) • v := fun v => by simp
  have hX : ∀ s', lam (sRep (Fm := Fm) p (k, r₀, d₀) g₁ s') = -lam s' := by
    intro s'
    rw [hlam, hlam, ← LinearMap.comp_apply φ, hφ, LinearMap.comp_apply,
      triFP_cube k J r₁ d₁ r₂ d₂ r₃ d₃ g₁ (by rw [hg₁]; exact hG₁), hg₁, plGL_inv_val, act₁x,
      act₁y, act₁z, hneg x]
    have := triFP_smul p J r₁ d₁ r₂ d₂ r₃ d₃ (φ s') (-1) 1 1 x y z
    simp only [one_smul, map_one, one_mul, frob_neg_one] at this
    rw [this]; ring
  have hY : ∀ s', lam (sRep (Fm := Fm) p (k, r₀, d₀) g₂ s') = -lam s' := by
    intro s'
    rw [hlam, hlam, ← LinearMap.comp_apply φ, hφ, LinearMap.comp_apply,
      triFP_cube k J r₁ d₁ r₂ d₂ r₃ d₃ g₂ (by rw [hg₂]; exact hG₂), hg₂, plGL_inv_val, act₂x,
      act₂y, act₂z, hneg y]
    have := triFP_smul p J r₁ d₁ r₂ d₂ r₃ d₃ (φ s') 1 (-1) 1 x y z
    simp only [one_smul, map_one, one_mul, frob_neg_one] at this
    rw [this]; ring
  have hXY : ∀ s', sRep (Fm := Fm) p (k, r₀, d₀) g₁ (sRep (Fm := Fm) p (k, r₀, d₀) g₂ s') -
      sRep (Fm := Fm) p (k, r₀, d₀) g₁ s' - sRep (Fm := Fm) p (k, r₀, d₀) g₂ s' + s' = 0 := by
    intro s'
    have hmat := tw_plMat_sub_mul (p := p) r₀ d₀ hxw hwx hxx hww hyw hwy hyy hvv
      (plProj_comp_eq_zero (h12 _ mw₁ _ my).2 (h12 _ mw₁ _ mw₂).2 (h12 _ mx _ my).2
        (h12 _ mx _ mw₂).2)
      (plProj_comp_eq_zero (h12 _ mx _ mw₂).1 (h12 _ mw₁ _ mw₂).1 (h12 _ mx _ my).1
        (h12 _ mw₁ _ my).1)
    have hv := congrArg (fun M => M *ᵥ s') hmat
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.sub_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hv
    rw [sRep_apply_toLin', sRep_apply_toLin', hg₁, hg₂]
    simp only [Matrix.toLin'_apply]
    rw [← hv]; abel
  have := lam_eq_zero h2 lam _ _ hX hY hXY
  rw [← hlam s, this, LinearMap.zero_apply]

end Symp

end GroupIso.W5HomRange
