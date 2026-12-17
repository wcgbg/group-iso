import GroupIso.ThreeTensor.Alg3.W15Ax.OProj

/-!
# Contractions and insertions of the orthogonal cube

For the cube `V^{⊗3}` of the standard orthogonal coordinates (`OLet.lean`), `B` symmetric:

* the contractions `c₁₂, c₁₃, c₂₃ : V^{⊗3} → V` with `B` in two positions and their values on
  basis tensors; they commute with the isometries and with the Lie algebra (`c12_kr`, `c12_dv`, …);
* the insertions `ins₁₂, ins₁₃, ins₂₃ : V → V^{⊗3}` of the invariant tensor
  `ω = Σ_x (gs x)⁻¹ e_x ⊗ e_{x'}` (the inverse of `B`), equivariant for the isometries and the Lie
  algebra (`ins12_kr`, `ins12_dv`, …);
* the relations between the contractions, the insertions and the position idempotents for a
  symmetric form (`c13_Es`, `c12_Ea`, `c12_E1`, `Es_ins13`, `E1_ins12`, …).

These are the contraction and insertion maps of the position summands of `cubic:detection`
for the orthogonal groups ("a self-dual natural module", `cubic:highest-weight-setup`). All proved.
-/

namespace GroupIso.W15Ax

open Matrix GroupIso.W14Ax

variable {K : Type*} [Field K] {m k : ℕ} (d : Fin k → K)

/-! ## The form -/

/-- The symmetric form `B(f, h) = Σ_y gs y f(y) h(y')`. -/
def om (f h : OL m k → K) : K := ∑ y, gs d y * (f y * h (ptO y))

theorem Go_mulVec (h : OL m k → K) (y : OL m k) :
    ((Go d : Matrix (OL m k) (OL m k) K) *ᵥ h) y = gs d y * h (ptO y) := by
  simp only [Matrix.mulVec, dotProduct, Go_apply, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

theorem om_eq (f h : OL m k → K) : om d f h = f ⬝ᵥ ((Go d : Matrix (OL m k) (OL m k) K) *ᵥ h) := by
  simp only [om, dotProduct, Go_mulVec]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The partner involution. -/
def ptOEquiv : OL m k ≃ OL m k := ⟨ptO, ptO, ptO_ptO, ptO_ptO⟩

theorem om_symm (f h : OL m k → K) : om d h f = om d f h := by
  unfold om
  rw [← Equiv.sum_comp (ptOEquiv (m := m) (k := k)) _]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [ptOEquiv, Equiv.coe_fn_mk, ptO_ptO, gs_ptO]
  ring

variable {d}

theorem om_kr {g : Matrix (OL m k) (OL m k) K} (hg : IsO d g) (f h : OL m k → K) :
    om d (g *ᵥ f) (g *ᵥ h) = om d f h := by
  rw [om_eq, om_eq, dot_mulVec_mulVec_gen, hg]
where
  dot_mulVec_mulVec_gen (g J : Matrix (OL m k) (OL m k) K) (f h : OL m k → K) :
      (g *ᵥ f) ⬝ᵥ (J *ᵥ (g *ᵥ h)) = f ⬝ᵥ ((gᵀ * J * g) *ᵥ h) := by
    rw [Matrix.dotProduct_mulVec (g *ᵥ f) J, Matrix.dotProduct_mulVec _ g h,
      Matrix.dotProduct_mulVec f _ h, ← Matrix.vecMul_transpose g f, Matrix.vecMul_vecMul,
      Matrix.vecMul_vecMul, Matrix.mul_assoc]

theorem om_dv {X : Matrix (OL m k) (OL m k) K} (hX : IsLieO d X) (f h : OL m k → K) :
    om d (X *ᵥ f) h + om d f (X *ᵥ h) = 0 := by
  rw [om_eq, om_eq, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (X *ᵥ f),
    ← Matrix.vecMul_transpose X f, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
    ← dotProduct_add, ← Matrix.add_mulVec, hX, Matrix.zero_mulVec, dotProduct_zero]

variable (d)

/-! ## Contractions -/

/-- Contraction of positions `1, 2`. -/
def c12 : (I3 (OL m k) → K) →ₗ[K] (OL m k → K) where
  toFun f z := ∑ x, gs d x * f (x, ptO x, z)
  map_add' f g := by funext z; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Contraction of positions `1, 3`. -/
def c13 : (I3 (OL m k) → K) →ₗ[K] (OL m k → K) where
  toFun f y := ∑ x, gs d x * f (x, y, ptO x)
  map_add' f g := by funext z; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Contraction of positions `2, 3`. -/
def c23 : (I3 (OL m k) → K) →ₗ[K] (OL m k → K) where
  toFun f x := ∑ y, gs d y * f (x, y, ptO y)
  map_add' f g := by funext z; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem c12_apply (f : I3 (OL m k) → K) (z : OL m k) :
    c12 d f z = ∑ x, gs d x * f (x, ptO x, z) := rfl
theorem c13_apply (f : I3 (OL m k) → K) (y : OL m k) :
    c13 d f y = ∑ x, gs d x * f (x, y, ptO x) := rfl
theorem c23_apply (f : I3 (OL m k) → K) (x : OL m k) :
    c23 d f x = ∑ y, gs d y * f (x, y, ptO y) := rfl

theorem c23_bv (x y z a : OL m k) :
    c23 d (bv (x, y, z) : I3 (OL m k) → K) a = if x = a ∧ z = ptO y then gs d y else 0 := by
  rw [c23_apply, Finset.sum_eq_single y]
  · by_cases h1 : x = a <;> by_cases h2 : z = ptO y <;> simp [h1, h2, eq_comm]
  · intro b _ hb; simp [hb]
  · simp

theorem c13_bv (x y z a : OL m k) :
    c13 d (bv (x, y, z) : I3 (OL m k) → K) a = if y = a ∧ z = ptO x then gs d x else 0 := by
  rw [c13_apply, Finset.sum_eq_single x]
  · by_cases h1 : y = a <;> by_cases h2 : z = ptO x <;> simp [h1, h2, eq_comm]
  · intro b _ hb; simp [hb]
  · simp

theorem c12_bv (x y z a : OL m k) :
    c12 d (bv (x, y, z) : I3 (OL m k) → K) a = if z = a ∧ y = ptO x then gs d x else 0 := by
  rw [c12_apply, Finset.sum_eq_single x]
  · by_cases h1 : z = a <;> by_cases h2 : y = ptO x <;> simp [h1, h2, eq_comm]
  · intro b _ hb; simp [hb]
  · simp

theorem c23_t3 (f g h : OL m k → K) : c23 d (t3 f g h) = om d g h • f := by
  funext x; simp only [c23_apply, t3_apply, om, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_; ring

theorem c13_t3 (f g h : OL m k → K) : c13 d (t3 f g h) = om d f h • g := by
  funext x; simp only [c13_apply, t3_apply, om, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_; ring

theorem c12_t3 (f g h : OL m k → K) : c12 d (t3 f g h) = om d f g • h := by
  funext x; simp only [c12_apply, t3_apply, om, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_; ring

variable {d}

theorem c23_kr {g : Matrix (OL m k) (OL m k) K} (hg : IsO d g) (f : I3 (OL m k) → K) :
    c23 d (kr g g g *ᵥ f) = g *ᵥ c23 d f := by
  have := lin_ext_t3 (F := c23 d ∘ₗ Matrix.mulVecLin (kr g g g)) (G := Matrix.mulVecLin g ∘ₗ c23 d)
    (fun x y z => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, kr_t3, c23_t3, om_kr hg,
        Matrix.mulVec_smul])
  exact LinearMap.congr_fun this f

theorem c13_kr {g : Matrix (OL m k) (OL m k) K} (hg : IsO d g) (f : I3 (OL m k) → K) :
    c13 d (kr g g g *ᵥ f) = g *ᵥ c13 d f := by
  have := lin_ext_t3 (F := c13 d ∘ₗ Matrix.mulVecLin (kr g g g)) (G := Matrix.mulVecLin g ∘ₗ c13 d)
    (fun x y z => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, kr_t3, c13_t3, om_kr hg,
        Matrix.mulVec_smul])
  exact LinearMap.congr_fun this f

theorem c12_kr {g : Matrix (OL m k) (OL m k) K} (hg : IsO d g) (f : I3 (OL m k) → K) :
    c12 d (kr g g g *ᵥ f) = g *ᵥ c12 d f := by
  have := lin_ext_t3 (F := c12 d ∘ₗ Matrix.mulVecLin (kr g g g)) (G := Matrix.mulVecLin g ∘ₗ c12 d)
    (fun x y z => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, kr_t3, c12_t3, om_kr hg,
        Matrix.mulVec_smul])
  exact LinearMap.congr_fun this f

theorem c23_dv {X : Matrix (OL m k) (OL m k) K} (hX : IsLieO d X) (f : I3 (OL m k) → K) :
    c23 d (dv X *ᵥ f) = X *ᵥ c23 d f := by
  have := lin_ext_t3 (F := c23 d ∘ₗ Matrix.mulVecLin (dv X)) (G := Matrix.mulVecLin X ∘ₗ c23 d)
    (fun x y z => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, dv_t3, map_add, c23_t3,
        Matrix.mulVec_smul]
      rw [add_assoc, ← add_smul, om_dv hX, zero_smul, add_zero])
  exact LinearMap.congr_fun this f

theorem c13_dv {X : Matrix (OL m k) (OL m k) K} (hX : IsLieO d X) (f : I3 (OL m k) → K) :
    c13 d (dv X *ᵥ f) = X *ᵥ c13 d f := by
  have := lin_ext_t3 (F := c13 d ∘ₗ Matrix.mulVecLin (dv X)) (G := Matrix.mulVecLin X ∘ₗ c13 d)
    (fun x y z => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, dv_t3, map_add, c13_t3,
        Matrix.mulVec_smul]
      rw [add_comm (om d (X *ᵥ ev x) (ev z) • ev y), add_assoc, ← add_smul, om_dv hX, zero_smul,
        add_zero])
  exact LinearMap.congr_fun this f

theorem c12_dv {X : Matrix (OL m k) (OL m k) K} (hX : IsLieO d X) (f : I3 (OL m k) → K) :
    c12 d (dv X *ᵥ f) = X *ᵥ c12 d f := by
  have := lin_ext_t3 (F := c12 d ∘ₗ Matrix.mulVecLin (dv X)) (G := Matrix.mulVecLin X ∘ₗ c12 d)
    (fun x y z => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, dv_t3, map_add, c12_t3,
        Matrix.mulVec_smul]
      rw [← add_smul, om_dv hX, zero_smul, zero_add])
  exact LinearMap.congr_fun this f

variable (d)

/-! ## The inverse form and the insertions -/

/-- The inverse form `Hm = B⁻¹`, `Hm(x, y) = [y = x'] (gs x)⁻¹`. -/
def Hm : Matrix (OL m k) (OL m k) K := Matrix.of fun x y => if y = ptO x then (gs d x)⁻¹ else 0

theorem Hm_apply (x y : OL m k) : Hm d x y = if y = ptO x then (gs d x)⁻¹ else 0 := rfl

theorem Hm_symm (x y : OL m k) : Hm d y x = Hm d x y := by
  simp only [Hm_apply]
  by_cases h : y = ptO x
  · subst h; simp
  · have h' : ¬x = ptO y := fun e => h (by rw [e, ptO_ptO])
    simp [h, h']

theorem Go_mul_Hm (hd : ∀ z, d z ≠ 0) : (Go d : Matrix (OL m k) (OL m k) K) * Hm d = 1 := by
  ext x y
  rw [Go_mul_apply, Hm_apply, Matrix.one_apply, ptO_ptO]
  by_cases h : y = x
  · subst h; simp [gs_ne_zero hd]
  · simp [h, Ne.symm h]

theorem Hm_mul_Go (hd : ∀ z, d z ≠ 0) : (Hm d : Matrix (OL m k) (OL m k) K) * Go d = 1 :=
  mul_eq_one_comm.1 (Go_mul_Hm d hd)

variable {d}

theorem isO_mul_transpose (hd : ∀ z, d z ≠ 0) {g : Matrix (OL m k) (OL m k) K} (hg : IsO d g) :
    g * Hm d * gᵀ = Hm d := by
  have h1 : (Hm d * gᵀ * Go d) * g = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᵀ, hg, Hm_mul_Go d hd]
  have h2 := mul_eq_one_comm.1 h1
  calc g * Hm d * gᵀ = g * Hm d * gᵀ * (Go d * Hm d) := by rw [Go_mul_Hm d hd, Matrix.mul_one]
    _ = (g * (Hm d * gᵀ * Go d)) * Hm d := by simp only [Matrix.mul_assoc]
    _ = Hm d := by rw [h2, Matrix.one_mul]

theorem sum_gs_mul (hd : ∀ z, d z ≠ 0) (g : Matrix (OL m k) (OL m k) K) (hg : IsO d g)
    (a b : OL m k) :
    ∑ y, (gs d y)⁻¹ * (g a y * g b (ptO y)) = (Hm d : Matrix (OL m k) (OL m k) K) a b := by
  rw [← isO_mul_transpose hd hg, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (ptO y)]
  · simp [Hm_apply]; ring
  · intro z _ hz; simp [Hm_apply, hz]
  · simp

variable (d)

/-- `v ↦ v ⊗ ω` (`ω` in positions `2, 3`). -/
def ins23 : (OL m k → K) →ₗ[K] (I3 (OL m k) → K) where
  toFun v ι := Hm d ι.2.1 ι.2.2 * v ι.1
  map_add' f g := by funext ι; simp [mul_add]
  map_smul' c f := by funext ι; simp; ring

/-- `ω` in positions `1, 3`, `v` in position `2`. -/
def ins13 : (OL m k → K) →ₗ[K] (I3 (OL m k) → K) where
  toFun v ι := Hm d ι.1 ι.2.2 * v ι.2.1
  map_add' f g := by funext ι; simp [mul_add]
  map_smul' c f := by funext ι; simp; ring

/-- `ω ⊗ v` (`ω` in positions `1, 2`). -/
def ins12 : (OL m k → K) →ₗ[K] (I3 (OL m k) → K) where
  toFun v ι := Hm d ι.1 ι.2.1 * v ι.2.2
  map_add' f g := by funext ι; simp [mul_add]
  map_smul' c f := by funext ι; simp; ring

theorem ins23_apply (v : OL m k → K) (x y z : OL m k) :
    ins23 d v (x, y, z) = (if z = ptO y then (gs d y)⁻¹ else 0) * v x := rfl
theorem ins13_apply (v : OL m k → K) (x y z : OL m k) :
    ins13 d v (x, y, z) = (if z = ptO x then (gs d x)⁻¹ else 0) * v y := rfl
theorem ins12_apply (v : OL m k → K) (x y z : OL m k) :
    ins12 d v (x, y, z) = (if y = ptO x then (gs d x)⁻¹ else 0) * v z := rfl

variable {d}

theorem ins23_kr (hd : ∀ z, d z ≠ 0) {g : Matrix (OL m k) (OL m k) K} (hg : IsO d g)
    (v : OL m k → K) : ins23 d (g *ᵥ v) = kr g g g *ᵥ ins23 d v := by
  funext ⟨x, a, b⟩
  rw [kr_apply3, ins23_apply, ← Hm_apply, ← sum_gs_mul hd g hg]
  have inner : ∀ u, ∑ v', ∑ t, g x u * (g a v' * g b t) * ins23 d v (u, v', t) =
      g x u * v u * ∑ y, (gs d y)⁻¹ * (g a y * g b (ptO y)) := by
    intro u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (ptO y)]
    · simp [ins23_apply]; ring
    · intro t _ ht; simp [ins23_apply, ht]
    · simp
  rw [Finset.sum_congr rfl fun u _ => inner u, ← Finset.sum_mul]
  simp only [Matrix.mulVec, dotProduct]
  ring

theorem ins13_kr (hd : ∀ z, d z ≠ 0) {g : Matrix (OL m k) (OL m k) K} (hg : IsO d g)
    (v : OL m k → K) : ins13 d (g *ᵥ v) = kr g g g *ᵥ ins13 d v := by
  funext ⟨x, a, b⟩
  rw [kr_apply3, ins13_apply, ← Hm_apply, ← sum_gs_mul hd g hg]
  have inner : ∀ u, ∑ v', ∑ t, g x u * (g a v' * g b t) * ins13 d v (u, v', t) =
      (gs d u)⁻¹ * (g x u * g b (ptO u)) * ∑ v', g a v' * v v' := by
    intro u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (ptO u)]
    · simp [ins13_apply]; ring
    · intro t _ ht; simp [ins13_apply, ht]
    · simp
  rw [Finset.sum_congr rfl fun u _ => inner u, ← Finset.sum_mul]
  simp only [Matrix.mulVec, dotProduct]

theorem ins12_kr (hd : ∀ z, d z ≠ 0) {g : Matrix (OL m k) (OL m k) K} (hg : IsO d g)
    (v : OL m k → K) : ins12 d (g *ᵥ v) = kr g g g *ᵥ ins12 d v := by
  funext ⟨x, a, b⟩
  rw [kr_apply3, ins12_apply, ← Hm_apply, ← sum_gs_mul hd g hg]
  have inner : ∀ u, ∑ v', ∑ t, g x u * (g a v' * g b t) * ins12 d v (u, v', t) =
      (gs d u)⁻¹ * (g x u * g a (ptO u)) * ∑ t, g b t * v t := by
    intro u
    rw [Finset.sum_eq_single (ptO u), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun t _ => ?_
      simp [ins12_apply]; ring
    · intro y _ hy
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [ins12_apply, hy]
    · simp
  rw [Finset.sum_congr rfl fun u _ => inner u, ← Finset.sum_mul]
  simp only [Matrix.mulVec, dotProduct]

/-- The Lie algebra kills the inverse form. -/
theorem lie_Hm (hd : ∀ z, d z ≠ 0) {X : Matrix (OL m k) (OL m k) K} (hX : IsLieO d X) :
    X * Hm d + Hm d * Xᵀ = 0 := by
  have e : Hm d * (Xᵀ * Go d + Go d * X) * Hm d = Hm d * Xᵀ + X * Hm d := by
    rw [Matrix.mul_add, Matrix.add_mul]
    rw [show Hm d * (Xᵀ * Go d) * Hm d = Hm d * Xᵀ * (Go d * Hm d) by
      simp only [Matrix.mul_assoc]]
    rw [show Hm d * (Go d * X) * Hm d = (Hm d * Go d) * X * Hm d by
      simp only [Matrix.mul_assoc]]
    rw [Go_mul_Hm d hd, Hm_mul_Go d hd, Matrix.mul_one, Matrix.one_mul]
  have hX' : Xᵀ * Go d + Go d * X = 0 := hX
  rw [add_comm, ← e, hX']; simp

theorem lie_Hm_apply (hd : ∀ z, d z ≠ 0) {X : Matrix (OL m k) (OL m k) K} (hX : IsLieO d X)
    (y z : OL m k) : ∑ w, X y w * Hm d w z + ∑ t, Hm d y t * X z t = 0 := by
  have := congrFun (congrFun (lie_Hm hd hX) y) z
  simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] using this

theorem ins23_dv (hd : ∀ z, d z ≠ 0) {X : Matrix (OL m k) (OL m k) K} (hX : IsLieO d X)
    (v : OL m k → K) : dv X *ᵥ ins23 d v = ins23 d (X *ᵥ v) := by
  funext ⟨x, y, z⟩
  rw [dv_apply]
  simp only [ins23, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
  have e := lie_Hm_apply hd hX y z
  have a1 : ∑ u, X x u * (Hm d y z * v u) = Hm d y z * ∑ u, X x u * v u := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have a2 : ∑ w, X y w * (Hm d w z * v x) = (∑ w, X y w * Hm d w z) * v x := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have a3 : ∑ t, X z t * (Hm d y t * v x) = (∑ t, Hm d y t * X z t) * v x := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [a1, a2, a3, add_assoc, ← add_mul, e, zero_mul, add_zero]

theorem ins13_dv (hd : ∀ z, d z ≠ 0) {X : Matrix (OL m k) (OL m k) K} (hX : IsLieO d X)
    (v : OL m k → K) : dv X *ᵥ ins13 d v = ins13 d (X *ᵥ v) := by
  funext ⟨x, y, z⟩
  rw [dv_apply]
  simp only [ins13, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
  have e := lie_Hm_apply hd hX x z
  have a1 : ∑ u, X x u * (Hm d u z * v y) = (∑ u, X x u * Hm d u z) * v y := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have a2 : ∑ w, X y w * (Hm d x z * v w) = Hm d x z * ∑ w, X y w * v w := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have a3 : ∑ t, X z t * (Hm d x t * v y) = (∑ t, Hm d x t * X z t) * v y := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [a1, a2, a3]
  linear_combination v y * e

theorem ins12_dv (hd : ∀ z, d z ≠ 0) {X : Matrix (OL m k) (OL m k) K} (hX : IsLieO d X)
    (v : OL m k → K) : dv X *ᵥ ins12 d v = ins12 d (X *ᵥ v) := by
  funext ⟨x, y, z⟩
  rw [dv_apply]
  simp only [ins12, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
  have e := lie_Hm_apply hd hX x y
  have a1 : ∑ u, X x u * (Hm d u y * v z) = (∑ u, X x u * Hm d u y) * v z := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have a2 : ∑ w, X y w * (Hm d x w * v z) = (∑ t, Hm d x t * X y t) * v z := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have a3 : ∑ t, X z t * (Hm d x y * v t) = Hm d x y * ∑ t, X z t * v t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [a1, a2, a3]
  linear_combination v z * e

/-! ## Contractions and the position idempotents -/

theorem c12_perm_t3 (f g h : OL m k → K) :
    c12 d (P12 (t3 f g h)) = c12 d (t3 f g h) ∧ c12 d (P13 (t3 f g h)) = c23 d (t3 f g h) ∧
      c12 d (P23 (t3 f g h)) = c13 d (t3 f g h) ∧ c12 d (C1 (t3 f g h)) = c13 d (t3 f g h) ∧
      c12 d (C2 (t3 f g h)) = c23 d (t3 f g h) := by
  simp only [P12_t3, P13_t3, P23_t3, C1_t3, C2_t3, c12_t3, c13_t3, c23_t3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | (rw [om_symm])

theorem c13_perm_t3 (f g h : OL m k → K) :
    c13 d (P12 (t3 f g h)) = c23 d (t3 f g h) ∧ c13 d (P13 (t3 f g h)) = c13 d (t3 f g h) ∧
      c13 d (P23 (t3 f g h)) = c12 d (t3 f g h) ∧ c13 d (C1 (t3 f g h)) = c23 d (t3 f g h) ∧
      c13 d (C2 (t3 f g h)) = c12 d (t3 f g h) := by
  simp only [P12_t3, P13_t3, P23_t3, C1_t3, C2_t3, c12_t3, c13_t3, c23_t3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | (rw [om_symm])

theorem c23_perm_t3 (f g h : OL m k → K) :
    c23 d (P12 (t3 f g h)) = c13 d (t3 f g h) ∧ c23 d (P13 (t3 f g h)) = c12 d (t3 f g h) ∧
      c23 d (P23 (t3 f g h)) = c23 d (t3 f g h) ∧ c23 d (C1 (t3 f g h)) = c12 d (t3 f g h) ∧
      c23 d (C2 (t3 f g h)) = c13 d (t3 f g h) := by
  simp only [P12_t3, P13_t3, P23_t3, C1_t3, C2_t3, c12_t3, c13_t3, c23_t3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | (rw [om_symm])

/-- Linear identities between contractions composed with position maps extend from pure
tensors. -/
theorem contr_ext {F G : (I3 (OL m k) → K) →ₗ[K] (OL m k → K)}
    (h : ∀ f g h : OL m k → K, F (t3 f g h) = G (t3 f g h)) : F = G :=
  lin_ext_t3 fun _ _ _ => h _ _ _

theorem c13_Es (f : I3 (OL m k) → K) : c13 d (Es f) = c12 d (Es f) := by
  have := contr_ext (m := m) (F := c13 d ∘ₗ Es) (G := c12 d ∘ₗ Es) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c12_perm_t3 (d := d) f g h
    obtain ⟨d1, d2, d3, d4, d5⟩ := c13_perm_t3 (d := d) f g h
    simp only [LinearMap.comp_apply, Es, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_add, map_smul, e1, e2, e3, e4, e5, d1, d2, d3, d4, d5]
    module
  exact LinearMap.congr_fun this f

theorem c23_Es (f : I3 (OL m k) → K) : c23 d (Es f) = c12 d (Es f) := by
  have := contr_ext (m := m) (F := c23 d ∘ₗ Es) (G := c12 d ∘ₗ Es) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c12_perm_t3 (d := d) f g h
    obtain ⟨d1, d2, d3, d4, d5⟩ := c23_perm_t3 (d := d) f g h
    simp only [LinearMap.comp_apply, Es, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_add, map_smul, e1, e2, e3, e4, e5, d1, d2, d3, d4, d5]
    module
  exact LinearMap.congr_fun this f

theorem c12_Ea (f : I3 (OL m k) → K) : c12 d (Ea f) = 0 := by
  have := contr_ext (m := m) (F := c12 d ∘ₗ Ea) (G := 0) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c12_perm_t3 (d := d) f g h
    simp only [LinearMap.comp_apply, Ea, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub, map_smul, e1, e2, e3, e4, e5,
      LinearMap.zero_apply]
    module
  exact LinearMap.congr_fun this f

theorem c13_Ea (f : I3 (OL m k) → K) : c13 d (Ea f) = 0 := by
  have := contr_ext (m := m) (F := c13 d ∘ₗ Ea) (G := 0) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c13_perm_t3 (d := d) f g h
    simp only [LinearMap.comp_apply, Ea, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub, map_smul, e1, e2, e3, e4, e5,
      LinearMap.zero_apply]
    module
  exact LinearMap.congr_fun this f

theorem c23_Ea (f : I3 (OL m k) → K) : c23 d (Ea f) = 0 := by
  have := contr_ext (m := m) (F := c23 d ∘ₗ Ea) (G := 0) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c23_perm_t3 (d := d) f g h
    simp only [LinearMap.comp_apply, Ea, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub, map_smul, e1, e2, e3, e4, e5,
      LinearMap.zero_apply]
    module
  exact LinearMap.congr_fun this f

theorem c23_E1 (f : I3 (OL m k) → K) : c23 d (E1 f) = c13 d (E1 f) := by
  have := contr_ext (m := m) (F := c23 d ∘ₗ E1) (G := c13 d ∘ₗ E1) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c23_perm_t3 (d := d) f g h
    obtain ⟨d1, d2, d3, d4, d5⟩ := c13_perm_t3 (d := d) f g h
    simp only [LinearMap.comp_apply, E1, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub, map_smul, e1, d1, c13_Es,
      c23_Es]
    module
  exact LinearMap.congr_fun this f

theorem c12_E1 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (f : I3 (OL m k) → K) :
    c12 d (E1 f) = (-2 : K) • c13 d (E1 f) := by
  have := contr_ext (m := m) (F := c12 d ∘ₗ E1) (G := (-2 : K) • (c13 d ∘ₗ E1)) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c12_perm_t3 (d := d) f g h
    obtain ⟨d1, d2, d3, d4, d5⟩ := c13_perm_t3 (d := d) f g h
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, E1, Es, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub, map_smul,
      e1, e2, e3, e4, e5, d1, d2, d3, d4, d5]
    have h6 := six_ne_zero' h2 h3
    match_scalars <;> field_simp <;> ring
  exact LinearMap.congr_fun this f

theorem c12_E2 (f : I3 (OL m k) → K) : c12 d (E2 f) = 0 := by
  have := contr_ext (m := m) (F := c12 d ∘ₗ E2) (G := 0) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c12_perm_t3 (d := d) f g h
    simp only [LinearMap.comp_apply, E2, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_sub, map_smul, e1, c12_Ea,
      LinearMap.zero_apply]
    module
  exact LinearMap.congr_fun this f

theorem c23_E2 (f : I3 (OL m k) → K) : c23 d (E2 f) = -c13 d (E2 f) := by
  have := contr_ext (m := m) (F := c23 d ∘ₗ E2) (G := -(c13 d ∘ₗ E2)) fun f g h => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := c23_perm_t3 (d := d) f g h
    obtain ⟨d1, d2, d3, d4, d5⟩ := c13_perm_t3 (d := d) f g h
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, E2, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_sub, map_smul, e1, d1, c13_Ea, c23_Ea]
    module
  exact LinearMap.congr_fun this f

/-! ## The insertions and the position maps -/

theorem P12_ins12 (v : OL m k → K) : P12 (ins12 d v) = ins12 d v := by
  funext ⟨x, y, z⟩
  simp only [P12_apply]
  change Hm d y x * v z = Hm d x y * v z
  rw [Hm_symm]

theorem P23_ins12 (v : OL m k → K) : P23 (ins12 d v) = ins13 d v := rfl
theorem C1_ins12 (v : OL m k → K) : C1 (ins12 d v) = ins23 d v := rfl
theorem P12_ins13 (v : OL m k → K) : P12 (ins13 d v) = ins23 d v := rfl

theorem P13_ins13 (v : OL m k → K) : P13 (ins13 d v) = ins13 d v := by
  funext ⟨x, y, z⟩
  simp only [P13_apply]
  change Hm d z x * v y = Hm d x z * v y
  rw [Hm_symm]

theorem P23_ins23 (v : OL m k → K) : P23 (ins23 d v) = ins23 d v := by
  funext ⟨x, y, z⟩
  simp only [P23_apply]
  change Hm d z y * v x = Hm d y z * v x
  rw [Hm_symm]

theorem Es_P12 (f : I3 (OL m k) → K) : Es (P12 f) = Es f := by
  funext ⟨x, y, z⟩; simp only [Es_apply, P12_apply]; ring
theorem Es_P13 (f : I3 (OL m k) → K) : Es (P13 f) = Es f := by
  funext ⟨x, y, z⟩; simp only [Es_apply, P13_apply]; ring
theorem Es_P23 (f : I3 (OL m k) → K) : Es (P23 f) = Es f := by
  funext ⟨x, y, z⟩; simp only [Es_apply, P23_apply]; ring
theorem Es_C1 (f : I3 (OL m k) → K) : Es (C1 f) = Es f := by
  funext ⟨x, y, z⟩; simp only [Es_apply, C1_apply]; ring
theorem Ea_P12 (f : I3 (OL m k) → K) : Ea (P12 f) = -Ea f := by
  funext ⟨x, y, z⟩; simp only [Ea_apply, P12_apply, Pi.neg_apply]; ring
theorem Ea_P13 (f : I3 (OL m k) → K) : Ea (P13 f) = -Ea f := by
  funext ⟨x, y, z⟩; simp only [Ea_apply, P13_apply, Pi.neg_apply]; ring
theorem Ea_P23 (f : I3 (OL m k) → K) : Ea (P23 f) = -Ea f := by
  funext ⟨x, y, z⟩; simp only [Ea_apply, P23_apply, Pi.neg_apply]; ring
theorem E1_P12 (f : I3 (OL m k) → K) : E1 (P12 f) = E1 f := by
  funext ⟨x, y, z⟩; simp only [E1_apply, Es_apply, P12_apply]; ring
theorem E2_P12 (f : I3 (OL m k) → K) : E2 (P12 f) = -E2 f := by
  funext ⟨x, y, z⟩; simp only [E2_apply, Ea_apply, P12_apply, Pi.neg_apply]; ring

theorem eq_zero_of_eq_neg (h2 : (2 : K) ≠ 0) {u : I3 (OL m k) → K} (h : u = -u) : u = 0 := by
  have : (2 : K) • u = 0 := by rw [two_smul]; nth_rewrite 2 [h]; simp
  exact (smul_eq_zero.1 this).resolve_left h2

theorem Es_ins13 (v : OL m k → K) : Es (ins13 d v) = Es (ins12 d v) := by
  rw [← P23_ins12, Es_P23]
theorem Es_ins23 (v : OL m k → K) : Es (ins23 d v) = Es (ins12 d v) := by
  rw [← C1_ins12, Es_C1]
theorem Ea_ins12 (h2 : (2 : K) ≠ 0) (v : OL m k → K) : Ea (ins12 d v) = 0 :=
  eq_zero_of_eq_neg h2 (by conv_lhs => rw [← P12_ins12]; rw [Ea_P12])
theorem Ea_ins13 (h2 : (2 : K) ≠ 0) (v : OL m k → K) : Ea (ins13 d v) = 0 :=
  eq_zero_of_eq_neg h2 (by conv_lhs => rw [← P13_ins13]; rw [Ea_P13])
theorem Ea_ins23 (h2 : (2 : K) ≠ 0) (v : OL m k → K) : Ea (ins23 d v) = 0 :=
  eq_zero_of_eq_neg h2 (by conv_lhs => rw [← P23_ins23]; rw [Ea_P23])
theorem E1_ins23 (v : OL m k → K) : E1 (ins23 d v) = E1 (ins13 d v) := by
  rw [← P12_ins13, E1_P12]
theorem E2_ins23 (v : OL m k → K) : E2 (ins23 d v) = -E2 (ins13 d v) := by
  rw [← P12_ins13, E2_P12]
theorem E2_ins12 (h2 : (2 : K) ≠ 0) (v : OL m k → K) : E2 (ins12 d v) = 0 :=
  eq_zero_of_eq_neg h2 (by conv_lhs => rw [← P12_ins12]; rw [E2_P12])

theorem E1_ins12 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (v : OL m k → K) :
    E1 (ins12 d v) = (-2 : K) • E1 (ins13 d v) := by
  have h6 := six_ne_zero' h2 h3
  funext ⟨x, y, z⟩
  have e1 : ∀ a b c : OL m k, ins13 d v (a, b, c) = ins12 d v (a, c, b) := fun _ _ _ => rfl
  have e2 : ∀ a b c : OL m k, ins12 d v (b, a, c) = ins12 d v (a, b, c) := fun a b c => by
    simp only [ins12_apply]
    change Hm d b a * v c = Hm d a b * v c
    rw [Hm_symm]
  simp only [E1_apply, Es_apply, Pi.smul_apply, smul_eq_mul, e1]
  rw [e2 x z y, e2 y z x, e2 z y x, e2 x y z]
  rw [e2 y x z]
  field_simp
  ring

end GroupIso.W15Ax
