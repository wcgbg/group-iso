import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GMath

/-!
# The mixed general-linear pattern: the projected observations

The algebra behind the comparison of the observations of the bad-tuple family of
`tensor:affine-reduction` ("the observation of a tensor `t` is
`ε(t) = (D_{j,t,v} + 𝔽 P_v)_{j,v}` [...] Pairing translations map into those relations, so the
induced observation action is linear") in the mixed general-linear pattern, with the marks
`v = (ξ, u, ψ)` and projections `P_v = P_{x,φ}` of `tensor:mixed-general-linear-pattern` in the form of
`TTI2/Deep/W21PGL/GMath.lean`. This is `TTI2/Deep/W19Paired/ObsMath.lean` for these marks; it uses
only the naturality `P_{h v} = A(h) P_v A(h)⁻¹` (`W21PGL.pvG_act`, `tensor:mixed-general-linear-pattern`), the
commutation with `𝕂` and the vanishing on the insertions of the other pair (`tensor:mixed-general-linear-pattern`).

* `RelG`, `MapG`, `FixG`: the relations `𝕂 P_w N₀` of a mark; `h` maps the marks `v` to `w` and
  the observations `O` to `O'` modulo the relations; `h` fixes them;
* `relG_act`: the action carries the relations of `v` onto those of `h v`;
* `mapG_coset`, `mapG_closed`: the maps from a source form a coset of the stabilizer, and they are
  closed under `(a, b, c) ↦ a b⁻¹ c`;
* `obs_shiftG`, `exact_relG`, `relG_exact`: an exact match after a shift by `c ∈ 𝕂` is a match
  modulo the relations, and conversely;
* `sol_relG`: a solution `h·T + j = T'` maps the observation of `v` for `T` to that of `h v` for
  `T'` modulo the relations (`tensor:g7-projected-shift`, `tensor:scalar-pairing-extraction`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix
open GroupIso.W16Jz (commSub mul_inv_hom inv_mul_hom)
open GroupIso.W17Bal (Ten con act Setting InJ con_add exists_kappa conj_mem_comm con_mem_pair
  exists_scalar mark_surj con_act kappa_unit)
open GroupIso.W18Paired (InJ2 Oth exists_op op_cancel isProj_X mat_ext_mulVec)

variable {K : Type*} [Field K] {G : Type*} [Group G] {m a b : ℕ}

/-! ### Relations and maps -/

/-- **The relations of the mark `w`**: `Z = s P_w N₀` for some `s ∈ 𝕂`. -/
def RelG (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (Jl Jj : Set (Ten K m a b))
    (N₀ : Matrix (Fin a) (Fin b) K) (w : MG K m a) (Z : Matrix (Fin a) (Fin b) K) : Prop :=
  ∃ s ∈ commSub D A, Z = s * pvG D A Jl Jj N₀ w * N₀

/-- **`h` maps the marks `v` to `w` and the observations `O` to `O'`** modulo the relations of
the target marks. -/
def MapG (D : Subgroup G) (Cm : G →* Matrix (Fin m) (Fin m) K) (A : G →* Matrix (Fin a) (Fin a) K)
    (B : G →* Matrix (Fin b) (Fin b) K) (Jl Jj : Set (Ten K m a b))
    (N₀ : Matrix (Fin a) (Fin b) K) (h : G) (v w : Fin 3 → MG K m a)
    (O O' : Fin 3 → Matrix (Fin a) (Fin b) K) : Prop :=
  ∀ k, actG Cm A h (v k) = w k ∧ RelG D A Jl Jj N₀ (w k) (A h * O k * (B h)ᵀ - O' k)

/-- **`h` fixes the marks `v` and the observations `O`** modulo the relations. -/
def FixG (D : Subgroup G) (Cm : G →* Matrix (Fin m) (Fin m) K) (A : G →* Matrix (Fin a) (Fin a) K)
    (B : G →* Matrix (Fin b) (Fin b) K) (Jl Jj : Set (Ten K m a b))
    (N₀ : Matrix (Fin a) (Fin b) K) (h : G) (v : Fin 3 → MG K m a)
    (O : Fin 3 → Matrix (Fin a) (Fin b) K) : Prop :=
  MapG D Cm A B Jl Jj N₀ h v v O O

variable {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) K} {B : G →* Matrix (Fin b) (Fin b) K}
  {Cm : G →* Matrix (Fin m) (Fin m) K} {Jl Jj : Set (Ten K m a b)} {N₀ : Matrix (Fin a) (Fin b) K}
  {o : Bool}

theorem relG_zero (w : MG K m a) : RelG D A Jl Jj N₀ w 0 :=
  ⟨0, (commSub D A).zero_mem, by simp⟩

theorem relG_add {w : MG K m a} {Z Z' : Matrix (Fin a) (Fin b) K} (h : RelG D A Jl Jj N₀ w Z)
    (h' : RelG D A Jl Jj N₀ w Z') : RelG D A Jl Jj N₀ w (Z + Z') := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨s', hs', rfl⟩ := h'
  exact ⟨s + s', (commSub D A).add_mem hs hs', by simp only [Matrix.add_mul]⟩

theorem relG_neg {w : MG K m a} {Z : Matrix (Fin a) (Fin b) K} (h : RelG D A Jl Jj N₀ w Z) :
    RelG D A Jl Jj N₀ w (-Z) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨-s, (commSub D A).neg_mem hs, by simp only [Matrix.neg_mul]⟩

theorem relG_sub {w : MG K m a} {Z Z' : Matrix (Fin a) (Fin b) K} (h : RelG D A Jl Jj N₀ w Z)
    (h' : RelG D A Jl Jj N₀ w Z') : RelG D A Jl Jj N₀ w (Z - Z') := by
  rw [sub_eq_add_neg]; exact relG_add h (relG_neg h')

/-- The action on marks is an action. -/
theorem actG_mul (u h : G) (w : MG K m a) :
    actG Cm A (u * h) w = actG Cm A u (actG Cm A h w) := by
  simp only [actG, _root_.mul_inv_rev, map_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- A projection of an admissible mark is idempotent. -/
theorem pvG_idem' {w : MG K m a} (hw : AdmG o D A Jl Jj N₀ w) :
    pvG D A Jl Jj N₀ w * pvG D A Jl Jj N₀ w = pvG D A Jl Jj N₀ w := by
  have hP := isProj_pvG hw
  refine mat_ext_mulVec fun x => ?_
  rw [← Matrix.mulVec_mulVec, isProj_X hw.disj hP (hP x).1]

section Setting

variable (hS : Setting D A B N₀)
  (hJl : ∀ h, ∀ T ∈ Jl, act Cm A B h T ∈ Jl) (hJj : ∀ h, ∀ T ∈ Jj, act Cm A B h T ∈ Jj)
include hS hJl hJj

/-- **The action on a relation**: `A(h) (s P_w N₀) B(h)ᵀ = (A(h) s A(h)⁻¹ κ) P_{h w} N₀`, where
`A(h) N₀ B(h)ᵀ = κ N₀`. -/
theorem act_relG {w : MG K m a} (hw : AdmG o D A Jl Jj N₀ w) (h : G) {κ : Matrix (Fin a) (Fin a) K}
    (hκ : κ ∈ commSub D A) (e : A h * N₀ * (B h)ᵀ = κ * N₀) (s : Matrix (Fin a) (Fin a) K) :
    A h * (s * pvG D A Jl Jj N₀ w * N₀) * (B h)ᵀ =
      (A h * s * A h⁻¹ * κ) * pvG D A Jl Jj N₀ (actG Cm A h w) * N₀ := by
  have hw' := admG_act hJl hJj hS h hw
  rw [Matrix.mul_assoc (A h * s * A h⁻¹) κ, pvG_comm hw' hκ, pvG_act hJl hJj hS h hw]
  calc A h * (s * pvG D A Jl Jj N₀ w * N₀) * (B h)ᵀ
      = A h * s * (A h⁻¹ * A h) * pvG D A Jl Jj N₀ w * (A h⁻¹ * A h) * N₀ * (B h)ᵀ := by
        rw [inv_mul_hom]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = A h * s * A h⁻¹ * (A h * pvG D A Jl Jj N₀ w * A h⁻¹) * (A h * N₀ * (B h)ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [e]; simp only [Matrix.mul_assoc]

/-- **The action carries the relations of `w` onto those of `h w`.** -/
theorem relG_act {w : MG K m a} (hw : AdmG o D A Jl Jj N₀ w) (h : G) {Z : Matrix (Fin a) (Fin b) K}
    (hZ : RelG D A Jl Jj N₀ w Z) : RelG D A Jl Jj N₀ (actG Cm A h w) (A h * Z * (B h)ᵀ) := by
  obtain ⟨s, hs, rfl⟩ := hZ
  obtain ⟨κ, hκ, e⟩ := exists_kappa hS h
  exact ⟨A h * s * A h⁻¹ * κ, (commSub D A).mul_mem (conj_mem_comm hS h hs) hκ,
    act_relG hS hJl hJj hw h hκ e s⟩

/-- **The maps from a source form a coset of the stabilizer**: if `u` maps the source to the
target, `u h` does exactly when `h` fixes the source. -/
theorem mapG_coset {u : G} {v w : Fin 3 → MG K m a} {O O' : Fin 3 → Matrix (Fin a) (Fin b) K}
    (hv : AdmVG o D A Jl Jj N₀ v) (hu : MapG D Cm A B Jl Jj N₀ u v w O O') (h : G) :
    MapG D Cm A B Jl Jj N₀ (u * h) v w O O' ↔ FixG D Cm A B Jl Jj N₀ h v O := by
  have hBt : ∀ x y : G, (B (x * y))ᵀ = (B y)ᵀ * (B x)ᵀ := fun x y => by
    rw [map_mul, Matrix.transpose_mul]
  constructor
  · intro hm k
    obtain ⟨h1, h2⟩ := hm k
    obtain ⟨u1, u2⟩ := hu k
    have hfix : actG Cm A h (v k) = v k := by
      have := congrArg (actG Cm A u⁻¹) (h1.trans u1.symm)
      rwa [actG_mul, actG_inv, actG_inv] at this
    refine ⟨hfix, ?_⟩
    have hd := relG_sub h2 u2
    have e1 : A (u * h) * O k * (B (u * h))ᵀ - O' k - (A u * O k * (B u)ᵀ - O' k) =
        A u * (A h * O k * (B h)ᵀ - O k) * (B u)ᵀ := by
      rw [map_mul, hBt]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [e1] at hd
    have hw : AdmG o D A Jl Jj N₀ (w k) := u1 ▸ admG_act hJl hJj hS u (hv k)
    have := relG_act hS hJl hJj hw u⁻¹ hd
    rw [← u1, actG_inv] at this
    rwa [show A u⁻¹ * (A u * (A h * O k * (B h)ᵀ - O k) * (B u)ᵀ) * (B u⁻¹)ᵀ =
        (A u⁻¹ * A u) * (A h * O k * (B h)ᵀ - O k) * ((B u)ᵀ * (B u⁻¹)ᵀ) by
      simp only [Matrix.mul_assoc], inv_mul_hom, ← Matrix.transpose_mul, inv_mul_hom,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at this
  · intro hf k
    obtain ⟨f1, f2⟩ := hf k
    obtain ⟨u1, u2⟩ := hu k
    refine ⟨by rw [actG_mul, f1, u1], ?_⟩
    have h3 := relG_act hS hJl hJj (hv k) u f2
    rw [u1] at h3
    have e1 : A (u * h) * O k * (B (u * h))ᵀ - O' k =
        A u * (A h * O k * (B h)ᵀ - O k) * (B u)ᵀ + (A u * O k * (B u)ᵀ - O' k) := by
      rw [map_mul, hBt]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [e1]
    exact relG_add h3 u2

/-- **The maps from a source to a target are closed under `(a, b, c) ↦ a b⁻¹ c`.** -/
theorem mapG_closed {v w : Fin 3 → MG K m a} {O O' : Fin 3 → Matrix (Fin a) (Fin b) K}
    (hv : AdmVG o D A Jl Jj N₀ v) {x y z : G} (hx : MapG D Cm A B Jl Jj N₀ x v w O O')
    (hy : MapG D Cm A B Jl Jj N₀ y v w O O') (hz : MapG D Cm A B Jl Jj N₀ z v w O O') :
    MapG D Cm A B Jl Jj N₀ (x * y⁻¹ * z) v w O O' := by
  have hf : FixG D Cm A B Jl Jj N₀ (y⁻¹ * z) v O :=
    (mapG_coset hS hJl hJj hv hy _).1 (by rwa [mul_inv_cancel_left])
  rw [mul_assoc]
  exact (mapG_coset hS hJl hJj hv hx _).2 hf

omit hJl hJj in
/-- **The observation of a shifted operator**: if `X₀ N₀ = T(ξ)` and `X N₀ = T(ξ) - c N₀` with
`c ∈ 𝕂`, then `P_v X P_v N₀ = P_v X₀ P_v N₀ - c P_v N₀`. -/
theorem obs_shiftG {v : MG K m a} (hv : AdmG o D A Jl Jj N₀ v) {T : Ten K m a b}
    {c X X₀ : Matrix (Fin a) (Fin a) K} (hc : c ∈ commSub D A) (hX : X * N₀ = con T v.1 - c * N₀)
    (hX₀ : X₀ * N₀ = con T v.1) :
    pvG D A Jl Jj N₀ v * X * pvG D A Jl Jj N₀ v * N₀ =
      pvG D A Jl Jj N₀ v * X₀ * pvG D A Jl Jj N₀ v * N₀ - c * pvG D A Jl Jj N₀ v * N₀ := by
  have e : X = X₀ - c := op_cancel hS (by rw [hX, Matrix.sub_mul, hX₀])
  rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, ← pvG_comm hv hc, Matrix.mul_assoc c,
    pvG_idem' hv]

/-- **An exact match after a shift is a match modulo the relations**: if `h v = v'`, `c ∈ 𝕂` and
`A(h) (P_v X P_v N₀) B(h)ᵀ = O'` with `X N₀ = T(ξ) - c N₀`, then the observation
`P_v X₀ P_v N₀` of `T(ξ)` is mapped to `O'` modulo the relations of `v'`. -/
theorem exact_relG {v : MG K m a} (hv : AdmG o D A Jl Jj N₀ v) {T : Ten K m a b} (h : G)
    {c X X₀ : Matrix (Fin a) (Fin a) K} (hc : c ∈ commSub D A) (hX : X * N₀ = con T v.1 - c * N₀)
    (hX₀ : X₀ * N₀ = con T v.1) {O' : Matrix (Fin a) (Fin b) K}
    (he : A h * (pvG D A Jl Jj N₀ v * X * pvG D A Jl Jj N₀ v * N₀) * (B h)ᵀ = O') :
    RelG D A Jl Jj N₀ (actG Cm A h v)
      (A h * (pvG D A Jl Jj N₀ v * X₀ * pvG D A Jl Jj N₀ v * N₀) * (B h)ᵀ - O') := by
  rw [← he, obs_shiftG hS hv hc hX hX₀]
  have e : ∀ Q R : Matrix (Fin a) (Fin b) K, A h * Q * (B h)ᵀ - A h * (Q - R) * (B h)ᵀ =
      A h * R * (B h)ᵀ := fun Q R => by rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e]
  exact relG_act hS hJl hJj hv h ⟨c, hc, rfl⟩

/-- **A match modulo the relations is an exact match after a shift by some `c ∈ 𝕂`.** -/
theorem relG_exact {v : MG K m a} (hv : AdmG o D A Jl Jj N₀ v) {T : Ten K m a b} (h : G)
    {X₀ : Matrix (Fin a) (Fin a) K} (hX₀ : X₀ * N₀ = con T v.1) {O' : Matrix (Fin a) (Fin b) K}
    (hr : RelG D A Jl Jj N₀ (actG Cm A h v)
      (A h * (pvG D A Jl Jj N₀ v * X₀ * pvG D A Jl Jj N₀ v * N₀) * (B h)ᵀ - O')) :
    ∃ c ∈ commSub D A, ∀ X : Matrix (Fin a) (Fin a) K, X * N₀ = con T v.1 - c * N₀ →
      A h * (pvG D A Jl Jj N₀ v * X * pvG D A Jl Jj N₀ v * N₀) * (B h)ᵀ = O' := by
  obtain ⟨s, hs, es⟩ := hr
  obtain ⟨κ, hκ, κ', hκ', e, -, h2⟩ := kappa_unit hS h
  have hc : A h⁻¹ * (s * κ') * A h ∈ commSub D A := by
    have := conj_mem_comm hS h⁻¹ ((commSub D A).mul_mem hs hκ')
    rwa [inv_inv] at this
  refine ⟨A h⁻¹ * (s * κ') * A h, hc, fun X hX => ?_⟩
  have e2 : A h * (A h⁻¹ * (s * κ') * A h) * A h⁻¹ * κ = s := by
    simp only [← Matrix.mul_assoc, mul_inv_hom, Matrix.one_mul]
    rw [Matrix.mul_assoc s κ' (A h), Matrix.mul_assoc s (κ' * A h), Matrix.mul_assoc κ' (A h),
      mul_inv_hom, Matrix.mul_one, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [obs_shiftG hS hv hc hX hX₀, Matrix.mul_sub, Matrix.sub_mul,
    act_relG hS hJl hJj hv h hκ e (A h⁻¹ * (s * κ') * A h), e2, ← es]
  abel

/-- **A solution maps the observations modulo the relations**: if `T' = h·T + j` with `j` in the
pairing submodule (`InJ2`), `X₀ N₀ = T(ξ)` and `Y N₀ = T'(h ξ)`, then
`A(h) (P_v X₀ P_v N₀) B(h)ᵀ - P_{h v} Y P_{h v} N₀` is a relation of `h v`
(`tensor:g7-projected-shift`, `tensor:scalar-pairing-extraction`). -/
theorem sol_relG {v : MG K m a} (hv : AdmG o D A Jl Jj N₀ v) (h : G) {T j : Ten K m a b}
    (hj : InJ2 A B D Jl Jj j) {X₀ Y : Matrix (Fin a) (Fin a) K} (hX₀ : X₀ * N₀ = con T v.1)
    (hY : Y * N₀ = con (act Cm A B h T + j) (actG Cm A h v).1) :
    RelG D A Jl Jj N₀ (actG Cm A h v)
      (A h * (pvG D A Jl Jj N₀ v * X₀ * pvG D A Jl Jj N₀ v * N₀) * (B h)ᵀ -
        pvG D A Jl Jj N₀ (actG Cm A h v) * Y * pvG D A Jl Jj N₀ (actG Cm A h v) * N₀) := by
  obtain ⟨j₁, j₂, h₁, h₂, rfl⟩ := hj
  have hv' := admG_act hJl hJj hS h hv
  obtain ⟨s, hs, es⟩ := exists_scalar hS (con_mem_pair h₁ (actG Cm A h v).1)
  obtain ⟨Yj, hYj⟩ := exists_op hS (con j₂ (actG Cm A h v).1)
  obtain ⟨κ, hκ, e⟩ := exists_kappa hS h
  set P := pvG D A Jl Jj N₀ v
  set P' := pvG D A Jl Jj N₀ (actG Cm A h v)
  have hP' : P' = A h * P * A h⁻¹ := pvG_act hJl hJj hS h hv
  have hA2 : A h⁻¹ * A h = 1 := inv_mul_hom A h
  -- the operator of the target
  have hAX : A h * (X₀ * N₀) * (B h)ᵀ = A h * X₀ * A h⁻¹ * κ * N₀ := by
    rw [Matrix.mul_assoc _ κ N₀, ← e]
    calc A h * (X₀ * N₀) * (B h)ᵀ = A h * X₀ * (A h⁻¹ * A h) * N₀ * (B h)ᵀ := by
          rw [hA2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hYe : Y = A h * X₀ * A h⁻¹ * κ + s + Yj := by
    refine op_cancel hS ?_
    rw [hY, con_add, con_add]
    show con (act Cm A B h T) ((Cm h⁻¹)ᵀ *ᵥ v.1) +
      (con j₁ (actG Cm A h v).1 + con j₂ (actG Cm A h v).1) = _
    rw [con_act, es, ← hYj, ← hX₀, hAX]
    simp only [Matrix.add_mul]
    abel
  have h0 : P' * Yj * P' = 0 := pvG_null hv' h₂ hYj
  have hκP : κ * P' = P' * κ := pvG_comm hv' hκ
  have hsP : s * P' = P' * s := pvG_comm hv' hs
  have hPP : P' * P' = P' := pvG_idem' hv'
  have t1 : P' * (A h * X₀ * A h⁻¹ * κ) * P' = A h * (P * X₀ * P) * A h⁻¹ * κ := by
    calc P' * (A h * X₀ * A h⁻¹ * κ) * P' = P' * (A h * X₀ * A h⁻¹) * (κ * P') := by
          simp only [Matrix.mul_assoc]
      _ = P' * (A h * X₀ * A h⁻¹) * (P' * κ) := by rw [hκP]
      _ = A h * P * (A h⁻¹ * A h) * X₀ * (A h⁻¹ * A h) * P * A h⁻¹ * κ := by
          rw [hP']; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have t2 : P' * s * P' = s * P' := by
    rw [← hsP, Matrix.mul_assoc, hPP]
  -- the projected operator of the target
  have hD : P' * Y * P' = A h * (P * X₀ * P) * A h⁻¹ * κ + s * P' := by
    rw [hYe, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h0, add_zero, t1, t2]
  -- the image of the source observation
  have hL : A h * (P * X₀ * P * N₀) * (B h)ᵀ = A h * (P * X₀ * P) * A h⁻¹ * κ * N₀ := by
    rw [Matrix.mul_assoc _ κ N₀, ← e]
    calc A h * (P * X₀ * P * N₀) * (B h)ᵀ = A h * (P * X₀ * P) * (A h⁻¹ * A h) * N₀ * (B h)ᵀ := by
          rw [hA2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hL, hD, Matrix.add_mul, sub_add_cancel_left]
  exact ⟨-s, (commSub D A).neg_mem hs, by rw [Matrix.neg_mul, Matrix.neg_mul]⟩

end Setting

end GroupIso.W21PGL
