import GroupIso.ThreeTensor.Algebras

/-!
# Projected contractions: the marks of the self-dual pattern

The marks and projections of `tensor:removing-pairing-terms-from-marked-contractions`, for a nondegenerate reflexive form `b` on an
`𝔽`-space `A` that is `𝔽`-linear in its first argument (alternating, symmetric or Hermitian; the
Hermitian form is linear in its first argument, `tensor:pairing-coordinate-formulas`):

> For `x ≠ 0`, choose a nondegenerate `𝔽`-subspace `E ≤ A` of dimension at most two containing
> `x`. If `b(x, x) ≠ 0`, use `E = 𝔽x`. Otherwise choose `y` with `b(x, y) ≠ 0` and use
> `E = ⟨x, y⟩_𝔽`. [...] each mark is represented by a pair `(x, y)`, using `y = x` for the
> one-dimensional case. Let `P_v` be the orthogonal projection onto `E^⊥`. It is `𝔽`-linear and
> self-adjoint for `q₀`.

* `ReflForm`: the properties of `b` used (biadditive, `𝔽`-linear in the first argument, its zeros
  preserved by scalars in the second argument, reflexive orthogonality);
* `markProj b x y`: the projection along `E` onto `E^⊥ = {w : b(w, e) = 0, e ∈ E}`, given by
  explicit formulas (`IsMark b x y`: `y = x` with `b(x, x) ≠ 0`, or `b(x, x) = 0 ≠ b(y, x)`);
* `markProj_idem`, `ker_markProj_le`, `finrank_ker_markProj_le`, `b_markProj_left`,
  `b_markProj_right`, `markProj_adjoint`: it is idempotent, its kernel lies in `E` (so has
  `F_p`-dimension at most `2f`), `b(x, P w) = 0`, and `b(P u, w) = b(u, P w)` (so `P` is
  self-adjoint for `q₀ = tr ∘ b`);
* `exists_mark`: every nonzero `x` has a mark when `b` is nondegenerate.

Not a numbered environment; the setting of `tensor:projected-pairing-contractions`.
-/

namespace GroupIso.W17Paired

open Module

variable {𝔽 A : Type*} [Field 𝔽] [AddCommGroup A] [Module 𝔽 A]

/-- **The properties of the form `b` used for the marks** (`tensor:pairing-coordinate-formulas`): biadditive,
`𝔽`-linear in its first argument, `b(u, w) = 0 → b(u, t w) = 0` (true for bilinear and for
sesquilinear forms), and reflexive orthogonality `b(u, w) = 0 ↔ b(w, u) = 0` (true for
alternating, symmetric and Hermitian forms). -/
structure ReflForm (b : A → A → 𝔽) : Prop where
  add_left : ∀ u u' w, b (u + u') w = b u w + b u' w
  smul_left : ∀ (t : 𝔽) u w, b (t • u) w = t * b u w
  add_right : ∀ u w w', b u (w + w') = b u w + b u w'
  smul_right : ∀ (t : 𝔽) u w, b u w = 0 → b u (t • w) = 0
  refl : ∀ u w, b u w = 0 → b w u = 0

variable {b : A → A → 𝔽} (hb : ReflForm b)

/-- The `𝔽`-linear functional `w ↦ b(w, x)`. -/
def bLeft (hb : ReflForm b) (x : A) : A →ₗ[𝔽] 𝔽 where
  toFun w := b w x
  map_add' u u' := hb.add_left u u' x
  map_smul' t u := hb.smul_left t u x

theorem ReflForm.zero_left (hb : ReflForm b) (w : A) : b 0 w = 0 := by
  have := hb.add_left 0 0 w
  simp only [add_zero] at this
  exact left_eq_add.mp this

/-- **A mark** `(x, y)` (`tensor:removing-pairing-terms-from-marked-contractions`): `x ≠ 0` and either `y = x` with `b(x, x) ≠ 0`
(`E = 𝔽x`), or `b(x, x) = 0` and `b(y, x) ≠ 0` (`E = ⟨x, y⟩`). -/
def IsMark (b : A → A → 𝔽) (x y : A) : Prop :=
  x ≠ 0 ∧ ((b x x ≠ 0 ∧ y = x) ∨ (b x x = 0 ∧ b y x ≠ 0))

/-- The coefficient of `y` in the two-dimensional projection: `β(w) = b(w, x) / b(y, x)`. -/
noncomputable def coefY (hb : ReflForm b) (x y : A) : A →ₗ[𝔽] 𝔽 := (b y x)⁻¹ • bLeft hb x

/-- The coefficient of `x` in the two-dimensional projection:
`α(w) = (b(w, y) - β(w) b(y, y)) / b(x, y)`. -/
noncomputable def coefX (hb : ReflForm b) (x y : A) : A →ₗ[𝔽] 𝔽 :=
  (b x y)⁻¹ • (bLeft hb y - b y y • coefY hb x y)

open Classical in
/-- **The projection of the mark `(x, y)`** onto `E^⊥` along `E` (`tensor:removing-pairing-terms-from-marked-contractions`):
`w - (b(w, x) / b(x, x)) x` when `b(x, x) ≠ 0`, and `w - α(w) x - β(w) y` otherwise, with
`b(P w, x) = b(P w, y) = 0`. -/
noncomputable def markProj (hb : ReflForm b) (x y : A) : A →ₗ[𝔽] A :=
  if b x x ≠ 0 then LinearMap.id - ((b x x)⁻¹ • bLeft hb x).smulRight x
  else LinearMap.id - (coefX hb x y).smulRight x - (coefY hb x y).smulRight y

variable (𝔽) in
/-- The subspace `E = ⟨x, y⟩_𝔽` of a mark (`E = 𝔽 x` when `y = x`). -/
def markE (x y : A) : Submodule 𝔽 A := Submodule.span 𝔽 {x, y}

theorem markProj_one {x y : A} (h : b x x ≠ 0) (w : A) :
    markProj hb x y w = w - (b w x / b x x) • x := by
  simp [markProj, h, bLeft, div_eq_inv_mul]

theorem markProj_two {x y : A} (h : b x x = 0) (w : A) :
    markProj hb x y w = w - coefX hb x y w • x - coefY hb x y w • y := by
  simp [markProj, h]

/-- **`P w` is orthogonal to `E`** (on the left): `b(P w, x) = 0`, and `b(P w, y) = 0` for a
mark. -/
theorem b_markProj_x {x y : A} (hm : IsMark b x y) (w : A) : b (markProj hb x y w) x = 0 := by
  rcases hm.2 with ⟨h, -⟩ | ⟨h, h'⟩
  · rw [markProj_one hb h, sub_eq_add_neg, hb.add_left, ← neg_smul, hb.smul_left]
    field_simp
    ring
  · rw [markProj_two hb h, sub_eq_add_neg, sub_eq_add_neg, hb.add_left, hb.add_left, ← neg_smul,
      ← neg_smul, hb.smul_left, hb.smul_left, h]
    simp only [coefY, LinearMap.smul_apply, bLeft, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    field_simp
    ring

theorem b_markProj_y {x y : A} (hm : IsMark b x y) (w : A) : b (markProj hb x y w) y = 0 := by
  rcases hm.2 with ⟨h, rfl⟩ | ⟨h, h'⟩
  · exact b_markProj_x hb hm w
  · have hxy : b x y ≠ 0 := fun e => h' (hb.refl _ _ e)
    rw [markProj_two hb h, sub_eq_add_neg, sub_eq_add_neg, hb.add_left, hb.add_left, ← neg_smul,
      ← neg_smul, hb.smul_left, hb.smul_left]
    simp only [coefX, coefY, LinearMap.smul_apply, LinearMap.sub_apply, bLeft, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul]
    field_simp
    ring

/-- `w - P w ∈ E`. -/
theorem sub_markProj_mem (x y w : A) : w - markProj hb x y w ∈ markE 𝔽 x y := by
  by_cases h : b x x ≠ 0
  · rw [markProj_one hb h, sub_sub_cancel]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  · rw [markProj_two hb (not_not.1 h), sub_sub, sub_sub_cancel]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

include hb in
/-- Vectors orthogonal (on the left) to `x` and `y` are orthogonal to `E`. -/
theorem b_left_markE {u x y : A} (hx : b u x = 0) (hy : b u y = 0) {e : A} (he : e ∈ markE 𝔽 x y) :
    b u e = 0 := by
  induction he using Submodule.span_induction with
  | mem e he =>
    rcases he with rfl | rfl
    · exact hx
    · exact hy
  | zero => exact hb.refl _ _ (hb.zero_left u)
  | add e e' _ _ h h' => rw [hb.add_right, h, h', add_zero]
  | smul t e _ h => exact hb.smul_right t u e h

include hb in
/-- Vectors orthogonal (on the right) to `x` and `y` are orthogonal to `E`. -/
theorem b_right_markE {w x y : A} (hx : b x w = 0) (hy : b y w = 0) {e : A} (he : e ∈ markE 𝔽 x y) :
    b e w = 0 := by
  induction he using Submodule.span_induction with
  | mem e he =>
    rcases he with rfl | rfl
    · exact hx
    · exact hy
  | zero => exact hb.zero_left w
  | add e e' _ _ h h' => rw [hb.add_left, h, h', add_zero]
  | smul t e _ h => rw [hb.smul_left, h, mul_zero]

/-- **`b(x, P w) = 0`** (`tensor:projected-pairing-contractions`: the pairing terms containing `b(x, P_v y)` vanish). -/
theorem b_markProj_left {x y : A} (hm : IsMark b x y) (w : A) : b x (markProj hb x y w) = 0 :=
  hb.refl _ _ (b_markProj_x hb hm w)

/-- `P w` is orthogonal to `E` on both sides. -/
theorem b_markE_markProj {x y : A} (hm : IsMark b x y) (w : A) {e : A} (he : e ∈ markE 𝔽 x y) :
    b e (markProj hb x y w) = 0 :=
  b_right_markE hb (b_markProj_left hb hm w) (hb.refl _ _ (b_markProj_y hb hm w)) he

theorem b_markProj_markE {x y : A} (hm : IsMark b x y) (u : A) {e : A} (he : e ∈ markE 𝔽 x y) :
    b (markProj hb x y u) e = 0 :=
  b_left_markE hb (b_markProj_x hb hm u) (b_markProj_y hb hm u) he

/-- **The projection is idempotent**: `P w` is already orthogonal to `E`, so its coefficients
vanish. -/
theorem markProj_idem {x y : A} (hm : IsMark b x y) (w : A) :
    markProj hb x y (markProj hb x y w) = markProj hb x y w := by
  have h1 := b_markProj_x hb hm w
  have h2 := b_markProj_y hb hm w
  by_cases h : b x x ≠ 0
  · rw [markProj_one hb h (markProj hb x y w), h1, zero_div, zero_smul, sub_zero]
  · rw [markProj_two hb (not_not.1 h) (markProj hb x y w)]
    simp only [coefX, coefY, LinearMap.smul_apply, LinearMap.sub_apply, bLeft, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul, h1, h2]
    simp

/-- **The kernel of the projection lies in `E`.** -/
theorem ker_markProj_le (x y : A) : LinearMap.ker (markProj hb x y) ≤ markE 𝔽 x y := by
  intro w hw
  have := sub_markProj_mem hb x y w
  rwa [LinearMap.mem_ker.1 hw, sub_zero] at this

/-- **`P` is self-adjoint for `b`**: `b(P u, w) = b(P u, P w) = b(u, P w)` (so for
`q₀ = tr ∘ b`, `tensor:removing-pairing-terms-from-marked-contractions`). -/
theorem markProj_adjoint {x y : A} (hm : IsMark b x y) (u w : A) :
    b (markProj hb x y u) w = b u (markProj hb x y w) := by
  have e1 : b (markProj hb x y u) w = b (markProj hb x y u) (markProj hb x y w) := by
    have := hb.add_right (markProj hb x y u) (markProj hb x y w) (w - markProj hb x y w)
    rw [add_sub_cancel, b_markProj_markE hb hm u (sub_markProj_mem hb x y w), add_zero] at this
    exact this
  have e2 : b u (markProj hb x y w) = b (markProj hb x y u) (markProj hb x y w) := by
    have := hb.add_left (markProj hb x y u) (u - markProj hb x y u) (markProj hb x y w)
    rw [add_sub_cancel, b_markE_markProj hb hm w (sub_markProj_mem hb x y u), add_zero] at this
    exact this
  rw [e1, e2]

omit [Module 𝔽 A] in
/-- **Every nonzero vector has a mark** (`tensor:removing-pairing-terms-from-marked-contractions`) when `b` is nondegenerate. -/
theorem exists_mark (hnd : ∀ x : A, x ≠ 0 → ∃ y, b y x ≠ 0) {x : A} (hx : x ≠ 0) :
    ∃ y, IsMark b x y := by
  by_cases h : b x x = 0
  · obtain ⟨y, hy⟩ := hnd x hx
    exact ⟨y, hx, Or.inr ⟨h, hy⟩⟩
  · exact ⟨x, hx, Or.inl ⟨h, rfl⟩⟩

/-- **The kernel of the projection has `F_p`-dimension at most `2f`** (`dim_𝔽 E ≤ 2`,
`tensor:removing-pairing-terms-from-marked-contractions`, `tensor:projected-pairing-contractions`). -/
theorem finrank_ker_markProj_le (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) 𝔽] [Module (ZMod p) A]
    [IsScalarTower (ZMod p) 𝔽 A] [Module.Finite (ZMod p) 𝔽] (x y : A) :
    finrank (ZMod p) (LinearMap.ker ((markProj hb x y).restrictScalars (ZMod p))) ≤
      2 * finrank (ZMod p) 𝔽 := by
  let g : (𝔽 × 𝔽) →ₗ[ZMod p] A :=
    { toFun := fun st => st.1 • x + st.2 • y
      map_add' := fun s t => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun c s => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_assoc, RingHom.id_apply, smul_add] }
  have hle : LinearMap.ker ((markProj hb x y).restrictScalars (ZMod p)) ≤ LinearMap.range g := by
    intro w hw
    obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 (ker_markProj_le hb x y hw)
    exact ⟨(s, t), hst⟩
  refine (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le g).trans ?_)
  rw [Module.finrank_prod]
  omega

end GroupIso.W17Paired
