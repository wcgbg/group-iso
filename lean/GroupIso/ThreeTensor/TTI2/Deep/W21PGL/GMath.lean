import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupMath

/-!
# The mixed general-linear pattern: marks `(x, φ)` and their projected tuple algebras

The marks of the mixed general-linear pattern of `tensor:affine-reduction` (`tensor:mixed-general-linear-pattern`: "A mark is `(x, φ)` with `x ≠ 0`, `φ ∈ Hom_𝔽(A, 𝔽)` and `φ(x) = 1`. Use
`P_{x,φ} = I - x ⊗ φ`, `D_{j,T,(x,φ)} = P_{x,φ} M_{j,T}(x) P_{x,φ}` ... the term `β_j(P_{x,φ} y) x`
is killed by the left projection ... Naturality of `P_{x,φ}` under the given natural and dual
actions replaces self-adjointness"), in the abstract setting of
`TTI2/Deep/W18Paired/TupMath.lean` (slices along one argument `i`, the pairing `N₀` of the other
two arguments `j`, `l`, the insertions `Jl`, `Jj` of the other pairs).

In this pattern exactly one other pair is paired, so exactly one of the insertion families is
nonzero. If it is `Jl`, the contractions at a mark `ξ` have their columns in the `𝔽`-line `U_ξ`
(the paper's `𝔽 x`), and the projection needs a complementary `𝕂`-stable hyperplane: the kernel
`ker_𝕂 ψ` of the `𝔽`-linear functional determined by a prime-field functional `ψ` on `V_j` (the
paper's `ker φ`). If it is `Jj`, the contractions vanish on the hyperplane `N₀ W_ξ`, and the
projection needs a complementary `𝔽`-line `𝕂 u`. A mark is therefore a triple `v = (ξ, u, ψ)`:

* `kSpan D A u = 𝕂 u`, `kerK D A ψ = {w : ψ(k w) = 0 for all k ∈ 𝕂}`;
* `UvG v = U_ξ + 𝕂 u`, `XvG v = N₀ W_ξ ∩ ker_𝕂 ψ`, `pvG v` the projection onto `XvG v` along
  `UvG v`;
* `ShO o v`: the shape of the marks of the orientation (`u = 0` when `o`, the case `Jl`;
  `ψ = 0` otherwise);
* `AdmG o`: the shape, and `UvG v`, `XvG v` complementary and stable under `𝕂`;
* `actG`: the action `h · (ξ, u, ψ) = (Cm(h⁻¹)ᵀ ξ, A(h) u, A(h⁻¹)ᵀ ψ)`; `pvG_act`:
  `P_{h v} = A(h) P_v A(h)⁻¹` (the naturality of `tensor:mixed-general-linear-pattern`);
* `pvG_comm`, `pvG_null`: `P_v` commutes with `𝕂` and kills the insertions of the other pair
  (`tensor:mixed-general-linear-pattern`);
* `tAlgG`, `TPassG`, `TFailG`: the projected tuple algebras `alg(𝕂, P_v, P_v M_T(ξ_v) P_v)`, the
  tuple test and a failing triple (`tensor:affine-reduction`);
* `tAlgG_addJ`, `tAlgG_act`, `tFailG_addJ`, `tFailG_act`: the invariance under the pairing
  submodule and the action (`tensor:affine-reduction`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix Module GroupIso.W16Jz
open GroupIso.W17Bal (Ten con act Setting InJ con_add exists_kappa conj_mem_comm con_mem_pair
  exists_scalar mark_surj con_act conjAH conjAH_apply QPass qpass_map_iff kappa_unit)
open GroupIso.W18Paired (IsProj prj isProj_prj prj_eq isProj_U isProj_X isProj_conj
  mat_ext_mulVec Uof Wof Oth InJ2 inJ2_neg mulVecLin_injective Uof_act Wof_act act_mul act_one
  exists_op op_cancel stab_map)

variable {K : Type*} [Field K] {G : Type*} [Group G] {m a b : ℕ}

/-! ### The subspaces of a mark -/

/-- A mark `(ξ, u, ψ)`: a mark `ξ` of the argument `i`, a vector `u` and a functional `ψ` of
`V_j`. -/
abbrev MG (K : Type*) (m a : ℕ) := (Fin m → K) × (Fin a → K) × (Fin a → K)

/-- **The `𝔽`-line `𝕂 u`.** -/
def kSpan (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (u : Fin a → K) :
    Submodule K (Fin a → K) :=
  Submodule.span K {w | ∃ k ∈ commSub D A, w = k *ᵥ u}

/-- **The `𝔽`-hyperplane `ker_𝕂 ψ`**: the largest `𝕂`-stable subspace of `ker ψ`. -/
def kerK (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (ψ : Fin a → K) :
    Submodule K (Fin a → K) where
  carrier := {w | ∀ k ∈ commSub D A, ψ ⬝ᵥ (k *ᵥ w) = 0}
  add_mem' := fun {w w'} hw hw' k hk => by
    rw [Matrix.mulVec_add, dotProduct_add, hw k hk, hw' k hk, add_zero]
  zero_mem' := fun k _ => by rw [Matrix.mulVec_zero, dotProduct_zero]
  smul_mem' := fun c w hw k hk => by
    rw [Matrix.mulVec_smul, dotProduct_smul, hw k hk, smul_zero]

theorem mem_kerK {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) K} {ψ w : Fin a → K} :
    w ∈ kerK D A ψ ↔ ∀ k ∈ commSub D A, ψ ⬝ᵥ (k *ᵥ w) = 0 := Iff.rfl

/-- **The subspace `U_v = U_ξ + 𝕂 u`.** -/
def UvG (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (Jl : Set (Ten K m a b))
    (v : MG K m a) : Submodule K (Fin a → K) :=
  Uof Jl v.1 ⊔ kSpan D A v.2.1

/-- **The subspace `X_v = N₀ W_ξ ∩ ker_𝕂 ψ`.** -/
def XvG (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (Jj : Set (Ten K m a b))
    (N₀ : Matrix (Fin a) (Fin b) K) (v : MG K m a) : Submodule K (Fin a → K) :=
  (Wof Jj v.1).map N₀.mulVecLin ⊓ kerK D A v.2.2

/-- **The shape of the marks of an orientation**: `u = 0` when the other pair is inserted at `l`
(`o = true`), `ψ = 0` when it is inserted at `j`. -/
def ShO (o : Bool) (v : MG K m a) : Prop := if o then v.2.1 = 0 else v.2.2 = 0

/-- **An admissible mark**: of the shape `o`, with `U_v` and `X_v` complementary and stable under
`𝕂`. -/
structure AdmG (o : Bool) (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K)
    (Jl Jj : Set (Ten K m a b)) (N₀ : Matrix (Fin a) (Fin b) K) (v : MG K m a) : Prop where
  sh : ShO o v
  disj : UvG D A Jl v ⊓ XvG D A Jj N₀ v = ⊥
  sup : UvG D A Jl v ⊔ XvG D A Jj N₀ v = ⊤
  stabU : ∀ k ∈ commSub D A, ∀ u ∈ UvG D A Jl v, k *ᵥ u ∈ UvG D A Jl v
  stabX : ∀ k ∈ commSub D A, ∀ x ∈ XvG D A Jj N₀ v, k *ᵥ x ∈ XvG D A Jj N₀ v

/-- **The projection `P_v`** onto `X_v` along `U_v` (the paper's `P_{x,φ} = I - x ⊗ φ`). -/
noncomputable def pvG (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K)
    (Jl Jj : Set (Ten K m a b)) (N₀ : Matrix (Fin a) (Fin b) K) (v : MG K m a) :
    Matrix (Fin a) (Fin a) K :=
  prj (UvG D A Jl v) (XvG D A Jj N₀ v)

variable {o : Bool} {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) K}
  {B : G →* Matrix (Fin b) (Fin b) K} {Cm : G →* Matrix (Fin m) (Fin m) K}
  {Jl Jj : Set (Ten K m a b)} {N₀ : Matrix (Fin a) (Fin b) K}

theorem isProj_pvG {v : MG K m a} (hv : AdmG o D A Jl Jj N₀ v) :
    IsProj (UvG D A Jl v) (XvG D A Jj N₀ v) (pvG D A Jl Jj N₀ v) :=
  isProj_prj hv.disj hv.sup

/-- **`P_v` commutes with `𝕂`** for an admissible mark. -/
theorem pvG_comm {v : MG K m a} (hv : AdmG o D A Jl Jj N₀ v) {k : Matrix (Fin a) (Fin a) K}
    (hk : k ∈ commSub D A) : k * pvG D A Jl Jj N₀ v = pvG D A Jl Jj N₀ v * k := by
  have hP := isProj_pvG hv
  refine mat_ext_mulVec fun w => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have e : k *ᵥ w = k *ᵥ (pvG D A Jl Jj N₀ v *ᵥ w) + k *ᵥ (w - pvG D A Jl Jj N₀ v *ᵥ w) := by
    rw [← Matrix.mulVec_add, add_sub_cancel]
  rw [e, Matrix.mulVec_add, isProj_X hv.disj hP (hv.stabX k hk _ (hP w).1),
    isProj_U hv.disj hP (hv.stabU k hk _ (hP w).2), add_zero]

/-- **The projection kills the contractions of the other pairs** (`tensor:mixed-general-linear-pattern`: "the term
`β_j(P_{x,φ} y) x` is killed by the left projection"): `P_v Y P_v = 0` when `Y N₀ = j(ξ)` for `j`
with `Oth Jl Jj j` and `ξ = v.1`. -/
theorem pvG_null {v : MG K m a} (hv : AdmG o D A Jl Jj N₀ v) {j : Ten K m a b}
    (hj : Oth Jl Jj j) {Y : Matrix (Fin a) (Fin a) K} (hY : Y * N₀ = con j v.1) :
    pvG D A Jl Jj N₀ v * Y * pvG D A Jl Jj N₀ v = 0 := by
  have hP := isProj_pvG hv
  refine mat_ext_mulVec fun w => ?_
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  obtain ⟨u, hu, hu'⟩ := (Submodule.mem_inf.1 (hP w).1).1
  rw [← hu']
  simp only [Matrix.mulVecLin_apply]
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hY, ← Matrix.mulVec_mulVec]
  exact isProj_U hv.disj hP (Submodule.mem_sup_left (hj v.1 u hu))

/-! ### The tuple algebras -/

/-- **The generators other than `𝕂`** of the algebra of a triple `V` of marks: the projections
`P_v` and the projected operators `P_v M P_v`, `M N₀ = T(ξ_v)`. -/
def pSetG (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (Jl Jj : Set (Ten K m a b))
    (N₀ : Matrix (Fin a) (Fin b) K) (T : Ten K m a b) (V : Fin 3 → MG K m a) :
    Set (Matrix (Fin a) (Fin a) K) :=
  {M | ∃ k, M = pvG D A Jl Jj N₀ (V k)} ∪
    {M | ∃ k, ∃ X : Matrix (Fin a) (Fin a) K, X * N₀ = con T (V k).1 ∧
      M = pvG D A Jl Jj N₀ (V k) * X * pvG D A Jl Jj N₀ (V k)}

/-- **The projected tuple algebra** `B_{T,𝒱} = alg(𝕂, P_v, P_v M_T(ξ_v) P_v : v ∈ 𝒱)` (`tensor:removing-pairing-terms-from-marked-contractions` with the marks of `tensor:mixed-general-linear-pattern`). -/
def tAlgG (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (Jl Jj : Set (Ten K m a b))
    (N₀ : Matrix (Fin a) (Fin b) K) (T : Ten K m a b) (V : Fin 3 → MG K m a) :
    Subalgebra K (Matrix (Fin a) (Fin a) K) :=
  Algebra.adjoin K ((commSub D A : Set (Matrix (Fin a) (Fin a) K)) ∪ pSetG D A Jl Jj N₀ T V)

/-- All marks of the triple are admissible. -/
def AdmVG (o : Bool) (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K)
    (Jl Jj : Set (Ten K m a b)) (N₀ : Matrix (Fin a) (Fin b) K) (V : Fin 3 → MG K m a) : Prop :=
  ∀ k, AdmG o D A Jl Jj N₀ (V k)

/-- **A triple passes the test**: if its marks are admissible, its algebra has a field quotient
whose annihilator has dimension at least `need`. -/
def TPassG (o : Bool) (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K)
    (Jl Jj : Set (Ten K m a b)) (N₀ : Matrix (Fin a) (Fin b) K) (need : ℕ) (T : Ten K m a b)
    (V : Fin 3 → MG K m a) : Prop :=
  AdmVG o D A Jl Jj N₀ V → QPass need (tAlgG D A Jl Jj N₀ T V)

/-- **Some triple fails the test** (`tensor:affine-reduction`: "a tuple without a sufficiently large
field quotient"). -/
def TFailG (o : Bool) (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K)
    (Jl Jj : Set (Ten K m a b)) (N₀ : Matrix (Fin a) (Fin b) K) (need : ℕ) (T : Ten K m a b) :
    Prop :=
  ∃ V, ¬ TPassG o D A Jl Jj N₀ need T V

/-! ### The pairing submodule -/

section Setting

variable (hS : Setting D A B N₀)
include hS

/-- The algebra of `T + j` lies in that of `T`. -/
theorem tAlgG_le_addJ {T j : Ten K m a b} (hj : InJ2 A B D Jl Jj j) {V : Fin 3 → MG K m a}
    (hV : AdmVG o D A Jl Jj N₀ V) : tAlgG D A Jl Jj N₀ (T + j) V ≤ tAlgG D A Jl Jj N₀ T V := by
  refine Algebra.adjoin_le ?_
  rintro M (hM | ⟨k, rfl⟩ | ⟨k, X', hX', rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hM)
  · exact Algebra.subset_adjoin (Or.inr (Or.inl ⟨k, rfl⟩))
  · obtain ⟨j₁, j₂, h₁, h₂, rfl⟩ := hj
    obtain ⟨s, hs, e⟩ := exists_scalar hS (con_mem_pair h₁ (V k).1)
    obtain ⟨X, hX⟩ := exists_op hS (con T (V k).1)
    have hY : (X' - X - s) * N₀ = con j₂ (V k).1 := by
      rw [Matrix.sub_mul, Matrix.sub_mul, hX', hX, con_add, con_add, e]; abel
    have h0 := pvG_null (hV k) h₂ hY
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, sub_sub, sub_eq_zero] at h0
    rw [h0]
    have hP : pvG D A Jl Jj N₀ (V k) ∈ tAlgG D A Jl Jj N₀ T V :=
      Algebra.subset_adjoin (Or.inr (Or.inl ⟨k, rfl⟩))
    have hs' : s ∈ tAlgG D A Jl Jj N₀ T V := Algebra.subset_adjoin (Or.inl hs)
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin (Or.inr (Or.inr ⟨k, X, hX, rfl⟩)))
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hP hs') hP)

/-- **The projected tuple algebras are unchanged by the pairing submodule** (`tensor:mixed-general-linear-pattern`: "The added pairing term changes this operator by `α_j(x) P_{x,φ}`"). -/
theorem tAlgG_addJ {T j : Ten K m a b} (hj : InJ2 A B D Jl Jj j) {V : Fin 3 → MG K m a}
    (hV : AdmVG o D A Jl Jj N₀ V) : tAlgG D A Jl Jj N₀ (T + j) V = tAlgG D A Jl Jj N₀ T V := by
  refine le_antisymm (tAlgG_le_addJ hS hj hV) ?_
  have := tAlgG_le_addJ hS (T := T + j) (inJ2_neg hj) hV
  rwa [add_neg_cancel_right] at this

/-- **A failing triple is unchanged by the pairing submodule.** -/
theorem tFailG_addJ {need : ℕ} {T j : Ten K m a b} (hj : InJ2 A B D Jl Jj j) :
    TFailG o D A Jl Jj N₀ need (T + j) ↔ TFailG o D A Jl Jj N₀ need T :=
  exists_congr fun _ => not_congr (imp_congr_right fun hV => by rw [tAlgG_addJ hS hj hV])

/-! ### The subspaces under the action -/

/-- `A(h⁻¹) k A(h)` lies in `𝕂` for `k ∈ 𝕂`. -/
theorem conj_mem_comm' (h : G) {k : Matrix (Fin a) (Fin a) K} (hk : k ∈ commSub D A) :
    A h⁻¹ * k * A h ∈ commSub D A := by
  have := conj_mem_comm hS h⁻¹ hk
  rwa [inv_inv] at this

/-- **The line `𝕂 u` is carried by `A(h)`.** -/
theorem kSpan_act (h : G) (u : Fin a → K) :
    kSpan D A (A h *ᵥ u) = (kSpan D A u).map (A h).mulVecLin := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨(A h⁻¹ * k * A h) *ᵥ u, Submodule.subset_span ⟨_, conj_mem_comm' hS h hk, rfl⟩, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, mul_inv_hom,
      Matrix.one_mul]
  · rw [kSpan, Submodule.map_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨A h * k * A h⁻¹, conj_mem_comm hS h hk, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, inv_mul_hom,
      Matrix.mul_one]

/-- **The hyperplane `ker_𝕂 ψ` is carried by `A(h)`** when `ψ` moves by `A(h⁻¹)ᵀ`. -/
theorem kerK_act (h : G) (ψ : Fin a → K) :
    kerK D A ((A h⁻¹)ᵀ *ᵥ ψ) = (kerK D A ψ).map (A h).mulVecLin := by
  have key : ∀ (k : Matrix (Fin a) (Fin a) K) (w : Fin a → K),
      ((A h⁻¹)ᵀ *ᵥ ψ) ⬝ᵥ (k *ᵥ w) = ψ ⬝ᵥ ((A h⁻¹ * k * A h) *ᵥ (A h⁻¹ *ᵥ w)) := by
    intro k w
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, mul_inv_hom, Matrix.mul_one]
  apply le_antisymm
  · intro w hw
    refine ⟨A h⁻¹ *ᵥ w, fun k hk => ?_, ?_⟩
    · have := hw (A h * k * A h⁻¹) (conj_mem_comm hS h hk)
      rw [key] at this
      have e : A h⁻¹ * (A h * k * A h⁻¹) * A h = k := by
        simp only [← Matrix.mul_assoc, inv_mul_hom, Matrix.one_mul]
        rw [Matrix.mul_assoc, inv_mul_hom, Matrix.mul_one]
      rwa [e] at this
    · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, mul_inv_hom, Matrix.one_mulVec]
  · rintro _ ⟨w, hw, rfl⟩ k hk
    rw [key]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, inv_mul_hom, Matrix.mul_one]
    exact hw _ (conj_mem_comm' hS h hk)

end Setting

/-- **The action on marks**: `h · (ξ, u, ψ) = (Cm(h⁻¹)ᵀ ξ, A(h) u, A(h⁻¹)ᵀ ψ)`. -/
def actG (Cm : G →* Matrix (Fin m) (Fin m) K) (A : G →* Matrix (Fin a) (Fin a) K) (h : G)
    (v : MG K m a) : MG K m a :=
  ((Cm h⁻¹)ᵀ *ᵥ v.1, A h *ᵥ v.2.1, (A h⁻¹)ᵀ *ᵥ v.2.2)

theorem actG_inv (h : G) (v : MG K m a) : actG Cm A h⁻¹ (actG Cm A h v) = v := by
  obtain ⟨ξ, u, ψ⟩ := v
  refine Prod.ext (mark_surj Cm h⁻¹ ξ) (Prod.ext ?_ ?_)
  · show A h⁻¹ *ᵥ (A h *ᵥ u) = u
    rw [Matrix.mulVec_mulVec, inv_mul_hom, Matrix.one_mulVec]
  · show (A h⁻¹⁻¹)ᵀ *ᵥ ((A h⁻¹)ᵀ *ᵥ ψ) = ψ
    rw [inv_inv, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, inv_mul_hom, Matrix.transpose_one,
      Matrix.one_mulVec]

theorem actG_inv' (h : G) (v : MG K m a) : actG Cm A h (actG Cm A h⁻¹ v) = v := by
  have := actG_inv (Cm := Cm) (A := A) h⁻¹ v
  rwa [inv_inv] at this

theorem shO_act (h : G) {v : MG K m a} (hv : ShO o v) : ShO o (actG Cm A h v) := by
  cases o
  · simp only [ShO, Bool.false_eq_true, ite_false] at hv ⊢
    show (A h⁻¹)ᵀ *ᵥ v.2.2 = 0
    rw [hv, Matrix.mulVec_zero]
  · simp only [ShO, ite_true] at hv ⊢
    show A h *ᵥ v.2.1 = 0
    rw [hv, Matrix.mulVec_zero]

section Act

variable (hJl : ∀ h, ∀ T ∈ Jl, act Cm A B h T ∈ Jl) (hJj : ∀ h, ∀ T ∈ Jj, act Cm A B h T ∈ Jj)
  (hS : Setting D A B N₀)

include hJl hS in
theorem UvG_act (h : G) (v : MG K m a) :
    UvG D A Jl (actG Cm A h v) = (UvG D A Jl v).map (A h).mulVecLin := by
  rw [UvG, UvG, actG, Uof_act hJl h, kSpan_act hS h, Submodule.map_sup]

include hJj hS in
theorem XvG_act (h : G) {v : MG K m a} (hv : AdmG o D A Jl Jj N₀ v) :
    XvG D A Jj N₀ (actG Cm A h v) = (XvG D A Jj N₀ v).map (A h).mulVecLin := by
  obtain ⟨κ, hκ, κ', hκ', e, h1, h2⟩ := kappa_unit hS h⁻¹
  have e' : N₀ * (B h⁻¹)ᵀ = A h * κ * N₀ := by
    rw [Matrix.mul_assoc, ← e]
    simp only [← Matrix.mul_assoc, mul_inv_hom, Matrix.one_mul]
  have hW : (Wof Jj (actG Cm A h v).1).map N₀.mulVecLin =
      ((Wof Jj v.1).map N₀.mulVecLin).map (A h * κ).mulVecLin := by
    show (Wof Jj ((Cm h⁻¹)ᵀ *ᵥ v.1)).map N₀.mulVecLin = _
    rw [Wof_act hJj h, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, e']
  have hKe : kerK D A (actG Cm A h v).2.2 =
      ((kerK D A v.2.2).map κ.mulVecLin).map (A h).mulVecLin := by
    show kerK D A ((A h⁻¹)ᵀ *ᵥ v.2.2) = _
    rw [kerK_act hS h]
    congr 1
    apply le_antisymm
    · intro w hw
      refine ⟨κ' *ᵥ w, fun k hk => ?_, ?_⟩
      · rw [Matrix.mulVec_mulVec]
        exact hw _ (Subalgebra.mul_mem _ hk hκ')
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    · rintro _ ⟨w, hw, rfl⟩ k hk
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      exact hw _ (Subalgebra.mul_mem _ hk hκ)
  have hinjA : Function.Injective (A h).mulVecLin := mulVecLin_injective (inv_mul_hom A h)
  have hinjK : Function.Injective κ.mulVecLin := mulVecLin_injective h2
  have hmapK : (XvG D A Jj N₀ v).map κ.mulVecLin = XvG D A Jj N₀ v := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hv.stabX κ hκ x hx
    · intro x hx
      refine ⟨κ' *ᵥ x, hv.stabX κ' hκ' x hx, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  rw [XvG, hW, hKe, Matrix.mulVecLin_mul, Submodule.map_comp, ← Submodule.map_inf _ hinjA,
    ← Submodule.map_inf _ hinjK]
  congr 1

include hJl hJj hS

/-- **Admissibility is preserved by the action.** -/
theorem admG_act (h : G) {v : MG K m a} (hv : AdmG o D A Jl Jj N₀ v) :
    AdmG o D A Jl Jj N₀ (actG Cm A h v) := by
  have hinj : Function.Injective (A h).mulVecLin := mulVecLin_injective (inv_mul_hom A h)
  have hsurj : LinearMap.range (A h).mulVecLin = ⊤ := LinearMap.range_eq_top.2 fun w =>
    ⟨A h⁻¹ *ᵥ w, by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, mul_inv_hom,
      Matrix.one_mulVec]⟩
  have hU := UvG_act hJl hS h v
  have hX := XvG_act hJj hS h hv
  refine ⟨shO_act h hv.sh, ?_, ?_, ?_, ?_⟩
  · rw [hU, hX, ← Submodule.map_inf _ hinj, hv.disj, Submodule.map_bot]
  · rw [hU, hX, ← Submodule.map_sup, hv.sup, Submodule.map_top, hsurj]
  · rw [hU]; exact stab_map hS h hv.stabU
  · rw [hX]; exact stab_map hS h hv.stabX

/-- **The projections are conjugated by the action** (`tensor:mixed-general-linear-pattern`):
`P_{h v} = A(h) P_v A(h)⁻¹`. -/
theorem pvG_act (h : G) {v : MG K m a} (hv : AdmG o D A Jl Jj N₀ v) :
    pvG D A Jl Jj N₀ (actG Cm A h v) = A h * pvG D A Jl Jj N₀ v * A h⁻¹ := by
  have hv' := admG_act hJl hJj hS h hv
  refine prj_eq hv'.disj hv'.sup ?_
  rw [UvG_act hJl hS, XvG_act hJj hS h hv]
  exact isProj_conj (mul_inv_hom A h) (isProj_pvG hv)

/-- The algebra of `h·T` at the marks `h·V` lies in the conjugate of that of `T` at `V`. -/
theorem tAlgG_act_le (h : G) (T : Ten K m a b) {V : Fin 3 → MG K m a}
    (hV : AdmVG o D A Jl Jj N₀ V) :
    tAlgG D A Jl Jj N₀ (act Cm A B h T) (fun k => actG Cm A h (V k)) ≤
      (tAlgG D A Jl Jj N₀ T V).map
        (conjAH (A h) (A h⁻¹) (mul_inv_hom A h) (inv_mul_hom A h)) := by
  have hA2 : ∀ {n : ℕ} (X : Matrix (Fin a) (Fin n) K), A h⁻¹ * (A h * X) = X := fun X => by
    rw [← Matrix.mul_assoc, inv_mul_hom, Matrix.one_mul]
  refine Algebra.adjoin_le ?_
  rintro M (hM | ⟨k, rfl⟩ | ⟨k, X', hX', rfl⟩)
  · refine ⟨A h⁻¹ * M * A h, Algebra.subset_adjoin (Or.inl (conj_mem_comm' hS h hM)), ?_⟩
    show A h * (A h⁻¹ * M * A h) * A h⁻¹ = M
    simp only [← Matrix.mul_assoc, mul_inv_hom, Matrix.one_mul]
    rw [Matrix.mul_assoc, mul_inv_hom, Matrix.mul_one]
  · exact ⟨pvG D A Jl Jj N₀ (V k), Algebra.subset_adjoin (Or.inr (Or.inl ⟨k, rfl⟩)),
      (pvG_act hJl hJj hS h (hV k)).symm⟩
  · obtain ⟨X, hX⟩ := exists_op hS (con T (V k).1)
    obtain ⟨κ, hκ, e⟩ := exists_kappa hS h
    have hXe : X' = A h * X * A h⁻¹ * κ := by
      refine op_cancel hS ?_
      rw [hX']
      show con (act Cm A B h T) ((Cm h⁻¹)ᵀ *ᵥ (V k).1) = _
      rw [con_act, ← hX, Matrix.mul_assoc _ κ N₀, ← e]
      simp only [Matrix.mul_assoc, hA2]
    have hκ'' : A h⁻¹ * κ * A h ∈ commSub D A := conj_mem_comm' hS h hκ
    set P := pvG D A Jl Jj N₀ (V k)
    refine ⟨P * X * P * (A h⁻¹ * κ * A h), Subalgebra.mul_mem _
      (Algebra.subset_adjoin (Or.inr (Or.inr ⟨k, X, hX, rfl⟩)))
      (Algebra.subset_adjoin (Or.inl hκ'')), ?_⟩
    show A h * (P * X * P * (A h⁻¹ * κ * A h)) * A h⁻¹ =
      pvG D A Jl Jj N₀ (actG Cm A h (V k)) * X' * pvG D A Jl Jj N₀ (actG Cm A h (V k))
    rw [pvG_act hJl hJj hS h (hV k), hXe, Matrix.mul_assoc (P * X) P,
      ← pvG_comm (hV k) hκ'']
    simp only [Matrix.mul_assoc, hA2]
    rfl

/-- **The action conjugates the projected tuple algebras.** -/
theorem tAlgG_act (h : G) (T : Ten K m a b) {V : Fin 3 → MG K m a}
    (hV : AdmVG o D A Jl Jj N₀ V) :
    tAlgG D A Jl Jj N₀ (act Cm A B h T) (fun k => actG Cm A h (V k)) =
      (tAlgG D A Jl Jj N₀ T V).map
        (conjAH (A h) (A h⁻¹) (mul_inv_hom A h) (inv_mul_hom A h)) := by
  refine le_antisymm (tAlgG_act_le hJl hJj hS h T hV) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hV' : AdmVG o D A Jl Jj N₀ (fun k => actG Cm A h (V k)) :=
    fun k => admG_act hJl hJj hS h (hV k)
  have key := tAlgG_act_le hJl hJj hS h⁻¹ (act Cm A B h T) hV'
  have e1 : act Cm A B h⁻¹ (act Cm A B h T) = T := by
    rw [act_mul, inv_mul_cancel, act_one]
  have e2 : (fun k => actG Cm A h⁻¹ (actG Cm A h (V k))) = V := funext fun k => actG_inv h _
  rw [e1, e2] at key
  obtain ⟨y, hy, hxy⟩ := key hx
  have hxy' : x = A h⁻¹ * y * A h := by
    rw [← hxy]
    show A h⁻¹ * y * A h⁻¹⁻¹ = _
    rw [inv_inv]
  have e3 : A h * x * A h⁻¹ = y := by
    rw [hxy']
    simp only [← Matrix.mul_assoc, mul_inv_hom, Matrix.one_mul]
    rw [Matrix.mul_assoc, mul_inv_hom, Matrix.mul_one]
  show A h * x * A h⁻¹ ∈ _
  rw [e3]
  exact hy

theorem admVG_act_iff (h : G) {V : Fin 3 → MG K m a} :
    AdmVG o D A Jl Jj N₀ (fun k => actG Cm A h (V k)) ↔ AdmVG o D A Jl Jj N₀ V := by
  refine ⟨fun hV k => ?_, fun hV k => admG_act hJl hJj hS h (hV k)⟩
  have := admG_act hJl hJj hS h⁻¹ (hV k)
  rwa [actG_inv] at this

/-- **A triple passes for `T` iff its image passes for `h·T`.** -/
theorem tPassG_act {need : ℕ} (h : G) (T : Ten K m a b) (V : Fin 3 → MG K m a) :
    TPassG o D A Jl Jj N₀ need (act Cm A B h T) (fun k => actG Cm A h (V k)) ↔
      TPassG o D A Jl Jj N₀ need T V := by
  unfold TPassG
  rw [admVG_act_iff hJl hJj hS h]
  exact imp_congr_right fun hV => by rw [tAlgG_act hJl hJj hS h T hV, qpass_map_iff]

/-- **A failing triple is invariant under the action** (`tensor:affine-reduction`). -/
theorem tFailG_act {need : ℕ} (h : G) (T : Ten K m a b) :
    TFailG o D A Jl Jj N₀ need (act Cm A B h T) ↔ TFailG o D A Jl Jj N₀ need T := by
  constructor
  · rintro ⟨V', hV'⟩
    refine ⟨fun k => actG Cm A h⁻¹ (V' k), fun hp => hV' ?_⟩
    have e : (fun k => actG Cm A h (actG Cm A h⁻¹ (V' k))) = V' := funext fun k => actG_inv' h _
    have := (tPassG_act hJl hJj hS h T (fun k => actG Cm A h⁻¹ (V' k))).2 hp
    rwa [e] at this
  · rintro ⟨V, hn⟩
    exact ⟨fun k => actG Cm A h (V k), fun hp => hn ((tPassG_act hJl hJj hS h T V).1 hp)⟩

end Act

end GroupIso.W21PGL
