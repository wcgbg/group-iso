import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Math
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Tup

/-!
# The patterns with at least two pairs: the projected tuple algebras are invariant

The algebra behind the first exit of the tuple tests in the self-dual and mixed general-linear
patterns of `tensor:affine-reduction` ("For the self-dual and mixed
general-linear patterns, use the projected operators constructed above ... test every tuple of at
most three marks for each tensor. The existence of a tuple without a sufficiently large field
quotient is invariant under the group action and pairing translations"), with the projected
operators and algebras of `tensor:projected-pairing-contractions` (`tensor:removing-pairing-terms-from-marked-contractions`,
statement of `tensor:projected-pairing-contractions`, proof of `tensor:projected-pairing-contractions`), in the abstract setting of
`TTI2/Deep/W18Paired/Math.lean` (slices along `i`, the pairing `N₀` of `(j, l)`, the insertions
`Jl`, `Jj` of the other pairs).

The paper's marks are pairs `v = (x, E)` with `E ∋ x` a nondegenerate subspace of dimension at
most two, represented by pairs `(x, y)` (`tensor:removing-pairing-terms-from-marked-contractions`), and `P_v` is the orthogonal
projection onto `E^⊥` (`tensor:removing-pairing-terms-from-marked-contractions`). Here a mark is a pair `v = (ξ, η)` of marks of the
argument `i`; the subspace `U_v = U_ξ + U_η` (columns of the contractions of `Jl`) plays the role
of `E` and `X_v = N₀ (W_ξ ∩ W_η)` (`W` the common kernels of the contractions of `Jj`) the role
of `E^⊥`, and `P_v` is the projection onto `X_v` along `U_v`:

* `IsProj U X P`, `prj U X`: `P` is a projection onto `X` along `U`; it is unique when
  `U ⊓ X = ⊥` (`isProj_unique`) and exists when `U ⊔ X = ⊤` (`exists_isProj`);
* `Adm`: the mark is admissible: `U_v`, `X_v` are complementary and stable under
  `𝕂 = End_D(V_j)` (the paper's `E` is nondegenerate and `P_v` is `𝔽`-linear, `tensor:removing-pairing-terms-from-marked-contractions`); then `P_v` commutes with `𝕂` (`pv_comm`);
* `tAlgP D A Jl Jj N₀ T V`: the algebra `B_{T,𝒱} = alg(𝕂, P_v, P_v M_T(ξ_v) P_v : v ∈ 𝒱)` of a
  triple `𝒱` of marks, `M_T(ξ) N₀ = T(ξ)` (`tensor:removing-pairing-terms-from-marked-contractions`,
  `(tensor:g7-projected-algebras)`);
* `TPassP`, `TFailP`: a triple of admissible marks has a field quotient whose annihilator has
  dimension at least `need`; some triple of admissible marks fails;
* `tAlgP_addJ`: the algebras are unchanged by the pairing submodule `InJ2` (the main part moves
  `M_T(ξ)` by a scalar `s ∈ 𝕂`, and the projections kill the other pairs:
  `(tensor:g7-projected-shift)`, `tensor:g7-projected-shift`, proof of `tensor:projected-pairing-contractions`);
* `tAlgP_act`: the action of `h` conjugates the algebras by `A(h)` (`P_{h v} = A(h) P_v A(h)⁻¹`);
* `tFailP_addJ`, `tFailP_act`: the existence of a failing triple is invariant (`tensor:affine-reduction`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Paired

open Matrix Module GroupIso.W16Jz
open GroupIso.W17Bal (Ten con act Setting InJ con_add exists_kappa conj_mem_comm con_mem_pair
  exists_scalar mark_surj con_act conjAH conjAH_apply QPass qpass_map_iff kappa_unit)

variable {K : Type*} [Field K] {G : Type*} [Group G] {m a b : ℕ}

/-! ### Projections -/

/-- **`P` is a projection onto `X` along `U`**: `P w ∈ X` and `w - P w ∈ U` for every `w`. -/
def IsProj (U X : Submodule K (Fin a → K)) (P : Matrix (Fin a) (Fin a) K) : Prop :=
  ∀ w, P *ᵥ w ∈ X ∧ w - P *ᵥ w ∈ U

section Proj

variable {U X : Submodule K (Fin a → K)} {P P' : Matrix (Fin a) (Fin a) K}

theorem mat_ext_mulVec {n : ℕ} {M M' : Matrix (Fin n) (Fin a) K} (h : ∀ w, M *ᵥ w = M' *ᵥ w) :
    M = M' :=
  Matrix.toLin'.injective (LinearMap.ext fun w => by simp only [Matrix.toLin'_apply, h])

theorem isProj_U (hd : U ⊓ X = ⊥) (hP : IsProj U X P) {u : Fin a → K} (hu : u ∈ U) :
    P *ᵥ u = 0 := by
  have h1 := (hP u).1
  have h2 : P *ᵥ u ∈ U := by
    have := U.sub_mem hu (hP u).2
    rwa [sub_sub_cancel] at this
  have : P *ᵥ u ∈ U ⊓ X := ⟨h2, h1⟩
  rwa [hd, Submodule.mem_bot] at this

theorem isProj_X (hd : U ⊓ X = ⊥) (hP : IsProj U X P) {x : Fin a → K} (hx : x ∈ X) :
    P *ᵥ x = x := by
  have : x - P *ᵥ x ∈ U ⊓ X := ⟨(hP x).2, X.sub_mem hx (hP x).1⟩
  rw [hd, Submodule.mem_bot, sub_eq_zero] at this
  exact this.symm

/-- **The projection is unique** for `U ⊓ X = ⊥`. -/
theorem isProj_unique (hd : U ⊓ X = ⊥) (hP : IsProj U X P) (hP' : IsProj U X P') : P = P' := by
  refine mat_ext_mulVec fun w => ?_
  have h1 : P *ᵥ w - P' *ᵥ w ∈ X := X.sub_mem (hP w).1 (hP' w).1
  have h2 : P *ᵥ w - P' *ᵥ w ∈ U := by
    have := U.sub_mem (hP' w).2 (hP w).2
    rwa [sub_sub_sub_cancel_left] at this
  have : P *ᵥ w - P' *ᵥ w ∈ U ⊓ X := ⟨h2, h1⟩
  rw [hd, Submodule.mem_bot, sub_eq_zero] at this
  exact this

/-- **The projection exists** for complementary subspaces. -/
theorem exists_isProj (hd : U ⊓ X = ⊥) (hs : U ⊔ X = ⊤) : ∃ P, IsProj U X P := by
  have hc : IsCompl X U := ⟨by rw [disjoint_iff, inf_comm]; exact hd,
    by rw [codisjoint_iff, sup_comm]; exact hs⟩
  refine ⟨LinearMap.toMatrix' (X.projection U hc), fun w => ?_⟩
  have e : LinearMap.toMatrix' (X.projection U hc) *ᵥ w = X.projection U hc w := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rw [e]
  refine ⟨Submodule.projection_apply_mem hc w, ?_⟩
  rw [sub_eq_of_eq_add' (Submodule.projection_add_projection_eq_self hc w).symm]
  exact Submodule.projection_apply_mem _ w

open _root_.Classical in
/-- **The projection onto `X` along `U`** (zero if there is none). -/
noncomputable def prj (U X : Submodule K (Fin a → K)) : Matrix (Fin a) (Fin a) K :=
  if h : ∃ P, IsProj U X P then Classical.choose h else 0

theorem isProj_prj (hd : U ⊓ X = ⊥) (hs : U ⊔ X = ⊤) : IsProj U X (prj U X) := by
  unfold prj
  rw [dite_eq_left (exists_isProj hd hs)]
  exact Classical.choose_spec (exists_isProj hd hs)

theorem prj_eq (hd : U ⊓ X = ⊥) (hs : U ⊔ X = ⊤) (hP : IsProj U X P) : prj U X = P :=
  isProj_unique hd (isProj_prj hd hs) hP

/-- **Conjugate projections**: `Q P Q⁻¹` projects onto `Q X` along `Q U`. -/
theorem isProj_conj {Q Q' : Matrix (Fin a) (Fin a) K} (hQ : Q * Q' = 1) (hP : IsProj U X P) :
    IsProj (U.map Q.mulVecLin) (X.map Q.mulVecLin) (Q * P * Q') := by
  intro w
  refine ⟨⟨P *ᵥ (Q' *ᵥ w), (hP _).1, by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩,
    ⟨Q' *ᵥ w - P *ᵥ (Q' *ᵥ w), (hP _).2, ?_⟩⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec, Matrix.mul_assoc]

end Proj

/-! ### The marks and their projections -/

/-- A mark: a pair `(ξ, η)` of marks of the argument `i` (the paper's `(x, y)`). -/
abbrev MP (K : Type*) (m : ℕ) := (Fin m → K) × (Fin m → K)

/-- **The subspace `U_v = U_ξ + U_η`.** -/
def Uv (Jl : Set (Ten K m a b)) (v : MP K m) : Submodule K (Fin a → K) :=
  Uof Jl v.1 ⊔ Uof Jl v.2

/-- **The subspace `W_v = W_ξ ∩ W_η`.** -/
def Wv (Jj : Set (Ten K m a b)) (v : MP K m) : Submodule K (Fin b → K) :=
  Wof Jj v.1 ⊓ Wof Jj v.2

/-- **The subspace `X_v = N₀ W_v`.** -/
def Xv (Jj : Set (Ten K m a b)) (N₀ : Matrix (Fin a) (Fin b) K) (v : MP K m) :
    Submodule K (Fin a → K) :=
  (Wv Jj v).map N₀.mulVecLin

/-- **An admissible mark**: `U_v` and `X_v` are complementary and stable under `𝕂`. -/
structure Adm (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (Jl Jj : Set (Ten K m a b))
    (N₀ : Matrix (Fin a) (Fin b) K) (v : MP K m) : Prop where
  disj : Uv Jl v ⊓ Xv Jj N₀ v = ⊥
  sup : Uv Jl v ⊔ Xv Jj N₀ v = ⊤
  stabU : ∀ k ∈ commSub D A, ∀ u ∈ Uv Jl v, k *ᵥ u ∈ Uv Jl v
  stabX : ∀ k ∈ commSub D A, ∀ x ∈ Xv Jj N₀ v, k *ᵥ x ∈ Xv Jj N₀ v

/-- **The projection `P_v`** onto `X_v` along `U_v`. -/
noncomputable def pv (Jl Jj : Set (Ten K m a b)) (N₀ : Matrix (Fin a) (Fin b) K) (v : MP K m) :
    Matrix (Fin a) (Fin a) K :=
  prj (Uv Jl v) (Xv Jj N₀ v)

variable {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) K} {B : G →* Matrix (Fin b) (Fin b) K}
  {Cm : G →* Matrix (Fin m) (Fin m) K} {Jl Jj : Set (Ten K m a b)} {N₀ : Matrix (Fin a) (Fin b) K}

theorem isProj_pv {v : MP K m} (hv : Adm D A Jl Jj N₀ v) :
    IsProj (Uv Jl v) (Xv Jj N₀ v) (pv Jl Jj N₀ v) :=
  isProj_prj hv.disj hv.sup

/-- **`P_v` commutes with `𝕂`** for an admissible mark. -/
theorem pv_comm {v : MP K m} (hv : Adm D A Jl Jj N₀ v) {k : Matrix (Fin a) (Fin a) K}
    (hk : k ∈ commSub D A) : k * pv Jl Jj N₀ v = pv Jl Jj N₀ v * k := by
  have hP := isProj_pv hv
  refine mat_ext_mulVec fun w => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have e : k *ᵥ w = k *ᵥ (pv Jl Jj N₀ v *ᵥ w) + k *ᵥ (w - pv Jl Jj N₀ v *ᵥ w) := by
    rw [← Matrix.mulVec_add, add_sub_cancel]
  rw [e, Matrix.mulVec_add, isProj_X hv.disj hP (hv.stabX k hk _ (hP w).1),
    isProj_U hv.disj hP (hv.stabU k hk _ (hP w).2), add_zero]

/-- **The projection kills the contractions of the other pairs**: `P_v Y P_v = 0` when
`Y N₀ = j(ξ)` for `j` with `Oth Jl Jj j` and `ξ = v.1`. -/
theorem pv_null {v : MP K m} (hv : Adm D A Jl Jj N₀ v) {j : Ten K m a b} (hj : Oth Jl Jj j)
    {Y : Matrix (Fin a) (Fin a) K} (hY : Y * N₀ = con j v.1) :
    pv Jl Jj N₀ v * Y * pv Jl Jj N₀ v = 0 := by
  have hP := isProj_pv hv
  refine mat_ext_mulVec fun w => ?_
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  obtain ⟨u, hu, hu'⟩ := (hP w).1
  rw [← hu']
  simp only [Matrix.mulVecLin_apply]
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hY, ← Matrix.mulVec_mulVec]
  refine isProj_U hv.disj hP (Submodule.mem_sup_left ?_)
  exact hj v.1 u (Submodule.mem_inf.1 hu).1

/-! ### The tuple algebras -/

/-- **The generators other than `𝕂`** of the algebra of a triple `V` of marks: the projections
`P_v` and the projected operators `P_v M P_v`, `M N₀ = T(ξ_v)`. -/
def pSet (Jl Jj : Set (Ten K m a b)) (N₀ : Matrix (Fin a) (Fin b) K) (T : Ten K m a b)
    (V : Fin 3 → MP K m) : Set (Matrix (Fin a) (Fin a) K) :=
  {M | ∃ k, M = pv Jl Jj N₀ (V k)} ∪
    {M | ∃ k, ∃ X : Matrix (Fin a) (Fin a) K, X * N₀ = con T (V k).1 ∧
      M = pv Jl Jj N₀ (V k) * X * pv Jl Jj N₀ (V k)}

/-- **The projected tuple algebra** `B_{T,𝒱} = alg(𝕂, P_v, P_v M_T(ξ_v) P_v : v ∈ 𝒱)` (`tensor:removing-pairing-terms-from-marked-contractions`, `(tensor:g7-projected-algebras)`). -/
def tAlgP (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (Jl Jj : Set (Ten K m a b))
    (N₀ : Matrix (Fin a) (Fin b) K) (T : Ten K m a b) (V : Fin 3 → MP K m) :
    Subalgebra K (Matrix (Fin a) (Fin a) K) :=
  Algebra.adjoin K ((commSub D A : Set (Matrix (Fin a) (Fin a) K)) ∪ pSet Jl Jj N₀ T V)

/-- All marks of the triple are admissible. -/
def AdmV (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (Jl Jj : Set (Ten K m a b))
    (N₀ : Matrix (Fin a) (Fin b) K) (V : Fin 3 → MP K m) : Prop :=
  ∀ k, Adm D A Jl Jj N₀ (V k)

/-- **A triple passes the test**: if its marks are admissible, its algebra has a field quotient
whose annihilator has dimension at least `need`. -/
def TPassP (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (Jl Jj : Set (Ten K m a b))
    (N₀ : Matrix (Fin a) (Fin b) K) (need : ℕ) (T : Ten K m a b) (V : Fin 3 → MP K m) : Prop :=
  AdmV D A Jl Jj N₀ V → QPass need (tAlgP D A Jl Jj N₀ T V)

/-- **Some triple fails the test** (`tensor:affine-reduction`: "a tuple without a sufficiently large
field quotient"). -/
def TFailP (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (Jl Jj : Set (Ten K m a b))
    (N₀ : Matrix (Fin a) (Fin b) K) (need : ℕ) (T : Ten K m a b) : Prop :=
  ∃ V, ¬ TPassP D A Jl Jj N₀ need T V

/-! ### The pairing submodule -/

section Setting

variable (hS : Setting D A B N₀)
include hS

/-- **Operators exist**: every `Z` is `X N₀` for some `X` (`N₀` is bijective). -/
theorem exists_op (Z : Matrix (Fin a) (Fin b) K) : ∃ X : Matrix (Fin a) (Fin a) K, X * N₀ = Z := by
  have hinj : Function.Injective N₀.mulVec := ker_bot hS.irrB hS.mem hS.ne
  have hsurj : LinearMap.range (Matrix.toLin' N₀) = ⊤ := range_top hS.irrA hS.mem hS.ne
  have hbij : Function.Bijective (Matrix.toLin' N₀) :=
    ⟨fun u w h => hinj (by simpa only [Matrix.toLin'_apply] using h),
      LinearMap.range_eq_top.1 hsurj⟩
  let e := LinearEquiv.ofBijective (Matrix.toLin' N₀) hbij
  refine ⟨LinearMap.toMatrix' (Matrix.toLin' Z ∘ₗ e.symm.toLinearMap), mat_ext_mulVec fun w => ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.toLin'_apply (LinearMap.toMatrix' _),
    Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply]
  congr 1
  exact e.symm_apply_apply w

/-- **Right cancellation of `N₀`.** -/
theorem op_cancel {M M' : Matrix (Fin a) (Fin a) K} (h : M * N₀ = M' * N₀) : M = M' := by
  have hsurj : LinearMap.range (Matrix.toLin' N₀) = ⊤ := range_top hS.irrA hS.mem hS.ne
  refine mat_ext_mulVec fun v => ?_
  obtain ⟨w, hw⟩ : v ∈ LinearMap.range (Matrix.toLin' N₀) := by rw [hsurj]; trivial
  rw [← hw, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

/-- The algebra of `T + j` lies in that of `T`. -/
theorem tAlgP_le_addJ {T j : Ten K m a b} (hj : InJ2 A B D Jl Jj j) {V : Fin 3 → MP K m}
    (hV : AdmV D A Jl Jj N₀ V) : tAlgP D A Jl Jj N₀ (T + j) V ≤ tAlgP D A Jl Jj N₀ T V := by
  refine Algebra.adjoin_le ?_
  rintro M (hM | ⟨k, rfl⟩ | ⟨k, X', hX', rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hM)
  · exact Algebra.subset_adjoin (Or.inr (Or.inl ⟨k, rfl⟩))
  · obtain ⟨j₁, j₂, h₁, h₂, rfl⟩ := hj
    obtain ⟨s, hs, e⟩ := exists_scalar hS (con_mem_pair h₁ (V k).1)
    obtain ⟨X, hX⟩ := exists_op hS (con T (V k).1)
    have hY : (X' - X - s) * N₀ = con j₂ (V k).1 := by
      rw [Matrix.sub_mul, Matrix.sub_mul, hX', hX, con_add, con_add, e]; abel
    have h0 := pv_null (hV k) h₂ hY
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, sub_sub, sub_eq_zero] at h0
    rw [h0]
    have hP : pv Jl Jj N₀ (V k) ∈ tAlgP D A Jl Jj N₀ T V :=
      Algebra.subset_adjoin (Or.inr (Or.inl ⟨k, rfl⟩))
    have hs' : s ∈ tAlgP D A Jl Jj N₀ T V := Algebra.subset_adjoin (Or.inl hs)
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin (Or.inr (Or.inr ⟨k, X, hX, rfl⟩)))
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hP hs') hP)

/-- **The projected tuple algebras are unchanged by the pairing submodule** (`tensor:g7-projected-shift`, `tensor:projected-pairing-contractions`). -/
theorem tAlgP_addJ {T j : Ten K m a b} (hj : InJ2 A B D Jl Jj j) {V : Fin 3 → MP K m}
    (hV : AdmV D A Jl Jj N₀ V) : tAlgP D A Jl Jj N₀ (T + j) V = tAlgP D A Jl Jj N₀ T V := by
  refine le_antisymm (tAlgP_le_addJ hS hj hV) ?_
  have := tAlgP_le_addJ hS (T := T + j) (inJ2_neg hj) hV
  rwa [add_neg_cancel_right] at this

/-- **A failing triple is unchanged by the pairing submodule.** -/
theorem tFailP_addJ {need : ℕ} {T j : Ten K m a b} (hj : InJ2 A B D Jl Jj j) :
    TFailP D A Jl Jj N₀ need (T + j) ↔ TFailP D A Jl Jj N₀ need T :=
  exists_congr fun _ => not_congr (imp_congr_right fun hV => by rw [tAlgP_addJ hS hj hV])

/-! ### The action -/

omit hS in
/-- A stable subspace stays stable after moving it by `A(h)`. -/
theorem stab_map (hS : Setting D A B N₀) (h : G) {S : Submodule K (Fin a → K)}
    (hst : ∀ k ∈ commSub D A, ∀ u ∈ S, k *ᵥ u ∈ S) :
    ∀ k ∈ commSub D A, ∀ u ∈ S.map (A h).mulVecLin, k *ᵥ u ∈ S.map (A h).mulVecLin := by
  rintro k hk _ ⟨u, hu, rfl⟩
  have hk' := conj_mem_comm hS h⁻¹ hk
  rw [inv_inv] at hk'
  refine ⟨(A h⁻¹ * k * A h) *ᵥ u, hst _ hk' u hu, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, mul_inv_hom,
    Matrix.one_mul]

end Setting

/-- **The action on marks**: `h · (ξ, η) = (Cm(h⁻¹)ᵀ ξ, Cm(h⁻¹)ᵀ η)`. -/
def actV (Cm : G →* Matrix (Fin m) (Fin m) K) (h : G) (v : MP K m) : MP K m :=
  ((Cm h⁻¹)ᵀ *ᵥ v.1, (Cm h⁻¹)ᵀ *ᵥ v.2)

section Act

variable (hJl : ∀ h, ∀ T ∈ Jl, act Cm A B h T ∈ Jl) (hJj : ∀ h, ∀ T ∈ Jj, act Cm A B h T ∈ Jj)

include hJl in
theorem Uv_act (h : G) (v : MP K m) :
    Uv Jl (actV Cm h v) = (Uv Jl v).map (A h).mulVecLin := by
  rw [Uv, Uv, actV, Uof_act hJl h, Uof_act hJl h, Submodule.map_sup]

include hJj in
theorem Wv_act (h : G) (v : MP K m) :
    Wv Jj (actV Cm h v) = (Wv Jj v).map ((B h⁻¹)ᵀ).mulVecLin := by
  have hinj : Function.Injective ((B h⁻¹)ᵀ).mulVecLin := mulVecLin_injective (P' := (B h)ᵀ)
    (by rw [← Matrix.transpose_mul, inv_mul_hom, Matrix.transpose_one])
  rw [Wv, Wv, actV, Wof_act hJj h, Wof_act hJj h, Submodule.map_inf _ hinj]

variable (hS : Setting D A B N₀)
include hS hJl hJj

omit hJl in
theorem Xv_act (h : G) {v : MP K m} (hv : Adm D A Jl Jj N₀ v) :
    Xv Jj N₀ (actV Cm h v) = (Xv Jj N₀ v).map (A h).mulVecLin := by
  obtain ⟨κ, hκ, κ', hκ', e, h1, -⟩ := kappa_unit hS h⁻¹
  have e' : N₀ * (B h⁻¹)ᵀ = A h * κ * N₀ := by
    rw [Matrix.mul_assoc, ← e]
    simp only [← Matrix.mul_assoc, mul_inv_hom, Matrix.one_mul]
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    rw [Wv_act hJj] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    refine ⟨κ *ᵥ (N₀ *ᵥ u), hv.stabX κ hκ _ ⟨u, hu, rfl⟩, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, e']
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hu'⟩ := hv.stabX κ' hκ' x hx
    refine ⟨(B h⁻¹)ᵀ *ᵥ u, by rw [Wv_act hJj]; exact ⟨u, hu, rfl⟩, ?_⟩
    simp only [Matrix.mulVecLin_apply] at hu' ⊢
    rw [Matrix.mulVec_mulVec, e', ← Matrix.mulVec_mulVec, hu', Matrix.mulVec_mulVec,
      Matrix.mul_assoc, h1, Matrix.mul_one]

/-- **Admissibility is preserved by the action.** -/
theorem adm_act (h : G) {v : MP K m} (hv : Adm D A Jl Jj N₀ v) :
    Adm D A Jl Jj N₀ (actV Cm h v) := by
  have hinj : Function.Injective (A h).mulVecLin := mulVecLin_injective (inv_mul_hom A h)
  have hsurj : LinearMap.range (A h).mulVecLin = ⊤ := LinearMap.range_eq_top.2 fun w =>
    ⟨A h⁻¹ *ᵥ w, by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, mul_inv_hom,
      Matrix.one_mulVec]⟩
  have hU := Uv_act hJl h v
  have hX := Xv_act hJj hS h hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hU, hX, ← Submodule.map_inf _ hinj, hv.disj, Submodule.map_bot]
  · rw [hU, hX, ← Submodule.map_sup, hv.sup, Submodule.map_top, hsurj]
  · rw [hU]; exact stab_map hS h hv.stabU
  · rw [hX]; exact stab_map hS h hv.stabX

/-- **The projections are conjugated by the action**: `P_{h v} = A(h) P_v A(h)⁻¹`. -/
theorem pv_act (h : G) {v : MP K m} (hv : Adm D A Jl Jj N₀ v) :
    pv Jl Jj N₀ (actV Cm h v) = A h * pv Jl Jj N₀ v * A h⁻¹ := by
  have hv' := adm_act hJl hJj hS h hv
  refine prj_eq hv'.disj hv'.sup ?_
  rw [Uv_act hJl, Xv_act hJj hS h hv]
  exact isProj_conj (mul_inv_hom A h) (isProj_pv hv)

/-- The algebra of `h·T` at the marks `h·V` lies in the conjugate of that of `T` at `V`. -/
theorem tAlgP_act_le (h : G) (T : Ten K m a b) {V : Fin 3 → MP K m}
    (hV : AdmV D A Jl Jj N₀ V) :
    tAlgP D A Jl Jj N₀ (act Cm A B h T) (fun k => actV Cm h (V k)) ≤
      (tAlgP D A Jl Jj N₀ T V).map
        (conjAH (A h) (A h⁻¹) (mul_inv_hom A h) (inv_mul_hom A h)) := by
  have hA2 : ∀ {n : ℕ} (X : Matrix (Fin a) (Fin n) K), A h⁻¹ * (A h * X) = X := fun X => by
    rw [← Matrix.mul_assoc, inv_mul_hom, Matrix.one_mul]
  refine Algebra.adjoin_le ?_
  rintro M (hM | ⟨k, rfl⟩ | ⟨k, X', hX', rfl⟩)
  · have hk' := conj_mem_comm hS h⁻¹ hM
    rw [inv_inv] at hk'
    refine ⟨A h⁻¹ * M * A h, Algebra.subset_adjoin (Or.inl hk'), ?_⟩
    show A h * (A h⁻¹ * M * A h) * A h⁻¹ = M
    simp only [← Matrix.mul_assoc, mul_inv_hom, Matrix.one_mul]
    rw [Matrix.mul_assoc, mul_inv_hom, Matrix.mul_one]
  · exact ⟨pv Jl Jj N₀ (V k), Algebra.subset_adjoin (Or.inr (Or.inl ⟨k, rfl⟩)),
      (pv_act hJl hJj hS h (hV k)).symm⟩
  · obtain ⟨X, hX⟩ := exists_op hS (con T (V k).1)
    obtain ⟨κ, hκ, e⟩ := exists_kappa hS h
    have hXe : X' = A h * X * A h⁻¹ * κ := by
      refine op_cancel hS ?_
      rw [hX']
      show con (act Cm A B h T) ((Cm h⁻¹)ᵀ *ᵥ (V k).1) = _
      rw [con_act, ← hX, Matrix.mul_assoc _ κ N₀, ← e]
      simp only [Matrix.mul_assoc, hA2]
    have hκ'' : A h⁻¹ * κ * A h ∈ commSub D A := by
      have := conj_mem_comm hS h⁻¹ hκ
      rwa [inv_inv] at this
    set P := pv Jl Jj N₀ (V k)
    refine ⟨P * X * P * (A h⁻¹ * κ * A h), Subalgebra.mul_mem _
      (Algebra.subset_adjoin (Or.inr (Or.inr ⟨k, X, hX, rfl⟩)))
      (Algebra.subset_adjoin (Or.inl hκ'')), ?_⟩
    show A h * (P * X * P * (A h⁻¹ * κ * A h)) * A h⁻¹ =
      pv Jl Jj N₀ (actV Cm h (V k)) * X' * pv Jl Jj N₀ (actV Cm h (V k))
    rw [pv_act hJl hJj hS h (hV k), hXe, Matrix.mul_assoc (P * X) P,
      ← pv_comm (hV k) hκ'']
    simp only [Matrix.mul_assoc, hA2]
    rfl

/-- **The action conjugates the projected tuple algebras.** -/
theorem tAlgP_act (h : G) (T : Ten K m a b) {V : Fin 3 → MP K m}
    (hV : AdmV D A Jl Jj N₀ V) :
    tAlgP D A Jl Jj N₀ (act Cm A B h T) (fun k => actV Cm h (V k)) =
      (tAlgP D A Jl Jj N₀ T V).map
        (conjAH (A h) (A h⁻¹) (mul_inv_hom A h) (inv_mul_hom A h)) := by
  refine le_antisymm (tAlgP_act_le hJl hJj hS h T hV) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hV' : AdmV D A Jl Jj N₀ (fun k => actV Cm h (V k)) := fun k => adm_act hJl hJj hS h (hV k)
  have key := tAlgP_act_le hJl hJj hS h⁻¹ (act Cm A B h T) hV'
  have e1 : act Cm A B h⁻¹ (act Cm A B h T) = T := by
    rw [act_mul, inv_mul_cancel, act_one]
  have e2 : (fun k => actV Cm h⁻¹ (actV Cm h (V k))) = V :=
    funext fun k => Prod.ext (mark_surj Cm h⁻¹ _) (mark_surj Cm h⁻¹ _)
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

theorem admV_act_iff (h : G) {V : Fin 3 → MP K m} :
    AdmV D A Jl Jj N₀ (fun k => actV Cm h (V k)) ↔ AdmV D A Jl Jj N₀ V := by
  refine ⟨fun hV k => ?_, fun hV k => adm_act hJl hJj hS h (hV k)⟩
  have := adm_act hJl hJj hS h⁻¹ (hV k)
  rwa [show actV Cm h⁻¹ (actV Cm h (V k)) = V k from
    Prod.ext (mark_surj Cm h⁻¹ _) (mark_surj Cm h⁻¹ _)] at this

/-- **A triple passes for `T` iff its image passes for `h·T`.** -/
theorem tPassP_act {need : ℕ} (h : G) (T : Ten K m a b) (V : Fin 3 → MP K m) :
    TPassP D A Jl Jj N₀ need (act Cm A B h T) (fun k => actV Cm h (V k)) ↔
      TPassP D A Jl Jj N₀ need T V := by
  unfold TPassP
  rw [admV_act_iff hJl hJj hS h]
  exact imp_congr_right fun hV => by rw [tAlgP_act hJl hJj hS h T hV, qpass_map_iff]

/-- **A failing triple is invariant under the action** (`tensor:affine-reduction`). -/
theorem tFailP_act {need : ℕ} (h : G) (T : Ten K m a b) :
    TFailP D A Jl Jj N₀ need (act Cm A B h T) ↔ TFailP D A Jl Jj N₀ need T := by
  constructor
  · rintro ⟨V', hV'⟩
    refine ⟨fun k => actV Cm h⁻¹ (V' k), fun hp => hV' ?_⟩
    have e : (fun k => actV Cm h (actV Cm h⁻¹ (V' k))) = V' := funext fun k => by
      have e1 := mark_surj Cm h (V' k).1
      have e2 := mark_surj Cm h (V' k).2
      simp only [actV, inv_inv] at e1 e2 ⊢
      exact Prod.ext e1 e2
    have := (tPassP_act hJl hJj hS h T (fun k => actV Cm h⁻¹ (V' k))).2 hp
    rwa [e] at this
  · rintro ⟨V, hn⟩
    exact ⟨fun k => actV Cm h (V k), fun hp => hn ((tPassP_act hJl hJj hS h T V).1 hp)⟩

end Act

end GroupIso.W18Paired
