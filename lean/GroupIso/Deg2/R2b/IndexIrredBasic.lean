import GroupIso.Deg2.R2b.Sp
import GroupIso.MatrixGroup.Linear
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Irreducibility of the natural module: common tools, `SL` and `Sp`

Tools for `GroupIso.Deg2.R2bIndex.classical_natural_irreducible` (`thm:large-component`: "The natural
modules are absolutely irreducible"; used in the proof of `lem:multiplicity-bound`). Let `U ≤ K^a` be invariant under a classical group `T`. A root element `g ∈ T` with
`g x = x + c v` (`c ≠ 0`) for some `x ∈ U` puts `v` into `U` (`mem_of_shift`).

* `sl_irreducible`: `SL_a(K)`, `a ≥ 2`. If `u_j ≠ 0` for some `u ∈ U`, the elementary
  transvections `x ↦ x + x_j e_i` give `e_i ∈ U` for `i ≠ j`, and then `e_j ∈ U`.
* `sp_irreducible`: `Sp_a(K, B)`. The symplectic transvections `x ↦ x + B(v, x) v` lie in `T` for
  every `v`; if `0 ≠ u ∈ U`, every `v` with `B(v, u) ≠ 0` lies in `U`, and every other `v` is a
  difference of two such vectors.
* For the forms `h(x, y) = σ(x)ᵀ G y` with `h(y, x) = σ(h(x, y))` and a hyperbolic family
  `e_1, …, e_w`, `f_1, …, f_w` (`h(e_i, e_j) = h(f_i, f_j) = 0`, `h(e_i, f_j) = δ_ij`):
  `hproj x = x - Σ_j h(e_j, x) f_j - Σ_j h(f_j, x) e_j` is orthogonal to the family
  (`hf_e_hproj`, `hf_f_hproj`), so a subspace containing the family and every vector orthogonal
  to it is everything (`eq_top_of_hyp`).

All proved.
-/

namespace GroupIso.Deg2.R2bIndex

open Matrix Module GroupIso.MatrixGroup GroupIso.Deg2.R2b

variable {K : Type*} [Field K] {a : ℕ}

/-! ### Root elements put vectors into invariant subspaces -/

/-- If `x, y ∈ U` and `y = x + c v` with `c ≠ 0`, then `v ∈ U`. -/
theorem mem_of_shift {U : Submodule K (Fin a → K)} {x y v : Fin a → K} {c : K} (hx : x ∈ U)
    (hy : y ∈ U) (h : y = x + c • v) (hc : c ≠ 0) : v ∈ U := by
  have h1 : c • v ∈ U := by
    have := U.sub_mem hy hx
    rwa [h, add_sub_cancel_left] at this
  have := U.smul_mem c⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- A vector is the sum of its coordinates times the standard basis vectors. -/
theorem eq_sum_single (x : Fin a → K) : x = ∑ i, x i • (Pi.single i (1 : K) : Fin a → K) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- A subspace containing every standard basis vector is everything. -/
theorem eq_top_of_single {U : Submodule K (Fin a → K)} (h : ∀ i, (Pi.single i (1 : K)) ∈ U) :
    U = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [eq_sum_single x]
  exact U.sum_mem fun i _ => U.smul_mem _ (h i)

/-- A nonzero vector has a nonzero coordinate. -/
theorem exists_coord_ne_zero {u : Fin a → K} (hu : u ≠ 0) : ∃ j, u j ≠ 0 := by
  by_contra h
  push Not at h
  exact hu (funext h)

/-! ### `SL` -/

/-- The elementary transvection `1 + c E_ij`, `i ≠ j`, as an element of `GL(a, K)`. -/
def transvGL (i j : Fin a) (hij : i ≠ j) (c : K) : GL (Fin a) K :=
  ⟨transvection i j c, transvection i j (-c),
    (transvection_mul_transvection_same i j hij c (-c)).trans (by simp),
    (transvection_mul_transvection_same i j hij (-c) c).trans (by simp)⟩

theorem transvGL_mulVec (i j : Fin a) (hij : i ≠ j) (c : K) (x : Fin a → K) :
    ((transvGL i j hij c : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ x =
      x + (c * x j) • (Pi.single i (1 : K) : Fin a → K) := by
  show transvection i j c *ᵥ x = _
  rw [transvection, add_mulVec, one_mulVec, single_mulVec_eq]

theorem det_transvGL (i j : Fin a) (hij : i ≠ j) (c : K) :
    ((transvGL i j hij c : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).det = 1 :=
  det_transvection_of_ne i j hij c

/-- **The natural module of `SL_a(K)`, `a ≥ 2`, is irreducible.** -/
theorem sl_irreducible (ha : 2 ≤ a) {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1})
    (U : Submodule K (Fin a → K))
    (hU : ∀ g ∈ T, ∀ v ∈ U, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hu0
  have hmem : ∀ i j (hij : i ≠ j) (c : K), transvGL i j hij c ∈ T := fun i j hij c => by
    rw [← SetLike.mem_coe, hT]
    exact det_transvGL i j hij c
  have h1 : ∀ i, i ≠ j → (Pi.single i (1 : K) : Fin a → K) ∈ U := fun i hij =>
    mem_of_shift huU (hU _ (hmem i j hij 1) u huU) (transvGL_mulVec i j hij 1 u)
      (by rw [one_mul]; exact hj)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin a, i₀ ≠ j := by
    by_cases h0 : j = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h => by rw [h0] at h; simp [Fin.ext_iff] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
  have h2 : (Pi.single j (1 : K) : Fin a → K) ∈ U := by
    have hx := h1 i₀ hi₀
    refine mem_of_shift hx (hU _ (hmem j i₀ hi₀.symm 1) _ hx)
      (transvGL_mulVec j i₀ hi₀.symm 1 _) ?_
    simp
  refine eq_top_of_single fun i => ?_
  by_cases hij : i = j
  · rw [hij]; exact h2
  · exact h1 i hij

/-! ### Nondegenerate forms -/

section Form

variable {σ : K →+* K} {G : Matrix (Fin a) (Fin a) K}

/-- For an invertible `G` and `u ≠ 0` there is `y` with `h(y, u) ≠ 0`. -/
theorem exists_hf_ne_zero (hG : IsUnit G.det) {u : Fin a → K} (hu : u ≠ 0) :
    ∃ y, hf σ G y u ≠ 0 := by
  have hGu : G *ᵥ u ≠ 0 := by
    intro h
    have hinj : Function.Injective G.mulVec :=
      mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det G).2 hG)
    exact hu (hinj (by rw [h, mulVec_zero]))
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hGu
  refine ⟨Pi.single i 1, ?_⟩
  rw [hf, cv_single, single_one_dotProduct]
  exact hi

/-! ### Hyperbolic families -/

variable (σ G) in
/-- The projection `x - Σ_j h(e_j, x) f_j - Σ_j h(f_j, x) e_j` of `x` to the orthogonal of a
hyperbolic family. -/
def hproj {w : ℕ} (e f : Fin w → Fin a → K) (x : Fin a → K) : Fin a → K :=
  x - ∑ j, hf σ G (e j) x • f j - ∑ j, hf σ G (f j) x • e j

variable {w : ℕ} {e f : Fin w → Fin a → K}

/-- `h(f_k, e_j) = δ_jk` for a dual pair of a Hermitian or symmetric form. -/
theorem hf_f_e (hsym : ∀ x y, hf σ G y x = 1 * σ (hf σ G x y)) (hd : IsDual σ G e f)
    (k j : Fin w) : hf σ G (f k) (e j) = if j = k then 1 else 0 := by
  rw [hsym (e j) (f k), hd j k, one_mul]
  split_ifs <;> simp

theorem hf_e_hproj (he : IsoFam σ G e) (hd : IsDual σ G e f) (x : Fin a → K) (k : Fin w) :
    hf σ G (e k) (hproj σ G e f x) = 0 := by
  have hd' : ∀ j, hf σ G (e k) (f j) = if k = j then 1 else 0 := fun j => hd k j
  simp only [hproj, hf_sub_right, hf_sum_right, hf_smul_right, hd', he k _, mul_zero,
    Finset.sum_const_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, sub_self]

theorem hf_f_hproj (hsym : ∀ x y, hf σ G y x = 1 * σ (hf σ G x y)) (hfi : IsoFam σ G f)
    (hd : IsDual σ G e f) (x : Fin a → K) (k : Fin w) :
    hf σ G (f k) (hproj σ G e f x) = 0 := by
  have hfe : ∀ j, hf σ G (f k) (e j) = if j = k then 1 else 0 := fun j => hf_f_e hsym hd k j
  simp only [hproj, hf_sub_right, hf_sum_right, hf_smul_right, hfe, hfi k _, mul_zero,
    Finset.sum_const_zero, sub_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, sub_self]

/-- `h(hproj y, u) = h(y, u)` for `u` orthogonal to the family. -/
theorem hf_hproj_left {u : Fin a → K} (hue : ∀ j, hf σ G (e j) u = 0)
    (huf : ∀ j, hf σ G (f j) u = 0) (y : Fin a → K) :
    hf σ G (hproj σ G e f y) u = hf σ G y u := by
  simp [hproj, hue, huf]

theorem hproj_decomp (x : Fin a → K) :
    x = hproj σ G e f x + ∑ j, hf σ G (e j) x • f j + ∑ j, hf σ G (f j) x • e j := by
  simp only [hproj]
  abel

/-- A subspace containing a hyperbolic family and every vector orthogonal to it is everything. -/
theorem eq_top_of_hyp (hsym : ∀ x y, hf σ G y x = 1 * σ (hf σ G x y)) (he : IsoFam σ G e)
    (hfi : IsoFam σ G f) (hd : IsDual σ G e f) {U : Submodule K (Fin a → K)}
    (hE : ∀ j, e j ∈ U) (hF : ∀ j, f j ∈ U)
    (hP : ∀ z, (∀ j, hf σ G (e j) z = 0) → (∀ j, hf σ G (f j) z = 0) → z ∈ U) : U = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [hproj_decomp (σ := σ) (G := G) (e := e) (f := f) x]
  refine U.add_mem (U.add_mem ?_ ?_) ?_
  · exact hP _ (hf_e_hproj he hd x) (hf_f_hproj hsym hfi hd x)
  · exact U.sum_mem fun j _ => U.smul_mem _ (hF j)
  · exact U.sum_mem fun j _ => U.smul_mem _ (hE j)

end Form

/-! ### `Sp` -/

/-- The symplectic transvection `x ↦ x + B(v, x) v`, a radical element of the one-vector family
`(v)`. -/
theorem sp_transv_mulVec {B : Matrix (Fin a) (Fin a) K} {v : Fin a → K}
    (hv : IsoFam (RingHom.id K) B ![v]) (x : Fin a → K) :
    ((radX (RingHom.id K) B ![v] hv !![1] : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ x =
      x + hf (RingHom.id K) B v x • v := by
  rw [radX_mulVec]
  simp

/-- **The natural module of `Sp_a(K, B)` is irreducible.** -/
theorem sp_irreducible {B : Matrix (Fin a) (Fin a) K} (hBu : IsUnit B.det) (hskew : Bᵀ = -B)
    (hdiag : ∀ i, B i i = 0) {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) =
      {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K)ᵀ * B * g = B})
    (U : Submodule K (Fin a → K))
    (hU : ∀ g ∈ T, ∀ v ∈ U, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  right
  have hε : (-1 : K) * -1 = 1 := by ring
  have hsym := sp_hsym hskew
  have hiso : ∀ v : Fin a → K, IsoFam (RingHom.id K) B ![v] := fun v i j => by
    fin_cases i; fin_cases j
    rw [hf_id]; exact dot_self_alt hskew hdiag v
  have hskS : IsSkew (RingHom.id K) (-1) (!![1] : Matrix (Fin 1) (Fin 1) K) := fun i j => by
    fin_cases i; fin_cases j; simp
  have hmem : ∀ v, radX (RingHom.id K) B ![v] (hiso v) !![1] ∈ T := fun v => by
    rw [← SetLike.mem_coe, hT]
    have := radX_isometry_mat hε hsym (hiso v) hskS
    rwa [map_id_eq] at this
  -- `v ∈ U` whenever `B(v, x) ≠ 0` for some `x ∈ U`
  have hshift : ∀ v, ∀ x ∈ U, hf (RingHom.id K) B v x ≠ 0 → v ∈ U := fun v x hx hvx =>
    mem_of_shift hx (hU _ (hmem v) x hx) (sp_transv_mulVec (hiso v) x) hvx
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨y, hy⟩ := exists_hf_ne_zero (σ := RingHom.id K) hBu hu0
  have hyU : y ∈ U := hshift y u huU hy
  rw [eq_top_iff]
  intro v _
  by_cases hv : hf (RingHom.id K) B v u = 0
  · have hvy : v + y ∈ U := hshift (v + y) u huU (by rw [hf_add_left, hv, zero_add]; exact hy)
    have := U.sub_mem hvy hyU
    rwa [add_sub_cancel_right] at this
  · exact hshift v u huU hv

end GroupIso.Deg2.R2bIndex
