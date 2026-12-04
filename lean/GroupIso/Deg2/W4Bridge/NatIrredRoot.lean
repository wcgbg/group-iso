import GroupIso.Deg2.R2b.IndexIrred
import GroupIso.MatrixGroup.Nonalt.Omega
import GroupIso.MatrixGroup.Nonalt.SU
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Irreducibility over the prime field: root elements with a parameter

The natural module `K^a` of a classical group `T ≤ GL(a, K)` in the stable range, viewed over the
prime field, has no invariant additive subgroups but `0` and `K^a` (used for the standard modules
of `thm:large-component`(1),(4), `thm:large-component`). Not a numbered environment;
all proved.

* `eq_top_of_line`: an invariant additive subgroup containing a whole line `K v`, `v ≠ 0`, is
  everything, by irreducibility over `K` (`natRep_irreducible`): the vectors `y` with `K y ⊆ W`
  form a nonzero invariant `K`-subspace.
* `exists_not_mem_of_ne_bot`: a nonzero invariant additive subgroup is not contained in a proper
  `K`-subspace (its `K`-span is invariant).
* `natural_addIrred`: root elements with a parameter `c ∈ K` give a line in `W`: the transvections
  `1 + c E_ij` (`SL`), the symplectic transvections (`Sp`), the radical elements of a totally
  isotropic pair (`SU`) and the Siegel transformations (`Ω`).
-/

namespace GroupIso.W4Bridge

open Module GroupIso.MatrixGroup GroupIso.Deg2.R2b GroupIso.Deg2.R2bIndex Matrix

variable {K : Type*} [Field K] {a : ℕ}

/-- The vectors `y` with `K y ⊆ W`. -/
def lineSub (W : AddSubgroup (Fin a → K)) : Submodule K (Fin a → K) where
  carrier := {y | ∀ c : K, c • y ∈ W}
  add_mem' := fun {y z} hy hz c => by rw [smul_add]; exact W.add_mem (hy c) (hz c)
  zero_mem' := fun c => by rw [smul_zero]; exact W.zero_mem
  smul_mem' := fun d y hy c => by rw [smul_smul]; exact hy (c * d)

/-- **A line in an invariant additive subgroup** makes it everything. -/
theorem eq_top_of_line {T : Subgroup (GL (Fin a) K)} {ψ : GL (Fin a) K → Matrix (Fin a) (Fin a) K}
    (hirr : ∀ U : Submodule K (Fin a → K), (∀ g ∈ T, ∀ v ∈ U, ψ g *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    {W : AddSubgroup (Fin a → K)} (hW : ∀ g ∈ T, ∀ v ∈ W, ψ g *ᵥ v ∈ W) {v : Fin a → K}
    (hv : v ≠ 0) (hline : ∀ c : K, c • v ∈ W) : W = ⊤ := by
  have hinv : ∀ g ∈ T, ∀ y ∈ lineSub W, ψ g *ᵥ y ∈ lineSub W := fun g hg y hy c => by
    rw [← Matrix.mulVec_smul]; exact hW g hg _ (hy c)
  rcases hirr _ hinv with h | h
  · exfalso
    have : v ∈ lineSub W := hline
    rw [h, Submodule.mem_bot] at this
    exact hv this
  · rw [eq_top_iff]
    intro y _
    have : y ∈ lineSub W := by rw [h]; exact Submodule.mem_top
    simpa using this 1

/-- **A nonzero invariant additive subgroup** is not contained in a proper `K`-subspace. -/
theorem exists_not_mem_of_ne_bot {T : Subgroup (GL (Fin a) K)}
    (hirr : ∀ U : Submodule K (Fin a → K),
      (∀ g ∈ T, ∀ v ∈ U, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    {W : AddSubgroup (Fin a → K)}
    (hW : ∀ g ∈ T, ∀ v ∈ W, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W) (hne : W ≠ ⊥)
    {Y : Submodule K (Fin a → K)} (hY : Y ≠ ⊤) : ∃ x ∈ W, x ∉ Y := by
  by_contra hall
  push Not at hall
  let S := Submodule.span K (W : Set (Fin a → K))
  have hinv : ∀ g ∈ T, ∀ v ∈ S, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ S := by
    intro g hg v hv
    refine Submodule.span_induction (p := fun v _ => (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ S)
      (fun x hx => Submodule.subset_span (hW g hg x hx)) (by simp) (fun x y _ _ hx hy => ?_)
      (fun c x _ hx => ?_) hv
    · rw [Matrix.mulVec_add]; exact S.add_mem hx hy
    · rw [Matrix.mulVec_smul]; exact S.smul_mem c hx
  rcases hirr S hinv with h | h
  · apply hne
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ S := Submodule.subset_span hx
    rw [h, Submodule.mem_bot] at this
    exact (AddSubgroup.mem_bot).2 this
  · apply hY
    rw [eq_top_iff, ← h, Submodule.span_le]
    exact fun x hx => hall x hx

/-! ### The four families -/

/-- `SL`: elementary transvections. -/
theorem sl_addIrred (ha : 2 ≤ a) {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1})
    (W : AddSubgroup (Fin a → K))
    (hW : ∀ g ∈ T, ∀ v ∈ W, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x, hxW, hx0⟩ : ∃ x ∈ W, x ≠ 0 := by
    by_contra h
    push Not at h
    exact hbot (eq_bot_iff.2 fun y hy => (AddSubgroup.mem_bot).2 (h y hy))
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hx0
  obtain ⟨i, hij⟩ : ∃ i : Fin a, i ≠ j := by
    by_cases h0 : j = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h => by rw [h0] at h; simp [Fin.ext_iff] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
  have hmem : ∀ c : K, transvGL i j hij c ∈ T := fun c => by
    rw [← SetLike.mem_coe, hT]; exact det_transvGL i j hij c
  refine eq_top_of_line (T := T) (ψ := fun g => (g : Matrix (Fin a) (Fin a) K))
    (fun U hU => sl_irreducible ha hT U hU) hW (v := Pi.single i 1)
    (fun h => by simpa using congrFun h i) fun c => ?_
  have h1 := hW _ (hmem (c / x j)) x hxW
  rw [transvGL_mulVec, div_mul_cancel₀ c hj] at h1
  have := W.sub_mem h1 hxW
  rwa [add_sub_cancel_left] at this

/-- `Sp`: symplectic transvections `x ↦ x + c B(v, x) v`. -/
theorem sp_addIrred {B : Matrix (Fin a) (Fin a) K} (hBu : IsUnit B.det) (hskew : Bᵀ = -B)
    (hdiag : ∀ i, B i i = 0) {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) =
      {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K)ᵀ * B * g = B})
    (W : AddSubgroup (Fin a → K))
    (hW : ∀ g ∈ T, ∀ v ∈ W, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x, hxW, hx0⟩ : ∃ x ∈ W, x ≠ 0 := by
    by_contra h
    push Not at h
    exact hbot (eq_bot_iff.2 fun y hy => (AddSubgroup.mem_bot).2 (h y hy))
  have hε : (-1 : K) * -1 = 1 := by ring
  have hsym := sp_hsym hskew
  have hiso : ∀ v : Fin a → K, IsoFam (RingHom.id K) B ![v] := fun v i j => by
    fin_cases i; fin_cases j
    rw [hf_id]; exact dot_self_alt hskew hdiag v
  have hskS : ∀ s : K, IsSkew (RingHom.id K) (-1) (!![s] : Matrix (Fin 1) (Fin 1) K) :=
    fun s i j => by fin_cases i; fin_cases j; simp
  have hmem : ∀ v s, radX (RingHom.id K) B ![v] (hiso v) !![s] ∈ T := fun v s => by
    rw [← SetLike.mem_coe, hT]
    have := radX_isometry_mat hε hsym (hiso v) (hskS s)
    rwa [map_id_eq] at this
  obtain ⟨v, hv⟩ := exists_hf_ne_zero (σ := RingHom.id K) hBu hx0
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  refine eq_top_of_line (T := T) (ψ := fun g => (g : Matrix (Fin a) (Fin a) K))
    (fun U hU => sp_irreducible hBu hskew hdiag hT U hU) hW hv0 fun c => ?_
  have h1 := hW _ (hmem v (c / hf (RingHom.id K) B v x)) x hxW
  rw [radX_mulVec] at h1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] at h1
  rw [div_mul_cancel₀ c hv] at h1
  have := W.sub_mem h1 hxW
  rwa [add_sub_cancel_left] at this

/-- `SU`: radical elements `x ↦ x + s h(v, x) u - σ(s) h(u, x) v` of a totally isotropic pair
`(u, v)`. -/
theorem su_addIrred {σ : K ≃+* K} (hσ1 : σ ≠ RingEquiv.refl K)
    (hσ2 : σ.trans σ = RingEquiv.refl K) {B : Matrix (Fin a) (Fin a) K} (hBu : IsUnit B.det)
    (hBh : (B.map σ)ᵀ = B) {w : ℕ} (hw : 2 ≤ w) (hiso : HasIsotropic (σ : K →+* K) B w)
    {T : Subgroup (GL (Fin a) K)}
    (hT : (T : Set (GL (Fin a) K)) = {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K).det = 1 ∧
      ((g : Matrix (Fin a) (Fin a) K).map σ)ᵀ * B * g = B})
    (W : AddSubgroup (Fin a → K))
    (hW : ∀ g ∈ T, ∀ v ∈ W, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  set τ : K →+* K := (σ : K →+* K) with hτ
  have hσσ : ∀ c, τ (τ c) = c := fun c => congrArg (fun e : K ≃+* K => e c) hσ2
  have hBh' : (B.map τ)ᵀ = B := hBh
  have hsym := su_hsym hσσ hBh'
  have hirrK : ∀ U : Submodule K (Fin a → K),
      (∀ g ∈ T, ∀ v ∈ U, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤ :=
    fun U hU => su_irreducible hσ1 hσ2 hBu hBh (by omega) hiso hT U hU
  obtain ⟨U, hUw, hUiso⟩ := hiso
  have hUiso' : ∀ x ∈ U, ∀ y ∈ U, hf τ B x y = 0 := hUiso
  -- the orthogonal of `U`
  let Y : Submodule K (Fin a → K) :=
    { carrier := {x | ∀ u ∈ U, hf τ B u x = 0}
      add_mem' := fun {x y} hx hy u hu => by rw [hf_add_right, hx u hu, hy u hu, add_zero]
      zero_mem' := fun u _ => hf_zero_right u
      smul_mem' := fun c x hx u hu => by rw [hf_smul_right, hx u hu, mul_zero] }
  have hUne : U ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hUw; omega
  obtain ⟨u₀, hu₀U, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
  have hY : Y ≠ ⊤ := by
    intro h
    obtain ⟨y, hy⟩ := exists_hf_ne_zero (σ := τ) hBu hu₀
    have hy' : y ∈ Y := by rw [h]; exact Submodule.mem_top
    apply hy
    rw [hsym, hy' u₀ hu₀U, map_zero, mul_zero]
  obtain ⟨x, hxW, hxY⟩ := exists_not_mem_of_ne_bot hirrK hW hbot hY
  obtain ⟨u₁, hu₁U, hu₁x⟩ : ∃ u ∈ U, hf τ B u x ≠ 0 := by
    by_contra h
    push Not at h
    exact hxY h
  -- a second vector of `U`
  obtain ⟨u₂, hu₂U, hu₂⟩ : ∃ u ∈ U, u ∉ Submodule.span K {u₁} := by
    by_contra h
    push Not at h
    have hle : U ≤ Submodule.span K {u₁} := fun u hu => h u hu
    have h1 := Submodule.finrank_mono hle
    have h2 := finrank_span_le_card (R := K) ({u₁} : Set (Fin a → K))
    simp at h2
    omega
  set φ₁ := hf τ B u₁ x
  set φ₂ := hf τ B u₂ x
  set v := τ φ₂ • u₁ - τ φ₁ • u₂ with hvdef
  have hvU : v ∈ U := U.sub_mem (U.smul_mem _ hu₁U) (U.smul_mem _ hu₂U)
  have hvx : hf τ B v x = 0 := by
    rw [hvdef, hf_sub_left, hf_smul_left, hf_smul_left, hσσ, hσσ]
    ring
  have hv0 : v ≠ 0 := by
    intro h
    apply hu₂
    have hτ1 : τ φ₁ ≠ 0 := fun h' => hu₁x (by rw [← hσσ φ₁, h', map_zero])
    have : u₂ = (τ φ₁)⁻¹ • (τ φ₂ • u₁) := by
      rw [hvdef, sub_eq_zero] at h
      rw [h, smul_smul, inv_mul_cancel₀ hτ1, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₁))
  -- the radical elements of the pair `(u₁, v)`
  let e : Fin 2 → Fin a → K := ![u₁, v]
  have he : IsoFam τ B e := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [e, hUiso' _ hu₁U _ hvU, hUiso' _ hvU _ hu₁U,
      hUiso' _ hu₁U _ hu₁U, hUiso' _ hvU _ hvU]
  let S : K → Matrix (Fin 2) (Fin 2) K := fun s => !![0, s; -τ s, 0]
  have hS : ∀ s, IsSkew τ 1 (S s) := fun s i j => by
    fin_cases i <;> fin_cases j <;> simp [S, hσσ]
  have hε : (1 : K) * 1 = 1 := mul_one 1
  have hmem : ∀ s, radX τ B e he (S s) ∈ T := fun s => by
    rw [← SetLike.mem_coe, hT]
    exact ⟨det_radX _ _, radX_isometry_mat hε hsym he (hS s)⟩
  refine eq_top_of_line (T := T) (ψ := fun g => (g : Matrix (Fin a) (Fin a) K)) hirrK hW hv0
    fun c => ?_
  have h1 := hW _ (hmem (τ (-(c / φ₁)))) x hxW
  rw [radX_mulVec] at h1
  simp only [Fin.sum_univ_two, S, e, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hvx, hσσ] at h1
  have hc : -(-(c / φ₁)) * hf τ B u₁ x = c := by
    show -(-(c / φ₁)) * φ₁ = c
    rw [neg_neg, div_mul_cancel₀ c hu₁x]
  simp only [zero_mul, mul_zero, add_zero, zero_add, zero_smul] at h1
  have := W.sub_mem h1 hxW
  rwa [add_sub_cancel_left, hc] at this

/-- `Ω`: Siegel transformations `x ↦ x + t (β(e_j, x) e_k - β(e_k, x) e_j)`. -/
theorem omega_addIrred {Q : Matrix (Fin a) (Fin a) K} (hQu : IsUnit (Q + Qᵀ).det)
    (U : Submodule K (Fin a → K)) (hU3 : 3 ≤ finrank K U) (hUQ : ∀ x ∈ U, quadForm Q x = 0)
    {T : Subgroup (GL (Fin a) K)} (hT : T = ⁅orthSub Q, orthSub Q⁆)
    (W : AddSubgroup (Fin a → K))
    (hW : ∀ g ∈ T, ∀ v ∈ W, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  have hirrK : ∀ U' : Submodule K (Fin a → K),
      (∀ g ∈ T, ∀ v ∈ U', (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ U') → U' = ⊥ ∨ U' = ⊤ :=
    fun U' hU' => omega_irreducible hQu ⟨U, hU3, hUQ⟩ hT U' hU'
  obtain ⟨e, f, he, -, hd, hQe, hQf⟩ := omega_family Q hQu U hUQ
  set i₀ : Fin (finrank K U) := ⟨0, by omega⟩
  set i₁ : Fin (finrank K U) := ⟨1, by omega⟩
  let Y : Submodule K (Fin a → K) :=
    { carrier := {x | ∀ j, pol Q (e j) x = 0}
      add_mem' := fun {x y} hx hy j => by rw [pol, hf_add_right, ← pol, ← pol, hx j, hy j, add_zero]
      zero_mem' := fun j => hf_zero_right _
      smul_mem' := fun c x hx j => by rw [pol, hf_smul_right, ← pol, hx j, mul_zero] }
  have hY : Y ≠ ⊤ := by
    intro h
    have : f i₀ ∈ Y := by rw [h]; exact Submodule.mem_top
    have h1 := this i₀
    have h2 := hd i₀ i₀
    simp only [ite_true] at h2
    rw [pol, h2] at h1
    exact one_ne_zero h1
  obtain ⟨x, hxW, hxY⟩ := exists_not_mem_of_ne_bot hirrK hW hbot hY
  obtain ⟨j, hj⟩ : ∃ j, pol Q (e j) x ≠ 0 := by
    by_contra h
    push Not at h
    exact hxY h
  obtain ⟨k, hkj⟩ : ∃ k, k ≠ j := by
    by_cases h : j = i₀
    · exact ⟨i₁, by rw [h]; simp [i₀, i₁, Fin.ext_iff]⟩
    · exact ⟨i₀, fun h' => h h'.symm⟩
  set v := pol Q (e j) x • e k - pol Q (e k) x • e j with hvdef
  have hv0 : v ≠ 0 := by
    intro h
    have h1 := congrArg (fun y => hf (RingHom.id K) (Q + Qᵀ) y (f k)) h
    simp only [hvdef, hf_sub_left, hf_smul_left, RingHom.id_apply, hf_zero_left] at h1
    rw [hd k k, hd j k] at h1
    simp only [ite_true, hkj.symm, ite_false, mul_one, mul_zero, sub_zero] at h1
    exact hj h1
  have hw : 3 ≤ finrank K U := hU3
  refine eq_top_of_line (T := T) (ψ := fun g => (g : Matrix (Fin a) (Fin a) K)) hirrK hW hv0
    fun c => ?_
  have hmem := omega_elem_mem hw he hd hQe hQf c hkj
  rw [← hT] at hmem
  have h1 := hW _ hmem x hxW
  rw [radX_elem_mulVec Q he c hkj x] at h1
  have := W.sub_mem h1 hxW
  convert this using 1
  rw [hvdef, smul_sub, smul_smul, smul_smul]
  abel

/-- **The natural module of a classical group in the stable range is irreducible over `F_p`.** -/
theorem natural_addIrred {T : Subgroup (GL (Fin a) K)} (hT : IsClassicalMatrixGroup 64 32 T)
    (W : AddSubgroup (Fin a → K))
    (hW : ∀ g ∈ T, ∀ v ∈ W, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  obtain ⟨ha, h⟩ := hT
  rcases h with hSL | ⟨B, hBu, hskew, hdiag, -, hSp⟩ | ⟨σ, hσ1, hσ2, B, hBu, hBh, hiso, hSU⟩ |
    ⟨Q, hQu, ⟨U, hU, hUQ⟩, hΩ⟩
  · exact sl_addIrred (by omega) hSL W hW
  · exact sp_addIrred hBu hskew hdiag hSp W hW
  · exact su_addIrred hσ1 hσ2 hBu hBh (by norm_num) hiso hSU W hW
  · exact omega_addIrred hQu U (by omega) hUQ hΩ W hW

/-! ### The dual module -/

section Dual

variable [Fintype K]

/-- **The dual module is irreducible over `F_p` when the natural module is**: the annihilator of
an invariant subgroup `W` under the trace pairing `(w, y) ↦ Tr(w ⬝ y)` is invariant under the
natural action, and it is `0` (resp. everything) only if `W` is everything (resp. `0`). -/
theorem dual_addIrred {T : Subgroup (GL (Fin a) K)}
    (hnat : ∀ W : AddSubgroup (Fin a → K),
      (∀ g ∈ T, ∀ v ∈ W, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (W : AddSubgroup (Fin a → K)) (hW : ∀ g ∈ T, ∀ v ∈ W, natRep true g *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  set p := ringChar K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  set tr := Algebra.trace (ZMod p) K
  -- the trace pairing
  let B : LinearMap.BilinForm (ZMod p) (Fin a → K) :=
    LinearMap.mk₂ (ZMod p) (fun y w => tr (y ⬝ᵥ w))
      (fun y y' w => by rw [add_dotProduct, map_add])
      (fun c y w => by rw [smul_dotProduct, map_smul])
      (fun y w w' => by rw [dotProduct_add, map_add])
      (fun c y w => by rw [dotProduct_smul, map_smul])
  have hB : ∀ y w, B y w = tr (y ⬝ᵥ w) := fun y w => rfl
  -- nondegeneracy
  have hnd : ∀ y : Fin a → K, y ≠ 0 → ∃ w, tr (y ⬝ᵥ w) ≠ 0 := by
    intro y hy
    obtain ⟨i, hi⟩ := exists_coord_ne_zero hy
    obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate K hi
    refine ⟨Pi.single i b, ?_⟩
    rwa [dotProduct_single]
  have hker : LinearMap.ker B = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    by_contra hy0
    obtain ⟨w, hw⟩ := hnd y hy0
    apply hw
    rw [← hB, LinearMap.mem_ker.1 hy, LinearMap.zero_apply]
  let W' : Submodule (ZMod p) (Fin a → K) := AddSubgroup.toZModSubmodule p W
  have hmemW' : ∀ v, v ∈ W' ↔ v ∈ W := fun v => Iff.rfl
  let Wo := B.orthogonal W'
  -- the annihilator is invariant under the natural action
  have hWo : ∀ g ∈ T, ∀ v ∈ Wo.toAddSubgroup, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈
      Wo.toAddSubgroup := by
    intro g hg v hv n hn
    show B n ((g : Matrix (Fin a) (Fin a) K) *ᵥ v) = 0
    rw [hB, dotProduct_mulVec, ← mulVec_transpose]
    have hgn : (g : Matrix (Fin a) (Fin a) K)ᵀ *ᵥ n ∈ W := by
      have := hW g⁻¹ (T.inv_mem hg) n hn
      simpa [natRep_apply] using this
    exact hv _ hgn
  have hdim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) W'
  rw [hker, inf_bot_eq, finrank_bot, add_zero] at hdim
  rcases hnat _ hWo with h | h
  · right
    have hWo0 : B.orthogonal W' = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      have : v ∈ Wo.toAddSubgroup := hv
      rw [h] at this
      exact (Submodule.mem_bot _).2 ((AddSubgroup.mem_bot).1 this)
    rw [hWo0, finrank_bot, add_zero] at hdim
    have hW'top : W' = ⊤ := Submodule.eq_top_of_finrank_eq hdim
    rw [eq_top_iff]
    intro v _
    have : v ∈ W' := by rw [hW'top]; exact Submodule.mem_top
    exact this
  · left
    rw [eq_bot_iff]
    intro w hw
    rw [AddSubgroup.mem_bot]
    by_contra hw0
    have hw' : w ≠ 0 := hw0
    obtain ⟨y, hy⟩ := hnd w hw'
    have hyo : y ∈ Wo.toAddSubgroup := by rw [h]; exact AddSubgroup.mem_top _
    exact hy (hyo w hw)

end Dual

end GroupIso.W4Bridge
