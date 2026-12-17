import GroupIso.Classical.CharTwo.OrthH1
import GroupIso.Classical.CharTwo.DensityAux.Curves
import GroupIso.Classical.Tools
import GroupIso.Classical.W4SqR.OrthMain

/-!
# Characteristic two (Appendix C.4): part Density

Split verbatim from `GroupIso/Classical/CharTwo.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.

`family:orthogonal-density` (`family:orthogonal-statements`) is proved. `leviGrade_compDisjoint` (the Levi
components of different grades are composition-disjoint, `family:orthogonal-density`) is
proved in wave 4 (key `SqR`) from `Cited.steinberg_leviSquare_disjoint`
(`GroupIso.W4SqR.orth_leviGrade`, `GroupIso/Classical/W4SqR/`); `wittProj_mul` was moved
unchanged above it. Proved (step P6, key `C2Dens`): `siegel_subset_closure_unipRad` (hence
`omegaG_le_closure_unipRad`, with the cited `taylor92_omega_siegel`) and
`wittCochar_radical_curves`, with the Siegel-transformation helpers in
`GroupIso/Classical/CharTwo/DensityAux/` (namespace `P6bC2Dens`); `wittCochar_sq_mem` follows from
`leviGrade_compDisjoint` through `wittGrade_mem_envAlg` (the grade projections, by
`family_joint_enveloping_splitting`) and the scalar extension `bcEnd`. The block
`sum_sum_eq_diag_add_upper`, `quadF_apply`, `dot_conj`, `glMapF_mem_oG`, `glMapF_mem_omegaG` was
moved unchanged above `wittCochar_sq_mem`, whose helpers use it.
-/

namespace GroupIso.Classical

open Matrix

/-! ## `family:orthogonal-density`: the cocharacter argument -/
section Density

/-- The tensor-square action `X ↦ g X gᵀ` of all of `GL(n, L)` on `Mat(n, L)`. -/
noncomputable def sqRepGL (L : Type) [Field L] (n : ℕ) :
    Representation L (GL (Fin n) L) (Matrix (Fin n) (Fin n) L) where
  toFun g :=
    { toFun := fun X => (g : Matrix (Fin n) (Fin n) L) * X * (g : Matrix (Fin n) (Fin n) L)ᵀ
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  map_one' := by ext X : 1; simp
  map_mul' g h := by ext X : 1; simp [Matrix.mul_assoc, Matrix.transpose_mul]

@[simp] theorem sqRepGL_apply (L : Type) [Field L] (n : ℕ) (g : GL (Fin n) L)
    (X : Matrix (Fin n) (Fin n) L) :
    sqRepGL L n g X = (g : Matrix (Fin n) (Fin n) L) * X * (g : Matrix (Fin n) (Fin n) L)ᵀ := rfl

variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}

/-- The image in `F^n` of a vector of `K^n`. -/
def vecToF (v : Fin n → K) : Fin n → F := fun i => algebraMap K F (v i)

/-- The scalar extension `Q_F` of `Q`, `Q_F(v) = vᵀ U v` with `U = qMat Q` (as in
`family_orthogonal_density`). -/
noncomputable def quadF (F : Type) [Field F] [Algebra K F] (Q : QuadraticForm K (Fin n → K)) :
    QuadraticForm F (Fin n → F) :=
  LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' F ((qMat Q).map (algebraMap K F)))

/-- The finite group `Ω(Q)` inside `GL(n, F)`. -/
noncomputable def glMapF (F : Type) [Field F] [Algebra K F] (n : ℕ) : GL (Fin n) K →* GL (Fin n) F :=
  Matrix.GeneralLinearGroup.map (algebraMap K F)

/-- The `F`-span `𝓔` of the tensor-square matrices of the finite group `Ω(Q)` (`family:orthogonal-density`). -/
noncomputable def omegaEnvF (F : Type) [Field F] [Algebra K F] (Q : QuadraticForm K (Fin n → K)) :
    Submodule F (Module.End F (Matrix (Fin n) (Fin n) F)) :=
  Submodule.span F (Set.range fun g : omegaG Q => sqRepGL F n (glMapF F n (g : GL (Fin n) K)))

/-- `𝓔` is closed under composition (it is the span of a group image). -/
theorem omegaEnvF_mul_mem (Q : QuadraticForm K (Fin n → K))
    {a b : Module.End F (Matrix (Fin n) (Fin n) F)} (ha : a ∈ omegaEnvF F Q)
    (hb : b ∈ omegaEnvF F Q) : a * b ∈ omegaEnvF F Q := by
  unfold omegaEnvF at ha hb ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g', rfl⟩ := hy
      refine Submodule.subset_span ⟨g * g', ?_⟩
      simp only [Subgroup.coe_mul, map_mul]
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- A cocharacter `h : F^× → GL(n, F)` of a `K`-rational Witt decomposition `K^n = U ⊕ U' ⊕ W`
(`family:orthogonal-density`): `U` is a maximal totally singular subspace, `U'` a totally singular
subspace in perfect polar duality with `U`, `W = (U + U')^⊥`, and `h(t)` acts as `t` on `U`, as
`t⁻¹` on `U'` and trivially on `W` (after scalar extension). In split type `W = 0` (cocharacter
`diag(t I, t⁻¹ I)`); in nonsplit type `W = Z` is the anisotropic plane (weights `2, 1, 0` up to a
shift, `family:orthogonal-density`). -/
def IsWittCochar (Q : QuadraticForm K (Fin n → K)) (U U' : Submodule K (Fin n → K))
    (h : Fˣ →* GL (Fin n) F) : Prop :=
  IsMaxTotSing Q U ∧ IsTotSing Q U' ∧ Module.finrank K U' = Module.finrank K U ∧
    (∀ u ∈ U, (∀ u' ∈ U', QuadraticMap.polar Q u u' = 0) → u = 0) ∧
    ∀ t : Fˣ, (∀ u ∈ U, (h t : Matrix (Fin n) (Fin n) F) *ᵥ vecToF u = (t : F) • vecToF u) ∧
      (∀ u ∈ U', (h t : Matrix (Fin n) (Fin n) F) *ᵥ vecToF u = (t : F)⁻¹ • vecToF u) ∧
      (∀ w, (∀ u ∈ U ⊔ U', QuadraticMap.polar Q u w = 0) →
        (h t : Matrix (Fin n) (Fin n) F) *ᵥ vecToF w = vecToF w)

/-- The polar orthogonal `W^⊥ = {v : b(w, v) = 0 for all w ∈ W}`. -/
def polarOrth {L : Type} [Field L] (Q : QuadraticForm L (Fin n → L)) (W : Submodule L (Fin n → L)) :
    Submodule L (Fin n → L) where
  carrier := {v | ∀ w ∈ W, QuadraticMap.polar Q w v = 0}
  add_mem' ha hb w hw := by rw [QuadraticMap.polar_add_right, ha w hw, hb w hw, add_zero]
  zero_mem' w _ := QuadraticMap.polar_zero_right Q w
  smul_mem' c v hv w hw := by rw [QuadraticMap.polar_smul_right, hv w hw, smul_zero]

/-- The unipotent radical of the stabilizer of a totally singular subspace `W` in `O(Q)`:
isometries `g` with `(g - 1) V ≤ W^⊥`, `(g - 1) W^⊥ ≤ W` and `g = 1` on `W` (`family:orthogonal-density`,
"root subgroups"). -/
def unipRad {L : Type} [Field L] (Q : QuadraticForm L (Fin n → L)) (W : Submodule L (Fin n → L)) :
    Set (GL (Fin n) L) :=
  {g | g ∈ oG Q ∧
    (∀ v, (g : Matrix (Fin n) (Fin n) L) *ᵥ v - v ∈ polarOrth Q W) ∧
    (∀ v ∈ polarOrth Q W, (g : Matrix (Fin n) (Fin n) L) *ᵥ v - v ∈ W) ∧
    ∀ v ∈ W, (g : Matrix (Fin n) (Fin n) L) *ᵥ v = v}

theorem map_mulVec_vecToF (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    (M.map (algebraMap K F)) *ᵥ vecToF v = vecToF (M *ᵥ v) := by
  funext i
  exact (RingHom.map_mulVec (algebraMap K F) M v i).symm

/-- **Witt decompositions over `K`** (`family:orthogonal-density`: split type
`V = E ⊕ E^*`, nonsplit type `V = E ⊕ Z ⊕ E^*`). A nondegenerate quadratic space over a finite field
of characteristic 2 has a `K`-rational Witt cocharacter (`IsWittCochar`) over every extension
field `F`: take a maximal totally singular `U` (`exists_maxTotSing`), an opposite `U'` with the
projections of `V = U ⊕ U' ⊕ (U + U')^⊥` (`exists_witt_projections`), and
`h(t) = t P_U + t⁻¹ P_{U'} + P_W` after scalar extension. -/
theorem exists_wittCochar [Fintype K] [CharP K 2] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) :
    ∃ (U U' : Submodule K (Fin n → K)) (h : Fˣ →* GL (Fin n) F), IsWittCochar Q U U' h := by
  obtain ⟨U, hU⟩ := exists_maxTotSing Q
  obtain ⟨U', pU, pU', hU'TS, hdim, hpair, hpUm, hpU'm, -, hUfix, hU'fix, hWker⟩ :=
    exists_witt_projections Q hV U hU.1
  set A := LinearMap.toMatrix' pU
  set B := LinearMap.toMatrix' pU'
  have hA : ∀ v, A *ᵥ v = pU v := fun v => LinearMap.toMatrix'_mulVec pU v
  have hB : ∀ v, B *ᵥ v = pU' v := fun v => LinearMap.toMatrix'_mulVec pU' v
  have hAA : A * A = A := by
    apply Matrix.toLin'.injective; refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hA, hA,
      (hUfix _ (hpUm v)).1]
  have hAB : A * B = 0 := by
    apply Matrix.toLin'.injective; refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply, ← Matrix.mulVec_mulVec, hB, hA,
      (hU'fix _ (hpU'm v)).1]
  have hBA : B * A = 0 := by
    apply Matrix.toLin'.injective; refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply, ← Matrix.mulVec_mulVec, hA, hB,
      (hUfix _ (hpUm v)).2]
  have hBB : B * B = B := by
    apply Matrix.toLin'.injective; refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hB, hB,
      (hU'fix _ (hpU'm v)).2]
  set AF := A.map (algebraMap K F)
  set BF := B.map (algebraMap K F)
  have hAAF : AF * AF = AF := by rw [← Matrix.map_mul, hAA]
  have hABF : AF * BF = 0 := by rw [← Matrix.map_mul, hAB, Matrix.map_zero _ (map_zero _)]
  have hBAF : BF * AF = 0 := by rw [← Matrix.map_mul, hBA, Matrix.map_zero _ (map_zero _)]
  have hBBF : BF * BF = BF := by rw [← Matrix.map_mul, hBB]
  set H : Fˣ → Matrix (Fin n) (Fin n) F := fun t =>
    (t : F) • AF + (t : F)⁻¹ • BF + (1 - AF - BF) with hH
  have hmul : ∀ s t, H s * H t = H (s * t) := by
    intro s t
    have hs : (s : F) ≠ 0 := s.ne_zero
    have ht : (t : F) ≠ 0 := t.ne_zero
    simp only [hH, Units.val_mul, mul_inv]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hAAF, hABF, hBAF, hBBF, smul_zero]
    module
  have hone : H 1 = 1 := by
    simp only [hH, Units.val_one, inv_one, one_smul]; abel
  let h : Fˣ →* GL (Fin n) F :=
    { toFun := fun t => ⟨H t, H t⁻¹, by rw [hmul, mul_inv_cancel, hone],
        by rw [hmul, inv_mul_cancel, hone]⟩
      map_one' := Units.ext hone
      map_mul' := fun s t => Units.ext (hmul s t).symm }
  have hh : ∀ t v, ((h t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ vecToF v =
      (t : F) • vecToF (pU v) + (t : F)⁻¹ • vecToF (pU' v) +
        (vecToF v - vecToF (pU v) - vecToF (pU' v)) := by
    intro t v
    change H t *ᵥ vecToF v = _
    have e1 : AF *ᵥ vecToF v = vecToF (pU v) := by rw [map_mulVec_vecToF, hA]
    have e2 : BF *ᵥ vecToF v = vecToF (pU' v) := by rw [map_mulVec_vecToF, hB]
    simp only [hH, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      e1, e2]
  have hvz : vecToF (F := F) (0 : Fin n → K) = 0 := by funext i; simp [vecToF]
  refine ⟨U, U', h, hU, hU'TS, hdim, hpair, fun t => ⟨fun u hu => ?_, fun u hu => ?_,
    fun w hw => ?_⟩⟩
  · rw [hh, (hUfix u hu).1, (hUfix u hu).2, hvz]; simp
  · rw [hh, (hU'fix u hu).1, (hU'fix u hu).2, hvz]; simp
  · obtain ⟨h1, h2⟩ := hWker w hw
    rw [hh, h1, h2, hvz]; simp

/-- The sum `Σ_{i,j} f i j` as diagonal plus symmetrized upper triangle. -/
theorem sum_sum_eq_diag_add_upper {R : Type*} [AddCommMonoid R] (f : Fin n → Fin n → R) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  have key : ∀ i j, f i j = (if i = j then f i j else 0) + (if i < j then f i j else 0) +
      (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp
    · simp [h, h.ne', not_lt.2 h.le]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [add_assoc]
  congr 1
  rw [Finset.sum_comm (f := fun i j => if j < i then f i j else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> simp

theorem quadF_apply (Q : QuadraticForm K (Fin n → K)) (v : Fin n → F) :
    quadF F Q v = v ⬝ᵥ ((qMat Q).map (algebraMap K F)) *ᵥ v := by
  simp [quadF, Matrix.toLinearMap₂'_apply']

theorem dot_conj {R : Type*} [CommRing R] (A B : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    v ⬝ᵥ (Aᵀ * B * A) *ᵥ v = (A *ᵥ v) ⬝ᵥ B *ᵥ (A *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v Aᵀ,
    Matrix.vecMul_transpose]

/-- Isometries of `Q` are isometries of `Q_F`. -/
theorem glMapF_mem_oG [CharP K 2] (Q : QuadraticForm K (Fin n → K)) {g : GL (Fin n) K}
    (hg : g ∈ oG Q) : glMapF F n g ∈ oG (quadF F Q) := by
  set G := (g : Matrix (Fin n) (Fin n) K)
  set M := Gᵀ * qMat Q * G - qMat Q
  have hM : ∀ v : Fin n → K, v ⬝ᵥ M *ᵥ v = 0 := by
    intro v
    have hgv : Q (G *ᵥ v) = Q v := hg v
    rw [quad_eq_dot, quad_eq_dot] at hgv
    simp only [M, Matrix.sub_mulVec, dotProduct_sub, dot_conj, hgv, sub_self]
  have hdiag : ∀ i, M i i = 0 := fun i => by simpa using hM (Pi.single i 1)
  have hsym : ∀ i j, M i j + M j i = 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [hdiag, add_zero]
    · have := hM (Pi.single i 1 + Pi.single j 1)
      simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct,
        Matrix.mulVec_single, hdiag] at this
      linear_combination this
  have hMF : ∀ w : Fin n → F, w ⬝ᵥ (M.map (algebraMap K F)) *ᵥ w = 0 := by
    intro w
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [show (∑ i, ∑ j, w i * (M.map (algebraMap K F) i j * w j)) =
        ∑ i, ∑ j, (fun i j => algebraMap K F (M i j) * w i * w j) i j from
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [Matrix.map_apply]; ring]
    rw [sum_sum_eq_diag_add_upper]
    have e1 : ∀ i j, algebraMap K F (M i j) * w i * w j + algebraMap K F (M j i) * w j * w i =
        algebraMap K F (M i j + M j i) * (w i * w j) := fun i j => by rw [map_add]; ring
    simp only [e1, hsym, hdiag, map_zero, zero_mul, Finset.sum_const_zero, ite_self, zero_add]
  intro v
  rw [quadF_apply, quadF_apply, ← sub_eq_zero]
  have hGF : ((glMapF F n g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = G.map (algebraMap K F) :=
    rfl
  have e : (G.map (algebraMap K F)) *ᵥ v ⬝ᵥ (qMat Q).map (algebraMap K F) *ᵥ
      ((G.map (algebraMap K F)) *ᵥ v) - v ⬝ᵥ (qMat Q).map (algebraMap K F) *ᵥ v =
      v ⬝ᵥ (M.map (algebraMap K F)) *ᵥ v := by
    rw [Matrix.map_sub _ (map_sub (algebraMap K F)), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.sub_mulVec,
      dotProduct_sub, dot_conj]
  rw [hGF, e, hMF v]

/-- The finite group `Ω(Q)` maps into `Ω(Q_F)`. -/
theorem glMapF_mem_omegaG [CharP K 2] (Q : QuadraticForm K (Fin n → K)) {g : GL (Fin n) K}
    (hg : g ∈ omegaG Q) : glMapF F n g ∈ omegaG (quadF F Q) := by
  have hle : (oG Q).map (glMapF F n) ≤ oG (quadF F Q) := by
    rintro _ ⟨x, hx, rfl⟩; exact glMapF_mem_oG Q hx
  have : glMapF F n g ∈ (omegaG Q).map (glMapF F n) := ⟨g, hg, rfl⟩
  rw [omegaG, Subgroup.map_commutator] at this
  exact Subgroup.commutator_mono hle hle this

/-! ### Helpers for `wittCochar_radical_curves`: scalar extension and the line radicals -/

theorem vecToF_add (x y : Fin n → K) : vecToF (F := F) (x + y) = vecToF x + vecToF y := by
  funext i; simp [vecToF]

theorem vecToF_sub (x y : Fin n → K) : vecToF (F := F) (x - y) = vecToF x - vecToF y := by
  funext i; simp [vecToF]

theorem vecToF_smul (c : K) (x : Fin n → K) :
    vecToF (F := F) (c • x) = algebraMap K F c • vecToF x := by
  funext i; simp [vecToF]

theorem vecToF_single (i : Fin n) : vecToF (F := F) (Pi.single i (1 : K)) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [vecToF]
  · simp [vecToF, h]

theorem vecToF_injective : Function.Injective (vecToF (K := K) (F := F) (n := n)) :=
  fun _ _ h => funext fun i => (algebraMap K F).injective (congrFun h i)

theorem vecToF_dot (M : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    vecToF (F := F) x ⬝ᵥ M.map (algebraMap K F) *ᵥ vecToF y = algebraMap K F (x ⬝ᵥ M *ᵥ y) := by
  rw [map_mulVec_vecToF]
  simp only [vecToF, dotProduct, map_sum, map_mul]

theorem quadF_vecToF (Q : QuadraticForm K (Fin n → K)) (x : Fin n → K) :
    quadF F Q (vecToF x) = algebraMap K F (Q x) := by
  rw [quadF_apply, vecToF_dot, ← quad_eq_dot]

theorem polar_quadF_vecToF (Q : QuadraticForm K (Fin n → K)) (x y : Fin n → K) :
    QuadraticMap.polar (quadF F Q) (vecToF x) (vecToF y) =
      algebraMap K F (QuadraticMap.polar Q x y) := by
  simp only [QuadraticMap.polar, ← vecToF_add, quadF_vecToF, map_sub]

/-- The polar form of `Q_F` has Gram matrix the scalar extension of that of `Q`. -/
theorem polarBilin_quadF [CharP K 2] (Q : QuadraticForm K (Fin n → K)) :
    QuadraticMap.polarBilin (quadF F Q) =
      Matrix.toLinearMap₂' F ((polarMat Q).map (algebraMap K F)) := by
  refine LinearMap.ext₂ fun x y => ?_
  rw [QuadraticMap.polarBilin_apply_apply, quadF, LinearMap.BilinMap.polar_toQuadraticMap,
    Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply',
    ← qMat_add_transpose Q, Matrix.map_add _ (map_add _), Matrix.add_mulVec, dotProduct_add,
    Matrix.transpose_map, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec y,
    dotProduct_comm (y ᵥ* _) x]

/-- `Q_F` is nondegenerate. -/
theorem quadF_nondegenerate [CharP K 2] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) :
    (QuadraticMap.polarBilin (quadF F Q)).Nondegenerate := by
  rw [polarBilin_quadF, Matrix.nondegenerate_toLinearMap₂'_iff,
    Matrix.nondegenerate_iff_det_ne_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).2 (polarMat_det_ne_zero Q hV)

/-- The scalar extension of a Siegel transformation `ρ_{u,v}` of `Q` is the Siegel transformation
`ρ_{u_F, v_F}` of `Q_F`. -/
theorem isSieg_glMapF (Q : QuadraticForm K (Fin n → K)) {u v : Fin n → K} {g : GL (Fin n) K}
    (hg : P6bC2Dens.IsSieg Q u v g) :
    P6bC2Dens.IsSieg (quadF F Q) (vecToF u) (vecToF v) (glMapF F n g) := by
  have hGF : ((glMapF F n g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      (g : Matrix (Fin n) (Fin n) K).map (algebraMap K F) := rfl
  have key : Matrix.mulVecLin ((glMapF F n g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      P6bC2Dens.siegLin (quadF F Q) (vecToF u) (vecToF v) := by
    refine (Pi.basisFun F (Fin n)).ext fun i => ?_
    rw [Pi.basisFun_apply, Matrix.mulVecLin_apply, ← vecToF_single (K := K), hGF,
      map_mulVec_vecToF, hg, P6bC2Dens.siegLin_apply, P6bC2Dens.siegLin_apply,
      polar_quadF_vecToF, polar_quadF_vecToF, quadF_vecToF, vecToF_sub, vecToF_sub, vecToF_add,
      vecToF_smul, vecToF_smul, vecToF_smul, map_mul]
  intro z
  exact LinearMap.congr_fun key z

/-- A quadratic form `z ↦ zᵀ N z` over `F` vanishes if it vanishes on the `K`-rational vectors. -/
theorem dot_eq_zero_of_vecToF {N : Matrix (Fin n) (Fin n) F}
    (hN : ∀ x : Fin n → K, vecToF (F := F) x ⬝ᵥ N *ᵥ vecToF x = 0) (w : Fin n → F) :
    w ⬝ᵥ N *ᵥ w = 0 := by
  have hdiag : ∀ i, N i i = 0 := fun i => by simpa [vecToF_single] using hN (Pi.single i 1)
  have hsym : ∀ i j, N i j + N j i = 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [hdiag, add_zero]
    · have := hN (Pi.single i 1 + Pi.single j 1)
      rw [vecToF_add, vecToF_single, vecToF_single] at this
      simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct,
        Matrix.mulVec_single, hdiag] at this
      linear_combination this
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [show (∑ i, ∑ j, w i * (N i j * w j)) =
      ∑ i, ∑ j, (fun i j => N i j * w i * w j) i j from
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring]
  rw [sum_sum_eq_diag_add_upper]
  have e1 : ∀ i j, N i j * w i * w j + N j i * w j * w i = (N i j + N j i) * (w i * w j) :=
    fun i j => by ring
  simp only [e1, hsym, hdiag, zero_mul, Finset.sum_const_zero, ite_self, zero_add]

/-- A cocharacter `h(t)` acting as `t`, `t⁻¹`, `1` on `U`, `U'`, `(U + U')^⊥` (totally singular
`U`, `U'` with `K^n = U + U' + (U + U')^⊥`) is an isometry of `Q_F`. -/
theorem cochar_isometry (Q : QuadraticForm K (Fin n → K)) {U U' : Submodule K (Fin n → K)}
    (hU : IsTotSing Q U) (hU' : IsTotSing Q U')
    (hdec : ∀ x, ∃ a ∈ U, ∃ b ∈ U', ∃ c ∈ (P6bC2Dens.pB Q).orthogonal (U ⊔ U'), x = a + b + c)
    {H : Matrix (Fin n) (Fin n) F} {t : F} (ht : t ≠ 0)
    (hHU : ∀ u ∈ U, H *ᵥ vecToF u = t • vecToF u)
    (hHU' : ∀ u ∈ U', H *ᵥ vecToF u = t⁻¹ • vecToF u)
    (hHW : ∀ w, (∀ u ∈ U ⊔ U', QuadraticMap.polar Q u w = 0) → H *ᵥ vecToF w = vecToF w)
    (z : Fin n → F) : quadF F Q (H *ᵥ z) = quadF F Q z := by
  set M := (qMat Q).map (algebraMap K F)
  suffices hz : ∀ z, z ⬝ᵥ (Hᵀ * M * H - M) *ᵥ z = 0 by
    rw [quadF_apply, quadF_apply, ← sub_eq_zero, ← dot_conj, ← dotProduct_sub,
      ← Matrix.sub_mulVec]
    exact hz z
  refine dot_eq_zero_of_vecToF (K := K) fun x => ?_
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hdec x
  have hac : QuadraticMap.polar Q a c = 0 := hc a (Submodule.mem_sup_left ha)
  have hbc : QuadraticMap.polar Q b c = 0 := hc b (Submodule.mem_sup_right hb)
  rw [Matrix.sub_mulVec, dotProduct_sub, dot_conj, sub_eq_zero, ← quadF_apply, ← quadF_apply,
    vecToF_add, vecToF_add, Matrix.mulVec_add, Matrix.mulVec_add, hHU a ha, hHU' b hb,
    hHW c hc]
  simp only [QuadraticMap.map_add (quadF F Q), QuadraticMap.map_smul,
    QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    quadF_vecToF, polar_quadF_vecToF, hU a ha, hU' b hb, hac, hbc, map_zero, smul_eq_mul]
  field_simp
  ring

/-- **One radical.** Let `U`, `U'` be totally singular of equal dimension in perfect polar
duality, and `h` a cocharacter acting as `t`, `t⁻¹`, `1` on `U`, `U'`, `(U + U')^⊥`. For `e ∈ U`,
`e' ∈ U'` with `β(e, e') = 1`, the unipotent radical of the stabilizer of the line `F e_F` lies in
every group `G` containing `h(F^×)` and the finite group `Ω(Q)`. Every element of that radical is a
Siegel transformation `ρ_{e_F, y}` (`P6bC2Dens.line_isSieg`); `y` is an `F`-combination of
`K`-rational vectors of `e^⊥ = U + (U' ∩ e^⊥) + (U + U')^⊥`; conjugation by `h(t)` takes the
finite `ρ_{e, a}` to `ρ_{e, t² a}` (`a ∈ U`) and `ρ_{e, w}` to `ρ_{e, t w}` (`w ∈ (U + U')^⊥`),
and every element of the algebraically closed `F` is a square (`family:orthogonal-density`); for `b ∈ U' ∩ e^⊥`, `ρ_{b,z} ρ_{e, c a} ρ_{b,z}⁻¹ = ρ_{e, c a} ρ_{e, c b}` with
`a ∈ U^⊥`, `z ∈ U'^⊥ ∩ e^⊥`, `β(a, z) = 1`. -/
theorem unipRad_line_subset [Fintype K] [CharP K 2] [IsAlgClosed F]
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) {U U' : Submodule K (Fin n → K)} (hU : IsTotSing Q U)
    (hU' : IsTotSing Q U') (hdim : Module.finrank K U' = Module.finrank K U)
    (hpair : ∀ u ∈ U, (∀ u' ∈ U', QuadraticMap.polar Q u u' = 0) → u = 0)
    (h : Fˣ →* GL (Fin n) F)
    (hact : ∀ t : Fˣ,
      (∀ u ∈ U, (h t : Matrix (Fin n) (Fin n) F) *ᵥ vecToF u = (t : F) • vecToF u) ∧
      (∀ u ∈ U', (h t : Matrix (Fin n) (Fin n) F) *ᵥ vecToF u = (t : F)⁻¹ • vecToF u) ∧
      (∀ w, (∀ u ∈ U ⊔ U', QuadraticMap.polar Q u w = 0) →
        (h t : Matrix (Fin n) (Fin n) F) *ᵥ vecToF w = vecToF w))
    (G : Subgroup (GL (Fin n) F)) (hGh : ∀ t, h t ∈ G)
    (hGΩ : ∀ g ∈ omegaG Q, glMapF F n g ∈ G) {e e' : Fin n → K} (he : e ∈ U)
    (hee' : QuadraticMap.polar Q e e' = 1) :
    unipRad (quadF F Q) (Submodule.span F {vecToF e}) ⊆ G := by
  have hQ : (P6bC2Dens.pB Q).Nondegenerate := hV
  have hn : 64 ≤ n := hS.1
  have hpairL : ∀ w ∈ U, (∀ w' ∈ U', QuadraticMap.polar Q w' w = 0) → w = 0 :=
    fun w hw h => hpair w hw fun w' hw' => by rw [QuadraticMap.polar_comm]; exact h w' hw'
  have hpair' := P6bC2Dens.pair_symm hQ hdim hpairL
  have hdec := P6bC2Dens.exists_decomp3 hQ hU hdim hpair
  have hiso : ∀ t : Fˣ, h t ∈ oG (quadF F Q) := fun t =>
    cochar_isometry Q hU hU' hdec t.ne_zero (hact t).1 (hact t).2.1 (hact t).2.2
  set eF : Fin n → F := vecToF e
  have heq : Q e = 0 := hU e he
  have heF : quadF F Q eF = 0 := by rw [quadF_vecToF, heq, map_zero]
  have hee'F : QuadraticMap.polar (quadF F Q) eF (vecToF e') = 1 := by
    rw [polar_quadF_vecToF, hee', map_one]
  set S := P6bC2Dens.siegAdd (quadF F Q) heF G
  -- the radical part `U`: conjugation by `h(t)` scales by `t²`
  have hMa : ∀ a ∈ U, ∀ c : F, c • vecToF a ∈ S := by
    intro a ha c
    by_cases hc : c = 0
    · rw [hc, zero_smul]; exact S.zero_mem
    obtain ⟨t, rfl⟩ : ∃ t, t * t = c := by
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
      exact ⟨t, by rw [← ht]; ring⟩
    have ht : t ≠ 0 := by rintro rfl; simp at hc
    have hea : QuadraticMap.polar Q e a = 0 := polar_eq_zero_of_totSing Q hU he ha
    obtain ⟨r, hr⟩ := P6bC2Dens.isSieg_exists heq hea
    have hrΩ := P6bC2Dens.isSieg_mem_omegaG hV hS heq hea hr
    have hc' := (isSieg_glMapF (F := F) Q hr).conj (hiso (Units.mk0 t ht))
    rw [(hact _).1 e he, (hact _).1 a ha, P6bC2Dens.IsSieg.smul_left, smul_smul,
      Units.val_mk0] at hc'
    refine ⟨by rw [QuadraticMap.polar_smul_right, polar_quadF_vecToF, hea, map_zero, smul_zero],
      fun g hg => ?_⟩
    rw [P6bC2Dens.isSieg_unique hg hc']
    exact G.mul_mem (G.mul_mem (hGh _) (hGΩ r hrΩ)) (G.inv_mem (hGh _))
  -- the radical part `(U + U')^⊥`: conjugation by `h(t)` scales by `t`
  have hMc : ∀ w ∈ (P6bC2Dens.pB Q).orthogonal (U ⊔ U'), ∀ c : F, c • vecToF w ∈ S := by
    intro w hw c
    by_cases hc : c = 0
    · rw [hc, zero_smul]; exact S.zero_mem
    have hew : QuadraticMap.polar Q e w = 0 := hw e (Submodule.mem_sup_left he)
    obtain ⟨r, hr⟩ := P6bC2Dens.isSieg_exists heq hew
    have hrΩ := P6bC2Dens.isSieg_mem_omegaG hV hS heq hew hr
    have hc' := (isSieg_glMapF (F := F) Q hr).conj (hiso (Units.mk0 c hc))
    rw [(hact _).1 e he, (hact _).2.2 w hw, P6bC2Dens.IsSieg.smul_left, Units.val_mk0] at hc'
    refine ⟨by rw [QuadraticMap.polar_smul_right, polar_quadF_vecToF, hew, map_zero, smul_zero],
      fun g hg => ?_⟩
    rw [P6bC2Dens.isSieg_unique hg hc']
    exact G.mul_mem (G.mul_mem (hGh _) (hGΩ r hrΩ)) (G.inv_mem (hGh _))
  -- `U^⊥ = U + (U + U')^⊥`
  have hMperp : ∀ a ∈ (P6bC2Dens.pB Q).orthogonal U, ∀ c : F, c • vecToF a ∈ S := by
    intro a ha c
    obtain ⟨a1, ha1, b1, hb1, c1, hc1, rfl⟩ := hdec a
    have hb10 : b1 = 0 := by
      refine hpair' b1 hb1 fun w hw => ?_
      have h1 : QuadraticMap.polar Q w (a1 + b1 + c1) = 0 := ha w hw
      have h2 : QuadraticMap.polar Q w c1 = 0 := hc1 w (Submodule.mem_sup_left hw)
      rw [QuadraticMap.polar_add_right, QuadraticMap.polar_add_right,
        polar_eq_zero_of_totSing Q hU hw ha1, h2, zero_add, add_zero] at h1
      exact h1
    rw [hb10, add_zero, vecToF_add, smul_add]
    exact S.add_mem (hMa a1 ha1 c) (hMc c1 hc1 c)
  -- the Levi part `U' ∩ e^⊥`, by conjugation with a finite Siegel transformation
  have hMb : ∀ b ∈ U', QuadraticMap.polar Q e b = 0 → ∀ c : F, c • vecToF b ∈ S := by
    intro b hb heb c
    obtain ⟨a', ha', hba', z, hz, hez, ha'z⟩ :=
      P6bC2Dens.exists_pair hQ (by omega) hU hpair' he b
    have hbz : QuadraticMap.polar Q b z = 0 := hz b hb
    have hbq : Q b = 0 := hU' b hb
    obtain ⟨k, hk⟩ := P6bC2Dens.isSieg_exists hbq hbz
    have hkΩ := P6bC2Dens.isSieg_mem_omegaG hV hS hbq hbz hk
    have hkF := isSieg_glMapF (F := F) Q hk
    have hkO : glMapF F n k ∈ oG (quadF F Q) := hkF.mem_oG (by rw [quadF_vecToF, hbq, map_zero])
      (by rw [polar_quadF_vecToF, hbz, map_zero])
    have hke : ((glMapF F n k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ eF = eF := by
      rw [hkF, P6bC2Dens.siegLin_apply, polar_quadF_vecToF, polar_quadF_vecToF, hez, heb]
      simp
    have hka : ((glMapF F n k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ (c • vecToF a') =
        c • vecToF a' + c • vecToF b := by
      rw [Matrix.mulVec_smul, hkF, P6bC2Dens.siegLin_apply, polar_quadF_vecToF,
        polar_quadF_vecToF, ha'z, QuadraticMap.polar_comm Q a' b, hba']
      simp [smul_add]
    obtain ⟨hpA, hGA⟩ := hMperp a' ha' c
    obtain ⟨r, hr⟩ := P6bC2Dens.isSieg_exists heF hpA
    have hc := hr.conj hkO
    rw [hke, hka] at hc
    have hpb : QuadraticMap.polar (quadF F Q) eF (c • vecToF b) = 0 := by
      rw [QuadraticMap.polar_smul_right, polar_quadF_vecToF, heb, map_zero, smul_zero]
    refine ⟨hpb, fun g hg => ?_⟩
    have heq' := P6bC2Dens.isSieg_unique hc (hr.mul hg heF hpA hpb)
    have : g = r⁻¹ * (glMapF F n k * r * (glMapF F n k)⁻¹) := by
      rw [heq', inv_mul_cancel_left]
    rw [this]
    exact G.mul_mem (G.inv_mem (hGA r hr))
      (G.mul_mem (G.mul_mem (hGΩ k hkΩ) (hGA r hr)) (G.inv_mem (hGΩ k hkΩ)))
  -- every `K`-rational vector of `e^⊥`
  have hM : ∀ x, QuadraticMap.polar Q e x = 0 → ∀ c : F, c • vecToF x ∈ S := by
    intro x hx c
    obtain ⟨a, ha, b, hb, w, hw, rfl⟩ := hdec x
    have heb : QuadraticMap.polar Q e b = 0 := by
      have h2 : QuadraticMap.polar Q e w = 0 := hw e (Submodule.mem_sup_left he)
      rw [QuadraticMap.polar_add_right, QuadraticMap.polar_add_right,
        polar_eq_zero_of_totSing Q hU he ha, h2, zero_add, add_zero] at hx
      exact hx
    rw [vecToF_add, vecToF_add, smul_add, smul_add]
    exact S.add_mem (S.add_mem (hMa a ha c) (hMb b hb heb c)) (hMc w hw c)
  -- every `y ∈ e_F^⊥`
  have hall : ∀ y, QuadraticMap.polar (quadF F Q) eF y = 0 → y ∈ S := by
    intro y hy
    set x : Fin n → Fin n → K := fun i =>
      Pi.single i 1 - QuadraticMap.polar Q e (Pi.single i 1) • e'
    have hx : ∀ i, QuadraticMap.polar Q e (x i) = 0 := fun i => by
      simp only [x, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, hee',
        smul_eq_mul, mul_one, sub_self]
    have hyexp : y = ∑ i, y i • vecToF (F := F) (Pi.single i (1 : K)) := by
      simp only [vecToF_single]
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    set φ := QuadraticMap.polarBilin (quadF F Q) eF
    have hφ : ∑ i, y i * algebraMap K F (QuadraticMap.polar Q e (Pi.single i 1)) = 0 := by
      have : φ y = 0 := hy
      rw [hyexp, map_sum] at this
      simpa only [φ, eF, QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul,
        polar_quadF_vecToF] using this
    have hsum : y = ∑ i, y i • vecToF (F := F) (x i) := by
      simp only [x, vecToF_sub, vecToF_smul, smul_sub, Finset.sum_sub_distrib, smul_smul]
      rw [← Finset.sum_smul, hφ, zero_smul, sub_zero]
      exact hyexp
    rw [hsum]
    exact S.sum_mem fun i _ => hM (x i) (hx i) (y i)
  -- every element of the radical of the line
  intro g hg
  obtain ⟨hgO, h1, h2, h3⟩ := hg
  have hmem : eF ∈ Submodule.span F {eF} := Submodule.mem_span_singleton_self eF
  obtain ⟨y, hy, hgy⟩ := P6bC2Dens.line_isSieg heF hee'F hgO (fun v => h1 v eF hmem)
    (fun v hv => by
      have hv' : v ∈ polarOrth (quadF F Q) (Submodule.span F {eF}) := by
        intro x hx
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [QuadraticMap.polar_smul_left, hv, smul_zero]
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (h2 v hv')
      exact ⟨s, hs.symm⟩)
    (h3 eF hmem)
  exact (hall y hy).2 g hgy

/-! ### Helpers for `wittCochar_sq_mem`: grade projectors and scalar extension -/

/-- The operator `X ↦ P X Rᵀ` on `Mat(n, L)`. -/
def pairOp {L : Type} [Field L] (P R : Matrix (Fin n) (Fin n) L) :
    Module.End L (Matrix (Fin n) (Fin n) L) where
  toFun X := P * X * Rᵀ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

@[simp] theorem pairOp_apply {L : Type} [Field L] (P R X : Matrix (Fin n) (Fin n) L) :
    pairOp P R X = P * X * Rᵀ := rfl

theorem pairOp_add_left {L : Type} [Field L] (P P' R : Matrix (Fin n) (Fin n) L) :
    pairOp (P + P') R = pairOp P R + pairOp P' R :=
  LinearMap.ext fun X => by simp [Matrix.add_mul]

theorem pairOp_add_right {L : Type} [Field L] (P R R' : Matrix (Fin n) (Fin n) L) :
    pairOp P (R + R') = pairOp P R + pairOp P R' :=
  LinearMap.ext fun X => by simp [Matrix.mul_add]

theorem pairOp_smul_left {L : Type} [Field L] (c : L) (P R : Matrix (Fin n) (Fin n) L) :
    pairOp (c • P) R = c • pairOp P R :=
  LinearMap.ext fun X => by simp

theorem pairOp_smul_right {L : Type} [Field L] (c : L) (P R : Matrix (Fin n) (Fin n) L) :
    pairOp P (c • R) = c • pairOp P R :=
  LinearMap.ext fun X => by simp

theorem pairOp_mul {L : Type} [Field L] (P R P' R' : Matrix (Fin n) (Fin n) L) :
    pairOp P R * pairOp P' R' = pairOp (P * P') (R * R') :=
  LinearMap.ext fun X => by simp [Matrix.mul_assoc, Matrix.transpose_mul]

theorem pairOp_zero_left {L : Type} [Field L] (R : Matrix (Fin n) (Fin n) L) :
    pairOp (0 : Matrix (Fin n) (Fin n) L) R = 0 := LinearMap.ext fun X => by simp

theorem pairOp_zero_right {L : Type} [Field L] (P : Matrix (Fin n) (Fin n) L) :
    pairOp P (0 : Matrix (Fin n) (Fin n) L) = 0 := LinearMap.ext fun X => by simp

/-- The finite Levi: the stabilizer in `Ω(Q)` of the decomposition `K^n = U ⊕ U' ⊕ W` with
projections `A`, `B`, `1 - A - B`, i.e. the elements commuting with `A` and `B` (`family:orthogonal-density`). -/
def leviSub (Q : QuadraticForm K (Fin n → K)) (A B : Matrix (Fin n) (Fin n) K) :
    Subgroup (omegaG Q) where
  carrier := {g | ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * A =
      A * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
    ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * B =
      B * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, Units.val_mul] at *
    exact ⟨by rw [Matrix.mul_assoc, hh.1, ← Matrix.mul_assoc, hg.1, Matrix.mul_assoc],
      by rw [Matrix.mul_assoc, hh.2, ← Matrix.mul_assoc, hg.2, Matrix.mul_assoc]⟩
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq, InvMemClass.coe_inv] at *
    set G := ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    set Gi := (((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have h1 : Gi * G = 1 := by simp [Gi, G]
    have h2 : G * Gi = 1 := by simp [Gi, G]
    refine ⟨?_, ?_⟩
    · calc Gi * A = Gi * A * (G * Gi) := by rw [h2, Matrix.mul_one]
        _ = Gi * (G * A) * Gi := by rw [hg.1]; simp only [Matrix.mul_assoc]
        _ = A * Gi := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    · calc Gi * B = Gi * B * (G * Gi) := by rw [h2, Matrix.mul_one]
        _ = Gi * (G * B) * Gi := by rw [hg.2]; simp only [Matrix.mul_assoc]
        _ = B * Gi := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- The matrices `A`, `B`, `C` of `wittGrade_mem_envAlg` are the projections of
`K^n = U ⊕ U' ⊕ (U + U')^⊥`. -/
theorem wittProj_mul [CharP K 2] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) {U U' : Submodule K (Fin n → K)} (hU : IsTotSing Q U)
    (hU' : IsTotSing Q U') (hdim : Module.finrank K U' = Module.finrank K U)
    (hpair : ∀ u ∈ U, (∀ u' ∈ U', QuadraticMap.polar Q u u' = 0) → u = 0)
    {A B C : Matrix (Fin n) (Fin n) K} (hA : ∀ v, A *ᵥ v ∈ U) (hB : ∀ v, B *ᵥ v ∈ U')
    (hC : ∀ v, ∀ u ∈ U ⊔ U', QuadraticMap.polar Q u (C *ᵥ v) = 0) (hsum : A + B + C = 1) :
    A * A = A ∧ A * B = 0 ∧ A * C = 0 ∧ B * A = 0 ∧ B * B = B ∧ B * C = 0 ∧ C * A = 0 ∧
      C * B = 0 ∧ C * C = C := by
  have hQ : (P6bC2Dens.pB Q).Nondegenerate := hV
  have hpairL : ∀ w ∈ U, (∀ w' ∈ U', QuadraticMap.polar Q w' w = 0) → w = 0 :=
    fun w hw h => hpair w hw fun w' hw' => by rw [QuadraticMap.polar_comm]; exact h w' hw'
  have hpair' := P6bC2Dens.pair_symm hQ hdim hpairL
  have hdecv : ∀ v, v = A *ᵥ v + B *ᵥ v + C *ᵥ v := fun v => by
    rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, hsum, Matrix.one_mulVec]
  have sol : ∀ v x y z : Fin n → K, v = x + y + z →
      y = v - x - z ∧ x = v - y - z ∧ z = v - x - y := by
    rintro v x y z rfl; exact ⟨by abel, by abel, by abel⟩
  have hUU : ∀ x ∈ U, ∀ y ∈ U, QuadraticMap.polar Q x y = 0 :=
    fun x hx y hy => polar_eq_zero_of_totSing Q hU hx hy
  have hU'U' : ∀ x ∈ U', ∀ y ∈ U', QuadraticMap.polar Q x y = 0 :=
    fun x hx y hy => polar_eq_zero_of_totSing Q hU' hx hy
  have hCU : ∀ v, ∀ x ∈ U, QuadraticMap.polar Q x (C *ᵥ v) = 0 :=
    fun v x hx => hC v x (Submodule.mem_sup_left hx)
  have hCU' : ∀ v, ∀ x ∈ U', QuadraticMap.polar Q x (C *ᵥ v) = 0 :=
    fun v x hx => hC v x (Submodule.mem_sup_right hx)
  -- `B` and `C` vanish on `U`; `A` and `C` vanish on `U'`; `A` and `B` vanish on `W`
  have hBU : ∀ u ∈ U, B *ᵥ u = 0 := by
    intro u hu
    refine hpair' _ (hB u) fun x hx => ?_
    have e : B *ᵥ u = u - A *ᵥ u - C *ᵥ u := (sol _ _ _ _ (hdecv u)).1
    rw [e, QuadraticMap.polar_sub_right, QuadraticMap.polar_sub_right, hUU x hx u hu,
      hUU x hx _ (hA u), hCU u x hx, sub_zero, sub_zero]
  have hCU0 : ∀ u ∈ U, C *ᵥ u = 0 := by
    intro u hu
    have hCmem : C *ᵥ u ∈ U := by
      have e : C *ᵥ u = u - A *ᵥ u := by
        rw [(sol _ _ _ _ (hdecv u)).2.2, hBU u hu, sub_zero]
      rw [e]; exact U.sub_mem hu (hA u)
    refine hpair _ hCmem fun x hx => ?_
    rw [QuadraticMap.polar_comm]; exact hCU' u x hx
  have hAU' : ∀ u ∈ U', A *ᵥ u = 0 := by
    intro u hu
    refine hpair _ (hA u) fun x hx => ?_
    have e : A *ᵥ u = u - B *ᵥ u - C *ᵥ u := (sol _ _ _ _ (hdecv u)).2.1
    rw [e, QuadraticMap.polar_sub_left, QuadraticMap.polar_sub_left, hU'U' u hu x hx,
      hU'U' _ (hB u) x hx, QuadraticMap.polar_comm, hCU' u x hx, sub_zero, sub_zero]
  have hCU'0 : ∀ u ∈ U', C *ᵥ u = 0 := by
    intro u hu
    have hCmem : C *ᵥ u ∈ U' := by
      have e : C *ᵥ u = u - B *ᵥ u := by
        rw [(sol _ _ _ _ (hdecv u)).2.2, hAU' u hu, sub_zero]
      rw [e]; exact U'.sub_mem hu (hB u)
    exact hpair' _ hCmem fun x hx => hCU u x hx
  have hAC : ∀ v, A *ᵥ (C *ᵥ v) = 0 := by
    intro v
    refine hpair _ (hA _) fun x hx => ?_
    have e : A *ᵥ (C *ᵥ v) = C *ᵥ v - B *ᵥ (C *ᵥ v) - C *ᵥ (C *ᵥ v) :=
      (sol _ _ _ _ (hdecv (C *ᵥ v))).2.1
    rw [e, QuadraticMap.polar_sub_left, QuadraticMap.polar_sub_left, QuadraticMap.polar_comm,
      hCU' v x hx, hU'U' _ (hB _) x hx, QuadraticMap.polar_comm, hCU' _ x hx, sub_zero, sub_zero]
  have hBC : ∀ v, B *ᵥ (C *ᵥ v) = 0 := by
    intro v
    refine hpair' _ (hB _) fun x hx => ?_
    have e : B *ᵥ (C *ᵥ v) = C *ᵥ v - C *ᵥ (C *ᵥ v) := by
      rw [(sol _ _ _ _ (hdecv (C *ᵥ v))).1, hAC v, sub_zero]
    rw [e, QuadraticMap.polar_sub_right, hCU v x hx, hCU _ x hx, sub_zero]
  have hAA : ∀ v, A *ᵥ (A *ᵥ v) = A *ᵥ v := fun v => by
    have h := hdecv (A *ᵥ v)
    rw [hBU _ (hA v), hCU0 _ (hA v), add_zero, add_zero] at h
    exact h.symm
  have hBB : ∀ v, B *ᵥ (B *ᵥ v) = B *ᵥ v := fun v => by
    have h := hdecv (B *ᵥ v)
    rw [hAU' _ (hB v), hCU'0 _ (hB v), zero_add, add_zero] at h
    exact h.symm
  have hCC : ∀ v, C *ᵥ (C *ᵥ v) = C *ᵥ v := fun v => by
    have h := hdecv (C *ᵥ v)
    rw [hAC v, hBC v, zero_add, zero_add] at h
    exact h.symm
  have ext : ∀ {M N : Matrix (Fin n) (Fin n) K}, (∀ v, M *ᵥ v = N *ᵥ v) → M = N :=
    fun h => P6bC2Dens.mat_ext_mulVec' h
  refine ⟨ext fun v => ?_, ext fun v => ?_, ext fun v => ?_, ext fun v => ?_, ext fun v => ?_,
    ext fun v => ?_, ext fun v => ?_, ext fun v => ?_, ext fun v => ?_⟩ <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  · exact hAA v
  · exact hAU' _ (hB v)
  · exact hAC v
  · exact hBU _ (hA v)
  · exact hBB v
  · exact hBC v
  · exact hCU0 _ (hA v)
  · exact hCU'0 _ (hB v)
  · exact hCC v

/-- **The Levi components of different grades are composition-disjoint** (`family:orthogonal-density`: "The five square grades have disjoint finite Levi types"). In the setting of
`wittGrade_mem_envAlg`, for each of the four grade projections `Π` of `T = Mat(n, K)` with nonzero
grade, the image of `Π` (the grade) and its kernel (the sum of the other grades) are
composition-disjoint modules for the finite Levi `leviSub Q A B` (acting by `X ↦ g X gᵀ`).

Proof (the paper's argument; `GroupIso.W4SqR.orth_leviGrade`, with
`Cited.steinberg_leviSquare_disjoint` for `SL(U)`, `c = 0`). In coordinates adapted to
`K^n = U ⊕ U' ⊕ W` (`W = (U + U')^⊥`; dual bases of `U`, `U'`; `dim U ≥ 16` in the stable range;
`W` anisotropic of dimension at most `2` by Chevalley–Warning), `T` is the direct sum of the nine
Levi-invariant blocks `P X Rᵀ`, `P, R ∈ {A, B, C}`, ranges of orthogonal idempotents, and it
suffices that blocks of different grades are composition-disjoint
(`W4SqR.compDisjoint_sum_idem`). The Levi contains `SL(U)` (acting by `g`, `g^{-T}`, `1` on `U`,
`U'`, `W`; in `Ω(Q) = [O(Q), O(Q)]` since transvections are commutators) and, in nonsplit type, an
element `z = [r_a, r_b]` of the torus `T₀` (a commutator of two reflections in vectors of the
anisotropic plane `W`), trivial on `U ⊕ U'` and without nonzero fixed vectors on `W`. As
`SL(U)`-modules the blocks are `E ⊗ E`, `E ⊗ E^*`, `E^* ⊗ E`, `E^* ⊗ E^*`, copies of `E` and of
`E^*` (the odd grades) and the trivial `W ⊗ W`; composition-disjointness for the subgroup implies it
for the Levi (`W4SqR.compDisjoint_of_comp`). The axiom separates the even blocks and `E` from
`E^*`; `E ⊗ E` and `E^* ⊗ E^*` have no trivial factor because `E ⊗ E^* ⊇ K · 1`; the odd blocks
are separated from the `T₀`-trivial blocks `U ⊗ U`, `U ⊗ U'`, `U' ⊗ U`, `U' ⊗ U'` by `z` (a
polynomial in `z` coprime to `z - 1` kills them) and from `W ⊗ W` by the `SL(U)`-type (`E`, `E^*`
have no trivial factor, by transvections; the `T₀`-characters alone do not suffice when `q = 2`).
In split type `W = 0` and the odd grades vanish. -/
theorem leviGrade_compDisjoint [Fintype K] [CharP K 2] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable)
    {U U' : Submodule K (Fin n → K)} (hU : IsMaxTotSing Q U) (hU' : IsTotSing Q U')
    (hdim : Module.finrank K U' = Module.finrank K U)
    (hpair : ∀ u ∈ U, (∀ u' ∈ U', QuadraticMap.polar Q u u' = 0) → u = 0)
    {A B C : Matrix (Fin n) (Fin n) K} (hA : ∀ v, A *ᵥ v ∈ U) (hB : ∀ v, B *ᵥ v ∈ U')
    (hC : ∀ v, ∀ u ∈ U ⊔ U', QuadraticMap.polar Q u (C *ᵥ v) = 0) (hsum : A + B + C = 1) :
    ∀ Pr ∈ ({pairOp A A, pairOp A C + pairOp C A, pairOp B C + pairOp C B, pairOp B B} :
        Set (Module.End K (Matrix (Fin n) (Fin n) K))),
      CompDisjoint ((sqRep (omegaG Q)).comp (leviSub Q A B).subtype) (LinearMap.range Pr)
        ((sqRep (omegaG Q)).comp (leviSub Q A B).subtype) (LinearMap.ker Pr) :=
  W4SqR.orth_leviGrade Q hV hS hU hU' hdim hpair hA hB hC hsum
    (wittProj_mul Q hV hU.1 hU' hdim hpair hA hB hC hsum) (leviSub Q A B) (fun _ => Iff.rfl)

/-- **The grade projectors lie in the finite enveloping algebra** (`family:orthogonal-density`). Let `U` be a maximal totally singular subspace, `U'` a totally singular subspace in
perfect polar duality with `U`, and `A`, `B`, `C` matrices with `A + B + C = 1` whose images lie
in `U`, `U'` and `(U + U')^⊥` (so they are the projections of `K^n = U ⊕ U' ⊕ (U + U')^⊥`). Then
the projections of `T = Mat(n, K)` (`X ↦ g X gᵀ`) onto the grades `2`, `1`, `-1`, `-2` of the
cocharacter `t A + t⁻¹ B + C`, namely `X ↦ A X Aᵀ`, `X ↦ A X Cᵀ + C X Aᵀ`,
`X ↦ B X Cᵀ + C X Bᵀ` and `X ↦ B X Bᵀ`, lie in the `K`-span of the tensor-square matrices of
`Ω(Q)`.

Proof: each grade projection `Π` is idempotent and commutes with the finite Levi `leviSub Q A B`,
and its image and kernel are composition-disjoint Levi modules (`leviGrade_compDisjoint`), so
`family_joint_enveloping_splitting` puts `Π` into the enveloping algebra of the Levi, a
subalgebra of that of `Ω(Q)`. -/
theorem wittGrade_mem_envAlg [Fintype K] [CharP K 2] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable)
    {U U' : Submodule K (Fin n → K)} (hU : IsMaxTotSing Q U) (hU' : IsTotSing Q U')
    (hdim : Module.finrank K U' = Module.finrank K U)
    (hpair : ∀ u ∈ U, (∀ u' ∈ U', QuadraticMap.polar Q u u' = 0) → u = 0)
    {A B C : Matrix (Fin n) (Fin n) K} (hA : ∀ v, A *ᵥ v ∈ U) (hB : ∀ v, B *ᵥ v ∈ U')
    (hC : ∀ v, ∀ u ∈ U ⊔ U', QuadraticMap.polar Q u (C *ᵥ v) = 0) (hsum : A + B + C = 1) :
    pairOp A A ∈ envAlg (sqRep (omegaG Q)) ∧
      pairOp A C + pairOp C A ∈ envAlg (sqRep (omegaG Q)) ∧
      pairOp B C + pairOp C B ∈ envAlg (sqRep (omegaG Q)) ∧
      pairOp B B ∈ envAlg (sqRep (omegaG Q)) := by
  obtain ⟨hAA, hAB, hAC, hBA, hBB, hBC, hCA, hCB, hCC⟩ :=
    wittProj_mul Q hV hU.1 hU' hdim hpair hA hB hC hsum
  have hdisj := leviGrade_compDisjoint Q hV hS hU hU' hdim hpair hA hB hC hsum
  set D := leviSub Q A B
  set ρ := (sqRep (omegaG Q)).comp D.subtype
  have hfin : Finite D := by
    have := finite_subgroup_GL (omegaG Q)
    exact Subtype.finite
  have hle : envAlg ρ ≤ envAlg (sqRep (omegaG Q)) :=
    Submodule.span_mono (by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩)
  -- the Levi commutes with every `X ↦ P X Rᵀ`, `P, R ∈ {A, B, C}`
  have hCdef : C = 1 - A - B := by rw [← hsum]; abel
  have hcommP : ∀ g : D, ∀ P ∈ ({A, B, C} : Set (Matrix (Fin n) (Fin n) K)),
      (((g : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * P =
        P * (((g : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rintro ⟨g, hg⟩ P hP
    rcases hP with rfl | rfl | rfl
    · exact hg.1
    · exact hg.2
    · rw [hCdef]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hg.1, hg.2]
  have hcomm : ∀ g : D, ∀ P ∈ ({A, B, C} : Set (Matrix (Fin n) (Fin n) K)),
      ∀ R ∈ ({A, B, C} : Set (Matrix (Fin n) (Fin n) K)), ρ g * pairOp P R = pairOp P R * ρ g := by
    intro g P hP R hR
    refine LinearMap.ext fun X => ?_
    have h1 := hcommP g P hP
    have h2 := hcommP g R hR
    change (((g : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (P * X * Rᵀ) *
        (((g : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ =
      P * ((((g : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * X *
        (((g : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ) * Rᵀ
    have h2' : Rᵀ * (((g : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ =
        (((g : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * Rᵀ := by
      rw [← Matrix.transpose_mul, h2, Matrix.transpose_mul]
    calc _ = ((((g : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * P) * X *
          (Rᵀ * (((g : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = (P * (((g : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) * X *
          ((((g : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * Rᵀ) := by
          rw [h1, h2']
      _ = _ := by simp only [Matrix.mul_assoc]
  have hA' : A ∈ ({A, B, C} : Set (Matrix (Fin n) (Fin n) K)) := Or.inl rfl
  have hB' : B ∈ ({A, B, C} : Set (Matrix (Fin n) (Fin n) K)) := Or.inr (Or.inl rfl)
  have hC' : C ∈ ({A, B, C} : Set (Matrix (Fin n) (Fin n) K)) := Or.inr (Or.inr rfl)
  -- the splitting argument for one projection
  have key : ∀ Pr : Module.End K (Matrix (Fin n) (Fin n) K), IsIdempotentElem Pr →
      (∀ g : D, ρ g * Pr = Pr * ρ g) →
      CompDisjoint ρ (LinearMap.range Pr) ρ (LinearMap.ker Pr) → Pr ∈ envAlg (sqRep (omegaG Q)) := by
    intro Pr hid hc hd
    have hinvR : ∀ g, ∀ x ∈ LinearMap.range Pr, ρ g x ∈ LinearMap.range Pr := by
      rintro g _ ⟨y, rfl⟩
      exact ⟨ρ g y, LinearMap.congr_fun (hc g).symm y⟩
    have hinvK : ∀ g, ∀ x ∈ LinearMap.ker Pr, ρ g x ∈ LinearMap.ker Pr := by
      intro g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have := LinearMap.congr_fun (hc g) x
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, hx, map_zero] at this
      exact this.symm
    obtain ⟨h1, -, -⟩ := family_joint_enveloping_splitting ρ _ _ hinvR hinvK
      (LinearMap.IsIdempotentElem.isCompl hid) hd
    rw [← Submodule.projection, ← LinearMap.IsIdempotentElem.eq_projection hid] at h1
    exact hle h1
  refine ⟨key _ ?_ (fun g => hcomm g A hA' A hA') (hdisj _ (Or.inl rfl)),
    key _ ?_ (fun g => ?_) (hdisj _ (Or.inr (Or.inl rfl))),
    key _ ?_ (fun g => ?_) (hdisj _ (Or.inr (Or.inr (Or.inl rfl)))),
    key _ ?_ (fun g => hcomm g B hB' B hB') (hdisj _ (Or.inr (Or.inr (Or.inr rfl))))⟩
  · rw [IsIdempotentElem, pairOp_mul, hAA]
  · simp only [IsIdempotentElem, add_mul, mul_add, pairOp_mul, hAA, hCC, hAC, hCA,
      pairOp_zero_left, add_zero, zero_add]
  · rw [mul_add, add_mul, hcomm g A hA' C hC', hcomm g C hC' A hA']
  · simp only [IsIdempotentElem, add_mul, mul_add, pairOp_mul, hBB, hCC, hBC, hCB,
      pairOp_zero_left, add_zero, zero_add]
  · rw [mul_add, add_mul, hcomm g B hB' C hC', hcomm g C hC' B hB']
  · rw [IsIdempotentElem, pairOp_mul, hBB]

/-- Scalar extension of an operator on `Mat(n, K)`: the `F`-linear operator on `Mat(n, F)` that
agrees with `T` on the matrix units. -/
noncomputable def bcEnd (T : Module.End K (Matrix (Fin n) (Fin n) K)) :
    Module.End F (Matrix (Fin n) (Fin n) F) where
  toFun X := ∑ i, ∑ j, X i j • (T (Matrix.single i j 1)).map (algebraMap K F)
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum, smul_smul]

theorem endF_ext {φ ψ : Module.End F (Matrix (Fin n) (Fin n) F)}
    (h : ∀ i j, φ (Matrix.single i j 1) = ψ (Matrix.single i j 1)) : φ = ψ := by
  refine LinearMap.ext fun X => ?_
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : F) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, h]

theorem bcEnd_single (T : Module.End K (Matrix (Fin n) (Fin n) K)) (i j : Fin n) :
    bcEnd (F := F) T (Matrix.single i j 1) = (T (Matrix.single i j 1)).map (algebraMap K F) := by
  simp only [bcEnd, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i (fun k _ hk => Finset.sum_eq_zero fun l _ => by
      rw [Matrix.single_apply_of_row_ne (Ne.symm hk), zero_smul]) (by simp),
    Finset.sum_eq_single j (fun l _ hl => by rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hl),
      zero_smul]) (by simp), Matrix.single_apply_same, one_smul]

theorem bcEnd_add (T T' : Module.End K (Matrix (Fin n) (Fin n) K)) :
    bcEnd (F := F) (T + T') = bcEnd T + bcEnd T' :=
  endF_ext fun i j => by
    rw [LinearMap.add_apply, bcEnd_single, bcEnd_single, bcEnd_single, LinearMap.add_apply,
      Matrix.map_add _ (map_add _)]

theorem bcEnd_smul (c : K) (T : Module.End K (Matrix (Fin n) (Fin n) K)) :
    bcEnd (F := F) (c • T) = algebraMap K F c • bcEnd T :=
  endF_ext fun i j => by
    rw [LinearMap.smul_apply, bcEnd_single, bcEnd_single, LinearMap.smul_apply]
    ext k l
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem bcEnd_pairOp (P R : Matrix (Fin n) (Fin n) K) :
    bcEnd (F := F) (pairOp P R) = pairOp (P.map (algebraMap K F)) (R.map (algebraMap K F)) :=
  endF_ext fun i j => by
    rw [bcEnd_single, pairOp_apply, pairOp_apply, Matrix.map_mul, Matrix.map_mul,
      Matrix.transpose_map, Matrix.map_single, map_one]

/-- Scalar extension maps the `K`-span of `ρ(Ω(Q))` into its `F`-span `𝓔`. -/
theorem bcEnd_mem (Q : QuadraticForm K (Fin n → K)) {T : Module.End K (Matrix (Fin n) (Fin n) K)}
    (hT : T ∈ envAlg (sqRep (omegaG Q))) : bcEnd (F := F) T ∈ omegaEnvF F Q := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    have : sqRep (omegaG Q) g = pairOp ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
      LinearMap.ext fun X => rfl
    rw [this, bcEnd_pairOp]
    exact Submodule.subset_span ⟨g, LinearMap.ext fun X => rfl⟩
  | zero =>
    have : bcEnd (F := F) (0 : Module.End K (Matrix (Fin n) (Fin n) K)) = 0 :=
      endF_ext fun i j => by simp [bcEnd_single]
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [bcEnd_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [bcEnd_smul]; exact Submodule.smul_mem _ _ hx

/-- **The grading projectors lie in the finite enveloping algebra** (`family:orthogonal-density`). For a `K`-rational Witt cocharacter `h`, the tensor-square matrix of
every `h(t)` lies in the `F`-span `𝓔` of the tensor-square matrices of the finite group `Ω(Q)`.

Proof (with `leviGrade_compDisjoint`): with the projections `A`, `B`, `C` of
`K^n = U ⊕ U' ⊕ (U + U')^⊥` (`P6bC2Dens.exists_decomp3`), `h(t)` has matrix `t A + t⁻¹ B + C`, so
`ρ(h(t)) = Σ_i t^i P_i` with the grade projections `P_i` of `T = Mat(n, K)` scalar-extended
(`bcEnd`). The `P_i` with `i ≠ 0` lie in the `K`-span of `ρ(Ω(Q))` (`wittGrade_mem_envAlg`, by
`family_joint_enveloping_splitting` for the finite Levi), so does `P_0 = 1 - Σ_{i ≠ 0} P_i`, and
scalar extension maps that span into `𝓔` (`bcEnd_mem`). -/
theorem wittCochar_sq_mem [Fintype K] [CharP K 2] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable)
    {U U' : Submodule K (Fin n → K)} {h : Fˣ →* GL (Fin n) F} (hh : IsWittCochar Q U U' h)
    (t : Fˣ) : sqRepGL F n (h t) ∈ omegaEnvF F Q := by
  obtain ⟨hUm, hU', hdim, hpair, hact⟩ := hh
  have hQ : (P6bC2Dens.pB Q).Nondegenerate := hV
  have hdec := P6bC2Dens.exists_decomp3 hQ hUm.1 hdim hpair
  choose a ha b hb c hc hx using fun j : Fin n => hdec (Pi.single j (1 : K))
  have hcol : ∀ (w : Fin n → Fin n → K) (v : Fin n → K),
      (Matrix.of fun i j => w j i) *ᵥ v = ∑ j, v j • w j := by
    intro w v; ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hcolj : ∀ (w : Fin n → Fin n → K) (j : Fin n),
      (Matrix.of fun i j => w j i) *ᵥ Pi.single j 1 = w j := by
    intro w j
    rw [hcol, Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_smul])
      (by simp), Pi.single_eq_same, one_smul]
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => a j i
  set B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => b j i
  set C : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => c j i
  have hA : ∀ v, A *ᵥ v ∈ U := fun v => by
    rw [hcol]; exact U.sum_mem fun j _ => U.smul_mem _ (ha j)
  have hB : ∀ v, B *ᵥ v ∈ U' := fun v => by
    rw [hcol]; exact U'.sum_mem fun j _ => U'.smul_mem _ (hb j)
  have hC : ∀ v, ∀ u ∈ U ⊔ U', QuadraticMap.polar Q u (C *ᵥ v) = 0 := fun v u hu => by
    rw [hcol]
    change P6bC2Dens.pB Q u _ = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, (hc j) u hu, smul_zero]
  have hsum : A + B + C = 1 := by
    ext i j
    have := congrFun (hx j) i
    simp only [Pi.add_apply] at this
    simp only [A, B, C, Matrix.add_apply, Matrix.of_apply, ← this, Matrix.one_apply,
      Pi.single_apply]
  obtain ⟨h2, h1, hm1, hm2⟩ := wittGrade_mem_envAlg Q hV hS hUm hU' hdim hpair hA hB hC hsum
  have h0 : pairOp A B + pairOp B A + pairOp C C ∈ envAlg (sqRep (omegaG Q)) := by
    have hone : pairOp (1 : Matrix (Fin n) (Fin n) K) 1 ∈ envAlg (sqRep (omegaG Q)) :=
      Submodule.subset_span ⟨1, LinearMap.ext fun X => by simp [sqRep]⟩
    have e : pairOp A B + pairOp B A + pairOp C C = pairOp 1 1 - pairOp A A -
        (pairOp A C + pairOp C A) - (pairOp B C + pairOp C B) - pairOp B B := by
      rw [← hsum]; simp only [pairOp_add_left, pairOp_add_right]; abel
    rw [e]
    exact sub_mem (sub_mem (sub_mem (sub_mem hone h2) h1) hm1) hm2
  -- the matrix of `h(t)` is `t A + t⁻¹ B + C`
  set AF := A.map (algebraMap K F)
  set BF := B.map (algebraMap K F)
  set CF := C.map (algebraMap K F)
  have hH : ((h t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      (t : F) • AF + (t : F)⁻¹ • BF + CF := by
    apply Matrix.toLin'.injective
    refine (Pi.basisFun F (Fin n)).ext fun j => ?_
    rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, ← vecToF_single (K := K)]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      map_mulVec_vecToF, map_mulVec_vecToF, map_mulVec_vecToF, hcolj, hcolj, hcolj, hx j,
      vecToF_add, vecToF_add, Matrix.mulVec_add, Matrix.mulVec_add, (hact t).1 _ (ha j),
      (hact t).2.1 _ (hb j), (hact t).2.2 _ (hc j)]
  have hsq : sqRepGL F n (h t) =
      ((t : F) * t) • bcEnd (pairOp A A) + (t : F) • bcEnd (pairOp A C + pairOp C A) +
        bcEnd (pairOp A B + pairOp B A + pairOp C C) +
        (t : F)⁻¹ • bcEnd (pairOp B C + pairOp C B) +
        ((t : F)⁻¹ * (t : F)⁻¹) • bcEnd (pairOp B B) := by
    have e : sqRepGL F n (h t) = pairOp ((h t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)
        ((h t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := LinearMap.ext fun X => rfl
    have ht : (t : F) ≠ 0 := t.ne_zero
    rw [e, hH]
    simp only [bcEnd_add, bcEnd_pairOp, pairOp_add_left, pairOp_add_right, pairOp_smul_left,
      pairOp_smul_right, smul_add, smul_smul]
    rw [mul_inv_cancel₀ ht, inv_mul_cancel₀ ht, one_smul, one_smul]
    abel
  rw [hsq]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (bcEnd_mem Q h2)) (Submodule.smul_mem _ _ (bcEnd_mem Q h1)))
    (bcEnd_mem Q h0)) (Submodule.smul_mem _ _ (bcEnd_mem Q hm1)))
    (Submodule.smul_mem _ _ (bcEnd_mem Q hm2))

/-- **The radical curves** (`family:orthogonal-density`). For a `K`-rational Witt
cocharacter `h` over an algebraically closed `F`, `Q_F` is nondegenerate, and there are nonzero
totally singular subspaces `W`, `W'` of `F^n` of equal dimension in perfect polar duality whose
unipotent radicals lie in the group generated by `h(F^×)` and the finite group `Ω(Q)`.

Proof (a variant of the paper's argument, with the radicals of opposite singular lines instead of
those of `U_F`, `U'_F`): take `W = F e_F`, `W' = F e'_F` with `e ∈ U`, `e' ∈ U'`, `β(e, e') = 1`.
The radical of a singular line consists of Siegel transformations (`P6bC2Dens.line_isSieg`), and
conjugating the finite Siegel transformations by `h(t)` scales their parameters by `t²` on `U`
and by `t` on `(U + U')^⊥` (the paper's `u(Z) ↦ u(t² Z)`, `u(X, B) ↦ u(t X, t² B)`); every element
of `F` is a square, and the remaining Levi parameters in `U' ∩ e^⊥` come from one more conjugation
(`unipRad_line_subset`; for `W'` with `t ↦ h(t⁻¹)`). The finite Siegel transformations lie in
`Ω(Q)` (`P6bC2Dens.isSieg_mem_omegaG`, with the cited `taylor92_omega_two`). -/
theorem wittCochar_radical_curves [Fintype K] [CharP K 2] [IsAlgClosed F]
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable) {U U' : Submodule K (Fin n → K)}
    {h : Fˣ →* GL (Fin n) F} (hh : IsWittCochar Q U U' h) :
    (QuadraticMap.polarBilin (quadF F Q)).Nondegenerate ∧
    ∃ W W' : Submodule F (Fin n → F), IsTotSing (quadF F Q) W ∧ IsTotSing (quadF F Q) W' ∧
      W ≠ ⊥ ∧ Module.finrank F W' = Module.finrank F W ∧
      W ⊓ polarOrth (quadF F Q) W' = ⊥ ∧
      unipRad (quadF F Q) W ∪ unipRad (quadF F Q) W' ⊆
        Subgroup.closure (Set.range h ∪ glMapF F n '' (omegaG Q : Set (GL (Fin n) K))) := by
  obtain ⟨hUm, hU', hdim, hpair, hact⟩ := hh
  have hU := hUm.1
  have hQ : (P6bC2Dens.pB Q).Nondegenerate := hV
  have hn : 64 ≤ n := hS.1
  set G := Subgroup.closure (Set.range h ∪ glMapF F n '' (omegaG Q : Set (GL (Fin n) K)))
  have hGh : ∀ t, h t ∈ G := fun t => Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)
  have hGΩ : ∀ g ∈ omegaG Q, glMapF F n g ∈ G :=
    fun g hg => Subgroup.subset_closure (Or.inr ⟨g, hg, rfl⟩)
  -- a hyperbolic pair `e ∈ U`, `e' ∈ U'`
  have hU0 : U ≠ ⊥ := by
    intro hb
    have := maxTotSing_finrank Q hV U hUm
    rw [hb, finrank_bot] at this
    omega
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  obtain ⟨f, hf, hef⟩ : ∃ f ∈ U', QuadraticMap.polar Q e f ≠ 0 := by
    by_contra hc
    push Not at hc
    exact he0 (hpair e he hc)
  set e' := (QuadraticMap.polar Q e f)⁻¹ • f
  have he' : e' ∈ U' := U'.smul_mem _ hf
  have hee' : QuadraticMap.polar Q e e' = 1 := by
    rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hef]
  have he'e : QuadraticMap.polar Q e' e = 1 := by rw [QuadraticMap.polar_comm, hee']
  -- the opposite data `(U', U, t ↦ h(t⁻¹))`
  have hpairL : ∀ w ∈ U, (∀ w' ∈ U', QuadraticMap.polar Q w' w = 0) → w = 0 :=
    fun w hw h => hpair w hw fun w' hw' => by rw [QuadraticMap.polar_comm]; exact h w' hw'
  have hpair' : ∀ u ∈ U', (∀ u' ∈ U, QuadraticMap.polar Q u u' = 0) → u = 0 :=
    fun u hu h => P6bC2Dens.pair_symm hQ hdim hpairL u hu fun w hw => by
      rw [QuadraticMap.polar_comm]; exact h w hw
  set h' : Fˣ →* GL (Fin n) F := h.comp invMonoidHom
  have hact' : ∀ t : Fˣ,
      (∀ u ∈ U', (h' t : Matrix (Fin n) (Fin n) F) *ᵥ vecToF u = (t : F) • vecToF u) ∧
      (∀ u ∈ U, (h' t : Matrix (Fin n) (Fin n) F) *ᵥ vecToF u = (t : F)⁻¹ • vecToF u) ∧
      (∀ w, (∀ u ∈ U' ⊔ U, QuadraticMap.polar Q u w = 0) →
        (h' t : Matrix (Fin n) (Fin n) F) *ᵥ vecToF w = vecToF w) := by
    intro t
    refine ⟨fun u hu => ?_, fun u hu => ?_, fun w hw => ?_⟩
    · change (h t⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ vecToF u = _
      rw [(hact t⁻¹).2.1 u hu, Units.val_inv_eq_inv_val, inv_inv]
    · change (h t⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ vecToF u = _
      rw [(hact t⁻¹).1 u hu, Units.val_inv_eq_inv_val]
    · change (h t⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ vecToF w = _
      exact (hact t⁻¹).2.2 w fun u hu => hw u (by rwa [sup_comm])
  have hGh' : ∀ t, h' t ∈ G := fun t => hGh t⁻¹
  -- the two lines
  set eF : Fin n → F := vecToF e
  set e'F : Fin n → F := vecToF e'
  have heF0 : eF ≠ 0 := fun h0 => he0 (vecToF_injective (h0.trans (by funext i; simp [vecToF])))
  have he'F0 : e'F ≠ 0 := by
    intro h0
    have : QuadraticMap.polar (quadF F Q) eF e'F = 1 := by rw [polar_quadF_vecToF, hee', map_one]
    rw [h0, QuadraticMap.polar_zero_right] at this
    exact zero_ne_one this
  have hline : ∀ x : Fin n → K, Q x = 0 → IsTotSing (quadF F Q) (Submodule.span F {vecToF x}) := by
    intro x hx v hv
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [QuadraticMap.map_smul, quadF_vecToF, hx, map_zero, smul_zero]
  refine ⟨quadF_nondegenerate Q hV, Submodule.span F {eF}, Submodule.span F {e'F},
    hline e (hU e he), hline e' (hU' e' he'), ?_, ?_, ?_, ?_⟩
  · rwa [Ne, Submodule.span_singleton_eq_bot]
  · rw [finrank_span_singleton heF0, finrank_span_singleton he'F0]
  · rw [Submodule.eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h1 := hx' e'F (Submodule.mem_span_singleton_self e'F)
    rw [QuadraticMap.polar_smul_right, polar_quadF_vecToF, he'e, map_one, smul_eq_mul,
      mul_one] at h1
    rw [h1, zero_smul]
  · rintro g (hg | hg)
    · exact unipRad_line_subset Q hV hS hU hU' hdim hpair h hact G hGh hGΩ he hee' hg
    · exact unipRad_line_subset Q hV hS hU' hU hdim.symm hpair' h' hact' G hGh' hGΩ he' he'e hg

/-- `polarOrth` is the orthogonal complement for the polar bilinear form. -/
theorem mem_polarOrth_iff {L : Type} [Field L] (Q : QuadraticForm L (Fin n → L))
    (W : Submodule L (Fin n → L)) (v : Fin n → L) :
    v ∈ polarOrth Q W ↔ v ∈ (P6bC2Dens.pB Q).orthogonal W := Iff.rfl

/-- A Siegel transformation `ρ_{w,y}` with `w ∈ W` and `y ∈ W^⊥` lies in the unipotent radical of
the stabilizer of the totally singular subspace `W` (`family:orthogonal-density`). -/
theorem isSieg_mem_unipRad {L : Type} [Field L] (Q : QuadraticForm L (Fin n → L))
    {W : Submodule L (Fin n → L)} (hW : IsTotSing Q W) {w y : Fin n → L} (hw : w ∈ W)
    (hy : y ∈ polarOrth Q W) {g : GL (Fin n) L} (hg : P6bC2Dens.IsSieg Q w y g) :
    g ∈ unipRad Q W := by
  have hWW : ∀ x ∈ W, ∀ x' ∈ W, QuadraticMap.polar Q x x' = 0 :=
    fun x hx x' hx' => polar_eq_zero_of_totSing Q hW hx hx'
  have hwy : QuadraticMap.polar Q w y = 0 := hy w hw
  refine ⟨hg.mem_oG (hW w hw) hwy, fun v x hx => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · have e : P6bC2Dens.siegLin Q w y v - v = QuadraticMap.polar Q v y • w -
        QuadraticMap.polar Q v w • y - (Q y * QuadraticMap.polar Q v w) • w := by
      rw [P6bC2Dens.siegLin_apply]; abel
    change QuadraticMap.polar Q x (_ - v) = 0
    rw [hg, e]
    simp only [QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, hWW x hx w hw,
      hy x hx, smul_zero, sub_zero]
  · rw [hg, P6bC2Dens.siegLin_apply, QuadraticMap.polar_comm Q v w, hv w hw]
    simpa using W.smul_mem _ hw
  · rw [hg, P6bC2Dens.siegLin_apply, QuadraticMap.polar_comm Q v w, hWW w hw v hv, hy v hv]
    simp

/-- **The opposite radicals and their commutators give every root subgroup** (`family:orthogonal-density`:
"The opposite radical and commutators generate all connected type-D root subgroups"). Over an
algebraically closed field `L` of characteristic 2, let `Q` be a nondegenerate quadratic form on
`L^n`, `n ≥ 64`, and `W, W'` nonzero totally singular subspaces of equal dimension in perfect
polar duality. Then every Siegel transformation `ρ_{u,v}` lies in the group generated by the
unipotent radicals of the stabilizers of `W` and `W'`.

Proof (the paper's own step; no citation needed; neither the algebraic closure nor the
characteristic is used, and `n ≥ 6` suffices): the radicals contain the `ρ_{w,y}` with `w ∈ W`,
`y ∈ W^⊥` (`isSieg_mem_unipRad`) and symmetrically for `W'`. For `w₀ ∈ W`, `w₀' ∈ W'` with
`β(w₀, w₀') = 1`, the generated group `G₀` contains every `ρ_{w₀, y}`, `y ∈ ⟨w₀⟩^⊥`: write
`y = f + y₁`, `f ∈ W'`, `y₁ ∈ W^⊥`, and get `ρ_{w₀, f}` from the conjugate
`ρ_{f,z} ρ_{w₀,a} ρ_{f,z}⁻¹ = ρ_{w₀,a} ρ_{w₀,f}` ([Taylor92, Thm 11.19 (ii), (iii)]) with
`a ∈ W^⊥ ∩ f^⊥`, `z ∈ W'^⊥ ∩ w₀^⊥`, `β(a, z) = 1`; symmetrically for `w₀'`
(`P6bC2Dens.siegel_line_of_radicals`). Then `G₀` moves `w₀` or `w₀'` to a multiple of every
nonzero singular vector, and `ρ_{u,v} = g ρ_{w₀, c g⁻¹ v} g⁻¹` for `u = c g w₀`
(`P6bC2Dens.siegel_mem_of_line`). A finite analogue was checked by machine: on `O^±(6, 2)`, for
`W, W'` opposite of dimensions `1, 2` (and `3` in split type), the two radicals generate a group
containing every Siegel transformation. -/
theorem siegel_subset_closure_unipRad {L : Type} [Field L] [IsAlgClosed L] [CharP L 2] {n : ℕ}
    (Q : QuadraticForm L (Fin n → L)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hn : 64 ≤ n) (W W' : Submodule L (Fin n → L)) (hW : IsTotSing Q W) (hW' : IsTotSing Q W')
    (hW0 : W ≠ ⊥) (hdim : Module.finrank L W' = Module.finrank L W)
    (hpair : W ⊓ polarOrth Q W' = ⊥) :
    Cited.siegelSet Q ⊆ Subgroup.closure (unipRad Q W ∪ unipRad Q W') := by
  set G := Subgroup.closure (unipRad Q W ∪ unipRad Q W')
  have hG : G ≤ oG Q := (Subgroup.closure_le _).2 fun g hg => hg.elim (·.1) (·.1)
  have hpair' : ∀ w ∈ W, (∀ w' ∈ W', QuadraticMap.polar Q w' w = 0) → w = 0 :=
    fun w hw h => (Submodule.eq_bot_iff _).1 hpair w ⟨hw, h⟩
  intro g hg
  obtain ⟨u, v, hu, huv, hs⟩ := P6bC2Dens.isSieg_of_mem_siegelSet hg
  exact P6bC2Dens.siegel_mem_of_radicals hQ (by omega) hW hW' hW0 hdim hpair' G hG
    (fun w hw y hy g hg => Subgroup.subset_closure (Or.inl (isSieg_mem_unipRad Q hW hw hy hg)))
    (fun w hw y hy g hg => Subgroup.subset_closure (Or.inr (isSieg_mem_unipRad Q hW' hw hy hg)))
    u v g hu huv hs

/-- **Opposite unipotent radicals generate** (`family:orthogonal-density`: "Together they generate the
connected group"). Over an algebraically closed field `L` of characteristic 2, let `Q` be a
nondegenerate quadratic form on `L^n`, `n ≥ 64`, and `W, W'` nonzero totally singular subspaces of
equal dimension in perfect polar duality. Then `Ω(Q) = [O(Q), O(Q)]` is generated by the unipotent
radicals of the stabilizers of `W` and `W'`.

Proof: `Ω(Q)` is generated by the Siegel transformations (the cited [Taylor92, Thm 11.46],
`taylor92_omega_siegel`, which the paper cites at `family:orthogonal-statements` for the root-subgroup
descriptions; a nonzero vector of `W` is singular), and these lie in the group generated by the
two radicals (`siegel_subset_closure_unipRad`, the paper's commutator step). -/
theorem omegaG_le_closure_unipRad {L : Type} [Field L] [IsAlgClosed L] [CharP L 2] {n : ℕ}
    (Q : QuadraticForm L (Fin n → L)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hn : 64 ≤ n) (W W' : Submodule L (Fin n → L)) (hW : IsTotSing Q W) (hW' : IsTotSing Q W')
    (hW0 : W ≠ ⊥) (hdim : Module.finrank L W' = Module.finrank L W)
    (hpair : W ⊓ polarOrth Q W' = ⊥) :
    (omegaG Q : Set (GL (Fin n) L)) ⊆ Subgroup.closure (unipRad Q W ∪ unipRad Q W') := by
  have hsing : ∃ v : Fin n → L, v ≠ 0 ∧ Q v = 0 := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    exact ⟨w, hw0, hW w hw⟩
  have hle : Subgroup.closure (Cited.siegelSet Q) ≤ Subgroup.closure (unipRad Q W ∪ unipRad Q W') :=
    (Subgroup.closure_le _).2 (siegel_subset_closure_unipRad Q hQ hn W W' hW hW' hW0 hdim hpair)
  exact fun g hg => hle (GroupIso.Cited.taylor92_omega_siegel Q hQ (by omega) hsing hg)

end Density

/-- **`family:orthogonal-density`**. In the stable range, the defining-field
enveloping algebra of the finite group `Ω^±_{2m}(K)` on its tensor square becomes, after scalar
extension to an algebraically closed field `F ⊇ K`, the enveloping algebra of the connected
algebraic orthogonal group `Ω(Q_F)` (`Q_F` the scalar extension of `Q`) on that square.

Proof (`family:orthogonal-density`), with `leviGrade_compDisjoint`: for a `K`-rational Witt
cocharacter `h` (`exists_wittCochar`), every `ρ(h(t))` lies in the finite span `𝓔`
(`wittCochar_sq_mem`, from the Levi projections); the conjugates `h(t) u h(t)⁻¹` of the finite radical elements fill the algebraic
radicals (`wittCochar_radical_curves`), which generate `Ω(Q_F)` (`omegaG_le_closure_unipRad`:
the cited [Taylor92, Thm 11.46] plus the commutator step `siegel_subset_closure_unipRad`).
Since `𝓔` is closed under products (`omegaEnvF_mul_mem`), it contains `ρ(Ω(Q_F))`; the reverse
inclusion holds because `Ω(Q)` maps into `Ω(Q_F)` (`glMapF_mem_omegaG`). -/
theorem family_orthogonal_density {K F : Type} [Field K] [Fintype K] [CharP K 2] [Field F]
    [Algebra K F] [IsAlgClosed F] {n : ℕ} (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) :
    let QF : QuadraticForm F (Fin n → F) :=
      LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' F ((qMat Q).map (algebraMap K F)))
    let sqF : GL (Fin n) K → Module.End F (Matrix (Fin n) (Fin n) F) := fun g =>
      { toFun := fun X => glToF n g * X * (glToF n g)ᵀ
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by simp }
    Submodule.span F (Set.range fun g : omegaG Q => sqF g) = envAlg (sqRep (omegaG QF)) := by
  intro QF sqF
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap K F).injective 2
  have hsq : ∀ g, sqF g = sqRepGL F n (glMapF F n g) := fun g => LinearMap.ext fun X => rfl
  have hspan : Submodule.span F (Set.range fun g : omegaG Q => sqF g) = omegaEnvF F Q := by
    simp only [hsq]; rfl
  have hrep : ∀ x (hx : x ∈ omegaG QF), sqRep (omegaG QF) ⟨x, hx⟩ = sqRepGL F n x :=
    fun x hx => LinearMap.ext fun X => rfl
  rw [hspan]
  obtain ⟨U, U', h, hh⟩ := exists_wittCochar (F := F) Q hV
  obtain ⟨hnd, W, W', hW, hW', hW0, hdim, hpair, hrad⟩ := wittCochar_radical_curves Q hV hS hh
  have hgen := omegaG_le_closure_unipRad (quadF F Q) hnd hS.1 W W' hW hW' hW0 hdim hpair
  set X := Set.range h ∪ glMapF F n '' (omegaG Q : Set (GL (Fin n) K))
  have hmem : ∀ g ∈ omegaG Q, sqRepGL F n (glMapF F n g) ∈ omegaEnvF F Q :=
    fun g hg => Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩
  have hX : ∀ x ∈ X, sqRepGL F n x ∈ omegaEnvF F Q ∧ sqRepGL F n x⁻¹ ∈ omegaEnvF F Q := by
    rintro x (⟨t, rfl⟩ | ⟨g, hg, rfl⟩)
    · rw [← map_inv]
      exact ⟨wittCochar_sq_mem Q hV hS hh t, wittCochar_sq_mem Q hV hS hh t⁻¹⟩
    · rw [← map_inv]
      exact ⟨hmem g hg, hmem _ ((omegaG Q).inv_mem hg)⟩
  have hcl : ∀ x ∈ Subgroup.closure X,
      sqRepGL F n x ∈ omegaEnvF F Q ∧ sqRepGL F n x⁻¹ ∈ omegaEnvF F Q := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hX x hx
    | one =>
      have := hmem 1 (omegaG Q).one_mem
      rw [map_one] at this
      simpa using this
    | mul x y _ _ hx hy =>
      refine ⟨?_, ?_⟩
      · rw [map_mul]; exact omegaEnvF_mul_mem Q hx.1 hy.1
      · rw [_root_.mul_inv_rev, map_mul]; exact omegaEnvF_mul_mem Q hy.2 hx.2
    | inv x _ hx => exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    have hg : glMapF F n (g : GL (Fin n) K) ∈ omegaG QF := glMapF_mem_omegaG Q g.2
    show sqRepGL F n (glMapF F n (g : GL (Fin n) K)) ∈ _
    rw [← hrep _ hg]
    exact Submodule.subset_span ⟨⟨_, hg⟩, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨x, hx⟩ := g
    rw [hrep x hx]
    exact (hcl x ((Subgroup.closure_le _).2 hrad (hgen hx))).1

/-- **`family:dickson`**. For `g ∈ O(Q)` in characteristic 2,
`g X gᵀ - X ∈ A` and `ℓ(g X gᵀ - X)` is the Dickson invariant `rank(I - g) mod 2 ∈ F_2 ⊆ K`.

Stated under the standing stable-range assumption of its subsection (`family:orthogonal-statements`,
"Return to the degree-two range"). The paper cites [KMRT98, Example 12.31] for the identity; the
proof here avoids it: `g ↦ ℓ(g X gᵀ - X)` is a homomorphism `O(Q) → K` (`dickPhi_mul`), so it
vanishes on `Ω(Q) = [O(Q), O(Q)] = ker Δ` ([Taylor92], `taylor92_omega_two`), and it takes the
value `1` on an orthogonal reflection (`dickPhi_refl`), where `Δ = 1`; multiplicativity of `Δ`
(`taylor92_dickson_mul`) gives the rest. -/
theorem family_dickson {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) (hV : (ClForm.orthogonal Q).Valid)
    (hS : (ClForm.orthogonal Q).Stable)
    (g : GL (Fin n) K) (hg : g ∈ oG Q) :
    let gX := (g : Matrix (Fin n) (Fin n) K) * qRepX Q * (g : Matrix (Fin n) (Fin n) K)ᵀ
    gX - qRepX Q ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ∧
      ellMat (polarMat Q) (gX - qRepX Q) =
        if Even (1 - (g : Matrix (Fin n) (Fin n) K)).rank then 0 else 1 :=
  ⟨dickson_mem_altSub Q hV hg, dickPhi_eq Q hV hS hg⟩

/-- The algebra `𝓑 ≤ End_C(T)` of `family:orthogonal-image`: operators `a` commuting with `x` and `y`
such that, with `a ω = α(a) ω` and `a†` the adjoint of `a` for the tensor polar pairing,
`a X - α(a) X ∈ ker ℓ` and `a† X - α(a) X ∈ ker ℓ`. -/
noncomputable def orthAlg {K : Type} [Field K] {n : ℕ} (Q : QuadraticForm K (Fin n → K)) :
    Set (Module.End K (Matrix (Fin n) (Fin n) K)) :=
  let J := polarMat Q
  let X := qRepX Q
  {a | a ∈ commutant ({sqX, yOp J} : Set (Module.End K (Matrix (Fin _) (Fin _) K))) ∧ ∃ (c : K) (a' : Module.End K (Matrix (Fin n) (Fin n) K)),
    a (omegaMat J) = c • omegaMat J ∧ (∀ Y Z, polPair J (a Y) Z = polPair J Y (a' Z)) ∧
    a X - c • X ∈ ellKer J ∧ a' X - c • X ∈ ellKer J}

end GroupIso.Classical
