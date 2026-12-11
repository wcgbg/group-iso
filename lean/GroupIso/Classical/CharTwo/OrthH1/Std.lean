import GroupIso.Classical.CharTwo.OrthH1.Core

/-!
# `family:orthogonal-h1` in characteristic two: the parabolic in standard coordinates

Helpers for `GroupIso.Classical.omegaStab_index_odd`, `omegaStab_h1_split` and
`omegaStab_h1_nonsplit` (`family:first-cohomology-characteristic-two`). In block coordinates `V = E ⊕ E^* ⊕ Z` let `Q`
be in standard form `Q(x, y, z) = x ⬝ y + q_Z(z)` (`IsStdForm`; `family:orthogonal-h1` in split type,
`Z = 0`, and `family:first-cohomology-characteristic-two` in nonsplit type, "the classical parabolic coordinates are those of
[Taylor92, Chapter 11]"), and let `E = stdE σ` be the first block.

* Membership: the Levi elements `ℓ(g)` and the radical elements `u(Y, C)` (`RadOK`) are isometries
  (`leviGL_mem_oG_std`, `radGL_mem_oG_std`); they lie in `Ω(Q) = [O(Q), O(Q)]` for `g ∈ SL_m(K)`
  (`leviGL_mem_omega_std`) and for every `(Y, C)` (`radGL_mem_omega_std`): transvections and the
  radical elements are commutators with Levi transvections, in every characteristic.
* Structure (`stab_blocks`, `stab_decomp`): an isometry stabilizing `E` is block triangular, its
  `Z`-block is an isometry of `q_Z`, and if the `Z`-block is `1` it is `ℓ(g) u(Y, C)`.
* `stabE σ Q`: the stabilizer of `E` in `Ω(Q)`; `zBlock`: the homomorphism to `GL(Z)`;
  `P0 = ker zBlock`, which carries `ParabolicData` (`parabolicData_P0`).

All proved; no cited axiom.
-/

namespace GroupIso.Classical.P6bC2OrthH1

open Matrix GroupIso.Classical GroupIso.Classical.P6Orth
open scoped commutatorElement

section Std

variable {K : Type} [Field K] {m k n : ℕ} (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)
  (qZ : QuadraticForm K (Fin k → K)) (H : Matrix (Fin k) (Fin k) K)

/-- `Q` is in standard form: `Q(x, y, z) = x ⬝ y + q_Z(z)`. -/
def IsStdForm (Q : QuadraticForm K (Fin n → K)) : Prop :=
  ∀ v, Q v = vblk σ .E v ⬝ᵥ vblk σ .F v + qZ (vblk σ .Z v)

/-- The first block `E = {v : v_F = 0, v_Z = 0}`. -/
def stdE : Submodule K (Fin n → K) where
  carrier := {v | vblk σ .F v = 0 ∧ vblk σ .Z v = 0}
  add_mem' {v w} hv hw := ⟨by rw [vblk_add, hv.1, hw.1, add_zero], by
    rw [vblk_add, hv.2, hw.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c v hv := ⟨by rw [vblk_smul, hv.1, smul_zero], by rw [vblk_smul, hv.2, smul_zero]⟩

theorem mem_stdE {v : Fin n → K} : v ∈ stdE σ ↔ vblk σ .F v = 0 ∧ vblk σ .Z v = 0 := Iff.rfl

theorem mk3_mem_stdE (x : Fin m → K) : mk3 σ x 0 (0 : Fin k → K) ∈ stdE σ :=
  ⟨by simp, by simp⟩

variable {σ qZ} {Q : QuadraticForm K (Fin n → K)}

theorem std_mk3 (hQ : IsStdForm σ qZ Q) (x y : Fin m → K) (z : Fin k → K) :
    Q (mk3 σ x y z) = x ⬝ᵥ y + qZ z := by
  rw [hQ, vblk_mk3_E, vblk_mk3_F, vblk_mk3_Z]

/-- `(a x) ⬝ (d u) = x ⬝ (aᵀ d) u`. -/
theorem mulVec_dot_mulVec {a b c : ℕ} (M : Matrix (Fin a) (Fin b) K) (N : Matrix (Fin a) (Fin c) K)
    (x : Fin b → K) (u : Fin c → K) : (M *ᵥ x) ⬝ᵥ (N *ᵥ u) = x ⬝ᵥ (Mᵀ * N) *ᵥ u := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Mᵀ (N *ᵥ u), Matrix.vecMul_transpose]

/-- A matrix is determined by its bilinear form. -/
theorem mat_eq_of_dot {b c : ℕ} {M N : Matrix (Fin b) (Fin c) K}
    (h : ∀ x u, x ⬝ᵥ M *ᵥ u = x ⬝ᵥ N *ᵥ u) : M = N := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single, single_dotProduct] using this

theorem leviGL_mem_oG_std (hQ : IsStdForm σ qZ Q) (A : GL (Fin m) K) : leviGL σ A ∈ oG Q := by
  intro v
  change Q (leviM σ A *ᵥ v) = Q v
  rw [levi_mulVec, std_mk3 hQ, hQ, mulVec_dot_mulVec, ← Matrix.transpose_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mulVec]

theorem radGL_mem_oG_std (hQ : IsStdForm σ qZ Q)
    (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y)
    {Y : Matrix (Fin k) (Fin m) K} {C : Matrix (Fin m) (Fin m) K} (h : RadOK qZ Y C) :
    radGL σ H Y C ∈ oG Q := by
  intro v
  change Q (radM σ H Y C *ᵥ v) = Q v
  rw [rad_mulVec, std_mk3 hQ, hQ, QuadraticMap.map_add qZ, Matrix.neg_mulVec,
    QuadraticMap.map_neg, hqZ]
  set x := vblk σ .E v
  set y := vblk σ .F v
  set z := vblk σ .Z v
  have e1 : ((Yᵀ * H) *ᵥ z) ⬝ᵥ y = (Y *ᵥ y) ⬝ᵥ H *ᵥ z := by
    rw [← Matrix.mulVec_mulVec, transpose_mulVec_dot, dotProduct_comm]
  have e2 : (-(Y *ᵥ y)) ⬝ᵥ H *ᵥ z = -((Y *ᵥ y) ⬝ᵥ H *ᵥ z) := by
    rw [neg_dotProduct]
  simp only [add_dotProduct, e1, e2]
  linear_combination h y

theorem radOK_of_mem (hQ : IsStdForm σ qZ Q) {Y : Matrix (Fin k) (Fin m) K}
    {C : Matrix (Fin m) (Fin m) K} (h : radGL σ H Y C ∈ oG Q) : RadOK qZ Y C := by
  intro y
  have := h (mk3 σ 0 y 0)
  change Q (radM σ H Y C *ᵥ mk3 σ 0 y 0) = Q (mk3 σ 0 y 0) at this
  rw [rad_mulVec, std_mk3 hQ, std_mk3 hQ] at this
  simpa [Matrix.neg_mulVec, QuadraticMap.map_neg] using this

/-- Levi elements of determinant one lie in `Ω(Q)` (`m ≥ 3`, any characteristic). -/
theorem leviGL_mem_omega_std (hQ : IsStdForm σ qZ Q) (hm : 3 ≤ m) {A : GL (Fin m) K}
    (hA : A ∈ slG K m) : leviGL σ A ∈ omegaG Q := by
  have hle : (⁅(⊤ : Subgroup (GL (Fin m) K)), (⊤ : Subgroup (GL (Fin m) K))⁆).map (leviGL σ) ≤
      omegaG Q := by
    rw [Subgroup.map_commutator, omegaG]
    have : (⊤ : Subgroup (GL (Fin m) K)).map (leviGL σ) ≤ oG Q := by
      rintro _ ⟨g', -, rfl⟩
      exact leviGL_mem_oG_std hQ g'
    exact Subgroup.commutator_mono this this
  exact hle ⟨A, slG_le_commutator' hm hA, rfl⟩

theorem omegaG_le_oG (Q : QuadraticForm K (Fin n → K)) : omegaG Q ≤ oG Q :=
  ClForm.derived_le_full (.orthogonal Q)

/-- `[ℓ(g), u(Y, C)] = u(Y gᵀ - Y, …)`. -/
theorem commutator_levi_rad (g : GL (Fin m) K) (Y : Matrix (Fin k) (Fin m) K)
    (C : Matrix (Fin m) (Fin m) K) :
    ⁅leviGL σ g, radGL σ H Y C⁆ = radGL σ H (Y * ((g : Matrix (Fin m) (Fin m) K))ᵀ - Y)
      ((g : Matrix (Fin m) (Fin m) K) * C * ((g : Matrix (Fin m) (Fin m) K))ᵀ + (-C - Yᵀ * H * Y) -
        (Y * ((g : Matrix (Fin m) (Fin m) K))ᵀ)ᵀ * H * (-Y)) := by
  rw [commutatorElement_def, levi_conj_rad, radGL_inv, radGL_mul]
  congr 1
  exact (sub_eq_add_neg _ _).symm

/-- The centre of the radical lies in `Ω(Q)` (`m ≥ 3`, any characteristic). -/
theorem radGL_zero_mem_omega_std (hQ : IsStdForm σ qZ Q)
    (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y) (hm : 3 ≤ m)
    {B : Matrix (Fin m) (Fin m) K} (hB : IsAlt B) : radGL σ H 0 B ∈ omegaG Q := by
  have helem : ∀ (a i : Fin m) (c : K), radGL σ H 0 (c • altE a i) ∈ omegaG Q := by
    intro a i c
    by_cases hai : a = i
    · rw [hai, altE_self, smul_zero, radGL_zero_zero]; exact (omegaG Q).one_mem
    obtain ⟨b, hba, hbi⟩ := exists_third hm a i
    have hu : radGL σ H 0 (c • altE a b) ∈ oG Q :=
      radGL_mem_oG_std H hQ hqZ ((radOK_zero_iff qZ _).2 (isAlt_smul_altE c a b))
    have hl := leviGL_mem_oG_std (σ := σ) hQ (tGL (Ne.symm hbi) (1 : K))
    have hmem := commutator_mem_omegaG Q hl hu
    rw [commutator_levi_rad] at hmem
    convert hmem using 2
    · simp
    · have e := transvection_altE a b i (Ne.symm hba) (Ne.symm hbi) c
      simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, neg_zero, sub_zero]
      change _ = transvection i b (1 : K) * (c • altE a b) * (transvection i b (1 : K))ᵀ +
        -(c • altE a b)
      rw [e]
      abel
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin m) (Fin m) K),
      (∀ x ∈ s, radGL σ H 0 (f x) ∈ omegaG Q) → radGL σ H 0 (∑ x ∈ s, f x) ∈ omegaG Q := by
    intro ι s f h
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, radGL_zero_zero]; exact (omegaG Q).one_mem
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ← radGL_zero_mul]
      exact (omegaG Q).mul_mem (h a (Finset.mem_insert_self a s))
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
  rw [alt_decomp hB]
  exact hsum _ _ fun a _ => hsum _ _ fun b _ => helem a b _

/-- The matrix with `i`-th column `w` and zero elsewhere. -/
def colY (i : Fin m) (w : Fin k → K) : Matrix (Fin k) (Fin m) K :=
  Matrix.of fun l c => if c = i then w l else 0

theorem colY_mul_transvection {i j : Fin m} (hij : i ≠ j) (w : Fin k → K) :
    colY j w * ((tGL hij (1 : K) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ - colY j w =
      colY i w := by
  change colY j w * (transvection i j (1 : K))ᵀ - colY j w = colY i w
  rw [transvection_transpose', transvection, Matrix.mul_add, Matrix.mul_one, add_sub_cancel_left]
  ext l c
  simp only [colY, Matrix.mul_apply, Matrix.of_apply, Matrix.single_apply]
  by_cases hc : c = i
  · subst hc; simp
  · simp [hc, Ne.symm hc]

/-- The radical lies in `Ω(Q)` (`m ≥ 3`, any characteristic). -/
theorem radGL_mem_omega_std (hQ : IsStdForm σ qZ Q)
    (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y) (hm : 3 ≤ m)
    {Y : Matrix (Fin k) (Fin m) K} {C : Matrix (Fin m) (Fin m) K} (h : RadOK qZ Y C) :
    radGL σ H Y C ∈ omegaG Q := by
  -- single columns
  have hcol : ∀ (i : Fin m) (w : Fin k → K), ∃ C, RadOK qZ (colY i w) C ∧
      radGL σ H (colY i w) C ∈ omegaG Q := by
    intro i w
    obtain ⟨j, hji⟩ := exists_ne_fin (by omega) i
    obtain ⟨C', hC'⟩ := exists_radOK qZ (colY j w)
    have hu := radGL_mem_oG_std H hQ hqZ hC'
    have hl := leviGL_mem_oG_std (σ := σ) hQ (tGL (Ne.symm hji) (1 : K))
    have hmem := commutator_mem_omegaG Q hl hu
    rw [commutator_levi_rad, colY_mul_transvection] at hmem
    exact ⟨_, radOK_of_mem H hQ (omegaG_le_oG Q hmem), hmem⟩
  have hsum : ∀ s : Finset (Fin m), ∃ C, RadOK qZ (∑ i ∈ s, colY i (fun l => Y l i)) C ∧
      radGL σ H (∑ i ∈ s, colY i (fun l => Y l i)) C ∈ omegaG Q := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ?_, ?_⟩
      · rw [Finset.sum_empty]; exact (radOK_zero_iff qZ 0).2 isAlt_zero
      · rw [Finset.sum_empty, radGL_zero_zero]; exact (omegaG Q).one_mem
    | insert a s ha ih =>
      obtain ⟨C₁, h₁, m₁⟩ := hcol a (fun l => Y l a)
      obtain ⟨C₂, h₂, m₂⟩ := ih
      rw [Finset.sum_insert ha]
      exact ⟨_, radOK_mul hqZ h₁ h₂, by rw [← radGL_mul]; exact (omegaG Q).mul_mem m₁ m₂⟩
  have hY : (∑ i, colY i (fun l => Y l i)) = Y := by
    ext l c
    simp [colY, Matrix.sum_apply]
  obtain ⟨C₀, h₀, m₀⟩ := hsum Finset.univ
  rw [hY] at h₀ m₀
  have hA : IsAlt (C - C₀) := radOK_sub h₀ h
  have e : radGL σ H Y C = radGL σ H Y C₀ * radGL σ H 0 (C - C₀) := by
    rw [radGL_mul]; congr 1 <;> simp
  rw [e]
  exact (omegaG Q).mul_mem m₀ (radGL_zero_mem_omega_std H hQ hqZ hm hA)

/-! ## The stabilizer of `E` -/

theorem stab_mulVec (g : Matrix (Fin n) (Fin n) K) (hFE : blk σ .F .E g = 0)
    (hZE : blk σ .Z .E g = 0) (x u : Fin m → K) (z : Fin k → K) :
    g *ᵥ mk3 σ x u z = mk3 σ (blk σ .E .E g *ᵥ x + blk σ .E .F g *ᵥ u + blk σ .E .Z g *ᵥ z)
      (blk σ .F .F g *ᵥ u + blk σ .F .Z g *ᵥ z) (blk σ .Z .F g *ᵥ u + blk σ .Z .Z g *ᵥ z) := by
  conv_lhs => rw [eq_mk9 σ g]
  rw [mk9_mulVec, hFE, hZE]
  simp

/-- **Block structure of an isometry stabilizing `E`** (`family:orthogonal-h1`). If `g ∈ O(Q)` maps
`E` into `E`, then `g` is block triangular (`g_{FZ} = 0`), `g_{EE}ᵀ g_{FF} = 1`, the `Z`-block is an
isometry of `q_Z`, and the radical relations hold. -/
theorem stab_blocks (hQ : IsStdForm σ qZ Q)
    (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y) (hHt : Hᵀ = H) {g : GL (Fin n) K}
    (hg : g ∈ oG Q) (hFE : blk σ .F .E (g : Matrix (Fin n) (Fin n) K) = 0)
    (hZE : blk σ .Z .E (g : Matrix (Fin n) (Fin n) K) = 0) :
    (blk σ .E .E (g : Matrix (Fin n) (Fin n) K))ᵀ * blk σ .F .F (g : Matrix (Fin n) (Fin n) K) = 1 ∧
      blk σ .F .Z (g : Matrix (Fin n) (Fin n) K) = 0 ∧
      (∀ u, (blk σ .E .F (g : Matrix (Fin n) (Fin n) K) *ᵥ u) ⬝ᵥ
        (blk σ .F .F (g : Matrix (Fin n) (Fin n) K) *ᵥ u) +
          qZ (blk σ .Z .F (g : Matrix (Fin n) (Fin n) K) *ᵥ u) = 0) ∧
      (∀ z, qZ (blk σ .Z .Z (g : Matrix (Fin n) (Fin n) K) *ᵥ z) = qZ z) ∧
      (blk σ .E .Z (g : Matrix (Fin n) (Fin n) K))ᵀ * blk σ .F .F (g : Matrix (Fin n) (Fin n) K) +
        (blk σ .Z .Z (g : Matrix (Fin n) (Fin n) K))ᵀ * H *
          blk σ .Z .F (g : Matrix (Fin n) (Fin n) K) = 0 := by
  set G := (g : Matrix (Fin n) (Fin n) K)
  set a := blk σ .E .E G
  set b := blk σ .E .F G
  set c := blk σ .E .Z G
  set d := blk σ .F .F G
  set f := blk σ .F .Z G
  set y := blk σ .Z .F G
  set t := blk σ .Z .Z G
  have E : ∀ x u z, (a *ᵥ x + b *ᵥ u + c *ᵥ z) ⬝ᵥ (d *ᵥ u + f *ᵥ z) + qZ (y *ᵥ u + t *ᵥ z) =
      x ⬝ᵥ u + qZ z := by
    intro x u z
    have := hg (mk3 σ x u z)
    rw [stab_mulVec G hFE hZE, std_mk3 hQ, std_mk3 hQ] at this
    exact this
  -- `(b u) ⬝ (d u) + q_Z(y u) = 0`
  have h1 : ∀ u, (b *ᵥ u) ⬝ᵥ (d *ᵥ u) + qZ (y *ᵥ u) = 0 := by
    intro u
    have := E 0 u 0
    simpa using this
  -- `aᵀ d = 1`
  have had : aᵀ * d = 1 := by
    refine mat_eq_of_dot fun x u => ?_
    have e := E x u 0
    simp only [Matrix.mulVec_zero, add_zero, QuadraticMap.map_zero, add_dotProduct] at e
    rw [Matrix.one_mulVec, ← mulVec_dot_mulVec]
    linear_combination e - h1 u
  have hda : d * aᵀ = 1 := mul_eq_one_comm.1 had
  -- `aᵀ f = 0`, hence `f = 0`
  have haf : aᵀ * f = 0 := by
    refine mat_eq_of_dot fun x z => ?_
    have e1 := E x 0 z
    have e2 := E 0 0 z
    simp only [Matrix.mulVec_zero, zero_add, add_zero, dotProduct_zero, add_dotProduct] at e1 e2
    rw [Matrix.zero_mulVec, dotProduct_zero, ← mulVec_dot_mulVec]
    linear_combination e1 - e2
  have hf : f = 0 := by
    rw [← Matrix.one_mul f, ← hda, Matrix.mul_assoc, haf, Matrix.mul_zero]
  have ht : ∀ z, qZ (t *ᵥ z) = qZ z := by
    intro z
    have := E 0 0 z
    simpa [hf] using this
  refine ⟨had, hf, h1, ht, ?_⟩
  refine mat_eq_of_dot fun z u => ?_
  have e := E 0 u z
  simp only [Matrix.mulVec_zero, zero_add, hf, Matrix.zero_mulVec, add_zero, add_dotProduct,
    zero_dotProduct, QuadraticMap.map_add qZ, ht, hqZ] at e
  have e3 : (y *ᵥ u) ⬝ᵥ H *ᵥ (t *ᵥ z) = z ⬝ᵥ (tᵀ * H * y) *ᵥ u := by
    rw [Matrix.mul_assoc, ← mulVec_dot_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hHt, dotProduct_comm]
  rw [Matrix.zero_mulVec, dotProduct_zero, Matrix.add_mulVec, dotProduct_add, ← mulVec_dot_mulVec,
    ← e3]
  linear_combination e - h1 u

/-- **Levi decomposition** (`family:orthogonal-h1`): an isometry stabilizing `E` with
trivial `Z`-block is `ℓ(g) u(Y, C)`. -/
theorem stab_decomp (hQ : IsStdForm σ qZ Q)
    (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y) (hHt : Hᵀ = H) {g : GL (Fin n) K}
    (hg : g ∈ oG Q) (hFE : blk σ .F .E (g : Matrix (Fin n) (Fin n) K) = 0)
    (hZE : blk σ .Z .E (g : Matrix (Fin n) (Fin n) K) = 0)
    (hZZ : blk σ .Z .Z (g : Matrix (Fin n) (Fin n) K) = 1) :
    ∃ (A : GL (Fin m) K) (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K),
      RadOK qZ Y C ∧ g = leviGL σ A * radGL σ H Y C := by
  obtain ⟨had, hf, h1, -, hc⟩ := stab_blocks H hQ hqZ hHt hg hFE hZE
  set G := (g : Matrix (Fin n) (Fin n) K)
  set a := blk σ .E .E G with ha_def
  set b := blk σ .E .F G
  set c := blk σ .E .Z G
  set d := blk σ .F .F G
  set y := blk σ .Z .F G
  rw [hZZ, Matrix.transpose_one, Matrix.one_mul] at hc
  have haT : IsUnit aᵀ.det := Matrix.isUnit_det_of_right_inverse had
  have ha : IsUnit a.det := by rwa [Matrix.det_transpose] at haT
  have hd : d = (a⁻¹)ᵀ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.inv_eq_right_inv had]
  have hda : d * aᵀ = 1 := mul_eq_one_comm.1 had
  have hcy : c = -(a * yᵀ * H) := by
    have e : cᵀ = -(H * y * aᵀ) := by
      rw [← Matrix.mul_one cᵀ, ← hda, ← Matrix.mul_assoc, show cᵀ * d = -(H * y) from
        eq_neg_of_add_eq_zero_left hc, Matrix.neg_mul]
    rw [← Matrix.transpose_transpose c, e, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hHt, Matrix.mul_assoc]
  set A : GL (Fin m) K := Matrix.GeneralLinearGroup.mk'' a ha with hA
  have hAc : (A : Matrix (Fin m) (Fin m) K) = a := rfl
  have hAi : ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = a⁻¹ := by
    rw [Matrix.coe_units_inv, hAc]
  refine ⟨A, -y, a⁻¹ * b, fun u => ?_, ?_⟩
  · have e := h1 u
    rw [hd, mulVec_dot_mulVec] at e
    have e' : ((a⁻¹ * b) *ᵥ u) ⬝ᵥ u = u ⬝ᵥ (bᵀ * (a⁻¹)ᵀ) *ᵥ u := by
      rw [← Matrix.transpose_mul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [Matrix.neg_mulVec, QuadraticMap.map_neg, e']
    exact e
  · apply Units.ext
    change G = leviM σ A * radM σ H (-y) (a⁻¹ * b)
    rw [leviM, radM, mk9_mul, hAc, hAi]
    refine mat_ext σ fun B₁ B₂ => ?_
    cases B₁ <;> cases B₂ <;>
      simp only [blk_mk9_EE, blk_mk9_EF, blk_mk9_EZ, blk_mk9_FE, blk_mk9_FF, blk_mk9_FZ,
        blk_mk9_ZE, blk_mk9_ZF, blk_mk9_ZZ, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add]
    · rfl
    · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ha, Matrix.one_mul]
    · change c = _
      rw [hcy, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    · exact hFE
    · exact hd
    · exact hf
    · exact hZE
    · rw [neg_neg]
    · exact hZZ

end Std

/-! ## The stabilizer of `E` in `Ω(Q)` and its kernel on `Z` -/

section Stab

variable {K : Type} [Field K] {m k n : ℕ} (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

/-- The stabilizer of `E` in `Ω(Q)`, as a subgroup of `GL(n, K)`. -/
def stabE (Q : QuadraticForm K (Fin n → K)) : Subgroup (GL (Fin n) K) where
  carrier := {g | g ∈ omegaG Q ∧ ∀ v, v ∈ stdE σ ↔ (g : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ stdE σ}
  one_mem' := ⟨(omegaG Q).one_mem, fun v => by simp⟩
  mul_mem' {g h} hg hh := ⟨(omegaG Q).mul_mem hg.1 hh.1, fun v => by
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
    rw [hh.2 v, hg.2]⟩
  inv_mem' {g} hg := ⟨(omegaG Q).inv_mem hg.1, fun v => by
    set Gi := (((g⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)
    have e : (g : Matrix (Fin n) (Fin n) K) *ᵥ (Gi *ᵥ v) = v := by
      simp [Gi, Matrix.mulVec_mulVec]
    rw [hg.2 (Gi *ᵥ v), e]⟩

variable {σ} {qZ : QuadraticForm K (Fin k → K)} {H : Matrix (Fin k) (Fin k) K}
  {Q : QuadraticForm K (Fin n → K)}

theorem stabE_blocks {g : GL (Fin n) K} (hg : g ∈ stabE σ Q) :
    blk σ .F .E (g : Matrix (Fin n) (Fin n) K) = 0 ∧
      blk σ .Z .E (g : Matrix (Fin n) (Fin n) K) = 0 := by
  have h : ∀ x : Fin m → K, (g : Matrix (Fin n) (Fin n) K) *ᵥ mk3 σ x 0 0 ∈ stdE σ :=
    fun x => (hg.2 _).1 (mk3_mem_stdE σ x)
  constructor
  · ext i j
    have := congrFun (h (Pi.single j 1)).1 i
    rw [vblk_mulVec, vblk_mk3_E, vblk_mk3_F, vblk_mk3_Z] at this
    simpa [Matrix.mulVec_single] using this
  · ext i j
    have := congrFun (h (Pi.single j 1)).2 i
    rw [vblk_mulVec, vblk_mk3_E, vblk_mk3_F, vblk_mk3_Z] at this
    simpa [Matrix.mulVec_single] using this

theorem leviGL_stab (A : GL (Fin m) K) (v : Fin n → K) :
    v ∈ stdE σ ↔ (leviGL σ A : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ stdE σ := by
  rw [leviGL_coe, levi_mulVec, mem_stdE, mem_stdE, vblk_mk3_F, vblk_mk3_Z]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, Matrix.mulVec_zero], h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := congrArg (fun w => (((A : Matrix (Fin m) (Fin m) K))ᵀ) *ᵥ w) h1
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
    rwa [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one, Matrix.one_mulVec] at this

theorem radGL_stab (Y : Matrix (Fin k) (Fin m) K) (C : Matrix (Fin m) (Fin m) K)
    (v : Fin n → K) : v ∈ stdE σ ↔ (radGL σ H Y C : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ stdE σ := by
  rw [radGL_coe, rad_mulVec, mem_stdE, mem_stdE, vblk_mk3_F, vblk_mk3_Z]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2, Matrix.mulVec_zero, add_zero]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1, Matrix.mulVec_zero, zero_add] at h2⟩

variable (hQ : IsStdForm σ qZ Q) (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y)
  (hHt : Hᵀ = H)
include hQ hqZ hHt

theorem stabE_FZ {g : GL (Fin n) K} (hg : g ∈ stabE σ Q) :
    blk σ .F .Z (g : Matrix (Fin n) (Fin n) K) = 0 :=
  (stab_blocks H hQ hqZ hHt (omegaG_le_oG Q hg.1) (stabE_blocks hg).1 (stabE_blocks hg).2).2.1

theorem stabE_ZZ_mul {g h : GL (Fin n) K} (hg : g ∈ stabE σ Q) (hh : h ∈ stabE σ Q) :
    blk σ .Z .Z ((g * h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      blk σ .Z .Z (g : Matrix (Fin n) (Fin n) K) * blk σ .Z .Z (h : Matrix (Fin n) (Fin n) K) := by
  rw [Units.val_mul, blk_mul, (stabE_blocks hg).2, stabE_FZ hQ hqZ hHt hh, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, zero_add]

/-- The action on `Z`: the `Z`-block of an element of the stabilizer of `E`. -/
noncomputable def zBlock : stabE σ Q →* GL (Fin k) K where
  toFun g := ⟨blk σ .Z .Z ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K),
    blk σ .Z .Z (((g⁻¹ : stabE σ Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K),
    by rw [← stabE_ZZ_mul hQ hqZ hHt g.2 (g⁻¹).2, ← Subgroup.coe_mul, mul_inv_cancel]
       exact blk_one_self σ .Z,
    by rw [← stabE_ZZ_mul hQ hqZ hHt (g⁻¹).2 g.2, ← Subgroup.coe_mul, inv_mul_cancel]
       exact blk_one_self σ .Z⟩
  map_one' := Units.ext (blk_one_self σ .Z)
  map_mul' g h := Units.ext (stabE_ZZ_mul hQ hqZ hHt g.2 h.2)

theorem zBlock_coe (g : stabE σ Q) :
    ((zBlock hQ hqZ hHt g : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) =
      blk σ .Z .Z ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := rfl

/-- The kernel of the action on `Z`, as a subgroup of `GL(n, K)`. -/
noncomputable def P0 : Subgroup (GL (Fin n) K) := (zBlock hQ hqZ hHt).ker.map (stabE σ Q).subtype

theorem mem_P0 {g : GL (Fin n) K} :
    g ∈ P0 hQ hqZ hHt ↔ g ∈ stabE σ Q ∧ blk σ .Z .Z (g : Matrix (Fin n) (Fin n) K) = 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    have := congrArg (fun u : GL (Fin k) K => (u : Matrix (Fin k) (Fin k) K)) hx
    simpa [zBlock_coe] using this
  · rintro ⟨hg, h1⟩
    exact ⟨⟨g, hg⟩, Units.ext (by rw [zBlock_coe]; exact h1), rfl⟩

omit hqZ hHt in
theorem leviGL_mem_stabE (hm : 3 ≤ m) {A : GL (Fin m) K} (hA : A ∈ slG K m) :
    leviGL σ A ∈ stabE σ Q :=
  ⟨leviGL_mem_omega_std hQ hm hA, leviGL_stab A⟩

omit hHt in
theorem radGL_mem_stabE (hm : 3 ≤ m) {Y : Matrix (Fin k) (Fin m) K}
    {C : Matrix (Fin m) (Fin m) K} (h : RadOK qZ Y C) : radGL σ H Y C ∈ stabE σ Q :=
  ⟨radGL_mem_omega_std H hQ hqZ hm h, radGL_stab Y C⟩

/-- **The kernel of the action on `Z` has the structure of the parabolic** (`family:orthogonal-h1`):
it contains the radical and the Levi elements of determinant one, and is the product of its Levi
part and the radical. -/
theorem parabolicData_P0 (hHu : IsUnit H.det) (hm : 3 ≤ m) :
    ParabolicData σ qZ H (P0 hQ hqZ hHt) where
  hqZ := hqZ
  hHt := hHt
  hHu := hHu
  rad Y C h := (mem_P0 hQ hqZ hHt).2 ⟨radGL_mem_stabE hQ hqZ hm h, by
    rw [radGL_coe, radM, blk_mk9_ZZ]⟩
  dec g hg := by
    obtain ⟨hgS, hgZ⟩ := (mem_P0 hQ hqZ hHt).1 hg
    obtain ⟨A, Y, C, hYC, hgdec⟩ := stab_decomp H hQ hqZ hHt (omegaG_le_oG Q hgS.1)
      (stabE_blocks hgS).1 (stabE_blocks hgS).2 hgZ
    refine ⟨A, Y, C, ?_, hYC, hgdec⟩
    have hr : radGL σ H Y C ∈ P0 hQ hqZ hHt := (mem_P0 hQ hqZ hHt).2
      ⟨radGL_mem_stabE hQ hqZ hm hYC, by rw [radGL_coe, radM, blk_mk9_ZZ]⟩
    have : leviGL σ A = g * (radGL σ H Y C)⁻¹ := by rw [hgdec, mul_inv_cancel_right]
    rw [this]
    exact (P0 hQ hqZ hHt).mul_mem hg ((P0 hQ hqZ hHt).inv_mem hr)
  sl A hA := (mem_P0 hQ hqZ hHt).2 ⟨leviGL_mem_stabE hQ hm hA, by
    rw [leviGL_coe, leviM, blk_mk9_ZZ]⟩

end Stab

end GroupIso.Classical.P6bC2OrthH1
