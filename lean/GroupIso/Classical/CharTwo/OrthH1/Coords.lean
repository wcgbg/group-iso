import GroupIso.Classical.CharTwo.OrthH1.Index

/-!
# `family:orthogonal-h1` in characteristic two: coordinates adapted to a totally singular subspace

Helper for `GroupIso.Classical.omegaStab_h1_split`, `omegaStab_h1_nonsplit` and
`omegaStab_index_odd` (`family:orthogonal-h1`: "write `V = E ⊕ Z ⊕ E^*`"; "The
classical parabolic coordinates are those of [Taylor92, Chapter 11]", `family:first-cohomology-characteristic-two`).

* `exists_dual_family`: a basis `b_i` of a totally singular subspace `U` has a polar-dual family
  `w'_j` of singular, pairwise orthogonal vectors (the construction of
  `GroupIso.Classical.exists_witt_projections`).
* `exists_std_coords`: there is a change of basis `g₀` after which `Q` is in standard form
  `Q(x, y, z) = x ⬝ y + q_Z(z)` (`IsStdForm`), with `q_Z` of symmetric invertible polar Gram matrix
  `H`, and `g₀` maps the first block `E` onto `U`.

Proved; no cited axiom (Witt's theorem is not needed for this).
-/

namespace GroupIso.Classical.P6bC2OrthH1

open Matrix GroupIso.Classical GroupIso.Classical.P6Orth Module

section Dual

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A basis of a totally singular subspace has a polar-dual family of singular, pairwise orthogonal
vectors. -/
theorem exists_dual_family [CharP K 2] [FiniteDimensional K V] (Q : QuadraticForm K V)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (U : Submodule K V)
    (hU : ∀ u ∈ U, Q u = 0) :
    ∃ w' : Fin (finrank K U) → V,
      (∀ i j, QuadraticMap.polar Q ((Module.finBasis K U i : U) : V) (w' j) =
        if i = j then 1 else 0) ∧ (∀ j, Q (w' j) = 0) ∧
      ∀ j l, QuadraticMap.polar Q (w' j) (w' l) = 0 := by
  classical
  set r := finrank K U
  set bU := Module.finBasis K U
  set b : Fin r → V := fun i => (bU i : V)
  have hbU : ∀ i, b i ∈ U := fun i => (bU i).2
  have hpol0 : ∀ x ∈ U, ∀ y ∈ U, QuadraticMap.polar Q x y = 0 :=
    fun x hx y hy => polar_eq_zero_of_totSing Q hU hx hy
  have hcomm : ∀ x y, QuadraticMap.polar Q x y = QuadraticMap.polar Q y x :=
    QuadraticMap.polar_comm Q
  have h2 : ∀ z : K, z + z = 0 := CharTwo.add_self_eq_zero
  -- the dual family
  set φ : V →ₗ[K] (Fin r → K) := LinearMap.pi fun i => QuadraticMap.polarBilin Q (b i)
  have hφ : ∀ v i, φ v i = QuadraticMap.polar Q (b i) v := fun _ _ => rfl
  have hφsurj : Function.Surjective φ := by
    have hker : LinearMap.ker φ = LinearMap.BilinForm.orthogonal (QuadraticMap.polarBilin Q) U := by
      ext v
      rw [LinearMap.mem_ker]
      change φ v = 0 ↔ ∀ u ∈ U, QuadraticMap.polar Q u v = 0
      constructor
      · intro h u hu
        have hu' : u = ∑ i, bU.repr ⟨u, hu⟩ i • b i := by
          have := congrArg Subtype.val (bU.sum_repr ⟨u, hu⟩)
          push_cast at this
          exact this.symm
        rw [hu']
        rw [polar_sum_left]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← hφ, h]; simp
      · intro h; funext i; exact h _ (hbU i)
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker, LinearMap.BilinForm.finrank_orthogonal hQ] at this
    have hUV : r ≤ finrank K V := Submodule.finrank_le U
    have hr : finrank K (LinearMap.range φ) = finrank K (Fin r → K) := by
      rw [Module.finrank_fin_fun]; omega
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq hr
  choose w hw using fun j : Fin r => hφsurj (Pi.single j 1)
  have hbw : ∀ i j, QuadraticMap.polar Q (b i) (w j) = if i = j then 1 else 0 := by
    intro i j
    rw [← hφ, hw j, Pi.single_apply]
  -- the correction
  set c : Fin r → Fin r → K := fun j k =>
    if j = k then Q (w j) else if j < k then QuadraticMap.polar Q (w j) (w k) else 0
  set w' : Fin r → V := fun j => w j + ∑ k, c j k • b k
  have hsumU : ∀ j, (∑ k, c j k • b k) ∈ U := fun j => U.sum_mem fun k _ => U.smul_mem _ (hbU k)
  have hbw' : ∀ i j, QuadraticMap.polar Q (b i) (w' j) = if i = j then 1 else 0 := by
    intro i j
    simp only [w', QuadraticMap.polar_add_right]
    rw [hpol0 _ (hbU i) _ (hsumU j), add_zero, hbw]
  have hwb : ∀ j k, QuadraticMap.polar Q (w j) (b k) = if j = k then 1 else 0 := by
    intro j k; rw [hcomm, hbw]
    by_cases h : k = j
    · simp [h]
    · simp [h, Ne.symm h]
  have hpw_sum : ∀ j l, QuadraticMap.polar Q (w j) (∑ k, c l k • b k) = c l j := by
    intro j l
    rw [polar_sum_right]
    simp [hwb]
  have hQw' : ∀ j, Q (w' j) = 0 := by
    intro j
    simp only [w']
    rw [quad_add_eq, hU _ (hsumU j), add_zero, hpw_sum]
    simp only [c, ↓reduceIte]
    exact h2 _
  have hww' : ∀ j l, QuadraticMap.polar Q (w' j) (w' l) = 0 := by
    intro j l
    simp only [w', QuadraticMap.polar_add_left, QuadraticMap.polar_add_right]
    rw [hpw_sum, hcomm (∑ k, c j k • b k) (w l), hpw_sum,
      hpol0 _ (hsumU j) _ (hsumU l), add_zero]
    rcases lt_trichotomy j l with h | rfl | h
    · simp only [c, h.ne', not_lt.2 h.le, h.ne, h, ↓reduceIte]
      rw [add_zero, add_comm]; exact h2 _
    · rw [polar_self_charTwo, zero_add]; exact h2 _
    · simp only [c, h.ne', h, h.ne, not_lt.2 h.le, ↓reduceIte]
      rw [add_zero, hcomm]; exact h2 _
  exact ⟨w', hbw', hQw', hww'⟩

end Dual

section Coords

variable {K : Type} [Field K] {n : ℕ}

/-- **Standard coordinates adapted to a totally singular subspace** (`family:orthogonal-h1`, `family:first-cohomology-characteristic-two`). For a quadratic form `Q` with nondegenerate polar form over a field of
characteristic two and a totally singular subspace `U` of dimension `m`, there are block
coordinates `V = E ⊕ E^* ⊕ Z` (`dim E = m`) and `g₀ ∈ GL(n, K)` such that `Q ∘ g₀` is
`x ⬝ y + q_Z(z)`, `q_Z` has symmetric invertible polar Gram matrix `H`, and `g₀` maps `E` onto
`U`. -/
theorem exists_std_coords [CharP K 2] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (U : Submodule K (Fin n → K)) (hU : ∀ u ∈ U, Q u = 0) :
    ∃ (k : ℕ) (σ : (Σ A : Blk, Fin (bd (finrank K U) k A)) ≃ Fin n)
      (qZ : QuadraticForm K (Fin k → K)) (H : Matrix (Fin k) (Fin k) K) (g₀ : GL (Fin n) K),
      (∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y) ∧ Hᵀ = H ∧ IsUnit H.det ∧
        IsStdForm σ qZ (compGL Q g₀) ∧
          ∀ v, v ∈ stdE σ ↔ (g₀ : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ U := by
  classical
  set m := finrank K U with hm
  set bU := Module.finBasis K U
  set b : Fin m → (Fin n → K) := fun i => (bU i : Fin n → K)
  have hbU : ∀ i, b i ∈ U := fun i => (bU i).2
  obtain ⟨f, hbf₀, hQf, hff⟩ := exists_dual_family Q hV U hU
  have hbf : ∀ i j, QuadraticMap.polar Q (b i) (f j) = if i = j then 1 else 0 := hbf₀
  have hcomm : ∀ x y, QuadraticMap.polar Q x y = QuadraticMap.polar Q y x :=
    QuadraticMap.polar_comm Q
  have hbb : ∀ i j, QuadraticMap.polar Q (b i) (b j) = 0 := fun i j =>
    polar_eq_zero_of_totSing Q hU (hbU i) (hbU j)
  have hfb : ∀ i j, QuadraticMap.polar Q (f i) (b j) = if i = j then 1 else 0 := fun i j => by
    rw [hcomm, hbf]; by_cases h : i = j <;> simp [h, eq_comm]
  -- `R x = (β(f_i, x), β(b_i, x))`, `Z = ker R`
  let R : (Fin n → K) →ₗ[K] (Fin m ⊕ Fin m → K) :=
    LinearMap.pi fun t => Sum.elim (fun i => QuadraticMap.polarBilin Q (f i))
      (fun i => QuadraticMap.polarBilin Q (b i)) t
  have hR : ∀ x i, R x (.inl i) = QuadraticMap.polar Q (f i) x ∧
      R x (.inr i) = QuadraticMap.polar Q (b i) x := fun x i => ⟨rfl, rfl⟩
  set Z := LinearMap.ker R with hZ
  have hsurj : Function.Surjective R := by
    intro t
    refine ⟨∑ i, t (.inl i) • b i + ∑ i, t (.inr i) • f i, ?_⟩
    funext s
    cases s with
    | inl j =>
      rw [(hR _ j).1, QuadraticMap.polar_add_right, polar_sum_right, polar_sum_right]
      simp [hfb, hff]
    | inr j =>
      rw [(hR _ j).2, QuadraticMap.polar_add_right, polar_sum_right, polar_sum_right]
      simp [hbb, hbf]
  set k := finrank K Z with hk
  have hdim : k + (m + m) = n := by
    have := LinearMap.finrank_range_add_finrank_ker R
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin] at this
    rw [hk, hZ]
    omega
  set zb := Module.finBasis K Z
  set z : Fin k → Fin n → K := fun l => (zb l : Fin n → K)
  have hzR : ∀ l, R (z l) = 0 := fun l => (zb l).2
  have hfz : ∀ i l, QuadraticMap.polar Q (f i) (z l) = 0 := fun i l => by
    have := congrFun (hzR l) (.inl i); rw [(hR _ i).1] at this; exact this
  have hbz : ∀ i l, QuadraticMap.polar Q (b i) (z l) = 0 := fun i l => by
    have := congrFun (hzR l) (.inr i); rw [(hR _ i).2] at this; exact this
  have hzli : LinearIndependent K z :=
    zb.linearIndependent.map' Z.subtype (Submodule.ker_subtype Z)
  -- coordinates
  have hcard : Fintype.card (Σ A : Blk, Fin (bd m k A)) = Fintype.card (Fin n) := by
    rw [Fintype.card_sigma, Blk.sum_eq, Fintype.card_fin]
    simp [bd]
    omega
  let σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n := Fintype.equivOfCardEq hcard
  let col : (Σ A : Blk, Fin (bd m k A)) → Fin n → K := fun x => match x with
    | ⟨.E, i⟩ => b i
    | ⟨.F, i⟩ => f i
    | ⟨.Z, l⟩ => z l
  let M₀ : Matrix (Fin n) (Fin n) K := Matrix.of fun r c => col (σ.symm c) r
  have hM₀v : ∀ c : Fin n → K, M₀ *ᵥ c = ∑ i, vblk σ .E c i • b i + ∑ i, vblk σ .F c i • f i +
      ∑ l, vblk σ .Z c l • z l := fun c => by
    funext r
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, vblk_apply]
    rw [sum_fin_n σ, Fintype.sum_sigma, Blk.sum_eq]
    simp [M₀, col, mul_comm]
  -- pairings with `M₀ c`
  have hbM : ∀ j c, QuadraticMap.polar Q (b j) (M₀ *ᵥ c) = vblk σ .F c j := by
    intro j c
    rw [hM₀v, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right, polar_sum_right,
      polar_sum_right, polar_sum_right]
    simp [hbb, hbf, hbz]
  have hfM : ∀ j c, QuadraticMap.polar Q (f j) (M₀ *ᵥ c) = vblk σ .E c j := by
    intro j c
    rw [hM₀v, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right, polar_sum_right,
      polar_sum_right, polar_sum_right]
    simp [hfb, hff, hfz]
  have hzinj : ∀ c : Fin k → K, ∑ l, c l • z l = 0 → c = 0 := by
    intro c hc
    exact (Fintype.linearIndependent_iff.1 hzli) c hc |> funext
  have hM₀inj : ∀ c, M₀ *ᵥ c = 0 → c = 0 := by
    intro c hc
    have hE : vblk σ .E c = 0 := funext fun j => by rw [← hfM j c, hc]; simp
    have hF : vblk σ .F c = 0 := funext fun j => by rw [← hbM j c, hc]; simp
    rw [hM₀v, hE, hF] at hc
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hc
    have hZ0 := hzinj _ hc
    refine vec_ext σ fun A => ?_
    cases A
    · rw [hE]; rfl
    · rw [hF]; rfl
    · rw [hZ0]; rfl
  have hM₀u : IsUnit M₀.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hv (hM₀inj v hMv)
  set g₀ := Matrix.GeneralLinearGroup.mk'' M₀ hM₀u
  have hg₀ : (g₀ : Matrix (Fin n) (Fin n) K) = M₀ := rfl
  -- the form on `Z`
  let Zm : Matrix (Fin n) (Fin k) K := Matrix.of fun r l => z l r
  have hZm : ∀ c, Zm *ᵥ c = ∑ l, c l • z l := fun c => by
    funext r
    simp [Zm, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  set qZ : QuadraticForm K (Fin k → K) := Q.comp (Matrix.toLin' Zm)
  set H : Matrix (Fin k) (Fin k) K := Matrix.of fun l l' => QuadraticMap.polar Q (z l) (z l')
  have hqZv : ∀ c, qZ c = Q (∑ l, c l • z l) := fun c => by
    simp [qZ, hZm]
  have hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y := by
    intro x y
    have : QuadraticMap.polar qZ x y = QuadraticMap.polar Q (∑ l, x l • z l) (∑ l, y l • z l) := by
      simp only [QuadraticMap.polar, hqZv, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [this, polar_sum_left]
    simp only [polar_sum_right, dotProduct, Matrix.mulVec, Finset.mul_sum, H, Matrix.of_apply]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
  have hHt : Hᵀ = H := by
    ext l l'
    simp only [Matrix.transpose_apply, H, Matrix.of_apply]
    exact hcomm _ _
  -- `H` is invertible
  have hHu : IsUnit H.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hHv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    set x := ∑ l, v l • z l
    have hzx : ∀ l, QuadraticMap.polar Q (z l) x = 0 := fun l => by
      have := congrFun hHv l
      simp only [Matrix.mulVec, dotProduct, H, Matrix.of_apply, Pi.zero_apply] at this
      rw [polar_sum_right]
      simpa [mul_comm] using this
    have hbx : ∀ i, QuadraticMap.polar Q (b i) x = 0 := fun i => by
      simp only [x, polar_sum_right, hbz, mul_zero, Finset.sum_const_zero]
    have hfx : ∀ i, QuadraticMap.polar Q (f i) x = 0 := fun i => by
      simp only [x, polar_sum_right, hfz, mul_zero, Finset.sum_const_zero]
    have hall : ∀ y, QuadraticMap.polar Q y x = 0 := by
      intro y
      obtain ⟨c, rfl⟩ : ∃ c, M₀ *ᵥ c = y := by
        refine ⟨(M₀⁻¹) *ᵥ y, ?_⟩
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM₀u, Matrix.one_mulVec]
      rw [hM₀v, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left, polar_sum_left,
        polar_sum_left, polar_sum_left]
      simp only [hbx, hfx, hzx, mul_zero, Finset.sum_const_zero, add_zero]
    have hV' : (QuadraticMap.polarBilin Q).Nondegenerate := hV
    have hx0 : x = 0 := hV'.1 x fun y => by
      rw [QuadraticMap.polarBilin_apply_apply, hcomm]; exact hall y
    exact hv (hzinj v hx0)
  refine ⟨k, σ, qZ, H, g₀, hqZ, hHt, hHu, fun c => ?_, fun v => ?_⟩
  · -- the standard form
    change Q (M₀ *ᵥ c) = _
    set s := ∑ i, vblk σ .E c i • b i
    set t := ∑ i, vblk σ .F c i • f i
    have hs : Q s = 0 := hU _ (U.sum_mem fun i _ => U.smul_mem _ (hbU i))
    have ht : Q t = 0 := quad_span_eq_zero Q f hQf hff
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have hst : QuadraticMap.polar Q s t = vblk σ .E c ⬝ᵥ vblk σ .F c := by
      rw [polar_sum_left]
      simp only [t, polar_sum_right, hbf, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, dotProduct]
    have hsz : QuadraticMap.polar Q (s + t) (∑ l, vblk σ .Z c l • z l) = 0 := by
      rw [QuadraticMap.polar_add_left, polar_sum_left, polar_sum_left]
      simp [polar_sum_right, hbz, hfz]
    rw [hM₀v, QuadraticMap.map_add Q, QuadraticMap.map_add Q, hs, ht, hsz, hqZv]
    rw [hst]
    ring
  · -- `g₀` maps `E` onto `U`
    rw [hg₀, mem_stdE]
    constructor
    · rintro ⟨hF, hZ'⟩
      rw [hM₀v, hF, hZ']
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      exact U.sum_mem fun i _ => U.smul_mem _ (hbU i)
    · intro hv
      have hF : vblk σ .F v = 0 := funext fun j => by
        rw [← hbM j v]; exact polar_eq_zero_of_totSing Q hU (hbU j) hv
      refine ⟨hF, ?_⟩
      set x := ∑ l, vblk σ .Z v l • z l
      have hxU : x ∈ U := by
        have : x = M₀ *ᵥ v - ∑ i, vblk σ .E v i • b i := by
          rw [hM₀v, hF]; simp [x]
        rw [this]
        exact U.sub_mem hv (U.sum_mem fun i _ => U.smul_mem _ (hbU i))
      -- an element of `U` orthogonal to every `f_j` is zero
      have hx0 : x = 0 := by
        have hrep : x = ∑ i, bU.repr ⟨x, hxU⟩ i • b i := by
          have := congrArg Subtype.val (bU.sum_repr ⟨x, hxU⟩)
          push_cast at this
          exact this.symm
        have hc : ∀ j, bU.repr ⟨x, hxU⟩ j = 0 := by
          intro j
          have h1 : QuadraticMap.polar Q (f j) x = 0 := by
            simp only [x, polar_sum_right, hfz, mul_zero, Finset.sum_const_zero]
          rw [hrep, polar_sum_right] at h1
          simpa [hfb, Finset.sum_ite_eq'] using h1
        rw [hrep]
        exact Finset.sum_eq_zero fun i _ => by rw [hc i, zero_smul]
      exact hzinj _ hx0

end Coords

end GroupIso.Classical.P6bC2OrthH1
