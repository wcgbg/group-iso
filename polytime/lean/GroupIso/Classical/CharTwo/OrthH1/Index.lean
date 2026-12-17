import GroupIso.Classical.CharTwo.OrthH1.Std

/-!
# `family:orthogonal-h1` in characteristic two: the Dickson parity and the kernel on `Z`

Helpers for `GroupIso.Classical.omegaStab_index_odd`, `omegaStab_h1_split` and
`omegaStab_h1_nonsplit` (`family:first-cohomology-characteristic-two`).

* `dpar g = rank(I - g) mod 2`, the Dickson parity of `family:classical-characters`; `dpar_mul`: it is additive on
  `O(Q)` (the vendored theorem behind `Cited.taylor92_dickson_mul`, without the stable range);
  `dpar_omega`: it vanishes on `Ω(Q) = [O(Q), O(Q)]`; `dpar_levi`: it vanishes on the Levi
  elements over a finite field of characteristic two (`GL/SL` has odd order); `dpar_lZ`: the
  element acting by an involution `T ≠ 1` on a plane `Z` has odd parity.
* `zBlock_range_odd`: in split type (`Z = 0`) and nonsplit type (`dim Z = 2`), the image of the
  stabilizer of `E` in `GL(Z)` has odd order (`family:orthogonal-h1`: the parabolic
  contains a Sylow two-subgroup; the torus `T₀` has odd order `q + 1`). Hence `P0`, the kernel on
  `Z`, has odd index, and `H^1` of the stabilizer of `E` vanishes (`stabE_h1`, from `core_pair`,
  `core_nat` and restriction to a subgroup of odd index, `group:restriction-average`).

All proved; no cited axiom.
-/

namespace GroupIso.Classical.P6bC2OrthH1

open Matrix GroupIso.Classical GroupIso.Classical.P6Orth

/-! ## The Dickson parity -/

section Dickson

variable {K : Type} [Field K] {n : ℕ}

/-- The Dickson parity `rank(I - g) mod 2`. -/
noncomputable def dpar (g : GL (Fin n) K) : ZMod 2 :=
  ((1 - (g : Matrix (Fin n) (Fin n) K)).rank : ZMod 2)

/-- The Dickson parity is additive on `O(Q)` (any field, nondegenerate polar form). -/
theorem dpar_mul (Q : QuadraticForm K (Fin n → K)) (hQ : (ClForm.orthogonal Q).Valid)
    {g h : GL (Fin n) K} (hg : g ∈ oG Q) (hh : h ∈ oG Q) : dpar (g * h) = dpar g + dpar h := by
  let φ : GL (Fin n) K →* ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K)).toMonoidHom.comp
      Matrix.GeneralLinearGroup.toLin.toMonoidHom
  have hφ : ∀ (x : GL (Fin n) K) (v : Fin n → K), φ x v = (x : Matrix (Fin n) (Fin n) K) *ᵥ v :=
    fun x v => rfl
  have hO : ∀ x ∈ oG Q, φ x ∈ TauCeti.QuadraticMap.orthogonalGroup Q := fun x hx v => by
    rw [hφ]; exact hx v
  have hrank : ∀ x : GL (Fin n) K, Module.finrank K
      (CFSG.RankThree.OrthogonalInvolutions.commSpace (φ x)) =
      (1 - (x : Matrix (Fin n) (Fin n) K)).rank := by
    intro x
    have e : ((φ x : (Fin n → K) →ₗ[K] (Fin n → K)) - 1) =
        -(1 - (x : Matrix (Fin n) (Fin n) K)).mulVecLin := by
      refine LinearMap.ext fun v => ?_
      simp [hφ]
    rw [CFSG.RankThree.OrthogonalInvolutions.commSpace, e, LinearMap.range_neg, Matrix.rank]
  have key :=
    CFSG.RankThree.OrthogonalInvolutions.natCast_finrank_commSpace_mul hQ (hO g hg) (hO h hh)
  rw [← map_mul, hrank, hrank, hrank] at key
  exact key

theorem dpar_one : dpar (1 : GL (Fin n) K) = 0 := by simp [dpar]

theorem dpar_pow (Q : QuadraticForm K (Fin n → K)) (hQ : (ClForm.orthogonal Q).Valid)
    {g : GL (Fin n) K} (hg : g ∈ oG Q) (j : ℕ) : dpar (g ^ j) = j • dpar g := by
  induction j with
  | zero => simp [dpar_one]
  | succ j ih => rw [pow_succ, dpar_mul Q hQ ((oG Q).pow_mem hg j) hg, ih, succ_nsmul]

/-- The elements of `O(Q)` with even Dickson parity. -/
def dparKer (Q : QuadraticForm K (Fin n → K)) (hQ : (ClForm.orthogonal Q).Valid) :
    Subgroup (GL (Fin n) K) where
  carrier := {g | g ∈ oG Q ∧ dpar g = 0}
  one_mem' := ⟨(oG Q).one_mem, dpar_one⟩
  mul_mem' {g h} hg hh := ⟨(oG Q).mul_mem hg.1 hh.1, by rw [dpar_mul Q hQ hg.1 hh.1, hg.2, hh.2,
    add_zero]⟩
  inv_mem' {g} hg := ⟨(oG Q).inv_mem hg.1, by
    have := dpar_mul Q hQ ((oG Q).inv_mem hg.1) hg.1
    rw [inv_mul_cancel, dpar_one, hg.2, add_zero] at this
    exact this.symm⟩

/-- The Dickson parity vanishes on `Ω(Q) = [O(Q), O(Q)]`. -/
theorem dpar_omega (Q : QuadraticForm K (Fin n → K)) (hQ : (ClForm.orthogonal Q).Valid)
    {g : GL (Fin n) K} (hg : g ∈ omegaG Q) : dpar g = 0 := by
  have hle : omegaG Q ≤ dparKer Q hQ := by
    rw [omegaG, Subgroup.commutator_le]
    intro a ha b hb
    refine ⟨Subgroup.commutator_mem_commutator ha hb |> omegaG_le_oG Q, ?_⟩
    have hai := (oG Q).inv_mem ha
    have hbi := (oG Q).inv_mem hb
    have hinv : ∀ x ∈ oG Q, dpar x⁻¹ = dpar x := by
      intro x hx
      have := dpar_mul Q hQ ((oG Q).inv_mem hx) hx
      rw [inv_mul_cancel, dpar_one] at this
      rw [eq_neg_of_add_eq_zero_left this.symm, ZMod.neg_eq_self_mod_two]
    rw [commutatorElement_def, dpar_mul Q hQ ((oG Q).mul_mem ((oG Q).mul_mem ha hb) hai) hbi,
      dpar_mul Q hQ ((oG Q).mul_mem ha hb) hai, dpar_mul Q hQ ha hb, hinv a ha, hinv b hb]
    have h2 : ∀ x y : ZMod 2, x + y + x + y = 0 := by decide
    exact h2 _ _
  exact (hle hg).2

end Dickson

/-! ## Ranks of block matrices and involutions of a plane -/

section Rank

variable {K : Type} [Field K] {m k n : ℕ} (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

/-- The embedding `z ↦ (0, 0, z)` of `Z`. -/
def zEmb : (Fin k → K) →ₗ[K] (Fin n → K) where
  toFun z := mk3 σ (0 : Fin m → K) 0 z
  map_add' z z' := by rw [mk3_add]; simp
  map_smul' c z := by rw [RingHom.id_apply, mk3_smul]; simp

/-- The projection `v ↦ v_Z`. -/
def zProj : (Fin n → K) →ₗ[K] (Fin k → K) where
  toFun v := vblk σ .Z v
  map_add' v w := vblk_add σ v w .Z
  map_smul' c v := vblk_smul σ c v .Z

theorem zEmb_injective : Function.Injective (zEmb (m := m) σ (K := K)) := fun z z' h => by
  have := congrArg (vblk σ .Z) h
  simpa [zEmb] using this

/-- `rank (0 ⊕ 0 ⊕ N) = rank N`. -/
theorem rank_mk9_ZZ (N : Matrix (Fin k) (Fin k) K) :
    (mk9 σ (0 : Matrix (Fin m) (Fin m) K) 0 0 0 0 0 0 0 N).rank = N.rank := by
  have hcomp : (mk9 σ (0 : Matrix (Fin m) (Fin m) K) 0 0 0 0 0 0 0 N).mulVecLin =
      (zEmb (m := m) σ).comp (N.mulVecLin.comp (zProj σ)) := by
    refine LinearMap.ext fun v => ?_
    simp only [Matrix.mulVecLin_apply, LinearMap.coe_comp, Function.comp_apply]
    conv_lhs => rw [eq_mk3 σ v]
    rw [mk9_mulVec]
    simp [zEmb, zProj]
  have hsurj : LinearMap.range (zProj (K := K) σ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro z
    exact ⟨mk3 σ (0 : Fin m → K) 0 z, by simp [zProj]⟩
  rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ hsurj]
  exact (Submodule.equivMapOfInjective _ (zEmb_injective σ) _).finrank_eq.symm

/-- An involution `T ≠ 1` of a plane in characteristic two has `rank(1 - T) = 1`. -/
theorem rank_one_sub_involution [CharP K 2] (T : Matrix (Fin 2) (Fin 2) K) (hT2 : T * T = 1)
    (hT : T ≠ 1) : (1 - T).rank = 1 := by
  set N := 1 - T with hN
  have h2 : ∀ M : Matrix (Fin 2) (Fin 2) K, M + M = 0 := fun M => by
    ext i j; simp [CharTwo.add_self_eq_zero]
  have hNN : N * N = 0 := by
    have e : N * N = (1 + T * T) - (T + T) := by rw [hN]; noncomm_ring
    rw [e, hT2, h2, h2, sub_zero]
  have hle : Matrix.rank N ≤ 1 := by
    have hrk : LinearMap.range N.mulVecLin ≤ LinearMap.ker N.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      simp [LinearMap.mem_ker, Matrix.mulVec_mulVec, hNN]
    have h1 := Submodule.finrank_mono hrk
    have h2' := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [Module.finrank_fin_fun] at h2'
    rw [Matrix.rank]
    omega
  have hne : Matrix.rank N ≠ 0 := by
    intro h0
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    apply hT
    have hN0 : N = 0 := by
      ext i j
      have := congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using this
    rw [hN, sub_eq_zero] at hN0
    exact hN0.symm
  omega

end Rank

/-! ## The kernel of the action on `Z` has odd index -/

section ZBlock

variable {K : Type} [Field K] {m k n : ℕ} {σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n}
  {qZ : QuadraticForm K (Fin k → K)} {H : Matrix (Fin k) (Fin k) K}
  {Q : QuadraticForm K (Fin n → K)}

variable (σ) in
/-- The element acting by `T` on `Z` and trivially on `E ⊕ E^*`. -/
def lZGL (T : GL (Fin k) K) : GL (Fin n) K :=
  ⟨mk9 σ (1 : Matrix (Fin m) (Fin m) K) 0 0 0 1 0 0 0 (T : Matrix (Fin k) (Fin k) K),
    mk9 σ (1 : Matrix (Fin m) (Fin m) K) 0 0 0 1 0 0 0 ((T⁻¹ : GL (Fin k) K) :
      Matrix (Fin k) (Fin k) K),
    by rw [mk9_mul, mk9_one (σ := σ)]; simp,
    by rw [mk9_mul, mk9_one (σ := σ)]; simp⟩

theorem lZGL_mem_oG (hQ : IsStdForm σ qZ Q) {T : GL (Fin k) K}
    (hT : ∀ z, qZ ((T : Matrix (Fin k) (Fin k) K) *ᵥ z) = qZ z) : lZGL (m := m) σ T ∈ oG Q := by
  intro v
  change Q (mk9 σ (1 : Matrix (Fin m) (Fin m) K) 0 0 0 1 0 0 0 (T : Matrix (Fin k) (Fin k) K) *ᵥ
    v) = Q v
  conv_lhs => rw [eq_mk3 σ v]
  rw [mk9_mulVec, std_mk3 hQ, hQ]
  simp [hT]

theorem dpar_lZ [CharP K 2] (hk : k = 2) {T : GL (Fin k) K}
    (hT2 : T * T = 1) (hT : T ≠ 1) : dpar (lZGL (m := m) σ T) = 1 := by
  subst hk
  have hT2' : (T : Matrix (Fin 2) (Fin 2) K) * (T : Matrix (Fin 2) (Fin 2) K) = 1 := by
    rw [← Units.val_mul, hT2, Units.val_one]
  have hT' : (T : Matrix (Fin 2) (Fin 2) K) ≠ 1 := fun h => hT (Units.ext h)
  unfold dpar
  change ((1 - mk9 σ (1 : Matrix (Fin m) (Fin m) K) 0 0 0 1 0 0 0
    (T : Matrix (Fin 2) (Fin 2) K)).rank : ZMod 2) = 1
  rw [mk9_one (σ := σ), mk9_sub]
  simp only [sub_self]
  rw [rank_mk9_ZZ, rank_one_sub_involution _ hT2' hT']
  rfl

variable (hQ : IsStdForm σ qZ Q) (hqZ : ∀ x y, QuadraticMap.polar qZ x y = x ⬝ᵥ H *ᵥ y)
  (hHt : Hᵀ = H) (hV : (ClForm.orthogonal Q).Valid)

include hQ hV in
/-- The Levi elements have even Dickson parity (finite field of characteristic two, `m ≥ 3`):
`ℓ(g)^{q-1} = ℓ(g^{q-1})` lies in `Ω(Q)` and `q - 1` is odd. -/
theorem dpar_levi [Fintype K] [CharP K 2] (hm : 3 ≤ m) (A : GL (Fin m) K) :
    dpar (leviGL σ A) = 0 := by
  set q := Fintype.card K
  have hdet : A ^ (q - 1) ∈ slG K m := by
    rw [slG, MonoidHom.mem_ker, map_pow]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
    exact FiniteField.pow_card_sub_one_eq_one _ (Matrix.GeneralLinearGroup.det A).ne_zero
  have h0 : dpar (leviGL σ (A ^ (q - 1))) = 0 :=
    dpar_omega Q hV (leviGL_mem_omega_std hQ hm hdet)
  rw [map_pow, dpar_pow Q hV (leviGL_mem_oG_std hQ A)] at h0
  obtain ⟨t, hp, ht⟩ := FiniteField.card K 2
  have hodd : Odd (q - 1) := by
    have h1 : 1 ≤ (t : ℕ) := t.2
    have h2t : 2 ^ (t : ℕ) = 2 * 2 ^ ((t : ℕ) - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpos : 1 ≤ 2 ^ ((t : ℕ) - 1) := Nat.one_le_two_pow
    refine ⟨2 ^ ((t : ℕ) - 1) - 1, ?_⟩
    change Fintype.card K - 1 = _
    rw [ht, h2t]
    omega
  obtain ⟨j, hj⟩ := hodd
  rw [hj, add_nsmul, one_nsmul, mul_comm, mul_nsmul, two_nsmul,
    CharTwo.add_self_eq_zero] at h0
  simpa using h0

include hQ hqZ hHt hV in
/-- **The image on `Z` has odd order** (`family:orthogonal-h1`) in split type (`Z = 0`)
and nonsplit type (`dim Z = 2`): an element of the stabilizer of `E` in `Ω(Q)` cannot act on a
plane `Z` by an involution `T ≠ 1`, which has odd Dickson parity, since its Levi and radical parts
have even parity. -/
theorem zBlock_range_odd [Fintype K] [CharP K 2] (hm : 3 ≤ m) (hk : k = 0 ∨ k = 2) :
    Odd (Nat.card (zBlock hQ hqZ hHt).range) := by
  rcases hk with hk | hk
  · subst hk
    have : Subsingleton (GL (Fin 0) K) := inferInstance
    rw [Subgroup.eq_bot_of_subsingleton (zBlock hQ hqZ hHt).range, Subgroup.card_bot]
    exact odd_one
  · by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := (zBlock hQ hqZ hHt).range) 2
      (even_iff_two_dvd.1 hev)
    obtain ⟨g, hg⟩ := x.2
    set T := (zBlock hQ hqZ hHt) g with hTdef
    have hT2 : T * T = 1 := by
      have := pow_orderOf_eq_one x
      rw [hx, pow_two] at this
      have := congrArg Subtype.val this
      rw [Subgroup.coe_mul, ← hg] at this
      exact this
    have hT1 : T ≠ 1 := by
      intro h
      have : x = 1 := Subtype.ext (by rw [← hg, h]; rfl)
      rw [this, orderOf_one] at hx
      exact absurd hx (by norm_num)
    -- the element `g`
    have hgS := g.2
    obtain ⟨hFE, hZE⟩ := stabE_blocks hgS
    obtain ⟨-, hFZ, -, hTq, -⟩ := stab_blocks H hQ hqZ hHt (omegaG_le_oG Q hgS.1) hFE hZE
    have hTm : ((T : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) =
        blk σ .Z .Z ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := zBlock_coe hQ hqZ hHt g
    have hℓ : lZGL (m := m) σ T ∈ oG Q := lZGL_mem_oG hQ (fun z => by rw [hTm]; exact hTq z)
    set g' := (g : GL (Fin n) K) * (lZGL (m := m) σ T)⁻¹ with hg'
    have hg'O : g' ∈ oG Q := (oG Q).mul_mem (omegaG_le_oG Q hgS.1) ((oG Q).inv_mem hℓ)
    have hinvM : (((lZGL (m := m) σ T)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        mk9 σ (1 : Matrix (Fin m) (Fin m) K) 0 0 0 1 0 0 0
          ((T⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) := rfl
    have hblk : ∀ A, blk σ A .E (g' : Matrix (Fin n) (Fin n) K) =
          blk σ A .E ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
        blk σ A .Z (g' : Matrix (Fin n) (Fin n) K) =
          blk σ A .Z ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
            ((T⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) := by
      intro A
      rw [hg', Units.val_mul, hinvM, blk_mul, blk_mul]
      simp
    obtain ⟨A, Y, C, hYC, hdec⟩ := stab_decomp H hQ hqZ hHt hg'O
      ((hblk .F).1.trans hFE) ((hblk .Z).1.trans hZE)
      (by rw [(hblk .Z).2, ← hTm, ← Units.val_mul, mul_inv_cancel, Units.val_one])
    have hg_eq : (g : GL (Fin n) K) = leviGL σ A * radGL σ H Y C * lZGL (m := m) σ T := by
      rw [← hdec, hg', inv_mul_cancel_right]
    have h0 := dpar_omega Q hV hgS.1
    have hlO := leviGL_mem_oG_std hQ (σ := σ) A
    have hrO := radGL_mem_oG_std H hQ hqZ hYC (σ := σ)
    rw [hg_eq, dpar_mul Q hV ((oG Q).mul_mem hlO hrO) hℓ, dpar_mul Q hV hlO hrO,
      dpar_levi hQ hV hm A, dpar_omega Q hV (radGL_mem_omega_std H hQ hqZ hm hYC),
      dpar_lZ hk hT2 hT1] at h0
    exact absurd h0 (by decide)

omit hV in
include hQ hqZ hHt in
/-- **Vanishing on the kernel of the action on `Z`** (`family:orthogonal-h1`): `H^1` of
`ker(zBlock)` with coefficients in `V^{[a]}` and `V^{[a]} ⊗ V^{[b]}` (as `Mat(n, K)`) vanishes,
given `family:finite-gl` (i) for its Levi part (`core_nat`, `core_pair`). -/
theorem zBlock_ker_h1 {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype K] (hHu : IsUnit H.det)
    (hm : 5 ≤ m) (hgl : ∀ c : Component, c.length ≤ 2 →
      H1Zero ((glTensorRep (K := K) (F := K) p m [c]).comp
        ((P0 hQ hqZ hHt).comap (leviGL σ)).subtype)) :
    (∀ a : ℕ, H1Zero (((matRep (twistHom p n a)).comp (stabE σ Q).subtype).comp
      (zBlock hQ hqZ hHt).ker.subtype)) ∧
    (∀ a b : ℕ, H1Zero (((Cited.matPairRep (twistHom p n a) (twistHom p n b)).comp
      (stabE σ Q).subtype).comp (zBlock hQ hqZ hHt).ker.subtype)) := by
  have hP := parabolicData_P0 hQ hqZ hHt hHu (by omega)
  set φ := Subgroup.equivMapOfInjective (zBlock hQ hqZ hHt).ker (stabE σ Q).subtype
    Subtype.val_injective
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · exact h1Zero_of_mulEquiv _ _ φ (AddEquiv.refl _) (fun g x => rfl)
      (core_nat (by omega) hP hgl a)
  · exact h1Zero_of_mulEquiv _ _ φ (AddEquiv.refl _) (fun g x => rfl)
      (core_pair (by omega) hP hgl a b)

end ZBlock

end GroupIso.Classical.P6bC2OrthH1
