import GroupIso.Classical.OddWhole.UnitaryOrbit
import GroupIso.Classical.OddWhole.UnitaryWitt

/-!
# `family:odd-whole-hom`, special unitary factors: the parabolic has index prime to `p`

`unitary_parabolic_index` (`family:odd-whole-hom`, "In either case the parabolic index is prime to `p`",
and `family:odd-whole-hom` for unitary factors), with the block equations of an isometry stabilizing `E`
(`stab_blocks`) and the absence of `p`-elements in the isometry group of an anisotropic form
(`aniso_pow_p`). Namespace `GroupIso.Classical.P6Unit`.
-/

namespace GroupIso.Classical.P6Unit

open Matrix GroupIso.Classical

variable {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

section Helpers

variable {m k : ℕ}

omit [Fintype K] [Fact p.Prime] [CharP K p] in
/-- The block equations of `gᴴ J g = J` for `g` stabilizing `E`. -/
theorem stab_blocks (σ : K ≃+* K) (HZ : Matrix (Fin k) (Fin k) K) {A c i : Matrix (Fin m) (Fin m) K}
    {b h : Matrix (Fin m) (Fin k) K} {e : Matrix (Fin k) (Fin k) K} {f : Matrix (Fin k) (Fin m) K}
    (hJ : cT σ (blk3 A b c 0 e f 0 h i) * stdJ HZ * blk3 A b c 0 e f 0 h i = stdJ HZ) :
    h = 0 ∧ cT σ A * i = 1 ∧ cT σ e * HZ * e = HZ ∧ cT σ e * HZ * f + cT σ b * i = 0 ∧
      cT σ i * c + cT σ f * HZ * f + cT σ c * i = 0 := by
  rw [cT_blk3, stdJ, blk3_mul, blk3_mul] at hJ
  simp only [cT_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one] at hJ
  obtain ⟨-, h2, h3, -, h5, h6, -, -, h9⟩ := blk3_inj hJ
  have h3' : i * cT σ A = 1 := mul_eq_one_comm.1 h3
  have hh : h = 0 := by
    rw [← Matrix.one_mul h, ← h3', Matrix.mul_assoc, h2, Matrix.mul_zero]
  subst hh
  refine ⟨rfl, h3, ?_, ?_, ?_⟩
  · simpa using h5
  · simpa using h6
  · simpa [add_comm, add_left_comm, add_assoc] using h9

omit [Fintype K] in
/-- An isometry of an anisotropic Hermitian form has no element of order `p`. -/
theorem aniso_pow_p (σ : K ≃+* K) (HZ : Matrix (Fin k) (Fin k) K)
    (haniso : ∀ z : Fin k → K, z ≠ 0 → (fun a => σ (z a)) ⬝ᵥ HZ *ᵥ z ≠ 0) (x : GL (Fin k) K)
    (hx : cT σ (x : Matrix (Fin k) (Fin k) K) * HZ * x = HZ) (hxp : x ^ p = 1) : x = 1 := by
  classical
  by_contra hne
  have hk : Nonempty (Fin k) := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    exact hne (Units.ext (Subsingleton.elim _ _))
  set N : Matrix (Fin k) (Fin k) K := (x : Matrix (Fin k) (Fin k) K) - 1 with hN
  have hNp : N ^ p = 0 := by
    rw [hN, sub_pow_char_of_commute p (Commute.one_right _), one_pow, ← Units.val_pow_eq_pow_val,
      hxp, Units.val_one, sub_self]
  have hN0 : N ≠ 0 := by
    intro h0
    apply hne
    ext1
    rw [Units.val_one, ← sub_eq_zero]
    exact h0
  -- the least `l` with `N^l = 0`
  have hex : ∃ l, N ^ l = 0 := ⟨p, hNp⟩
  set l := Nat.find hex with hl
  have hNl : N ^ l = 0 := Nat.find_spec hex
  have hl2 : 2 ≤ l := by
    by_contra h
    push Not at h
    interval_cases hh : l
    · rw [pow_zero] at hNl
      exact one_ne_zero hNl
    · rw [pow_one] at hNl
      exact hN0 hNl
  have hNl1 : N ^ (l - 1) ≠ 0 := Nat.find_min hex (by omega)
  obtain ⟨v, hv⟩ : ∃ v, N ^ (l - 1) *ᵥ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hNl1 (Matrix.ext fun r s => by
      have := congrFun (h (Pi.single s 1)) r
      simpa [Matrix.mulVec_single_one] using this)
  set w := N ^ (l - 1) *ᵥ v with hw
  set u := N ^ (l - 2) *ᵥ v with hu
  have hwu : w = N *ᵥ u := by
    rw [hw, hu, Matrix.mulVec_mulVec, ← pow_succ']
    congr 2
    omega
  have hNw : N *ᵥ w = 0 := by
    rw [hw, Matrix.mulVec_mulVec, ← pow_succ', show l - 1 + 1 = l by omega, hNl,
      Matrix.zero_mulVec]
  have hxw : (x : Matrix (Fin k) (Fin k) K) *ᵥ w = w := by
    have : (x : Matrix (Fin k) (Fin k) K) = N + 1 := by rw [hN, sub_add_cancel]
    rw [this, Matrix.add_mulVec, hNw, Matrix.one_mulVec, zero_add]
  -- `w` is isotropic
  have hiso : ∀ a b : Fin k → K, (fun r => σ (((x : Matrix (Fin k) (Fin k) K) *ᵥ a) r)) ⬝ᵥ
      HZ *ᵥ ((x : Matrix (Fin k) (Fin k) K) *ᵥ b) = (fun r => σ (a r)) ⬝ᵥ HZ *ᵥ b := by
    intro a b
    have e := cT_mulVec_left (n := k) σ (x : Matrix (Fin k) (Fin k) K) a
      (HZ *ᵥ ((x : Matrix (Fin k) (Fin k) K) *ᵥ b))
    rw [e, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hx]
  have hww : (fun r => σ (w r)) ⬝ᵥ HZ *ᵥ w = 0 := by
    have hux : w = (x : Matrix (Fin k) (Fin k) K) *ᵥ u - u := by
      rw [hwu, hN, Matrix.sub_mulVec, Matrix.one_mulVec]
    have e1 : (fun r => σ (w r)) = (fun r => σ (((x : Matrix (Fin k) (Fin k) K) *ᵥ u) r)) -
        fun r => σ (u r) := by
      funext r
      rw [hux]
      simp
    have e2 : (fun r => σ (((x : Matrix (Fin k) (Fin k) K) *ᵥ u) r)) ⬝ᵥ HZ *ᵥ w =
        (fun r => σ (u r)) ⬝ᵥ HZ *ᵥ w := by
      conv_lhs => rw [← hxw]
      exact hiso u w
    rw [e1, sub_dotProduct, e2, sub_self]
  exact haniso w (by rw [hw]; exact hv) hww

end Helpers

/-- **Step of `family:odd-whole-hom`: the parabolic index is prime to `p`** (`family:odd-whole-hom`). In the coordinates `E ⊕ Z ⊕ E^∨` with Gram matrix `stdJ HZ`, `H_Z` anisotropic (so
`E` is a maximal totally isotropic subspace), the parabolic `P₀ = ⟨ℓ(A), u(X, B)⟩` has index
prime to `p` in `SU(σ, stdJ HZ)`.

Argument: the radical (a `p`-group) fixes exactly one point, `E`, of the orbit of `E` (an
`m`-dimensional subspace stable under the radical and containing a vector outside `E` contains
`E`), so the orbit has size `≡ 1 (mod p)`; the stabilizer of `E` maps to the isometry group of the
anisotropic form `H_Z` on `E^⊥/E`, which has no element of order `p`, with kernel in `P₀`.

Proved (elementary, no citation): `radSub_isPGroup`, `eq_Esub_of_stable`, `stab_blocks`,
`aniso_pow_p`. -/
theorem unitary_parabolic_index (hp : p ≠ 2) {m k : ℕ} (σ : K ≃+* K)
    (hσ : ∀ x, σ (σ x) = x) (hσ1 : σ ≠ RingEquiv.refl K) (HZ : Matrix (Fin k) (Fin k) K)
    (hHZ : cT σ HZ = HZ) (hdet : IsUnit HZ.det)
    (haniso : ∀ z : Fin k → K, z ≠ 0 → (fun a => σ (z a)) ⬝ᵥ HZ *ᵥ z ≠ 0) :
    ((parab m k σ HZ).relIndex (suI σ (stdJ HZ))).Coprime p := by
  classical
  have hpp : p.Prime := Fact.out
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K p] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 h')
  have hHi : cT σ HZ⁻¹ = HZ⁻¹ := cT_inv_of_cT σ hHZ hdet
  have hHH' : HZ⁻¹ * HZ = 1 := Matrix.nonsing_inv_mul _ hdet
  set Γ := suI σ (stdJ (m := m) HZ) with hΓ
  let _ : MulAction (GL (Idx m k) K) (Submodule K (Idx m k → K)) := subAct
  let _ : MulAction Γ (Submodule K (Idx m k → K)) := MulAction.compHom _ Γ.subtype
  have hsmulG : ∀ (g : GL (Idx m k) K) (W : Submodule K (Idx m k → K)),
      g • W = W.map (Matrix.toLin' (g : Matrix (Idx m k) (Idx m k) K)) := fun _ _ => rfl
  have hsmul : ∀ (g : Γ) (W : Submodule K (Idx m k → K)),
      g • W = W.map (Matrix.toLin' ((g : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K)) :=
    fun _ _ => rfl
  have hinj : ∀ g : GL (Idx m k) K,
      Function.Injective (Matrix.toLin' (g : Matrix (Idx m k) (Idx m k) K)) := by
    intro g x y hxy
    have := congrArg (Matrix.toLin' ((g⁻¹ : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K)) hxy
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Units.val_mul] using this
  -- the radical fixes `E` pointwise
  have hfixE : ∀ g ∈ radSub m σ hσ HZ hHZ hdet, g • Esub K m k = Esub K m k := by
    rintro g ⟨X, C, -, hg⟩
    have hv : ∀ x, (g : Matrix (Idx m k) (Idx m k) K) *ᵥ eVec (k := k) x = eVec x := by
      intro x
      rw [hg, radCMat, blk3_mulVec]
      ext z
      rcases z with (z | z) | z <;> simp [eVec, ← Pi.zero_def]
    rw [hsmulG]
    ext v
    constructor
    · rintro ⟨u, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (hv x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨eLin x, ⟨x, rfl⟩, hv x⟩
  -- the Levi maps `E` onto itself
  have hlevE : ∀ g ∈ leviSub m k σ, g • Esub K m k = Esub K m k := by
    rintro _ ⟨A, -, rfl⟩
    have hv : ∀ x, ((leviHom σ A : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K) *ᵥ
        eVec (k := k) x = eVec ((A : Matrix (Fin m) (Fin m) K) *ᵥ x) := by
      intro x
      rw [leviHom_val, leviMat, blk3_mulVec]
      ext z
      rcases z with (z | z) | z <;> simp [eVec, ← Pi.zero_def]
    rw [hsmulG]
    ext v
    constructor
    · rintro ⟨u, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, (hv x).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨eLin (((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ x), ⟨_, rfl⟩, ?_⟩
      show _ *ᵥ eVec _ = eVec x
      rw [hv, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]
  have hparabE : parab m k σ HZ ≤ MulAction.stabilizer (GL (Idx m k) K) (Esub K m k) := by
    refine (Subgroup.closure_le _).2 (Set.union_subset (fun g hg => hlevE g hg) fun g hg =>
      hfixE g (radSet_subset_radSub σ hσ HZ hHZ hdet h2 hg))
  set St := MulAction.stabilizer Γ (Esub K m k) with hStdef
  -- Part 1: the orbit of `E` has size `≡ 1 (mod p)`
  have hSt : St.index.Coprime p := by
    let R : Subgroup Γ := (radSub m σ hσ HZ hHZ hdet).subgroupOf Γ
    have hR : IsPGroup p R := by
      intro r
      refine ⟨1, ?_⟩
      rw [pow_one]
      apply Subtype.ext
      apply Subtype.ext
      have := radSub_pow_p hp σ hσ HZ hHZ hdet (Subgroup.mem_subgroupOf.1 r.2)
      simpa using this
    have : Finite (Submodule K (Idx m k → K)) :=
      Finite.of_injective (fun W : Submodule K (Idx m k → K) => (W : Set (Idx m k → K)))
        SetLike.coe_injective
    have hmod := hR.card_modEq_card_fixedPoints (MulAction.orbit Γ (Esub K m k))
    have hfix : Nat.card (MulAction.fixedPoints R (MulAction.orbit Γ (Esub K m k))) = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨⟨Esub K m k, MulAction.mem_orbit_self _⟩, fun r => ?_⟩, ?_⟩
      · apply Subtype.ext
        exact hfixE _ (Subgroup.mem_subgroupOf.1 r.2)
      · rintro ⟨⟨W, ⟨g, rfl⟩⟩, hWfix⟩
        apply Subtype.ext
        apply Subtype.ext
        have hdim : Module.finrank K ↥(g • Esub K m k) = m := by
          rw [hsmul, ← (Submodule.equivMapOfInjective _ (hinj _) _).finrank_eq, finrank_Esub]
        have hstab : ∀ x : GL (Idx m k) K, (hx : x ∈ Γ) →
            x ∈ radSub m σ hσ HZ hHZ hdet → ∀ w ∈ g • Esub K m k,
              (x : Matrix (Idx m k) (Idx m k) K) *ᵥ w ∈ g • Esub K m k := by
          intro x hxΓ hxR w hw
          have := congrArg Subtype.val (hWfix ⟨⟨x, hxΓ⟩, Subgroup.mem_subgroupOf.2 hxR⟩)
          change (⟨x, hxΓ⟩ : Γ) • (g • Esub K m k) = g • Esub K m k at this
          rw [← this, hsmul]
          exact ⟨w, hw, rfl⟩
        refine eq_Esub_of_stable σ hσ hσ1 h2 HZ _ hdim (fun B hB w hw => ?_) (fun X w hw => ?_)
        · have hc : (centerGL B : GL (Idx m k) K) ∈ radSet σ HZ :=
            centerSet_subset_radSet σ HZ ⟨B, hB, rfl⟩
          exact hstab _ (radSet_subset_suI σ hσ HZ hHZ hdet h2 hc)
            (radSet_subset_radSub σ hσ HZ hHZ hdet h2 hc) w hw
        · have hc : radGL σ h2 HZ X 0 ∈ radSet σ HZ := radXSet_subset_radSet σ HZ ⟨X, rfl⟩
          exact hstab _ (radSet_subset_suI σ hσ HZ hHZ hdet h2 hc)
            (radSet_subset_radSub σ hσ HZ hHZ hdet h2 hc) w hw
    rw [hfix] at hmod
    have hidx : St.index = Nat.card (MulAction.orbit Γ (Esub K m k)) := by
      rw [hStdef, MulAction.index_stabilizer, Nat.card_coe_set_eq]
    rw [hidx]
    refine (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hpp).2 fun hdvd => ?_))
    have h1 := (Nat.modEq_zero_iff_dvd.2 hdvd).symm.trans hmod
    rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hpp.one_lt] at h1
    exact zero_ne_one h1
  -- Part 2: `P₀` has index prime to `p` in the stabilizer of `E`
  have hP₀St : (parab m k σ HZ).subgroupOf Γ ≤ St := fun g hg =>
    hparabE (Subgroup.mem_subgroupOf.1 hg)
  have hrel : (((parab m k σ HZ).subgroupOf Γ).relIndex St).Coprime p := by
    let M : St → Matrix (Idx m k) (Idx m k) K := fun g =>
      (((g : Γ) : GL (Idx m k) K) : Matrix (Idx m k) (Idx m k) K)
    -- an element of the stabilizer maps `E` into `E`
    have hcol : ∀ g : St, (∀ a j, M g (.inl (.inr a)) (.inl (.inl j)) = 0) ∧
        ∀ i j, M g (.inr i) (.inl (.inl j)) = 0 := by
      intro g
      have hg : (g : Γ) • Esub K m k = Esub K m k := MulAction.mem_stabilizer_iff.1 g.2
      have hmem : ∀ j, M g *ᵥ eVec (k := k) (Pi.single j (1 : K)) ∈ Esub K m k := fun j => by
        rw [← hg, hsmul]
        exact ⟨_, eVec_mem _, rfl⟩
      have hcolv : ∀ j y, (M g *ᵥ eVec (k := k) (Pi.single j (1 : K))) y =
          M g y (.inl (.inl j)) := by
        intro j y
        simp [mulVec, dotProduct, eVec, Pi.single_apply]
      refine ⟨fun a j => ?_, fun i j => ?_⟩
      · rw [← hcolv]
        exact (mem_Esub.1 (hmem j)).1 a
      · rw [← hcolv]
        exact (mem_Esub.1 (hmem j)).2 i
    let bA : St → Matrix (Fin m) (Fin m) K := fun g x y => M g (.inl (.inl x)) (.inl (.inl y))
    let bb : St → Matrix (Fin m) (Fin k) K := fun g x y => M g (.inl (.inl x)) (.inl (.inr y))
    let bc : St → Matrix (Fin m) (Fin m) K := fun g x y => M g (.inl (.inl x)) (.inr y)
    let be : St → Matrix (Fin k) (Fin k) K := fun g x y => M g (.inl (.inr x)) (.inl (.inr y))
    let bf : St → Matrix (Fin k) (Fin m) K := fun g x y => M g (.inl (.inr x)) (.inr y)
    let bh : St → Matrix (Fin m) (Fin k) K := fun g x y => M g (.inr x) (.inl (.inr y))
    let bi : St → Matrix (Fin m) (Fin m) K := fun g x y => M g (.inr x) (.inr y)
    have hform0 : ∀ g, M g = blk3 (bA g) (bb g) (bc g) 0 (be g) (bf g) 0 (bh g) (bi g) := by
      intro g
      refine (blk3_eta (M g)).trans (blk3_ext rfl rfl rfl ?_ rfl rfl ?_ rfl rfl)
      · funext x y
        exact (hcol g).1 x y
      · funext x y
        exact (hcol g).2 x y
    have hblk : ∀ g, bh g = 0 ∧ cT σ (bA g) * bi g = 1 ∧ cT σ (be g) * HZ * be g = HZ ∧
        cT σ (be g) * HZ * bf g + cT σ (bb g) * bi g = 0 ∧
        cT σ (bi g) * bc g + cT σ (bf g) * HZ * bf g + cT σ (bc g) * bi g = 0 := fun g =>
      stab_blocks σ HZ (by rw [← hform0 g]; exact ((g : Γ).2).1)
    have hform : ∀ g, M g = blk3 (bA g) (bb g) (bc g) 0 (be g) (bf g) 0 0 (bi g) := fun g => by
      rw [hform0 g, (hblk g).1]
    have he_mul : ∀ g g' : St, be (g * g') = be g * be g' := by
      intro g g'
      have h : M (g * g') = M g * M g' := rfl
      rw [hform, hform g, hform g', blk3_mul] at h
      have := (blk3_inj h).2.2.2.2.1
      simpa using this
    have he_one : be 1 = 1 := by
      ext x y
      simp [be, M, Matrix.one_apply]
    let ζ : St →* GL (Fin k) K :=
      { toFun := fun g => ⟨be g, be g⁻¹, by rw [← he_mul, mul_inv_cancel, he_one],
          by rw [← he_mul, inv_mul_cancel, he_one]⟩
        map_one' := Units.ext he_one
        map_mul' := fun g g' => Units.ext (he_mul g g') }
    -- the image has no element of order `p`
    have hrange : ¬ p ∣ Nat.card ζ.range := by
      intro hdvd
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hdvd
      obtain ⟨g, hg⟩ := y.2
      have hyp : (y : GL (Fin k) K) ^ p = 1 := by
        have := pow_orderOf_eq_one y
        rw [hy] at this
        exact congrArg Subtype.val this
      have h1 := aniso_pow_p σ HZ haniso (y : GL (Fin k) K)
        (by rw [← hg]; exact (hblk g).2.2.1) hyp
      have : y = 1 := Subtype.ext h1
      rw [this, orderOf_one] at hy
      exact hpp.one_lt.ne hy
    -- the kernel lies in `P₀`
    have hker : ζ.ker ≤ ((parab m k σ HZ).subgroupOf Γ).subgroupOf St := by
      intro g hg
      have he1 : be g = 1 := congrArg Units.val hg
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
      obtain ⟨-, hAi, -, hf, hc⟩ := hblk g
      rw [he1, cT_one, Matrix.one_mul] at hf
      set A := bA g
      set b := bb g
      set c := bc g
      set f := bf g
      set i := bi g
      have hiA : cT σ i * A = 1 := by
        have := congrArg (cT σ) hAi
        rwa [cT_mul, cT_cT hσ, cT_one] at this
      have hAi' : A * cT σ i = 1 := mul_eq_one_comm.1 hiA
      let A' : GL (Fin m) K := ⟨A, cT σ i, hAi', hiA⟩
      obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin m) (Fin k) K, X = cT σ i * b := ⟨_, rfl⟩
      obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin m) (Fin m) K, C = cT σ i * c := ⟨_, rfl⟩
      obtain ⟨B, hBdef⟩ : ∃ B : Matrix (Fin m) (Fin m) K,
          B = C + (2 : K)⁻¹ • (X * HZ⁻¹ * cT σ X) := ⟨_, rfl⟩
      have hσ2 : σ (2 : K)⁻¹ = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
      have hcTX : cT σ X = cT σ b * i := by rw [hX, cT_mul, cT_cT hσ]
      have hfX : f = -(HZ⁻¹ * cT σ X) := by
        have : HZ * f = -(cT σ b * i) := eq_neg_of_add_eq_zero_left hf
        calc f = HZ⁻¹ * (HZ * f) := by rw [← Matrix.mul_assoc, hHH', Matrix.one_mul]
          _ = -(HZ⁻¹ * cT σ X) := by rw [this, hcTX, Matrix.mul_neg]
      have hY : cT σ (X * HZ⁻¹ * cT σ X) = X * HZ⁻¹ * cT σ X := by
        rw [cT_mul, cT_mul, cT_cT hσ, hHi, Matrix.mul_assoc]
      have hcTf : cT σ f = -(X * HZ⁻¹) := by rw [hfX, cT_neg, cT_mul, cT_cT hσ, hHi]
      have hfHf : cT σ f * HZ * f = X * HZ⁻¹ * cT σ X := by
        rw [hcTf, hfX]
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        rw [Matrix.mul_assoc X HZ⁻¹ HZ, hHH', Matrix.mul_one, Matrix.mul_assoc]
      have hB : cT σ B = -B := by
        rw [hBdef, cT_add, cT_smul, hσ2, hY, hC, cT_mul, cT_cT hσ]
        rw [hfHf] at hc
        have hh : (2 : K)⁻¹ • (X * HZ⁻¹ * cT σ X) + (2 : K)⁻¹ • (X * HZ⁻¹ * cT σ X) =
            X * HZ⁻¹ * cT σ X := by
          rw [← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
        rw [← sub_eq_zero, sub_neg_eq_add]
        calc cT σ c * i + (2 : K)⁻¹ • (X * HZ⁻¹ * cT σ X) +
              (cT σ i * c + (2 : K)⁻¹ • (X * HZ⁻¹ * cT σ X))
            = cT σ i * c + ((2 : K)⁻¹ • (X * HZ⁻¹ * cT σ X) +
                (2 : K)⁻¹ • (X * HZ⁻¹ * cT σ X)) + cT σ c * i := by abel
          _ = 0 := by rw [hh, hc]
      have hdetA : σ A.det = A.det := by
        have h1 : (M g).det = 1 := ((g : Γ).2).2
        rw [hform g, he1, det_blk3_upper, det_one, mul_one] at h1
        have h3 := congrArg Matrix.det hAi
        rw [det_mul, det_cT, det_one] at h3
        have hi0 : i.det ≠ 0 := right_ne_zero_of_mul_eq_one h1
        exact mul_right_cancel₀ hi0 (h3.trans h1.symm)
      have hA'mem : A' ∈ detK0 m σ := hdetA
      have hdec : ((g : Γ) : GL (Idx m k) K) = leviHom σ A' * radGL σ h2 HZ X B := by
        ext1
        rw [Units.val_mul, leviHom_val]
        show M g = leviMat σ A' * radMat σ HZ X B
        rw [hform g, he1]
        show blk3 A b c 0 1 f 0 0 i = leviMat σ A' * radMat σ HZ X B
        rw [leviMat, radMat, blk3_mul]
        have hAinv : ((A'⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = cT σ i := rfl
        rw [hAinv, cT_cT hσ]
        have hBC : B - (2 : K)⁻¹ • (X * HZ⁻¹ * cT σ X) = C := by rw [hBdef, add_sub_cancel_right]
        rw [hBC]
        refine blk3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · simp [A']
        · simp only [A', hX, ← Matrix.mul_assoc, hAi', Matrix.one_mul]
          simp
        · simp only [A', hC, ← Matrix.mul_assoc, hAi', Matrix.one_mul]
          simp
        · simp
        · simp
        · rw [hfX]; simp
        · simp
        · simp
        · simp
      rw [hdec]
      exact (parab m k σ HZ).mul_mem (leviSub_le_parab σ HZ ⟨A', hA'mem, rfl⟩)
        (radSet_subset_parab σ HZ ⟨X, B, hB, rfl⟩)
    have hdvd : ((parab m k σ HZ).subgroupOf Γ).relIndex St ∣ Nat.card ζ.range := by
      rw [← Subgroup.index_ker]
      exact Subgroup.index_dvd_of_le hker
    exact Nat.Coprime.coprime_dvd_left hdvd
      (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hpp).2 hrange))
  rw [Subgroup.relIndex, ← Subgroup.relIndex_mul_index hP₀St]
  exact Nat.Coprime.mul_left hrel hSt

end GroupIso.Classical.P6Unit
