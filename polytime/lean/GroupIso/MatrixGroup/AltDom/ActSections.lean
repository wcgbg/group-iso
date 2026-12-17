import GroupIso.MatrixGroup.AltDom.ActSpec

/-!
# `thm:alternating-dominant-actions`, item 2: the section bound of the assembled image

`thm:alternating-dominant-actions`. The assembled image `R(H)` maps to the permutations of the coordinates of
`⊕ A_s` by the letter part `perm(π) ⊗ 1` (at most `Σ a_s m_s ≤ 4d/3` points, so nonalternating simple
sections of order less than `3^{4d/3}`, [GMP17, Prop 6.1] through `perm_simpleSection_lt`); the
kernel fixes all axes, so it consists of block-diagonal matrices `1 ⊗ μ_s` and embeds in the product
of the multiplicity images, of order at most `p^{5d}`. The extension observation
(`thm_alternating_dominant_actions_sections`) gives the bound `p^{C_* d}` for `C_* ≥ 5`.
-/

namespace GroupIso.W4AltDom

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Local
open GroupIso.MatrixGroup.W3AltDom
open Matrix

/-! ### Groups of permutation matrices -/

/-- **A group of permutation matrices** of size `n` satisfies the section bound `T ≥ 3^n`: it
acts faithfully on the unit vectors, and nonalternating simple sections of `Sym(n)` have order
less than `3^n` (`perm_simpleSection_lt`). -/
theorem sectionBound_permMatrices {K : Type*} [Field K] {n : ℕ}
    (Γ : Subgroup (Matrix (Fin n) (Fin n) K)ˣ)
    (hΓ : ∀ g ∈ Γ, ∀ i, ∃ j, ((g : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i 1 = Pi.single j 1)
    {T : ℕ} (hT : 3 ^ n ≤ T) : SectionBound Γ T := by
  classical
  choose f hf using fun (g : Γ) i => hΓ g g.2 i
  have hsingle : ∀ i j : Fin n, (Pi.single i (1 : K) : Fin n → K) = Pi.single j 1 → i = j := by
    intro i j h
    by_contra hij
    have := congrFun h i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
    exact one_ne_zero this
  have hunique : ∀ (g : Γ) i j, ((g : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i 1 =
      Pi.single j 1 → f g i = j := fun g i j h => hsingle _ _ ((hf g i).symm.trans h)
  have hinj : ∀ g : Γ, Function.Injective (f g) := by
    intro g i i' h
    apply hsingle
    have e : ((g : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i 1 =
        ((g : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i' 1 := by rw [hf, hf, h]
    have := congrArg (fun v => (((g⁻¹ : Γ) : (Matrix (Fin n) (Fin n) K)ˣ) :
      Matrix (Fin n) (Fin n) K) *ᵥ v) e
    simp only [Matrix.mulVec_mulVec] at this
    rwa [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, Units.val_one,
      Matrix.one_mulVec, Matrix.one_mulVec] at this
  let θ : Γ →* Equiv.Perm (Fin n) :=
    { toFun := fun g => Equiv.ofBijective (f g) (Finite.injective_iff_bijective.1 (hinj g))
      map_one' := by
        ext i
        simp only [Equiv.ofBijective_apply, Equiv.Perm.coe_one, id_eq]
        exact congrArg Fin.val (hunique 1 i i (by
          rw [Subgroup.coe_one, Units.val_one, Matrix.one_mulVec]))
      map_mul' := fun g g' => by
        ext i
        simp only [Equiv.ofBijective_apply, Equiv.Perm.coe_mul, Function.comp_apply]
        refine congrArg Fin.val (hunique (g * g') i _ ?_)
        rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hf, hf] }
  have hθ : Function.Injective θ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    apply Subtype.ext
    apply Units.ext
    ext a b
    have h1 : f g b = b := by
      have := congrArg (fun σ : Equiv.Perm (Fin n) => σ b) hg
      simpa [θ] using this
    have := congrFun (hf g b) a
    rw [h1, Matrix.mulVec_single_one] at this
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
  exact sectionBound_mono (((sectionBound_perm n).subgroup θ.range).congr
    (MonoidHom.ofInjective hθ).symm) hT

/-! ### Unit tensors -/

/-- The unit tensor `e_l ⊗ f_k`. -/
def tsingle {p a m : ℕ} (l : Fin a) (k : Fin m) : Tens p a m :=
  fun l' k' => if l' = l ∧ k' = k then 1 else 0

theorem permTens_tsingle {p a m : ℕ} (π : Equiv.Perm (Fin a)) (l : Fin a) (k : Fin m) :
    permTens π (1 : Matrix (Fin m) (Fin m) (ZMod p)) (tsingle l k) = tsingle (π l) k := by
  funext l' k'
  simp only [permTens, Matrix.one_mulVec, tsingle]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1]; simp, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; simp, h2⟩

theorem permTens_one_tsingle_apply {p a m : ℕ} (μ : Matrix (Fin m) (Fin m) (ZMod p))
    (l : Fin a) (k k' : Fin m) : permTens 1 μ (tsingle l k') l k = μ k k' := by
  simp only [permTens, Matrix.mulVec, dotProduct, tsingle]
  simp only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply, true_and]
  rw [Finset.sum_eq_single k']
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- The value of an embedded tensor at an index of its copy. -/
theorem altEmbed_apply {p : ℕ} (alt : List (Option AltBlockOut)) {s a m : ℕ} (Y : Tens p a m) (l : Fin a) (k : Fin m)
    (hi : offA alt s + (k + m * l) < altTotal alt) :
    altEmbed alt s Y ⟨offA alt s + (k + m * l), hi⟩ = Y l k := by
  have hq : (k : ℕ) + m * l < a * m := by
    have := l.2; have := k.2
    calc (k : ℕ) + m * l < m + m * l := by omega
      _ = m * (l + 1) := by ring
      _ ≤ m * a := Nat.mul_le_mul_left _ (by omega)
      _ = a * m := by ring
  have hc : altOffset alt s ≤ offA alt s + (k + m * l) ∧
      offA alt s + (k + m * l) < altOffset alt s + a * m := by rw [← offA_eq]; omega
  simp only [altEmbed, hc, and_self, ↓reduceDIte, flattenT]
  have hm0 : 0 < m := by have := k.2; omega
  congr 1 <;> apply Fin.ext <;>
    simp [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, offA_eq, Nat.add_mul_div_left _ _ hm0,
      Nat.div_eq_of_lt k.2, Nat.mod_eq_of_lt k.2]

/-- **An embedded unit tensor is a unit vector.** -/
theorem altEmbed_tsingle {p : ℕ} (alt : List (Option AltBlockOut)) {s a m : ℕ}
    {rest : FMat × List FMat × List (List ℕ) × List FMat}
    (hb : alt.getD s none = some (a, m, rest)) (l : Fin a) (k : Fin m) :
    ∃ hi : offA alt s + (k + m * l) < altTotal alt,
      altEmbed alt s (tsingle (p := p) l k) = Pi.single ⟨offA alt s + (k + m * l), hi⟩ 1 := by
  classical
  have hO := off_add_le_total alt hb
  simp only at hO
  rw [← offA_eq] at hO
  have hq : (k : ℕ) + m * l < a * m := by
    have := l.2; have := k.2
    calc (k : ℕ) + m * l < m + m * l := by omega
      _ = m * (l + 1) := by ring
      _ ≤ m * a := Nat.mul_le_mul_left _ (by omega)
      _ = a * m := by ring
  refine ⟨by omega, ?_⟩
  funext j
  by_cases hj : altOffset alt s ≤ (j : ℕ) ∧ (j : ℕ) < altOffset alt s + a * m
  · have hm0 : 0 < m := by have := k.2; omega
    obtain ⟨q, hqlt, hjq⟩ : ∃ q, q < a * m ∧ (j : ℕ) = offA alt s + q :=
      ⟨(j : ℕ) - offA alt s, by rw [offA_eq]; omega, by rw [offA_eq]; omega⟩
    have hql : q / m < a := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hqlt)
    have hqk : q % m < m := Nat.mod_lt _ hm0
    have hjeq : j = ⟨offA alt s + ((⟨q % m, hqk⟩ : Fin m) + m * (⟨q / m, hql⟩ : Fin a)), by
        have := Nat.mod_add_div q m; simp only; omega⟩ := by
      apply Fin.ext; simp only; have := Nat.mod_add_div q m; omega
    rw [hjeq, altEmbed_apply alt]
    simp only [tsingle]
    by_cases hlk : (⟨q / m, hql⟩ : Fin a) = l ∧ (⟨q % m, hqk⟩ : Fin m) = k
    · simp only [hlk, and_self, ↓reduceIte]
      have h1 := congrArg Fin.val hlk.1
      have h2 := congrArg Fin.val hlk.2
      simp only at h1 h2
      have hidx : (⟨offA alt s + ((⟨q % m, hqk⟩ : Fin m) + m * (⟨q / m, hql⟩ : Fin a)), by
          have := Nat.mod_add_div q m; simp only; omega⟩ : Fin (altTotal alt)) =
          ⟨offA alt s + (k + m * l), by omega⟩ := Fin.ext (by simp only [h1, h2])
      rw [hidx, Pi.single_eq_same]
    · simp only [hlk, ↓reduceIte]
      rw [Pi.single_eq_of_ne]
      intro h
      apply hlk
      have h' := congrArg Fin.val h
      simp only at h'
      have hdm := Nat.mod_add_div q m
      have h1 : q = k + m * l := by omega
      constructor <;> apply Fin.ext <;> simp only [h1]
      · rw [Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt k.2, zero_add]
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
  · simp only [altEmbed, hj, ↓reduceDIte]
    rw [Pi.single_eq_of_ne]
    rintro rfl
    apply hj
    simp only
    rw [← offA_eq]
    omega

section Sections

variable {ba : LargeCompInst × ℕ → LC.BlockOut} {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
  {rz : AltRealInst → AltRealOut} {J : AltDomInst}

set_option hygiene false in
local notation "𝔭" => J.base.base.p
set_option hygiene false in
local notation "𝔡" => J.base.base.d
set_option hygiene false in
local notation "𝓗" => J.base.base.H
set_option hygiene false in
local notation "𝔬" => J.base.flag
set_option hygiene false in
local notation "𝔱" => FlagOut.t J.base.flag

variable [Fact (𝔭).Prime]
  {piF : ∀ r, BG ba tr J r →* Equiv.Perm (Fin (rz (realInst ba tr J r)).1)}
  {muF : ∀ r, BG ba tr J r →* Matrix (Fin (rz (realInst ba tr J r)).2.1)
    (Fin (rz (realInst ba tr J r)).2.1) (ZMod 𝔭)}

/-- **The section bound of the assembled image** (`thm:alternating-dominant-actions`): for `C_* ≥ 5`, every
nonalternating simple section of `R(H)` has order at most `p^{C_* d}`. The letter part of `R`
permutes the `Σ_s a_s m_s ≤ 4d/3` coordinates of `⊕ A_s`, so its image has nonalternating simple
sections of order less than `3^{4d/3} ≤ p^{3d}` ([GMP17, Prop 6.1], `perm_simpleSection_lt`); its
kernel consists of the block-diagonal matrices `1 ⊗ μ_r(c)` and embeds in the product of the
multiplicity images, of order at most `Π_s p^{5 d_s} ≤ p^{5d}`; conclude by the extension observation
(`thm_alternating_dominant_actions_sections`).

Classification: elementary: the extension argument of `thm:alternating-dominant-actions` for the assembled
homomorphism `RHom`. -/
theorem RHom_sectionBound (hba : BASpec ba) (htr : TrSpec tr) {c₀ C_star : ℕ} (hc₀ : 69 ≤ c₀)
    (hC : 5 ≤ C_star) (hJ : J.Valid c₀ C_star) {bits : List Bool}
    (hbits : ∀ s < 𝔱, (bits.getD s false = true ↔ IsAltLocal 𝓗 𝔬 J.comp.1 s))
    (hfam : FamOK ba tr rz J piF muF) (hdim : 3 * altTotal (altList ba tr rz J bits) ≤ 4 * 𝔡) :
    SectionBound (RHom (piF := piF) (muF := muF) hba htr hc₀ hJ bits hbits).toHomUnits.range
      (𝔭 ^ (C_star * 𝔡)) := by
  classical
  have hp2 : 2 ≤ 𝔭 := (Fact.out : (𝔭).Prime).two_le
  -- the letter part `P` (trivial multiplicities) and the assembled `R`
  set R := RHom (piF := piF) (muF := muF) hba htr hc₀ hJ bits hbits with hRdef
  set P := RHom (piF := piF) (muF := fun r => (1 : BG ba tr J r →*
    Matrix (Fin (rz (realInst ba tr J r)).2.1) (Fin (rz (realInst ba tr J r)).2.1) (ZMod 𝔭)))
    hba htr hc₀ hJ bits hbits with hPdef
  -- the action on a copy
  have hRY : ∀ (h : 𝓗) {s : ℕ}, s < 𝔱 → bits.getD s false = true →
      ∀ Y : Tens 𝔭 (rz (realInst ba tr J (repOf tr J s))).1
        (rz (realInst ba tr J (repOf tr J s))).2.1,
      R h *ᵥ altEmbed (altList ba tr rz J bits) s Y =
        altEmbed (altList ba tr rz J bits) (τH hJ.1 h s)
          (permTens (piF (repOf tr J s) (cBG ba tr J (repOf tr J s) s (τH hJ.1 h s) h))
            (muF (repOf tr J s) (cBG ba tr J (repOf tr J s) s (τH hJ.1 h s) h)) Y) := by
    intro h s hs hbs Y
    obtain ⟨-, hbτ, hrep, -⟩ := alt_facts htr hc₀ hJ hbits h hs hbs
    exact Rmat_mulVec hJ.1 bits h hs hbs hbτ hrep rfl Y
  have hPY : ∀ (h : 𝓗) {s : ℕ}, s < 𝔱 → bits.getD s false = true →
      ∀ Y : Tens 𝔭 (rz (realInst ba tr J (repOf tr J s))).1
        (rz (realInst ba tr J (repOf tr J s))).2.1,
      P h *ᵥ altEmbed (altList ba tr rz J bits) s Y =
        altEmbed (altList ba tr rz J bits) (τH hJ.1 h s)
          (permTens (piF (repOf tr J s) (cBG ba tr J (repOf tr J s) s (τH hJ.1 h s) h)) 1 Y) := by
    intro h s hs hbs Y
    obtain ⟨-, hbτ, hrep, -⟩ := alt_facts htr hc₀ hJ hbits h hs hbs
    exact Rmat_mulVec hJ.1 bits h hs hbs hbτ hrep rfl Y
  have hlen := length_altList (ba := ba) (tr := tr) (rz := rz) (J := J) bits
  -- every coordinate of `⊕ A_s` lies in the copy of an alternating block
  have hcover : ∀ i : Fin (altTotal (altList ba tr rz J bits)), ∃ s, s < 𝔱 ∧
      bits.getD s false = true ∧ ∃ (l : Fin (rz (realInst ba tr J (repOf tr J s))).1)
        (k : Fin (rz (realInst ba tr J (repOf tr J s))).2.1),
        (i : ℕ) = offA (altList ba tr rz J bits) s +
          (k + (rz (realInst ba tr J (repOf tr J s))).2.1 * l) := by
    intro i
    have hi : (i : ℕ) < offA (altList ba tr rz J bits) 𝔱 := by
      rw [← hlen, ← altTotal_eq]; exact i.2
    obtain ⟨s, hs, hin⟩ := ownerA_cover _ hi
    have hin' := (inBlk_iff _ _ _).1 hin
    obtain ⟨b, hb⟩ := some_of_szA_pos _ (by omega : 0 < szA (altList ba tr rz J bits) s)
    obtain ⟨hbs, rfl⟩ := altList_some hs hb
    rw [szA_of_some _ hb] at hin'
    simp only [blockOutR] at hin'
    have hm0 : 0 < (rz (realInst ba tr J (repOf tr J s))).2.1 := by
      rcases Nat.eq_zero_or_pos (rz (realInst ba tr J (repOf tr J s))).2.1 with h0 | h0
      · rw [h0] at hin'; omega
      · exact h0
    have hq : (i : ℕ) - offA (altList ba tr rz J bits) s <
        (rz (realInst ba tr J (repOf tr J s))).1 * (rz (realInst ba tr J (repOf tr J s))).2.1 := by
      omega
    refine ⟨s, hs, hbs, ⟨((i : ℕ) - offA (altList ba tr rz J bits) s) /
        (rz (realInst ba tr J (repOf tr J s))).2.1, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq)⟩,
      ⟨((i : ℕ) - offA (altList ba tr rz J bits) s) % (rz (realInst ba tr J (repOf tr J s))).2.1,
        Nat.mod_lt _ hm0⟩, ?_⟩
    simp only
    have := Nat.mod_add_div ((i : ℕ) - offA (altList ba tr rz J bits) s)
      (rz (realInst ba tr J (repOf tr J s))).2.1
    omega
  -- `P(H)` consists of permutation matrices
  have hPperm : ∀ (h : 𝓗) (i : Fin (altTotal (altList ba tr rz J bits))),
      ∃ j, P h *ᵥ Pi.single i 1 = Pi.single j 1 := by
    intro h i
    obtain ⟨s, hs, hbs, l, k, hik⟩ := hcover i
    have hb := altList_getD (ba := ba) (tr := tr) (rz := rz) (J := J) bits hs
    rw [hbs, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hb
    obtain ⟨-, hbτ, hrep, -⟩ := alt_facts htr hc₀ hJ hbits h hs hbs
    have hb' := altList_getD (ba := ba) (tr := tr) (rz := rz) (J := J) bits (τH_lt hJ.1 h hs)
    rw [hbτ, ite_eq_left_of_eq_true _ _ (eq_true rfl), hrep] at hb'
    obtain ⟨hi, he⟩ := altEmbed_tsingle (p := 𝔭) _ hb l k
    have hie : i = ⟨_, hi⟩ := Fin.ext hik
    rw [hie, ← he, hPY h hs hbs, permTens_tsingle]
    obtain ⟨hj, he'⟩ := altEmbed_tsingle (p := 𝔭) _ hb'
      ((piF (repOf tr J s)) (cBG ba tr J (repOf tr J s) s (τH hJ.1 h s) h) l) k
    exact ⟨_, he'⟩
  -- the letters of an alternating block are nonempty
  have hapos : ∀ s, s < 𝔱 → bits.getD s false = true →
      0 < (rz (realInst ba tr J (repOf tr J s))).1 := by
    intro s hs hbs
    obtain ⟨hr, -, hro⟩ := repOf_spec J htr hJ.1 hs
    obtain ⟨sg, hsg, hsgU⟩ := hro.symm
    have haltr := isAltLocal_of_map hc₀ hJ hsg hs hr hsgU ((hbits s hs).1 hbs)
    obtain ⟨-, -, hDP, -⟩ := hfam _ hr haltr
    have hdr1 : 1 ≤ dr J (repOf tr J s) := by
      rw [show dr J (repOf tr J s) = FlagOut.dim 𝔭 𝔡 𝔬 (repOf tr J s) from
        basOK_card (basL_basOK hJ.1.2 hr)]
      have := Submodule.finrank_lt_finrank_of_lt (flag_U_le 𝓗 𝔬 hJ.1.2 _ hr).1
      unfold FlagOut.dim; omega
    by_contra h0
    obtain ⟨Y, -, hY⟩ := hDP.onto (Pi.single (⟨0, hdr1⟩ : Fin (dr J (repOf tr J s))) 1)
      Submodule.mem_top
    have hY0 : Y = 0 := funext fun l => absurd l.2 (by omega)
    rw [hY0, map_zero, sub_zero, Submodule.mem_bot] at hY
    have := congrFun hY ⟨0, hdr1⟩
    simp at this
  -- the joint image and its letter part
  set Φ := R.toHomUnits.prod P.toHomUnits with hΦ
  set q : Φ.range →* (Matrix (Fin (altTotal (altList ba tr rz J bits)))
      (Fin (altTotal (altList ba tr rz J bits))) (ZMod 𝔭))ˣ :=
    (MonoidHom.snd _ _).comp Φ.range.subtype with hq
  have hT2 : 3 ^ altTotal (altList ba tr rz J bits) ≤ 𝔭 ^ (C_star * 𝔡) :=
    three_pow_le hp2 (by have := Nat.mul_le_mul_right 𝔡 hC; omega)
  have hrange : SectionBound q.range (𝔭 ^ (C_star * 𝔡)) := by
    refine sectionBound_permMatrices q.range ?_ hT2
    rintro g ⟨⟨_, h, rfl⟩, rfl⟩ i
    exact hPperm h i
  -- the kernel consists of the block-diagonal matrices `1 ⊗ μ`
  have hker1 : ∀ h : 𝓗, P h = 1 → ∀ {s : ℕ} (hs : s < 𝔱) (hbs : bits.getD s false = true)
      (Y : Tens 𝔭 (rz (realInst ba tr J (repOf tr J s))).1
        (rz (realInst ba tr J (repOf tr J s))).2.1),
      R h *ᵥ altEmbed (altList ba tr rz J bits) s Y = altEmbed (altList ba tr rz J bits) s
        (permTens 1 (muF (repOf tr J s) (cBG ba tr J (repOf tr J s) s (τH hJ.1 h s) h)) Y) := by
    intro h hP1 s hs hbs Y
    rw [hRY h hs hbs Y]
    have e := hPY h hs hbs
      (permTens 1 (muF (repOf tr J s) (cBG ba tr J (repOf tr J s) s (τH hJ.1 h s) h)) Y)
    rw [hP1, Matrix.one_mulVec, permTens_mul, mul_one, one_mul] at e
    exact e.symm
  let blk : Matrix (Fin (altTotal (altList ba tr rz J bits)))
      (Fin (altTotal (altList ba tr rz J bits))) (ZMod 𝔭) → ∀ s : Fin 𝔱,
      Matrix (Fin (rz (realInst ba tr J (repOf tr J s))).2.1)
        (Fin (rz (realInst ba tr J (repOf tr J s))).2.1) (ZMod 𝔭) := fun M s k k' =>
    if hc : bits.getD s false = true ∧ offA (altList ba tr rz J bits) s + k <
        altTotal (altList ba tr rz J bits) ∧ offA (altList ba tr rz J bits) s + k' <
          altTotal (altList ba tr rz J bits) then M ⟨_, hc.2.1⟩ ⟨_, hc.2.2⟩ else 0
  have hblk : ∀ h : 𝓗, P h = 1 → ∀ s : Fin 𝔱, bits.getD s false = true →
      blk (R h) s = muF (repOf tr J s) (cBG ba tr J (repOf tr J s) s (τH hJ.1 h s) h) := by
    intro h hP1 s hbs
    have hb := altList_getD (ba := ba) (tr := tr) (rz := rz) (J := J) bits s.2
    rw [hbs, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hb
    ext k k'
    have ha := hapos s s.2 hbs
    obtain ⟨hi, -⟩ := altEmbed_tsingle (p := 𝔭) _ hb (⟨0, ha⟩ : Fin _) k
    obtain ⟨hi', he'⟩ := altEmbed_tsingle (p := 𝔭) _ hb (⟨0, ha⟩ : Fin _) k'
    have hk : offA (altList ba tr rz J bits) s + k < altTotal (altList ba tr rz J bits) := by
      simpa using hi
    have hk' : offA (altList ba tr rz J bits) s + k' < altTotal (altList ba tr rz J bits) := by
      simpa using hi'
    show (if hc : _ then _ else _) = _
    rw [dite_eq_left_of_eq_true (eq_true ⟨hbs, hk, hk'⟩)]
    have e1 : (⟨offA (altList ba tr rz J bits) s + k', hk'⟩ :
        Fin (altTotal (altList ba tr rz J bits))) = ⟨_, hi'⟩ := Fin.ext (by simp)
    have e2 : (⟨offA (altList ba tr rz J bits) s + k, hk⟩ :
        Fin (altTotal (altList ba tr rz J bits))) = ⟨_, hi⟩ := Fin.ext (by simp)
    rw [e1, e2]
    have hcol := congrFun (hker1 h hP1 s.2 hbs (tsingle (⟨0, ha⟩ : Fin _) k')) ⟨_, hi⟩
    rw [he', Matrix.mulVec_single_one, altEmbed_apply, permTens_one_tsingle_apply] at hcol
    exact hcol
  -- finiteness
  have : Finite (GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) := LCSel.finite_glin
  have : Finite 𝓗 := Subtype.finite
  have : Finite Φ.range := Finite.of_surjective _ Φ.rangeRestrict_surjective
  have : Finite q.ker := Subtype.finite
  -- the kernel embeds in the product of the multiplicity images
  let e : q.ker → ∀ s : Fin 𝔱, Matrix (Fin (rz (realInst ba tr J (repOf tr J s))).2.1)
      (Fin (rz (realInst ba tr J (repOf tr J s))).2.1) (ZMod 𝔭) :=
    fun x => blk x.1.1.1.val
  have hkerP : ∀ x : q.ker, ∃ h : 𝓗, Φ h = x.1.1 ∧ P h = 1 := by
    rintro ⟨⟨_, h, rfl⟩, hx⟩
    refine ⟨h, rfl, ?_⟩
    have := congrArg (fun u : (Matrix (Fin (altTotal (altList ba tr rz J bits)))
      (Fin (altTotal (altList ba tr rz J bits))) (ZMod 𝔭))ˣ => u.val) hx
    exact this
  have he_inj : Function.Injective e := by
    intro x x' hxx
    obtain ⟨h, hh, hP⟩ := hkerP x
    obtain ⟨h', hh', hP'⟩ := hkerP x'
    have hR : R h = R h' := by
      refine matrix_ext_altList fun s hs hbs Y => ?_
      rw [hker1 h hP hs hbs Y, hker1 h' hP' hs hbs Y]
      have e1 := hblk h hP ⟨s, hs⟩ hbs
      have e2 := hblk h' hP' ⟨s, hs⟩ hbs
      have e3 : blk (R h) ⟨s, hs⟩ = blk (R h') ⟨s, hs⟩ := by
        have := congrFun hxx ⟨s, hs⟩
        simp only [e, ← hh, ← hh'] at this
        exact this
      rw [← e1, ← e2, e3]
    apply Subtype.ext; apply Subtype.ext
    rw [← hh, ← hh']
    refine Prod.ext (Units.ext hR) (Units.ext ?_)
    show P h = P h'
    rw [hP, hP']
  have hfinμ : ∀ r, ((MonoidHom.mrange (muF r) : Submonoid (Matrix
      (Fin (rz (realInst ba tr J r)).2.1) (Fin (rz (realInst ba tr J r)).2.1) (ZMod 𝔭))) :
        Set (Matrix (Fin (rz (realInst ba tr J r)).2.1) (Fin (rz (realInst ba tr J r)).2.1)
          (ZMod 𝔭))).Finite := fun r => by
    rw [MonoidHom.coe_mrange]; exact Set.finite_range _
  let S : ∀ s : Fin 𝔱, Finset (Matrix (Fin (rz (realInst ba tr J (repOf tr J s))).2.1)
      (Fin (rz (realInst ba tr J (repOf tr J s))).2.1) (ZMod 𝔭)) := fun s =>
    if bits.getD s false = true then (hfinμ (repOf tr J s)).toFinset else {0}
  have he_mem : ∀ x, e x ∈ Fintype.piFinset S := by
    intro x
    obtain ⟨h, hh, hP⟩ := hkerP x
    rw [Fintype.mem_piFinset]
    intro s
    by_cases hbs : bits.getD s false = true
    · simp only [S, hbs, ↓reduceIte, Set.Finite.mem_toFinset]
      have : e x s = blk (R h) s := by simp only [e, ← hh]; rfl
      rw [this, hblk h hP s hbs]
      exact ⟨_, rfl⟩
    · simp only [S, hbs, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton]
      funext k k'
      simp only [e, blk, hbs]
      rfl
  have hcardS : ∀ s : Fin 𝔱, (S s).card ≤
      𝔭 ^ (if bits.getD s false = true then 5 * FlagOut.dim 𝔭 𝔡 𝔬 s else 0) := by
    intro s
    by_cases hbs : bits.getD s false = true
    · simp only [S, hbs, ↓reduceIte]
      obtain ⟨hr, -, hro⟩ := repOf_spec J htr hJ.1 s.2
      obtain ⟨sg, hsg, hsgU⟩ := hro.symm
      have haltr := isAltLocal_of_map hc₀ hJ hsg s.2 hr hsgU ((hbits s s.2).1 hbs)
      obtain ⟨-, -, -, hcard⟩ := hfam _ hr haltr
      have hd : dr J (repOf tr J s) = FlagOut.dim 𝔭 𝔡 𝔬 s := by
        rw [← dim_eq_of_map hJ.1.2 hsg s.2 hr hsgU]
        exact basOK_card (basL_basOK hJ.1.2 hr)
      rw [← hd, ← Nat.card_eq_card_finite_toFinset]
      exact hcard
    · simp only [S, hbs, Bool.false_eq_true, ↓reduceIte, Finset.card_singleton, pow_zero,
        le_refl]
  have hker : SectionBound q.ker (𝔭 ^ (C_star * 𝔡)) := by
    refine sectionBound_of_card_le ?_
    calc Nat.card q.ker ≤ Nat.card (Fintype.piFinset S) :=
          Nat.card_le_card_of_injective (fun x => ⟨e x, he_mem x⟩)
            (fun x x' h => he_inj (congrArg Subtype.val h))
      _ = ∏ s, (S s).card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_piFinset]
      _ ≤ ∏ s : Fin 𝔱, 𝔭 ^ (if bits.getD s false = true then 5 * FlagOut.dim 𝔭 𝔡 𝔬 s else 0) :=
          Finset.prod_le_prod fun s _ => hcardS s
      _ = 𝔭 ^ (∑ s : Fin 𝔱, if bits.getD s false = true then 5 * FlagOut.dim 𝔭 𝔡 𝔬 s else 0) :=
          Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 𝔭 ^ (5 * 𝔡) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          calc (∑ s : Fin 𝔱, if bits.getD s false = true then 5 * FlagOut.dim 𝔭 𝔡 𝔬 s else 0)
              ≤ ∑ s : Fin 𝔱, 5 * FlagOut.dim 𝔭 𝔡 𝔬 s :=
                Finset.sum_le_sum fun s _ => by split_ifs <;> simp
            _ = 5 * 𝔡 := by rw [← Finset.mul_sum, flag_dim_sum 𝓗 𝔬 hJ.1.2]
      _ ≤ 𝔭 ^ (C_star * 𝔡) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hC)
  have hΦ' : SectionBound Φ.range (𝔭 ^ (C_star * 𝔡)) :=
    thm_alternating_dominant_actions_sections q hker hrange
  have hRrange : R.toHomUnits.range = ((MonoidHom.fst _ _).comp Φ.range.subtype).range := by
    ext g
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨⟨Φ h, h, rfl⟩, rfl⟩
    · rintro ⟨⟨_, h, rfl⟩, rfl⟩
      exact ⟨h, rfl⟩
  rw [hRrange]
  exact hΦ'.range _

end Sections

end GroupIso.W4AltDom
