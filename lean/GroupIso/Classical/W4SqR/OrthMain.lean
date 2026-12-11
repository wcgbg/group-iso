import GroupIso.Classical.W4SqR.OrthLevi

/-!
# The Levi grades of the orthogonal tensor square are composition-disjoint

Helper (wave 4, key `SqR`) for `GroupIso.Classical.leviGrade_compDisjoint` (`family:orthogonal-density`). `orth_leviGrade` is that statement with `pairOp` written as `biMap` and the finite
Levi given by its membership condition.

Proof (the paper's): `T = Mat(n, K)` is the direct sum of the nine blocks `P X Rᵀ`,
`P, R ∈ {A, B, C}`, ranges of orthogonal idempotents commuting with the Levi; the grade of the
block `(P, R)` is `w(P) + w(R)` with `w(A) = 1`, `w(B) = -1`, `w(C) = 0`. By
`compDisjoint_sum_idem` it suffices that blocks of different grades are composition-disjoint:

* `E ⊗ E`, `E ⊗ F`, `F ⊗ E`, `F ⊗ F` (blocks `AA`, `AB`, `BA`, `BB`) and `E` against `F`
  (blocks `AC`, `CA` against `BC`, `CB`, with multiplicities): `Cited.steinberg_leviSquare_disjoint`
  for `SL(m, K)` (`m = dim U ≥ 16`), acting through the Levi `leviHom`;
* `E ⊗ E` and `F ⊗ F` against the trivial block `CC`: the trivial line `K · 1 ⊆ E ⊗ F`;
* the odd blocks against the trivial block `CC`: no trivial factor in `E`, `F` (transvections);
* the odd blocks against the blocks `AA`, `AB`, `BA`, `BB`: the torus element `torus_elt`,
  trivial on the latter and without fixed vectors on `W` (in split type `W = 0` and the odd blocks
  vanish).

All proved.
-/

namespace GroupIso.W4SqR

open GroupIso.Classical Matrix Module QuadraticMap

section Main

variable {K : Type} [Field K] {n : ℕ}

/-- The weights of the blocks `A`, `B`, `C`. -/
def wt : Fin 3 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => 0

@[simp] theorem biMap_zero_left {a b c d : ℕ} (R : Matrix (Fin c) (Fin d) K) :
    biMap (0 : Matrix (Fin a) (Fin b) K) R = 0 := LinearMap.ext fun X => by simp

@[simp] theorem biMap_zero_right {a b c d : ℕ} (P : Matrix (Fin a) (Fin b) K) :
    biMap P (0 : Matrix (Fin c) (Fin d) K) = 0 := LinearMap.ext fun X => by simp

theorem orthCoords_k_ne_one [CharP K 2] {m : ℕ} {Q : QuadraticForm K (Fin n → K)}
    {A B C : Matrix (Fin n) (Fin n) K} (X : OrthCoords Q A B C m 1)
    (hV : (ClForm.orthogonal Q).Valid) (hsum : A + B + C = 1)
    (haniso : ∀ z, Q (X.Qc *ᵥ z) = 0 → z = 0) : False := by
  set a := X.Qc *ᵥ Pi.single 0 1 with ha_def
  have hα : Q a ≠ 0 := fun h => by
    have := congrFun (haniso _ h) 0; simp at this
  have hpp : ∀ v, polar Q v v = 0 := fun v => by
    rw [QuadraticMap.polar_self, two_smul, CharTwo.add_self_eq_zero]
  have ha0 : a = 0 := by
    refine hV.1 a fun v => ?_
    rw [QuadraticMap.polarBilin_apply_apply]
    conv_lhs => rw [decomp_vec X hsum v]
    rw [QuadraticMap.polar_add_right, QuadraticMap.polar_add_right,
      QuadraticMap.polar_comm Q a (X.Qa *ᵥ (X.Pa *ᵥ v)), X.pac,
      QuadraticMap.polar_comm Q a (X.Qb *ᵥ (X.Pb *ᵥ v)), X.pbc, zero_add, zero_add]
    have : X.Pc *ᵥ v = (X.Pc *ᵥ v) 0 • Pi.single 0 1 := by
      ext i; fin_cases i; simp
    rw [this, Matrix.mulVec_smul, QuadraticMap.polar_smul_right, ← ha_def, hpp, smul_zero]
  exact hα (by rw [ha0, QuadraticMap.map_zero])

variable {D : Type*} [Group D]

/-- Separation of the block `P X Cᵀ` by an element acting on it by right multiplication. -/
theorem sep_right_block (ρ : Representation K D (Matrix (Fin n) (Fin n) K))
    (M : D → Matrix (Fin n) (Fin n) K) (hρ : ∀ g X, ρ g X = M g * X * (M g)ᵀ) (z : D)
    (P C P' R' : Matrix (Fin n) (Fin n) K) (hP : M z * P = P) (hP' : M z * P' = P')
    (hR' : M z * R' = R') (hzC : M z * C = C * M z)
    (hfix : ∀ v ∈ LinearMap.range (Matrix.toLin' C), M z *ᵥ v = v → v = 0) :
    CompDisjoint ρ (LinearMap.range (biMap P C)) ρ (LinearMap.range (biMap P' R')) := by
  refine compDisjoint_right_mul ρ z (M z) (LinearMap.range (Matrix.toLin' C)) ?_ hfix _ _ ?_ ?_ ?_
    ?_
  · rintro _ ⟨y, rfl⟩
    refine ⟨M z *ᵥ y, ?_⟩
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hzC]
  · rintro _ ⟨Y, rfl⟩
    refine ⟨Y * (M z)ᵀ, ?_⟩
    simp only [biMap_apply, Matrix.mul_assoc, ← Matrix.transpose_mul, hzC]
  · rintro _ ⟨Y, rfl⟩
    simp only [biMap_apply, hρ, ← Matrix.mul_assoc, hP]
  · rintro _ ⟨Y, rfl⟩ i
    refine ⟨fun l => (P * Y) i l, ?_⟩
    ext j
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  · rintro _ ⟨Y, rfl⟩
    simp only [biMap_apply, hρ, ← Matrix.mul_assoc, hP']
    rw [Matrix.mul_assoc _ R'ᵀ, ← Matrix.transpose_mul, hR']

/-- Separation of the block `C X Pᵀ` by an element acting on it by left multiplication. -/
theorem sep_left_block (ρ : Representation K D (Matrix (Fin n) (Fin n) K))
    (M : D → Matrix (Fin n) (Fin n) K) (hρ : ∀ g X, ρ g X = M g * X * (M g)ᵀ) (z : D)
    (P C P' R' : Matrix (Fin n) (Fin n) K) (hP : M z * P = P) (hP' : M z * P' = P')
    (hR' : M z * R' = R') (hzC : M z * C = C * M z)
    (hfix : ∀ v ∈ LinearMap.range (Matrix.toLin' C), M z *ᵥ v = v → v = 0) :
    CompDisjoint ρ (LinearMap.range (biMap C P)) ρ (LinearMap.range (biMap P' R')) := by
  refine compDisjoint_left_mul ρ z (M z) (LinearMap.range (Matrix.toLin' C)) ?_ hfix _ _ ?_ ?_ ?_
    ?_
  · rintro _ ⟨y, rfl⟩
    refine ⟨M z *ᵥ y, ?_⟩
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hzC]
  · rintro _ ⟨Y, rfl⟩
    refine ⟨M z * Y, ?_⟩
    simp only [biMap_apply, ← Matrix.mul_assoc, hzC]
  · rintro _ ⟨Y, rfl⟩
    simp only [biMap_apply, hρ, Matrix.mul_assoc, ← Matrix.transpose_mul, hP]
  · rintro _ ⟨Y, rfl⟩ j
    refine ⟨fun l => (Y * Pᵀ) l j, ?_⟩
    ext i
    rw [biMap_apply, Matrix.mul_assoc]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  · rintro _ ⟨Y, rfl⟩
    simp only [biMap_apply, hρ, ← Matrix.mul_assoc, hP']
    rw [Matrix.mul_assoc _ R'ᵀ, ← Matrix.transpose_mul, hR']

set_option maxHeartbeats 400000 in
/-- **`leviGrade_compDisjoint` in block form** (`family:orthogonal-density`): for the
finite Levi `D` (the elements of `Ω(Q)` commuting with `A` and `B`), the image and the kernel of
each of the four grade projections `X ↦ A X Aᵀ`, `A X Cᵀ + C X Aᵀ`, `B X Cᵀ + C X Bᵀ`, `B X Bᵀ`
are composition-disjoint. -/
theorem orth_leviGrade [Fintype K] [CharP K 2] (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable)
    {U U' : Submodule K (Fin n → K)} (hU : IsMaxTotSing Q U) (hU' : IsTotSing Q U')
    (hdim : Module.finrank K U' = Module.finrank K U)
    (hpair : ∀ u ∈ U, (∀ u' ∈ U', QuadraticMap.polar Q u u' = 0) → u = 0)
    {A B C : Matrix (Fin n) (Fin n) K} (hA : ∀ v, A *ᵥ v ∈ U) (hB : ∀ v, B *ᵥ v ∈ U')
    (hC : ∀ v, ∀ u ∈ U ⊔ U', QuadraticMap.polar Q u (C *ᵥ v) = 0) (hsum : A + B + C = 1)
    (hrel : A * A = A ∧ A * B = 0 ∧ A * C = 0 ∧ B * A = 0 ∧ B * B = B ∧ B * C = 0 ∧
      C * A = 0 ∧ C * B = 0 ∧ C * C = C)
    (D : Subgroup (omegaG Q))
    (hD : ∀ g : omegaG Q, g ∈ D ↔
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * A =
          A * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
        ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * B =
          B * ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) :
    ∀ Pr ∈ ({biMap A A, biMap A C + biMap C A, biMap B C + biMap C B, biMap B B} :
        Set (Module.End K (Matrix (Fin n) (Fin n) K))),
      CompDisjoint ((sqRep (omegaG Q)).comp D.subtype) (LinearMap.range Pr)
        ((sqRep (omegaG Q)).comp D.subtype) (LinearMap.ker Pr) := by
  classical
  obtain ⟨hAA, hAB, hAC, hBA, hBB, hBC, hCA, hCB, hCC⟩ := hrel
  obtain ⟨m, k, X, hm, hk, haniso⟩ :=
    orth_coords Q hV hS hU hU' hdim hpair hA hB hC hsum hAA hBB hCC
  have R := orthRel_of X hAB hAC hBA hBC hCA hCB
  set ρ : Representation K D (Matrix (Fin n) (Fin n) K) := (sqRep (omegaG Q)).comp D.subtype
    with hρdef
  set M : D → Matrix (Fin n) (Fin n) K :=
    fun g => (((g : omegaG Q) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) with hMdef
  have hρ : ∀ g Y, ρ g Y = M g * Y * (M g)ᵀ := fun _ _ => rfl
  have hMA : ∀ g : D, M g * A = A * M g := fun g => ((hD g).1 g.2).1
  have hMB : ∀ g : D, M g * B = B * M g := fun g => ((hD g).1 g.2).2
  have hCdef : C = 1 - A - B := by rw [← hsum]; abel
  have hMC : ∀ g : D, M g * C = C * M g := fun g => by
    rw [hCdef, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hMA, hMB,
      Matrix.mul_one, Matrix.one_mul]
  -- the Levi `SL(m, K) → D`
  let ψ : slG K m →* D :=
    { toFun := fun g => ⟨⟨leviHom X R hCC hsum g,
        leviHom_mem_omegaG X R hCC hsum (by omega) g.2⟩,
        (hD _).2 ⟨leviMat_comm_A X R g, leviMat_comm_B X R g⟩⟩
      map_one' := Subtype.ext (Subtype.ext (map_one _))
      map_mul' := fun g h => Subtype.ext (Subtype.ext (map_mul _ _ _)) }
  have hψ : ∀ h : slG K m, M (ψ h) = leviMat X (h : GL (Fin m) K) := fun _ => rfl
  set E : slG K m →* GL (Fin m) K := (slG K m).subtype with hE
  set F : slG K m →* GL (Fin m) K := (twistDualHom 2 m 0 true).comp (slG K m).subtype with hF
  have hRa : ∀ h, M (ψ h) * X.Qa = X.Qa * ((E h : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) :=
    fun h => by rw [hψ]; exact leviMat_Qa X R _
  have hRb : ∀ h, M (ψ h) * X.Qb = X.Qb * ((F h : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) :=
    fun h => by
      rw [hψ, leviMat_Qb X R, hF, MonoidHom.comp_apply, twistDualHom_zero_true_coe]
      rfl
  have hRc : ∀ h, M (ψ h) * X.Qc =
      X.Qc * (((1 : slG K m →* GL (Fin k) K) h : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) :=
    fun h => by rw [hψ, leviMat_Qc X R]; simp
  have hax := Cited.steinberg_leviSquare_disjoint (K := K) (by omega : 5 ≤ m) 0 (slG K m) le_rfl
  obtain ⟨ax1, ax2, ax3, ax4⟩ := hax
  rw [matPairRep_eq_rectRep, matPairRep_eq_rectRep] at ax2 ax3 ax4
  -- the trivial block
  have htrivC : ∀ h, ∀ Y ∈ LinearMap.range (biMap (X.Qc * X.Pc) (X.Qc * X.Pc)),
      (ρ.comp ψ) h Y = Y := by
    rintro h _ ⟨Y, rfl⟩
    simp only [MonoidHom.comp_apply, hρ, biMap_apply, hψ]
    have hL : leviMat X (h : GL (Fin m) K) * (X.Qc * X.Pc) = X.Qc * X.Pc := by
      rw [← Matrix.mul_assoc, leviMat_Qc X R]
    calc leviMat X (h : GL (Fin m) K) * (X.Qc * X.Pc * Y * (X.Qc * X.Pc)ᵀ) *
          (leviMat X (h : GL (Fin m) K))ᵀ =
        (leviMat X (h : GL (Fin m) K) * (X.Qc * X.Pc)) * Y *
          (leviMat X (h : GL (Fin m) K) * (X.Qc * X.Pc))ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hL]
  have h10 : (1 : Matrix (Fin m) (Fin m) K) ≠ 0 := fun h0 => by
    have := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp at this
  have hfixEF : ∀ h, rectRep E F h (1 : Matrix (Fin m) (Fin m) K) = 1 := by
    intro h
    rw [rectRep_apply, Matrix.mul_one, hF, MonoidHom.comp_apply, twistDualHom_zero_true_coe,
      Matrix.transpose_transpose, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  -- the facts for `SL(m, K)`
  have fEE_triv : CompDisjoint ρ (LinearMap.range (biMap (X.Qa * X.Pa) (X.Qa * X.Pa))) ρ
      (LinearMap.range (biMap (X.Qc * X.Pc) (X.Qc * X.Pc))) := by
    refine compDisjoint_of_comp ψ ?_
    rw [range_biMap_proj X.ha X.ha]
    exact compDisjoint_map_left _ (biMap_injective X.ha X.ha)
      (biMap_equivariant ρ M hρ ψ hRa hRa)
      (compDisjoint_trivial_right (1 : Matrix (Fin m) (Fin m) K) h10 Submodule.mem_top
        hfixEF htrivC ax2)
  have fFF_triv : CompDisjoint ρ (LinearMap.range (biMap (X.Qb * X.Pb) (X.Qb * X.Pb))) ρ
      (LinearMap.range (biMap (X.Qc * X.Pc) (X.Qc * X.Pc))) := by
    refine compDisjoint_of_comp ψ ?_
    rw [range_biMap_proj X.hb X.hb]
    exact compDisjoint_map_left _ (biMap_injective X.hb X.hb)
      (biMap_equivariant ρ M hρ ψ hRb hRb)
      (compDisjoint_trivial_right (1 : Matrix (Fin m) (Fin m) K) h10 Submodule.mem_top
        hfixEF htrivC (compDisjoint_symm ax4))
  have hEtr : CompDisjoint (rectRep E (1 : slG K m →* GL (Fin k) K)) ⊤ (ρ.comp ψ)
      (LinearMap.range (biMap (X.Qc * X.Pc) (X.Qc * X.Pc))) :=
    rectRep_one_left E (matRep_compDisjoint_trivial (by omega) E (sl_transv) _ _ htrivC)
  have hFtr : CompDisjoint (rectRep F (1 : slG K m →* GL (Fin k) K)) ⊤ (ρ.comp ψ)
      (LinearMap.range (biMap (X.Qc * X.Pc) (X.Qc * X.Pc))) :=
    rectRep_one_left F (matRep_compDisjoint_trivial (by omega) F (sl_dual_transv) _ _ htrivC)
  have oddtriv : ∀ {Q₁ : Matrix (Fin n) (Fin m) K} {P₁ : Matrix (Fin m) (Fin n) K}
      (R₁ : slG K m →* GL (Fin m) K), P₁ * Q₁ = 1 →
      (∀ h, M (ψ h) * Q₁ = Q₁ * ((R₁ h : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) →
      CompDisjoint (rectRep R₁ (1 : slG K m →* GL (Fin k) K)) ⊤ (ρ.comp ψ)
        (LinearMap.range (biMap (X.Qc * X.Pc) (X.Qc * X.Pc))) →
      CompDisjoint ρ (LinearMap.range (biMap (Q₁ * P₁) (X.Qc * X.Pc))) ρ
          (LinearMap.range (biMap (X.Qc * X.Pc) (X.Qc * X.Pc))) ∧
        CompDisjoint ρ (LinearMap.range (biMap (X.Qc * X.Pc) (Q₁ * P₁))) ρ
          (LinearMap.range (biMap (X.Qc * X.Pc) (X.Qc * X.Pc))) := by
    intro Q₁ P₁ R₁ h₁ hR₁ hd
    refine ⟨compDisjoint_of_comp ψ ?_, compDisjoint_of_comp ψ ?_⟩
    · rw [range_biMap_proj h₁ X.hc]
      exact compDisjoint_map_left _ (biMap_injective h₁ X.hc) (biMap_equivariant ρ M hρ ψ hR₁ hRc)
        hd
    · rw [range_biMap_proj X.hc h₁]
      exact compDisjoint_map_left _ (biMap_injective X.hc h₁) (biMap_equivariant ρ M hρ ψ hRc hR₁)
        (rectRep_transpose_left _ _ hd)
  obtain ⟨fAC_CC, fCA_CC⟩ := oddtriv E X.ha hRa hEtr
  obtain ⟨fBC_CC, fCB_CC⟩ := oddtriv F X.hb hRb hFtr
  have fAA_AB := block_compDisjoint ρ M hρ ψ X.ha X.ha X.ha X.hb E E E F hRa hRa hRa hRb ax2
  have fAA_BA := block_compDisjoint ρ M hρ ψ X.ha X.ha X.hb X.ha E E F E hRa hRa hRb hRa (rectRep_transpose_right _ _ ax2)
  have fAA_BB := block_compDisjoint ρ M hρ ψ X.ha X.ha X.hb X.hb E E F F hRa hRa hRb hRb ax3
  have fAB_BB := block_compDisjoint ρ M hρ ψ X.ha X.hb X.hb X.hb E F F F hRa hRb hRb hRb ax4
  have fBA_BB := block_compDisjoint ρ M hρ ψ X.hb X.ha X.hb X.hb F E F F hRb hRa hRb hRb (rectRep_transpose_left _ _ ax4)
  have hmult := rectRep_multiplicity (k := k) (k' := k) E F ax1
  have fAC_BC := block_compDisjoint ρ M hρ ψ X.ha X.hc X.hb X.hc E 1 F 1 hRa hRc hRb hRc hmult
  have fAC_CB := block_compDisjoint ρ M hρ ψ X.ha X.hc X.hc X.hb E 1 1 F hRa hRc hRc hRb
    (rectRep_transpose_right _ _ hmult)
  have fCA_BC := block_compDisjoint ρ M hρ ψ X.hc X.ha X.hb X.hc 1 E F 1 hRc hRa hRb hRc (rectRep_transpose_left _ _ hmult)
  have fCA_CB := block_compDisjoint ρ M hρ ψ X.hc X.ha X.hc X.hb 1 E 1 F hRc hRa hRc hRb
    (rectRep_transpose_left _ _ (rectRep_transpose_right _ _ hmult))
  simp only [X.hA, X.hB, X.hC] at fEE_triv fFF_triv fAC_CC fCA_CC fBC_CC fCB_CC fAA_AB
  simp only [X.hA, X.hB, X.hC] at fAA_BA fAA_BB fAB_BB fBA_BB fAC_BC fAC_CB fCA_BC fCA_CB
  -- the torus facts
  have hsep : C = 0 ∨ ∃ z : D, M z * A = A ∧ M z * B = B ∧ M z * C = C * M z ∧
      ∀ v ∈ LinearMap.range (Matrix.toLin' C), M z *ᵥ v = v → v = 0 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · left
      calc C = X.Qc * X.Pc := X.hC.symm
        _ = 0 := by ext i j; simp [Matrix.mul_apply]
    · exact absurd (orthCoords_k_ne_one X hV hsum haniso) id
    · right
      obtain ⟨z, hz, h1, h2, h3, h4, h5⟩ := torus_elt X hV R hsum haniso
      refine ⟨⟨⟨z, hz⟩, (hD _).2 ⟨by rw [h1, h2], by rw [h3, h4]⟩⟩, h1, h3, ?_, ?_⟩
      · show (z : Matrix (Fin n) (Fin n) K) * C = C * z
        rw [hCdef, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h1, h2, h3, h4,
          Matrix.mul_one, Matrix.one_mul]
      · rintro _ ⟨y, rfl⟩ hy
        have e : Matrix.toLin' C y = X.Qc *ᵥ (X.Pc *ᵥ y) := by
          rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, X.hC]
        rw [e] at hy ⊢
        rw [h5 _ hy, Matrix.mulVec_zero]
  have sepR : ∀ P ∈ ({A, B} : Set (Matrix (Fin n) (Fin n) K)),
      ∀ P' ∈ ({A, B} : Set (Matrix (Fin n) (Fin n) K)),
      ∀ R' ∈ ({A, B} : Set (Matrix (Fin n) (Fin n) K)),
      CompDisjoint ρ (LinearMap.range (biMap P C)) ρ (LinearMap.range (biMap P' R')) ∧
        CompDisjoint ρ (LinearMap.range (biMap C P)) ρ (LinearMap.range (biMap P' R')) := by
    intro P hP P' hP' R' hR'
    rcases hsep with hC0 | ⟨z, hzA, hzB, hzC, hzfix⟩
    · simp only [hC0, biMap_zero_left, biMap_zero_right, LinearMap.range_zero]
      exact ⟨compDisjoint_bot_left, compDisjoint_bot_left⟩
    · have hfixP : ∀ P ∈ ({A, B} : Set (Matrix (Fin n) (Fin n) K)), M z * P = P := by
        rintro _ (rfl | rfl)
        · exact hzA
        · exact hzB
      exact ⟨sep_right_block ρ M hρ z P C P' R' (hfixP P hP) (hfixP P' hP') (hfixP R' hR') hzC
        hzfix, sep_left_block ρ M hρ z P C P' R' (hfixP P hP) (hfixP P' hP') (hfixP R' hR') hzC
        hzfix⟩
  have hAm : A ∈ ({A, B} : Set (Matrix (Fin n) (Fin n) K)) := Or.inl rfl
  have hBm : B ∈ ({A, B} : Set (Matrix (Fin n) (Fin n) K)) := Or.inr rfl
  obtain ⟨fAC_AA, fCA_AA⟩ := sepR A hAm A hAm A hAm
  obtain ⟨fAC_AB, fCA_AB⟩ := sepR A hAm A hAm B hBm
  obtain ⟨fAC_BA, fCA_BA⟩ := sepR A hAm B hBm A hAm
  obtain ⟨fAC_BB, fCA_BB⟩ := sepR A hAm B hBm B hBm
  obtain ⟨fBC_AA, fCB_AA⟩ := sepR B hBm A hAm A hAm
  obtain ⟨fBC_AB, fCB_AB⟩ := sepR B hBm A hAm B hBm
  obtain ⟨fBC_BA, fCB_BA⟩ := sepR B hBm B hBm A hAm
  obtain ⟨fBC_BB, fCB_BB⟩ := sepR B hBm B hBm B hBm
  clear sepR hsep oddtriv
  -- the block family
  set Pm : Fin 3 → Matrix (Fin n) (Fin n) K := ![A, B, C] with hPm_def
  set e : Fin 3 × Fin 3 → Module.End K (Matrix (Fin n) (Fin n) K) :=
    fun b => biMap (Pm b.1) (Pm b.2) with he_def
  have hPm : ∀ i j, Pm i * Pm j = if i = j then Pm i else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Pm, hAA, hAB, hAC, hBA, hBB, hBC, hCA, hCB, hCC]
  have horth : ∀ b b', e b * e b' = if b = b' then e b else 0 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    simp only [he_def, Module.End.mul_eq_comp, biMap_mul, hPm, Prod.mk.injEq]
    by_cases h : i = i' <;> by_cases h' : j = j' <;> simp [h, h']
  have hcomm : ∀ g i, M g * Pm i = Pm i * M g := by
    intro g i
    fin_cases i
    · exact hMA g
    · exact hMB g
    · exact hMC g
  have he : ∀ b g Y, e b (ρ g Y) = ρ g (e b Y) := by
    rintro ⟨i, j⟩ g Y
    simp only [he_def, biMap_apply, hρ]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcomm g i, Matrix.mul_assoc _ _ (Pm j)ᵀ,
      ← Matrix.transpose_mul, ← hcomm g j, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hsumPm : ∑ i, Pm i = 1 := by
    rw [Fin.sum_univ_three]; simpa [Pm] using hsum
  have hall : ∀ Y, (∑ b, e b) Y = Y := by
    intro Y
    rw [LinearMap.sum_apply, Fintype.sum_prod_type]
    simp only [he_def, biMap_apply]
    have : (∑ i, ∑ j, Pm i * Y * (Pm j)ᵀ) = (∑ i, Pm i) * Y * (∑ j, Pm j)ᵀ := by
      simp only [Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_comm
    rw [this, hsumPm, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  have pairAll : ∀ b b', wt b.1 + wt b.2 ≠ wt b'.1 + wt b'.2 →
      CompDisjoint ρ (LinearMap.range (e b)) ρ (LinearMap.range (e b')) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hw
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      try exact (hw (by decide)).elim
    exacts [fAA_AB,
      compDisjoint_symm fAC_AA,
      fAA_BA,
      fAA_BB,
      compDisjoint_symm fBC_AA,
      compDisjoint_symm fCA_AA,
      compDisjoint_symm fCB_AA,
      fEE_triv,
      compDisjoint_symm fAA_AB,
      compDisjoint_symm fAC_AB,
      fAB_BB,
      compDisjoint_symm fBC_AB,
      compDisjoint_symm fCA_AB,
      compDisjoint_symm fCB_AB,
      fAC_AA,
      fAC_AB,
      fAC_BA,
      fAC_BB,
      fAC_BC,
      fAC_CB,
      fAC_CC,
      compDisjoint_symm fAA_BA,
      compDisjoint_symm fAC_BA,
      fBA_BB,
      compDisjoint_symm fBC_BA,
      compDisjoint_symm fCA_BA,
      compDisjoint_symm fCB_BA,
      compDisjoint_symm fAA_BB,
      compDisjoint_symm fAB_BB,
      compDisjoint_symm fAC_BB,
      compDisjoint_symm fBA_BB,
      compDisjoint_symm fBC_BB,
      compDisjoint_symm fCA_BB,
      compDisjoint_symm fCB_BB,
      fFF_triv,
      fBC_AA,
      fBC_AB,
      compDisjoint_symm fAC_BC,
      fBC_BA,
      fBC_BB,
      compDisjoint_symm fCA_BC,
      fBC_CC,
      fCA_AA,
      fCA_AB,
      fCA_BA,
      fCA_BB,
      fCA_BC,
      fCA_CB,
      fCA_CC,
      fCB_AA,
      fCB_AB,
      compDisjoint_symm fAC_CB,
      fCB_BA,
      fCB_BB,
      compDisjoint_symm fCA_CB,
      fCB_CC,
      compDisjoint_symm fEE_triv,
      compDisjoint_symm fAC_CC,
      compDisjoint_symm fFF_triv,
      compDisjoint_symm fBC_CC,
      compDisjoint_symm fCA_CC,
      compDisjoint_symm fCB_CC]
  have key : ∀ g : ℤ, CompDisjoint ρ
      (LinearMap.range (∑ b ∈ Finset.univ.filter (fun b : Fin 3 × Fin 3 => wt b.1 + wt b.2 = g),
        e b)) ρ
      (LinearMap.ker (∑ b ∈ Finset.univ.filter (fun b : Fin 3 × Fin 3 => wt b.1 + wt b.2 = g),
        e b)) := by
    intro g
    set S := Finset.univ.filter (fun b : Fin 3 × Fin 3 => wt b.1 + wt b.2 = g)
    refine compDisjoint_mono_right (U₁ := LinearMap.ker (∑ b ∈ S, e b))
      (U' := LinearMap.range (∑ b ∈ Sᶜ, e b)) ?_
      (compDisjoint_sum_idem e e horth horth he he S Sᶜ fun b hb b' hb' => pairAll b b' ?_)
    · intro Y hY
      refine ⟨Y, ?_⟩
      have h1 := hall Y
      rw [← Finset.sum_add_sum_compl S, LinearMap.add_apply, LinearMap.mem_ker.1 hY,
        zero_add] at h1
      exact h1
    · simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
      rw [hb]; exact Ne.symm hb'
  have hS2 : biMap A A = ∑ b ∈ Finset.univ.filter (fun b : Fin 3 × Fin 3 => wt b.1 + wt b.2 = 2),
      e b := by
    rw [show Finset.univ.filter (fun b : Fin 3 × Fin 3 => wt b.1 + wt b.2 = 2) = {(0, 0)} by
      decide]
    simp [he_def, Pm]
  have hS1 : biMap A C + biMap C A =
      ∑ b ∈ Finset.univ.filter (fun b : Fin 3 × Fin 3 => wt b.1 + wt b.2 = 1), e b := by
    rw [show Finset.univ.filter (fun b : Fin 3 × Fin 3 => wt b.1 + wt b.2 = 1) =
      {(0, 2), (2, 0)} by decide]
    simp [he_def, Pm]
  have hSm1 : biMap B C + biMap C B =
      ∑ b ∈ Finset.univ.filter (fun b : Fin 3 × Fin 3 => wt b.1 + wt b.2 = -1), e b := by
    rw [show Finset.univ.filter (fun b : Fin 3 × Fin 3 => wt b.1 + wt b.2 = -1) =
      {(1, 2), (2, 1)} by decide]
    simp [he_def, Pm]
  have hSm2 : biMap B B =
      ∑ b ∈ Finset.univ.filter (fun b : Fin 3 × Fin 3 => wt b.1 + wt b.2 = -2), e b := by
    rw [show Finset.univ.filter (fun b : Fin 3 × Fin 3 => wt b.1 + wt b.2 = -2) = {(1, 1)} by
      decide]
    simp [he_def, Pm]
  intro Pr hPr
  rcases hPr with rfl | rfl | rfl | rfl
  · rw [hS2]; exact key 2
  · rw [hS1]; exact key 1
  · rw [hSm1]; exact key (-1)
  · rw [hSm2]; exact key (-2)

end Main

end GroupIso.W4SqR
