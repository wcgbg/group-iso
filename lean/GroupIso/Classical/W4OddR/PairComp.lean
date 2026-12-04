import GroupIso.Classical.W4OddR.Pair

/-!
# One same-factor component `V_{d₁}^{[r₁]} ⊗ V_{d₂}^{[r₂]}` over `F_p`

Helpers for `GroupIso.Classical.odd_image_sameFactor` (`family:odd-image`), namespace
`GroupIso.Classical.W4OddR`. For one stable factor `F` in odd characteristic, the tensor product
`compRep p F π r₁ d₁ r₂ d₂` of two basic modules (pulled back along a surjection `π` onto
`F.derived`) has a decomposition `S ⊕ ⊕_j R_j` with `S` semisimple over `F_p` and each `R_j`
isomorphic to the matrix module `M` of `F`, and no `R_j` unless `p ∣ n` (`comp_decomp`):

* exponents distinct modulo the twist period: absolutely irreducible (`hf.twist`, `twist_decomp`);
* equal exponents: a Frobenius twist (entrywise Frobenius, `HasDecomp.pair_map`) reduces to
  `r₁ = 0` and `r₂ ∈ {0, f}` (`f` only for `SU`, where `V^{[f]} ≅ V^*` via the Hermitian form,
  `su_flip`). Then `V_d ⊗ V_d = S² ⊕ Λ²` with both absolutely irreducible for `SL` and `SU`
  (`hf.square`, `square_decomp`); `V ⊗ V^* ≅ V^* ⊗ V` is `End_K(V)` under conjugation; for `Sp`
  and `Ω`, `V ≅ V^*` by the form (`isom_flip`). On `End_K(V)` (`conj_decomp`): `M` itself for
  `SL`; `M ⊕ θ M` for `SU` (`θ^σ = -θ`); `M ⊕ Sk` for `Sp` and `Ω`, with the form-anti-self-adjoint
  `Sk` absolutely irreducible (`hf.formAdjoint`). `M` is semisimple when `p ∤ n` (`hc`).
-/

namespace GroupIso.Classical.W4OddR

open Matrix

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}
  {D : Type*} [Group D]

variable (p) in
/-- The same-factor component `V_{d₁}^{[r₁]} ⊗ V_{d₂}^{[r₂]}` over `F_p`, pulled back along `π`. -/
noncomputable abbrev compRep (F : ClForm K n) (π : D →* F.derived) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) : Representation ℤ D (Matrix (Fin n) (Fin n) K) :=
  pairZ ((Cited.clBasicHom p F r₁ d₁).comp π) ((Cited.clBasicHom p F r₂ d₂).comp π)

omit [Fintype K] in
theorem clBasic_zero_false (F : ClForm K n) (g : F.derived) :
    ((Cited.clBasicHom p F 0 false g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  ext i j
  simp [Cited.clBasicHom, twistDualHom, twistHom]

omit [Fintype K] in
theorem clBasic_zero_true (F : ClForm K n) (g : F.derived) :
    ((Cited.clBasicHom p F 0 true g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ := by
  ext i j
  simp [Cited.clBasicHom, twistDualHom, twistHom, dualHom]

omit [Fintype K] in
theorem compRep_conj (F : ClForm K n) (π : D →* F.derived) (g : D)
    (X : Matrix (Fin n) (Fin n) K) : compRep p F π 0 false 0 true g X = conjRep F (π g) X :=
  P6bOddImg.clPairRep_zero F (π g) X

omit [Fintype K] [CharP K p] in
/-- **Splitting by a semilinear involution** (`2` invertible): every `x` is `y + z` with
`adj y = y`, `adj z = -z`, and only `0` is both. -/
theorem adj_split {W : Type*} [AddCommGroup W] [Module K W] (h2 : (2 : K) ≠ 0) (σ : K →+* K)
    (adj : W →+ W) (hsm : ∀ (c : K) x, adj (c • x) = σ c • adj x)
    (hinv : ∀ x, adj (adj x) = x) :
    (∀ x, adj x = x → adj x = -x → x = 0) ∧
      ∀ x, ∃ y z, adj y = y ∧ adj z = -z ∧ x = y + z := by
  have hσ2 : σ (2 : K)⁻¹ = (2 : K)⁻¹ := by rw [map_inv₀, map_ofNat]
  refine ⟨fun x h1 h1' => ?_, fun x => ⟨(2 : K)⁻¹ • (x + adj x), (2 : K)⁻¹ • (x - adj x), ?_, ?_,
    ?_⟩⟩
  · have : (2 : K) • x = 0 := by
      rw [two_smul]
      nth_rewrite 2 [← h1]
      rw [h1', add_neg_cancel]
    exact (smul_eq_zero.1 this).resolve_left h2
  · rw [hsm, map_add, hinv, hσ2, add_comm]
  · rw [hsm, map_sub, hinv, hσ2, ← smul_neg, neg_sub]
  · rw [← smul_add, show x + adj x + (x - adj x) = (2 : K) • x by rw [two_smul]; abel, smul_smul,
      inv_mul_cancel₀ h2, one_smul]

variable {V : Type*} [AddCommGroup V] {ρM : Representation ℤ D V} {M : AddSubgroup V}
  {div : Prop}

/-- **Distinct twists** (`hf.twist`, `family:odd-image`): the product is absolutely irreducible,
hence semisimple over `F_p`. -/
theorem twist_decomp (F : ClForm K n) (hf : OddFactorFacts p F) (π : D →* F.derived)
    (hπ : Function.Surjective π) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool)
    (h : ¬r₁ ≡ r₂ [MOD Cited.twistPeriod p F]) :
    HasDecomp (compRep p F π r₁ d₁ r₂ d₂) ρM M div := by
  refine hasDecomp_of_sumSimple _ _ _ ?_
  have := sumSimple_pair_of_irred (Cited.clBasicHom p F r₁ d₁) (Cited.clBasicHom p F r₂ d₂) π hπ ⊤
    (fun _ _ _ => Submodule.mem_top) fun U' _ hU' =>
      irred_of_envAlg_top _ (hf.twist r₁ r₂ d₁ d₂ h) U' hU'
  simpa using this

/-- **Squares of `SL` and `SU`** (`hf.square`): `V_d ⊗ V_d = S² ⊕ Λ²`, both absolutely
irreducible. -/
theorem square_decomp (hp : p ≠ 2) (F : ClForm K n) (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hf : OddFactorFacts p F) (π : D →* F.derived) (hπ : Function.Surjective π) (d : Bool) :
    HasDecomp (compRep p F π 0 d 0 d) ρM M div := by
  have h2 : (2 : K) ≠ 0 := P6bOddImg.two_ne_zero' hp
  obtain ⟨hS, hA⟩ := hf.square hF 0 d
  refine hasDecomp_of_sumSimple _ _ _ ?_
  have h1 := sumSimple_pair_of_irred (Cited.clBasicHom p F 0 d) (Cited.clBasicHom p F 0 d) π hπ _
    hS.2.1 (irred_of_absIrred _ hS)
  have h1' := sumSimple_pair_of_irred (Cited.clBasicHom p F 0 d) (Cited.clBasicHom p F 0 d) π hπ _
    hA.2.1 (irred_of_absIrred _ hA)
  convert sumSimple_sup h1 h1'
  refine (eq_top_iff.2 fun X _ => ?_).symm
  obtain ⟨-, hsplit⟩ := adj_split h2 (RingHom.id K)
    (Matrix.transposeAddEquiv (Fin n) (Fin n) K).toAddMonoidHom
    (fun c X => by simp [Matrix.transpose_smul]) (fun X => Matrix.transpose_transpose X)
  obtain ⟨Y, Z, hY, hZ, rfl⟩ := hsplit X
  refine AddSubgroup.add_mem_sup ?_ ?_
  · change Y ∈ LinearMap.ker (Cited.transposeEnd - 1)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact hY
  · change Z ∈ LinearMap.ker (Cited.transposeEnd + 1)
    rw [LinearMap.mem_ker, LinearMap.add_apply, add_eq_zero_iff_eq_neg]
    exact hZ

omit [Fintype K] in
theorem formAdjEnd_eq (B X : Matrix (Fin n) (Fin n) K) :
    Cited.formAdjEnd B X = P6bOddImg.formAdjHom (RingHom.id K) B X := by
  rw [P6bOddImg.formAdjHom_apply]
  rfl

/-- **The form-adjoint split of `End_K(V)` for `Sp` and `Ω`**: `M ⊕ Sk`, `Sk` absolutely
irreducible (`hf.formAdjoint`). -/
theorem conj_decomp_form (hp : p ≠ 2) (F : ClForm K n) (hV : F.Valid)
    (π : D →* F.derived) (hπ : Function.Surjective π) (B : Matrix (Fin n) (Fin n) K)
    (hB : IsUnit B.det) (ε : K) (hε : ε * ε = 1) (hBT : Bᵀ = ε • B)
    (hadj : ∀ X, X ∈ adjM F ↔ B⁻¹ * Xᵀ * B = X)
    (hSk : Cited.IsAbsIrredSubquot (Cited.clPairRep p F 0 false 0 true)
      (LinearMap.ker (Cited.formAdjEnd B + 1)) ⊥)
    (hM : ¬p ∣ n → SumSimple ((conjRep F).comp π) (adjM F)) :
    HasDecomp (compRep p F π 0 false 0 true) ((conjRep F).comp π) (adjM F) (p ∣ n) := by
  have h2 : (2 : K) ≠ 0 := P6bOddImg.two_ne_zero' hp
  have hinvM : IsInv (compRep p F π 0 false 0 true) (adjM F) := fun g x hx => by
    rw [compRep_conj]; exact P6bOddImg.isInv_adjM F hV (π g) x hx
  have hSs := sumSimple_pair_of_irred (Cited.clBasicHom p F 0 false) (Cited.clBasicHom p F 0 true)
    π hπ _ hSk.2.1 (irred_of_absIrred _ hSk)
  obtain ⟨hdisj, hsplit⟩ := adj_split h2 (RingHom.id K) (P6bOddImg.formAdjHom (RingHom.id K) B)
    (fun c X => P6bOddImg.formAdjHom_smul _ B c X)
    (P6bOddImg.formAdjHom_inv (RingHom.id K) (fun _ => rfl) B hB ε hε (by
      rw [show B.map (RingHom.id K) = B by ext; rfl]; exact hBT))
  have hmemM : ∀ X, X ∈ adjM F ↔ P6bOddImg.formAdjHom (RingHom.id K) B X = X := fun X => by
    rw [hadj, ← formAdjEnd_eq]; rfl
  have hmemS : ∀ X, X ∈ (LinearMap.ker (Cited.formAdjEnd B + 1)).toAddSubgroup ↔
      P6bOddImg.formAdjHom (RingHom.id K) B X = -X := fun X => by
    change X ∈ LinearMap.ker (Cited.formAdjEnd B + 1) ↔ _
    rw [LinearMap.mem_ker, LinearMap.add_apply, add_eq_zero_iff_eq_neg, formAdjEnd_eq]
    rfl
  refine hasDecomp_mk hM Unit _ (fun _ => adjM F) (sumSimple_isInv hSs) (fun _ => hinvM)
    (iSupIndep_subsingleton _) ?_ ?_ hSs fun _ => ⟨AddMonoidHom.id _, fun x _ h => h,
      AddSubgroup.map_id _, fun g x _ => compRep_conj F π g x⟩
  · rw [iSup_const, eq_bot_iff]
    rintro X ⟨hXS, hXM⟩
    rw [AddSubgroup.mem_bot]
    exact hdisj X ((hmemM X).1 hXM) ((hmemS X).1 hXS)
  · rw [iSup_const, eq_top_iff]
    intro X _
    obtain ⟨Y, Z, hY, hZ, rfl⟩ := hsplit X
    rw [add_comm Y Z]
    exact AddSubgroup.add_mem_sup ((hmemS Z).2 hZ) ((hmemM Y).2 hY)

/-- **`End_K(V)` under conjugation** (`family:odd-image`): `M` for `SL`, `M ⊕ θ M` for
`SU`, `M ⊕ Sk` for `Sp` and `Ω`. -/
theorem conj_decomp (hp : p ≠ 2) (F : ClForm K n) (hV : F.Valid) (hf : OddFactorFacts p F)
    (hc : ChainProps F (p ∣ n)) (π : D →* F.derived) (hπ : Function.Surjective π) :
    HasDecomp (compRep p F π 0 false 0 true) ((conjRep F).comp π) (adjM F) (p ∣ n) := by
  have h2 : (2 : K) ≠ 0 := P6bOddImg.two_ne_zero' hp
  have hM : ¬p ∣ n → SumSimple ((conjRep F).comp π) (adjM F) := fun hd =>
    sumSimple_comap π hπ (AddMonoidHom.id _) (fun g x hx => P6bOddImg.isInv_adjM F hV (π g) x hx)
      (fun x _ h => h) (AddSubgroup.map_id _) (fun g x _ => rfl)
      (sumSimple_of_ss (hc.2 hd).2.2)
  have hinvM : IsInv (compRep p F π 0 false 0 true) (adjM F) := fun g x hx => by
    rw [compRep_conj]; exact P6bOddImg.isInv_adjM F hV (π g) x hx
  have hfM : ∃ f : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K,
      (∀ x ∈ adjM F, f x = 0 → x = 0) ∧ (adjM F).map f = adjM F ∧
        ∀ g, ∀ x ∈ adjM F, f (compRep p F π 0 false 0 true g x) = (conjRep F).comp π g (f x) :=
    ⟨AddMonoidHom.id _, fun x _ h => h, AddSubgroup.map_id _, fun g x _ => compRep_conj F π g x⟩
  cases F with
  | linear =>
    refine hasDecomp_mk hM Unit ⊥ (fun _ => adjM .linear) (isInv_bot _) (fun _ => hinvM)
      (iSupIndep_subsingleton _) (by simp) ?_ (sumSimple_bot _) fun _ => hfM
    rw [iSup_const, bot_sup_eq]
    rfl
  | symplectic J =>
    have hinv : ∀ g, ((Cited.clBasicHom p (.symplectic J) 0 false g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)ᵀ * J *
        ((Cited.clBasicHom p (.symplectic J) 0 false g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = J := fun g => by
      have hg : (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J *
          ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = J := g.2
      simpa [Cited.clBasicHom, twistDualHom, twistHom] using hg
    have hFA := hf.formAdjoint (Or.inl ⟨J, rfl⟩) 0 false J hV.2.2 hinv
    exact conj_decomp_form hp _ hV π hπ J hV.2.2 (-1) (by norm_num) (by rw [hV.1, neg_one_smul])
      (fun X => by rw [adjM, mem_fixedOf]; rfl) hFA.2 hM
  | orthogonal Q =>
    have hinv : ∀ g, ((Cited.clBasicHom p (.orthogonal Q) 0 false g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)ᵀ * polarMat Q *
        ((Cited.clBasicHom p (.orthogonal Q) 0 false g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = polarMat Q := fun g => by
      have hg := polarMat_isometry Q g (ClForm.derived_le_full _ g.2)
      simpa [Cited.clBasicHom, twistDualHom, twistHom] using hg
    have hB := isUnit_polarMat_det Q hV
    have hFA := hf.formAdjoint (Or.inr ⟨Q, rfl⟩) 0 false (polarMat Q) hB hinv
    exact conj_decomp_form hp _ hV π hπ (polarMat Q) hB 1 (by norm_num)
      (by rw [one_smul]; exact P6bOddImg.pm_transpose Q)
      (fun X => by rw [adjM, mem_fixedOf]; rfl) hFA.2 hM
  | unitary σ H =>
    obtain ⟨hσ, hσσ, hH, hdet⟩ := id hV
    obtain ⟨θ, hθ, hσθ⟩ := P6bOddImg.exists_skew_of_ne σ hσ hσσ
    set adj := P6bOddImg.formAdjHom (σ : K →+* K) H
    have hadjM : ∀ X, X ∈ adjM (.unitary σ H) ↔ adj X = X := fun X => by
      rw [adjM, mem_fixedOf]; rfl
    obtain ⟨hdisj, hsplit⟩ := adj_split h2 (σ : K →+* K) adj
      (fun c X => P6bOddImg.formAdjHom_smul _ H c X)
      (P6bOddImg.formAdjHom_inv _ hσσ H hdet 1 (one_mul 1) (by rw [one_smul]; exact hH))
    let Sk : AddSubgroup (Matrix (Fin n) (Fin n) K) := (adj + AddMonoidHom.id _).ker
    have hSk : ∀ X, X ∈ Sk ↔ adj X = -X := fun X => by
      change adj X + X = 0 ↔ _
      rw [add_eq_zero_iff_eq_neg]
    have hσθi : σ θ⁻¹ = -θ⁻¹ := by rw [map_inv₀, hσθ, inv_neg]
    have hadj_conj : ∀ (g : (ClForm.unitary σ H : ClForm K n).derived) X,
        adj (conjRep (.unitary σ H) g X) = conjRep (.unitary σ H) g (adj X) := fun g X =>
      P6bOddImg.formAdj_conj_eq (σ : K →+* K) H hdet g g.2.1 X
    let R : Bool → AddSubgroup (Matrix (Fin n) (Fin n) K) := fun b => cond b (adjM (.unitary σ H)) Sk
    refine hasDecomp_mk hM Bool ⊥ R (isInv_bot _) (fun b => ?_) ?_ (by simp) ?_ (sumSimple_bot _)
      fun b => ?_
    · cases b
      · intro g X hX
        rw [compRep_conj]
        change _ ∈ Sk
        rw [hSk, hadj_conj, (hSk X).1 hX, map_neg]
      · exact hinvM
    · refine (iSupIndep_pair (i := true) (j := false) (by decide) ?_).2 ?_
      · intro k; cases k <;> simp
      · rw [disjoint_iff, eq_bot_iff]
        rintro X ⟨hXM, hXS⟩
        rw [AddSubgroup.mem_bot]
        exact hdisj X ((hadjM X).1 hXM) ((hSk X).1 hXS)
    · rw [bot_sup_eq, iSup_bool_eq, eq_top_iff]
      intro X _
      obtain ⟨Y, Z, hY, hZ, rfl⟩ := hsplit X
      exact AddSubgroup.add_mem_sup ((hadjM Y).2 hY) ((hSk Z).2 hZ)
    · cases b
      · refine ⟨smulAddHom K _ θ⁻¹, fun X _ h0 => ?_, ?_, fun g X _ => ?_⟩
        · exact (smul_eq_zero.1 h0).resolve_left (inv_ne_zero hθ)
        · ext Y
          constructor
          · rintro ⟨X, hX, rfl⟩
            rw [hadjM]
            change adj (θ⁻¹ • X) = θ⁻¹ • X
            rw [P6bOddImg.formAdjHom_smul]
            change σ θ⁻¹ • adj X = _
            rw [(hSk X).1 hX, hσθi, neg_smul_neg]
          · intro hY
            refine ⟨θ • Y, ?_, ?_⟩
            · change θ • Y ∈ Sk
              rw [hSk]
              change P6bOddImg.formAdjHom (σ : K →+* K) H (θ • Y) = _
              rw [P6bOddImg.formAdjHom_smul]
              change σ θ • adj Y = _
              rw [(hadjM Y).1 hY, hσθ, neg_smul]
            · change θ⁻¹ • θ • Y = Y
              rw [smul_smul, inv_mul_cancel₀ hθ, one_smul]
        · change θ⁻¹ • compRep p _ π 0 false 0 true g X = conjRep _ (π g) (θ⁻¹ • X)
          rw [compRep_conj, P6bOddImg.conjRep_smul]
      · exact hfM

omit [Fintype K] in
/-- **`Sp`, `Ω`: `V ≅ V^*` by the form** (`gᵀ B g = B`): every equal-twist product at `r = 0` is
`End_K(V)` under conjugation. -/
theorem isom_flip (F : ClForm K n) (π : D →* F.derived) (B : Matrix (Fin n) (Fin n) K)
    (hB : IsUnit B.det)
    (hiso : ∀ h : F.derived, ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * B *
      ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = B)
    (d₁ d₂ : Bool) (h : HasDecomp (compRep p F π 0 false 0 true) ρM M div) :
    HasDecomp (compRep p F π 0 d₁ 0 d₂) ρM M div := by
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hB
  have hBB' : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hB
  have hGi : ∀ h : F.derived, ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
      ((((h : GL (Fin n) K)⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K) = 1 := fun h => by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hTi : ∀ h : F.derived, ((((h : GL (Fin n) K)⁻¹ : GL (Fin n) K)) :
      Matrix (Fin n) (Fin n) K)ᵀ * ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = 1 :=
    fun h => by
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one]
  have h1 : HasDecomp (compRep p F π 0 false 0 d₂) ρM M div := by
    cases d₂
    · refine HasDecomp.pair_mul 1 1 B B⁻¹ (Matrix.one_mul 1) (Matrix.one_mul 1) hBB hBB'
        (fun g => by simp) (fun g => ?_) h
      simp only [MonoidHom.comp_apply, clBasic_zero_false, clBasic_zero_true,
        Matrix.transpose_transpose]
      set G := (((π g : F.derived) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      calc Gᵀ * B = Gᵀ * B * (G * (((π g : F.derived) : GL (Fin n) K)⁻¹ : GL (Fin n) K)) := by
            rw [hGi, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, hiso]
    · exact h
  cases d₁
  · exact h1
  · refine HasDecomp.pair_mul B⁻¹ B 1 1 hBB' hBB (Matrix.one_mul 1) (Matrix.one_mul 1)
      (fun g => ?_) (fun g => by simp) h1
    simp only [MonoidHom.comp_apply, clBasic_zero_false, clBasic_zero_true]
    set G := (((π g : F.derived) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    set Gi := ((((π g : F.derived) : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    -- `B G = Giᵀ B`, from `Gᵀ B G = B`
    have e1 : B * G = Giᵀ * B := by
      calc B * G = (Giᵀ * Gᵀ) * B * G := by rw [hTi, Matrix.one_mul]
        _ = Giᵀ * (Gᵀ * B * G) := by simp only [Matrix.mul_assoc]
        _ = Giᵀ * B := by rw [hiso]
    calc B⁻¹ * Giᵀ = B⁻¹ * (Giᵀ * B) * B⁻¹ := by
          rw [Matrix.mul_assoc B⁻¹ (Giᵀ * B), Matrix.mul_assoc Giᵀ B, hBB, Matrix.mul_one]
      _ = B⁻¹ * (B * G) * B⁻¹ := by rw [e1]
      _ = G * B⁻¹ := by rw [← Matrix.mul_assoc, hBB', Matrix.one_mul]

omit [Fintype K] in
/-- **`SU`: `V^{[f]} ≅ V^*` via the Hermitian form** (`σ = Frob^f`, `(g^σ)ᵀ H g = H`). -/
theorem su_flip (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) (hdet : IsUnit H.det)
    (π : D →* (ClForm.unitary σ H).derived) (f : ℕ) (hσf : ∀ x, σ x = x ^ p ^ f) (d₁ d₂ : Bool)
    (h : HasDecomp (compRep p (.unitary σ H) π 0 d₁ 0 (!d₂)) ρM M div) :
    HasDecomp (compRep p (.unitary σ H) π 0 d₁ f d₂) ρM M div := by
  have hmapσ : ∀ X : Matrix (Fin n) (Fin n) K, X.map (iterateFrobenius K p f) = X.map σ :=
    fun X => by ext i j; simp [iterateFrobenius_apply', hσf]
  have hu : ∀ h : (ClForm.unitary σ H : ClForm K n).derived,
      (((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ * H *
        ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = H := fun h => h.2.1
  have hGi : ∀ h : (ClForm.unitary σ H : ClForm K n).derived,
      ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        ((((h : GL (Fin n) K)⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K) = 1 := fun h => by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hGi' : ∀ h : (ClForm.unitary σ H : ClForm K n).derived,
      ((((h : GL (Fin n) K)⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K) *
        ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := fun h => by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hf_false : ∀ h : (ClForm.unitary σ H : ClForm K n).derived,
      ((Cited.clBasicHom p (.unitary σ H) f false h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ := fun h => by
    simp only [Cited.clBasicHom, MonoidHom.comp_apply, twistDualHom, Bool.false_eq_true,
      ↓reduceIte, Subgroup.coe_subtype]
    rw [twistHom_val, hmapσ]
  have hf_true : ∀ h : (ClForm.unitary σ H : ClForm K n).derived,
      ((Cited.clBasicHom p (.unitary σ H) f true h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        (((((h : GL (Fin n) K)⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K).map σ)ᵀ :=
    fun h => by
      simp only [Cited.clBasicHom, MonoidHom.comp_apply, twistDualHom, ↓reduceIte,
        Subgroup.coe_subtype]
      change ((((twistHom p n f (h : GL (Fin n) K))⁻¹ : GL (Fin n) K)) :
        Matrix (Fin n) (Fin n) K)ᵀ = _
      rw [← map_inv, twistHom_val, hmapσ]
  have hHT : IsUnit Hᵀ.det := by rwa [Matrix.det_transpose]
  cases d₂
  · refine HasDecomp.pair_mul 1 1 H H⁻¹ (Matrix.one_mul 1) (Matrix.one_mul 1)
      (Matrix.mul_nonsing_inv _ hdet) (Matrix.nonsing_inv_mul _ hdet) (fun g => by simp)
      (fun g => ?_) h
    simp only [MonoidHom.comp_apply, hf_false, Bool.not_false, clBasic_zero_true,
      Matrix.transpose_transpose]
    calc (((((π g : (ClForm.unitary σ H : ClForm K n).derived) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K)).map σ)ᵀ * H
        = ((((π g : (ClForm.unitary σ H : ClForm K n).derived) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K).map σ)ᵀ * H *
            ((((π g : (ClForm.unitary σ H : ClForm K n).derived) : GL (Fin n) K) :
              Matrix (Fin n) (Fin n) K) *
            (((((π g : (ClForm.unitary σ H : ClForm K n).derived) : GL (Fin n) K)⁻¹ :
              GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)) := by rw [hGi, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hu]
  · refine HasDecomp.pair_mul 1 1 Hᵀ⁻¹ Hᵀ (Matrix.one_mul 1) (Matrix.one_mul 1)
      (Matrix.nonsing_inv_mul _ hHT) (Matrix.mul_nonsing_inv _ hHT) (fun g => by simp)
      (fun g => ?_) h
    simp only [MonoidHom.comp_apply, hf_true, Bool.not_true, clBasic_zero_false,
      Matrix.transpose_transpose]
    set hh := π g
    set G := ((hh : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    set Gi := ((((hh : GL (Fin n) K)⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)
    -- membership of `hh⁻¹`: `((Gi^σ)ᵀ H Gi = H`
    have hu' : (Gi.map σ)ᵀ * H * Gi = H := hu hh⁻¹
    -- `(Gi^σ)ᵀ H = H G`, transposed: `Hᵀ Gi^σ = Gᵀ Hᵀ`
    have e1 : (Gi.map σ)ᵀ * H = H * G := by
      calc (Gi.map σ)ᵀ * H = (Gi.map σ)ᵀ * H * (Gi * G) := by rw [hGi', Matrix.mul_one]
        _ = H * G := by rw [← Matrix.mul_assoc, hu']
    have e2 : Hᵀ * Gi.map σ = Gᵀ * Hᵀ := by
      have := congrArg Matrix.transpose e1
      simpa [Matrix.transpose_mul] using this
    calc Gi.map σ * Hᵀ⁻¹ = Hᵀ⁻¹ * (Hᵀ * Gi.map σ) * Hᵀ⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHT, Matrix.one_mul]
      _ = Hᵀ⁻¹ * (Gᵀ * Hᵀ) * Hᵀ⁻¹ := by rw [e2]
      _ = Hᵀ⁻¹ * Gᵀ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHT, Matrix.mul_one]

/-- **Equal twists at `r = 0`**: `V_{d₁} ⊗ V_{d₂}` for all four types. -/
theorem zero_decomp (hp : p ≠ 2) (F : ClForm K n) (hV : F.Valid) (hf : OddFactorFacts p F)
    (hc : ChainProps F (p ∣ n)) (π : D →* F.derived) (hπ : Function.Surjective π)
    (d₁ d₂ : Bool) :
    HasDecomp (compRep p F π 0 d₁ 0 d₂) ((conjRep F).comp π) (adjM F) (p ∣ n) := by
  have hconj := conj_decomp hp F hV hf hc π hπ
  have hSLU : (F = .linear ∨ ∃ σ H, F = .unitary σ H) →
      HasDecomp (compRep p F π 0 d₁ 0 d₂) ((conjRep F).comp π) (adjM F) (p ∣ n) := fun hF => by
    cases d₁ <;> cases d₂
    · exact square_decomp hp F hF hf π hπ false
    · exact hconj
    · exact hconj.pair_transpose
    · exact square_decomp hp F hF hf π hπ true
  cases F with
  | linear => exact hSLU (Or.inl rfl)
  | unitary σ H => exact hSLU (Or.inr ⟨σ, H, rfl⟩)
  | symplectic J =>
    refine isom_flip _ π J hV.2.2 (fun h => ?_) d₁ d₂ hconj
    have hg : (((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J *
        ((h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = J := h.2
    simpa using hg
  | orthogonal Q =>
    exact isom_flip _ π (polarMat Q) (isUnit_polarMat_det Q hV)
      (fun h => polarMat_isometry Q h (ClForm.derived_le_full _ h.2)) d₁ d₂ hconj

/-- **The involution of `K/K₀` is the Frobenius `x ↦ x^{p^f}`**, `|K| = p^{2f}`. -/
theorem sigma_frob (σ : K ≃+* K) (hσ : σ ≠ RingEquiv.refl K) (hσσ : ∀ x, σ (σ x) = x) {N : ℕ}
    (hN : Fintype.card K = p ^ N) : ∃ f, N = 2 * f ∧ ∀ x, σ x = x ^ p ^ f := by
  obtain ⟨j, hj⟩ := exists_frob_eq (p := p) (RingHom.id K) (σ : K →+* K)
  simp only [RingHom.id_apply, RingEquiv.coe_toRingHom] at hj
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  set Fr := FiniteField.frobeniusAlgHom (ZMod p) K
  have hFr : ∀ (k : ℕ) (x : K), (Fr ^ k) x = x ^ p ^ k := fun k x => by
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]
  have hord : orderOf Fr = N := by
    rw [FiniteField.orderOf_frobeniusAlgHom]
    have h1 := FiniteField.pow_finrank_eq_card p K
    rw [hN] at h1
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le h1
  have h2j : N ∣ 2 * j := by
    rw [← hord]
    refine orderOf_dvd_of_pow_eq_one (AlgHom.ext fun x => ?_)
    rw [hFr, AlgHom.one_apply, two_mul, pow_add, pow_mul, ← hj, ← hj, hσσ]
  have hj' : ¬N ∣ j := by
    rw [← hord, orderOf_dvd_iff_pow_eq_one]
    intro h1
    apply hσ
    ext x
    rw [hj, ← hFr, h1]
    rfl
  refine ⟨j % N, ?_, fun x => ?_⟩
  · have hN0 : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h, pow_zero] at hN
        exact absurd hN (Fintype.one_lt_card (α := K)).ne'
      · exact h
    have hlt := Nat.mod_lt j hN0
    have hpos : 0 < j % N := Nat.pos_of_ne_zero fun h => hj' (Nat.dvd_of_mod_eq_zero h)
    have hd : N ∣ 2 * (j % N) := by
      have e : 2 * j = 2 * (j % N) + N * (2 * (j / N)) := by
        have := Nat.mod_add_div j N
        nlinarith [this]
      rw [e] at h2j
      exact (Nat.dvd_add_right (dvd_mul_right N _)).1 (by rwa [add_comm] at h2j)
    obtain ⟨c, hc⟩ := hd
    have hc1 : c = 1 := by
      rcases Nat.lt_or_ge c 2 with h | h
      · interval_cases c <;> omega
      · nlinarith
    rw [hc1, mul_one] at hc
    exact hc.symm
  · rw [hj, ← hFr, ← hFr, ← pow_mod_orderOf, hord]

/-- **One same-factor component** (`family:odd-image`): `V_{d₁}^{[r₁]} ⊗ V_{d₂}^{[r₂]}`
decomposes as `S ⊕ ⊕_j R_j`. -/
theorem comp_decomp (hp : p ≠ 2) (F : ClForm K n) (hV : F.Valid) (hf : OddFactorFacts p F)
    (hc : ChainProps F (p ∣ n)) (π : D →* F.derived) (hπ : Function.Surjective π)
    (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) :
    HasDecomp (compRep p F π r₁ d₁ r₂ d₂) ((conjRep F).comp π) (adjM F) (p ∣ n) := by
  obtain ⟨N', -, hN⟩ := FiniteField.card K p
  set N : ℕ := (N' : ℕ)
  have hN1 : 1 ≤ N := N'.pos
  have hlog : Nat.log p (Fintype.card K) = N := by
    rw [hN, Nat.log_pow (Fact.out : p.Prime).one_lt]
  by_cases ht : r₁ ≡ r₂ [MOD Cited.twistPeriod p F]
  swap
  · exact twist_decomp F hf π hπ r₁ d₁ r₂ d₂ ht
  set s := (N - 1) * r₁
  have hs1 : r₁ + s = 0 + N * r₁ := by
    obtain ⟨N₀, hN₀⟩ : ∃ N₀, N = N₀ + 1 := ⟨N - 1, by omega⟩
    simp only [s, hN₀, Nat.add_sub_cancel]
    ring
  set δ := (r₂ + s) % N
  have hs2 : r₂ + s = δ + N * ((r₂ + s) / N) := (Nat.mod_add_div _ _).symm
  have hred : HasDecomp (compRep p F π 0 d₁ δ d₂) ((conjRep F).comp π) (adjM F) (p ∣ n) →
      HasDecomp (compRep p F π r₁ d₁ r₂ d₂) ((conjRep F).comp π) (adjM F) (p ∣ n) := by
    intro h
    refine HasDecomp.pair_map (iterateFrobeniusEquiv K p s) (fun g => ?_) (fun g => ?_) h
    · simp only [MonoidHom.comp_apply, Cited.clBasicHom, Subgroup.coe_subtype]
      rw [coe_iterateFrobeniusEquiv, twistDual_map_frob, hs1, twistDualHom_add_period hN]
    · simp only [MonoidHom.comp_apply, Cited.clBasicHom, Subgroup.coe_subtype]
      rw [coe_iterateFrobeniusEquiv, twistDual_map_frob, hs2, twistDualHom_add_period hN]
  apply hred
  -- `r₂ + s ≡ r₁ + s ≡ 0` modulo the twist period
  have hmodT : (r₂ + s) % Cited.twistPeriod p F = 0 := by
    have h1 : (r₁ + s) % Cited.twistPeriod p F = (r₂ + s) % Cited.twistPeriod p F :=
      Nat.ModEq.add_right s ht
    rw [← h1, hs1, zero_add]
    cases F <;> simp only [Cited.twistPeriod, hlog]
    · exact Nat.mul_mod_right N r₁
    · exact Nat.mul_mod_right N r₁
    · obtain ⟨hσ, hσσ, -, -⟩ := hV
      obtain ⟨f, hNf, -⟩ := sigma_frob _ hσ hσσ hN
      rw [hNf, Nat.mul_div_cancel_left _ (by norm_num), show 2 * f * r₁ = f * (2 * r₁) by ring]
      exact Nat.mul_mod_right f _
    · exact Nat.mul_mod_right N r₁
  cases F with
  | unitary σ H =>
    obtain ⟨hσ, hσσ, hH, hdet⟩ := id hV
    obtain ⟨f, hNf, hσf⟩ := sigma_frob _ hσ hσσ hN
    have hT : Cited.twistPeriod p (.unitary σ H : ClForm K n) = f := by
      simp only [Cited.twistPeriod, hlog, hNf]
      omega
    rw [hT] at hmodT
    have hf0 : 0 < f := by omega
    have hδf : δ % f = 0 := by
      simp only [δ, hNf]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left f 2)]
      exact hmodT
    have hδlt : δ < 2 * f := hNf ▸ Nat.mod_lt _ (by omega)
    have hdiv := Nat.div_add_mod δ f
    have hq : δ / f < 2 := (Nat.div_lt_iff_lt_mul hf0).2 (by linarith)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq0 | hq1
    · have hq0 : δ / f = 0 := Nat.lt_one_iff.1 hq0
      have : δ = 0 := by rw [hq0, hδf] at hdiv; omega
      rw [this]
      exact zero_decomp hp _ hV hf hc π hπ d₁ d₂
    · have : δ = f := by rw [hq1, hδf] at hdiv; omega
      rw [this]
      exact su_flip σ H hdet π f hσf d₁ d₂ (zero_decomp hp _ hV hf hc π hπ d₁ (!d₂))
  | linear =>
    have : δ = 0 := by simpa [Cited.twistPeriod, hlog] using hmodT
    rw [this]
    exact zero_decomp hp _ hV hf hc π hπ d₁ d₂
  | symplectic J =>
    have : δ = 0 := by simpa [Cited.twistPeriod, hlog] using hmodT
    rw [this]
    exact zero_decomp hp _ hV hf hc π hπ d₁ d₂
  | orthogonal Q =>
    have : δ = 0 := by simpa [Cited.twistPeriod, hlog] using hmodT
    rw [this]
    exact zero_decomp hp _ hV hf hc π hπ d₁ d₂

end GroupIso.Classical.W4OddR
