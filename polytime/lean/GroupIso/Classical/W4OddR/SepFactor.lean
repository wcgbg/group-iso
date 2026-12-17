import GroupIso.Classical.W4OddR.Separate
import GroupIso.Classical.P6bC2Adj.Joint

/-!
# The matrix modules `M_i` separate from the rest of `End_K(V_i)`

A helper for `chain_injectives_injective` (`family:chain-injectives`, `family:matrix-enveloping-algebras-injective-quotients`). The
enveloping algebra `A` of `chain_injectives_injective` is that of the joint conjugation action on
the full matrix spaces `⊕_i Mat(n_i, K_i)`, not only on `⊕_i M_i`. Following `family:odd-image` (the remaining nontrivial simple types give separate semisimple factors, by the
two-sided Chinese remainder theorem), an element `z ∈ A` acts as the identity on `⊕_i M_i` and
kills everything an element of `A` vanishing on `⊕_i M_i` can produce (`exists_joint_sep`):

* `SL`: `M = Mat(n, K)`; `SU`: `Mat(n, K)` is the `K`-span of the Hermitian matrices
  (`P6bC2Adj.exists_adjM_decomp`) and `A` is `K`-linear, so nothing is left;
* `Sp`, `Ω`: `Mat(n, K) = M ⊕ Sk` with `Sk` the form-anti-self-adjoint matrices, absolutely
  irreducible (`OddFactorFacts.formAdjoint`) of dimension different from `dim H`; the separation
  `W4OddR.exists_sep` over `K` gives an element of `Span_K ρ(D)` that is the identity on `Sk` and
  kills `H`, and a root element `1 + s N` (with `N Sk N ≠ 0`, `sp_root_sk`, `omega_root_sk`)
  brings it into the prime-field augmentation ideal (`c • (X ↦ N X N)` lies there for every `c`).
  Its cube is the identity on `Sk` and kills `M` (`formSep`).

All proved, from the cited facts `OddFactorFacts` passed as hypotheses.
-/

namespace GroupIso.Classical.W4OddR

open GroupIso.Classical Matrix

section Generic

variable {K : Type} [Field K] {n : ℕ}

/-- The augmentation ideal maps `M` into `M₀`. -/
theorem aug_mem_adjM0 (F : ClForm K n) (hV : F.Valid)
    {A : Module.End ℤ (Matrix (Fin n) (Fin n) K)} (hA : A ∈ conjAugIdeal F)
    {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ adjM F) : A X ∈ adjM0 F := by
  induction hA using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    refine (P6bOddImg.mem_adjM0 F).2 ⟨sub_mem (conjRep_mem_adjM F hV g hX) hX, ?_⟩
    simp [P6bOddImg.trace_conjRep]
  | zero => simp
  | add x y _ _ hx hy => rw [LinearMap.add_apply]; exact add_mem hx hy
  | neg x _ hx => rw [LinearMap.neg_apply]; exact neg_mem hx

/-- The augmentation ideal kills the scalar line. -/
theorem aug_scalM (F : ClForm K n) {A : Module.End ℤ (Matrix (Fin n) (Fin n) K)}
    (hA : A ∈ conjAugIdeal F) {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ scalM F) : A X = 0 := by
  induction hA using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    rw [LinearMap.sub_apply, scalM_le_fixedSub F hX g, one_apply_eq_self, sub_self]
  | zero => rfl
  | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
  | neg x _ hx => rw [LinearMap.neg_apply, hx, neg_zero]

theorem aug_le_envFp (F : ClForm K n) : conjAugIdeal F ≤ envFp (conjRep F) :=
  (AddSubgroup.closure_le _).2 fun _ ⟨g, hg⟩ => hg ▸
    sub_mem (AddSubgroup.subset_closure ⟨g, rfl⟩) (P6bC2Adj.one_mem_envFp _)

/-- Elements of the prime-field enveloping algebra are `K`-linear. -/
theorem envFp_smul (F : ClForm K n) {β : Module.End ℤ (Matrix (Fin n) (Fin n) K)}
    (hβ : β ∈ envFp (conjRep F)) (c : K) (X : Matrix (Fin n) (Fin n) K) :
    β (c • X) = c • β X := by
  induction hβ using AddSubgroup.closure_induction with
  | mem y hy => obtain ⟨g, rfl⟩ := hy; exact P6bOddImg.conjRep_smul F g c X
  | zero => simp
  | add x y _ _ hx hy => rw [LinearMap.add_apply, LinearMap.add_apply, hx, hy, smul_add]
  | neg x _ hx => rw [LinearMap.neg_apply, LinearMap.neg_apply, hx, smul_neg]

theorem mem_formAdjKer_add {B X : Matrix (Fin n) (Fin n) K} :
    X ∈ LinearMap.ker (Cited.formAdjEnd B + 1) ↔ B⁻¹ * Xᵀ * B = -X := by
  simp [Cited.formAdjEnd, add_eq_zero_iff_eq_neg]

/-- The form adjoint is an involution for a symmetric or skew Gram matrix. -/
theorem formAdj_formAdj {B : Matrix (Fin n) (Fin n) K} (hB : IsUnit B.det) (hBT : Bᵀ = B ∨ Bᵀ = -B)
    (X : Matrix (Fin n) (Fin n) K) : B⁻¹ * (B⁻¹ * Xᵀ * B)ᵀ * B = X := by
  have hBi : (B⁻¹)ᵀ * Bᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv _ hB, transpose_one]
  rw [transpose_mul, transpose_mul, transpose_transpose]
  rcases hBT with h | h
  · rw [h] at hBi ⊢
    calc B⁻¹ * (B * (X * B⁻¹ᵀ)) * B = (B⁻¹ * B) * X * (B⁻¹ᵀ * B) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [nonsing_inv_mul _ hB, hBi, Matrix.one_mul, Matrix.mul_one]
  · rw [h, Matrix.mul_neg, ← neg_mul] at hBi
    rw [h]
    calc B⁻¹ * (-B * (X * B⁻¹ᵀ)) * B = -((B⁻¹ * B) * X * (B⁻¹ᵀ * B)) := by
          simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
      _ = X := by
          rw [nonsing_inv_mul _ hB, Matrix.one_mul, show B⁻¹ᵀ * B = -1 by
            rw [← neg_neg (B⁻¹ᵀ * B), ← Matrix.neg_mul, hBi], Matrix.mul_neg, Matrix.mul_one,
            neg_neg]

/-- `Mat(n, K) = M ⊕ Sk` for the form adjoint `X ↦ B⁻¹ Xᵀ B` (`2` invertible). -/
theorem formAdj_decomp (h2 : (2 : K) ≠ 0) {B : Matrix (Fin n) (Fin n) K} (hB : IsUnit B.det)
    (hBT : Bᵀ = B ∨ Bᵀ = -B) (X : Matrix (Fin n) (Fin n) K) :
    ∃ m s, B⁻¹ * mᵀ * B = m ∧ B⁻¹ * sᵀ * B = -s ∧ X = m + s := by
  set τX := B⁻¹ * Xᵀ * B
  have hττ : B⁻¹ * τXᵀ * B = X := formAdj_formAdj hB hBT X
  refine ⟨(2 : K)⁻¹ • (X + τX), (2 : K)⁻¹ • (X - τX), ?_, ?_, ?_⟩
  · simp only [transpose_smul, transpose_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, hττ]
    rw [add_comm]
  · simp only [transpose_smul, transpose_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, hττ, ← smul_neg, neg_sub, τX]
  · rw [← smul_add, add_add_sub_cancel, ← two_smul K X, smul_smul, inv_mul_cancel₀ h2, one_smul]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Separation for a symplectic or orthogonal factor** (`family:odd-image`): with
`Mat(n, K) = M ⊕ Sk` (`M`, `Sk` the form-self-adjoint and form-anti-self-adjoint matrices of the
Gram matrix `B`), some `y` in the augmentation ideal kills `M` and is the identity on `Sk`; hence an
element of the prime-field enveloping algebra that vanishes on `M` takes values on which `y` is the
identity. Inputs: the absolute irreducibility of `H = M₀/K I` and of `Sk` (`hH`, `hSk`, from
`OddFactorFacts.formAdjoint`), their dimensions (`hdim`), and a square-zero `N` whose root elements
lie in the group (`hfour`) with `N Y N ≠ 0` for some `Y ∈ Sk`. -/
theorem formSep (hp : p ≠ 2) (F : ClForm K n) (hV : F.Valid) (B : Matrix (Fin n) (Fin n) K)
    (hB : IsUnit B.det) (hBT : Bᵀ = B ∨ Bᵀ = -B) (hadj : ∀ X, X ∈ adjM F ↔ B⁻¹ * Xᵀ * B = X)
    (hH : Cited.IsAbsIrredSubquot (Cited.clPairRep p F 0 false 0 true)
      (LinearMap.ker (Cited.formAdjEnd B - 1) ⊓ Cited.traceZeroSub)
      (LinearMap.ker (Cited.formAdjEnd B - 1) ⊓ Cited.traceZeroSub ⊓ Cited.scalarLine))
    (hSk : Cited.IsAbsIrredSubquot (Cited.clPairRep p F 0 false 0 true)
      (LinearMap.ker (Cited.formAdjEnd B + 1)) ⊥)
    (hdim : Module.finrank K (LinearMap.ker (Cited.formAdjEnd B + 1)) +
        Module.finrank K (LinearMap.ker (Cited.formAdjEnd B - 1) ⊓ Cited.traceZeroSub ⊓
          Cited.scalarLine : Submodule K (Matrix (Fin n) (Fin n) K)) ≠
      Module.finrank K (LinearMap.ker (Cited.formAdjEnd B - 1) ⊓ Cited.traceZeroSub :
        Submodule K (Matrix (Fin n) (Fin n) K)))
    (Nm : Matrix (Fin n) (Fin n) K)
    (hfour : ∀ c : K, ∃ g₁ g₂ g₃ : F.derived, ∀ X,
      conjRep F g₁ X - conjRep F g₂ X - conjRep F g₃ X + X = c • (Nm * X * Nm))
    (Y : Matrix (Fin n) (Fin n) K) (hY : B⁻¹ * Yᵀ * B = -Y) (hNY : Nm * Y * Nm ≠ 0) :
    ∃ y ∈ conjAugIdeal F, (∀ X ∈ adjM F, y X = 0) ∧
      ∀ β ∈ envFp (conjRep F), (∀ X ∈ adjM F, β X = 0) → ∀ X, y (β X) = β X := by
  classical
  set ρK := Cited.clPairRep p F 0 false 0 true
  have hρ : ∀ g X, ρK g X = conjRep F g X := fun g X => P6bOddImg.clPairRep_zero F g X
  have hρZ : ∀ g, (ρK g).restrictScalars ℤ = conjRep F g := fun g =>
    LinearMap.ext fun X => hρ g X
  set Sk : Submodule K (Matrix (Fin n) (Fin n) K) := LinearMap.ker (Cited.formAdjEnd B + 1)
  -- the separating element over `K`
  obtain ⟨a₀, ha₀, ha₀N, ha₀S⟩ := exists_sep hSk hH hdim
  -- the sandwich `X ↦ N X N`
  obtain ⟨g₁, g₂, g₃, h1⟩ := hfour 1
  set s₀ : Module.End K (Matrix (Fin n) (Fin n) K) := ρK g₁ - ρK g₂ - ρK g₃ + 1
  have hs₀A : s₀ ∈ envAlg ρK :=
    add_mem (sub_mem (sub_mem (Submodule.subset_span ⟨g₁, rfl⟩)
      (Submodule.subset_span ⟨g₂, rfl⟩)) (Submodule.subset_span ⟨g₃, rfl⟩)) (one_mem_envAlg ρK)
  have hs₀ : ∀ X, s₀ X = Nm * X * Nm := fun X => by
    have := h1 X
    rw [one_smul] at this
    simp only [s₀, LinearMap.add_apply, LinearMap.sub_apply, hρ, one_apply_eq_self, this]
  have hYS : Y ∈ Sk := mem_formAdjKer_add.2 hY
  obtain ⟨m, a, b, ha, hb, hab⟩ := exists_spread hSk
    (fun x hx => envAlg_apply_mem hSk.2.1 hs₀A hx)
    (fun x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]) hYS
    (by rw [Submodule.mem_bot, hs₀]; exact hNY)
  set y' : Module.End K (Matrix (Fin n) (Fin n) K) := a₀ * ∑ k, a k * s₀ * b k
  -- `y'` kills `H` and is the identity on `Sk`
  have hmemN : ∀ X ∈ adjM0 F, X ∈ (LinearMap.ker (Cited.formAdjEnd B - 1) ⊓ Cited.traceZeroSub :
      Submodule K (Matrix (Fin n) (Fin n) K)) := fun X hX =>
    ⟨P6bOddImg.mem_formAdjKer.2 ((hadj X).1 ((P6bOddImg.mem_adjM0 F).1 hX).1),
      P6bOddImg.mem_traceZeroSub.2 ((P6bOddImg.mem_adjM0 F).1 hX).2⟩
  have hy'N : ∀ X ∈ adjM0 F, y' X ∈ scalM F := by
    intro X hX
    have h := ha₀N _ (envAlg_apply_mem hH.2.1 (sum_mul_mem ha hb hs₀A) (hmemN X hX))
    obtain ⟨⟨hk, -⟩, hl⟩ := h
    obtain ⟨c, hc⟩ := P6bOddImg.mem_scalarLine.1 hl
    exact (P6bOddImg.mem_scalM F).2 ⟨(hadj _).2 (P6bOddImg.mem_formAdjKer.1 hk), c, hc⟩
  have hy'S : ∀ X ∈ Sk, y' X = X := by
    intro X hX
    have h := hab X hX
    rw [Submodule.mem_bot, sub_eq_zero] at h
    simp only [y', mul_apply_eq_comp, h, ha₀S X hX]
  -- `y'` lies in the prime-field augmentation ideal
  have hcs : ∀ c : K, (c • s₀).restrictScalars ℤ ∈ conjAugIdeal F := by
    intro c
    obtain ⟨g₁', g₂', g₃', h⟩ := hfour c
    have e : (c • s₀).restrictScalars ℤ =
        conjRep F g₁' - conjRep F g₂' - conjRep F g₃' + 1 := by
      refine LinearMap.ext fun X => ?_
      simp only [LinearMap.restrictScalars_apply, LinearMap.smul_apply, hs₀,
        LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self, h X]
    rw [e]
    exact P6bOddImg.four_mem_aug F _ _ _
  have hright : ∀ b ∈ envAlg ρK, ∀ (g : F.derived) (c : K),
      (ρK g * (c • s₀) * b).restrictScalars ℤ ∈ conjAugIdeal F := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      intro g c
      have e : (ρK g * (c • s₀) * ρK h).restrictScalars ℤ =
          conjRep F g * (c • s₀).restrictScalars ℤ * conjRep F h := by
        rw [← hρZ, ← hρZ]; rfl
      rw [e]
      exact P6bOddImg.aug_mul_right F h (P6bOddImg.aug_mul_left F g (hcs c))
    | zero => intro g c; rw [mul_zero]; exact zero_mem _
    | add x z _ _ hx hz =>
      intro g c
      rw [mul_add, LinearMap.restrictScalars_add]
      exact add_mem (hx g c) (hz g c)
    | smul d x _ hx =>
      intro g c
      have e : ρK g * (c • s₀) * (d • x) = ρK g * ((d * c) • s₀) * x := by
        simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [e]
      exact hx g (d * c)
  have hboth : ∀ a ∈ envAlg ρK, ∀ b ∈ envAlg ρK, ∀ c : K,
      (a * (c • s₀) * b).restrictScalars ℤ ∈ conjAugIdeal F := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact fun b hb c => hright b hb g c
    | zero => intro b _ c; rw [zero_mul, zero_mul]; exact zero_mem _
    | add x z _ _ hx hz =>
      intro b hb c
      rw [add_mul, add_mul, LinearMap.restrictScalars_add]
      exact add_mem (hx b hb c) (hz b hb c)
    | smul d x _ hx =>
      intro b hb c
      have e : (d • x) * (c • s₀) * b = x * ((d * c) • s₀) * b := by
        simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm c d]
      rw [e]
      exact hx b hb (d * c)
  set yZ : Module.End ℤ (Matrix (Fin n) (Fin n) K) := y'.restrictScalars ℤ
  have hyZ : yZ ∈ conjAugIdeal F := by
    have e : yZ = ∑ k, ((a₀ * a k) * ((1 : K) • s₀) * b k).restrictScalars ℤ := by
      refine LinearMap.ext fun X => ?_
      simp only [yZ, y', LinearMap.restrictScalars_apply, LinearMap.sum_apply, mul_apply_eq_comp,
        one_smul, map_sum]
    rw [e]
    exact sum_mem fun k _ => hboth _ (envAlg_mul_mem ha₀ (ha k)) _ (hb k) 1
  have hyZE := aug_le_envFp F hyZ
  refine ⟨yZ * yZ * yZ, P6bOddImg.aug_mul_envFp F (P6bOddImg.aug_mul_envFp F hyZ hyZE) hyZE,
    fun X hX => ?_, fun β hβ hβ0 X => ?_⟩
  · -- `y = y'³` kills `M`: `M → M₀ → K I → 0`
    have h1 : yZ X ∈ adjM0 F := aug_mem_adjM0 F hV hyZ hX
    have h2 : yZ (yZ X) ∈ scalM F := hy'N _ h1
    simp only [mul_apply_eq_comp]
    exact aug_scalM F hyZ h2
  · -- `X = m + s` with `m ∈ M`, `s ∈ Sk`
    obtain ⟨mX, sX, hm, hs, hXms⟩ := formAdj_decomp (P6bOddImg.two_ne_zero' hp) hB hBT X
    have hβX : β X = β sX := by rw [hXms, map_add, hβ0 _ ((hadj _).2 hm), zero_add]
    have hSkinv : IsInv (conjRep F) Sk.toAddSubgroup := fun g x hx => by
      rw [← hρ]; exact hSk.2.1 g x hx
    have hβs : β sX ∈ Sk :=
      P6bOddImg.envFp_apply_mem _ hSkinv hβ (mem_formAdjKer_add.2 hs)
    rw [hβX]
    simp only [mul_apply_eq_comp]
    have e : yZ (β sX) = β sX := hy'S _ hβs
    rw [e, e, e]

end Generic

section Dim

variable {K : Type} [Field K] [Fintype K] {n : ℕ} {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The dimension condition of `formSep`: with `dim M = dim H + 2`, `dim M₀ = dim H + 1`,
`dim (M₀ ∩ K I) = 1` (`p ∣ n`) and `dim M + dim Sk = n²`, it reduces to `n² ≠ 2 dim H + 2`. -/
theorem formDim (hp : p ≠ 2) (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (hdiv : p ∣ n)
    (hK : ∀ c, c ∈ defField F) (B : Matrix (Fin n) (Fin n) K) (hB : IsUnit B.det)
    (hBT : Bᵀ = B ∨ Bᵀ = -B) (hadj : ∀ X, X ∈ adjM F ↔ B⁻¹ * Xᵀ * B = X)
    (harith : n * n ≠ 2 * adjDimH F + 2) :
    Module.finrank K (LinearMap.ker (Cited.formAdjEnd B + 1)) +
        Module.finrank K (LinearMap.ker (Cited.formAdjEnd B - 1) ⊓ Cited.traceZeroSub ⊓
          Cited.scalarLine : Submodule K (Matrix (Fin n) (Fin n) K)) ≠
      Module.finrank K (LinearMap.ker (Cited.formAdjEnd B - 1) ⊓ Cited.traceZeroSub :
        Submodule K (Matrix (Fin n) (Fin n) K)) := by
  classical
  have h2 : (2 : K) ≠ 0 := P6bOddImg.two_ne_zero' hp
  have hn : 0 < n := by have := hS.1; omega
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hdef : Nat.card (defField F) = Nat.card K := by
    rw [Set.eq_univ_of_forall hK, Nat.card_univ]
  set Mk : Submodule K (Matrix (Fin n) (Fin n) K) := LinearMap.ker (Cited.formAdjEnd B - 1)
  set Sk : Submodule K (Matrix (Fin n) (Fin n) K) := LinearMap.ker (Cited.formAdjEnd B + 1)
  have hfin : ∀ (V : Submodule K (Matrix (Fin n) (Fin n) K)) (A : AddSubgroup _) (d : ℕ),
      (∀ X, X ∈ V ↔ X ∈ A) → Nat.card A = Nat.card K ^ d → Module.finrank K V = d := by
    intro V A d hVA hA
    have h := Module.natCard_eq_pow_finrank (K := K) (V := V)
    rw [Nat.card_congr (Equiv.subtypeEquivRight hVA), hA] at h
    exact (Nat.pow_right_injective hq h).symm
  have hMk : Module.finrank K Mk = adjDimH F + 2 := by
    refine hfin Mk (adjM F) _ (fun X => by rw [hadj]; exact P6bOddImg.mem_formAdjKer) ?_
    rw [P6bOddImg.card_adjM_pow h2 F hV hS, hdef]
  have hN : Module.finrank K (Mk ⊓ Cited.traceZeroSub :
      Submodule K (Matrix (Fin n) (Fin n) K)) = adjDimH F + 1 := by
    refine hfin _ (adjM0 F) _ (fun X => ?_) ?_
    · rw [Submodule.mem_inf, P6bOddImg.mem_formAdjKer, P6bOddImg.mem_traceZeroSub,
        P6bOddImg.mem_adjM0, hadj]
    · rw [P6bOddImg.chain_card' h2 F hV hS, P6bOddImg.card_scalM F hV hn, hdef]
  have hP : Module.finrank K (Mk ⊓ Cited.traceZeroSub ⊓ Cited.scalarLine :
      Submodule K (Matrix (Fin n) (Fin n) K)) = 1 := by
    refine hfin _ (scalM F) _ (fun X => ?_) ?_
    · rw [Submodule.mem_inf, Submodule.mem_inf, P6bOddImg.mem_formAdjKer,
        P6bOddImg.mem_traceZeroSub, P6bOddImg.mem_scalarLine, P6bOddImg.mem_scalM, hadj]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, c, rfl⟩
        exact ⟨⟨h1, P6bOddImg.trace_scalar_of_dvd hdiv c⟩, c, rfl⟩
    · rw [P6bOddImg.card_scalM F hV hn, hdef, pow_one]
  have hsum : Module.finrank K Mk + Module.finrank K Sk = n * n := by
    have hsup : Mk ⊔ Sk = ⊤ := by
      refine eq_top_iff.2 fun X _ => ?_
      obtain ⟨m, s, hm, hs, rfl⟩ := formAdj_decomp h2 hB hBT X
      exact Submodule.add_mem_sup (P6bOddImg.mem_formAdjKer.2 hm) (mem_formAdjKer_add.2 hs)
    have hinf : Mk ⊓ Sk = ⊥ := by
      refine eq_bot_iff.2 fun X hX => ?_
      have h1 := P6bOddImg.mem_formAdjKer.1 hX.1
      have h3 := mem_formAdjKer_add.1 hX.2
      rw [h1] at h3
      rw [Submodule.mem_bot]
      have h4 : (2 : K) • X = 0 := by rw [two_smul]; nth_rw 1 [h3]; exact neg_add_cancel X
      exact (smul_eq_zero.1 h4).resolve_left h2
    have := Submodule.finrank_sup_add_finrank_inf_eq Mk Sk
    rw [hsup, hinf, finrank_top, finrank_bot, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self] at this
    omega
  rw [hN, hP]
  omega

end Dim

section Roots

open GroupIso.MatrixGroup GroupIso.MatrixGroup.LCCent P6bOddImg

variable {K : Type} [Field K] {n : ℕ}

/-- **A root element of `Sp(J)` acting nontrivially on `Sk`** (as `P6bOddImg.sp_root`): for the
same `N = u ⟨w, ·⟩ + w ⟨u, ·⟩`, the form-anti-self-adjoint `Y = c ⟨a, ·⟩ + a ⟨c, ·⟩` has
`tr(Y N Y N) = 2`. -/
theorem sp_root_sk (h2 : (2 : K) ≠ 0) (J : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.symplectic J).Valid) (hW : (ClForm.symplectic J).WittGE 32) :
    ∃ (N : Matrix (Fin n) (Fin n) K) (hN : N * N = 0), (∀ s, rootUnit N hN s ∈ spG J) ∧
      ∃ Y : Matrix (Fin n) (Fin n) K, J⁻¹ * Yᵀ * J = -Y ∧ trace (Y * (N * Y * N)) ≠ 0 := by
  obtain ⟨hskew, hdiag, hdet⟩ := hV
  obtain ⟨U, hU, hUi⟩ := hW
  have hdetT : IsUnit Jᵀ.det := by rwa [det_transpose]
  have halt : ∀ x : Fin n → K, x ⬝ᵥ J *ᵥ x = 0 := dot_self_alt hskew hdiag
  obtain ⟨u, huU, w, hwU, huw⟩ := exists_indep_pair (U := U) (by omega)
  have huw' : u ⬝ᵥ J *ᵥ w = 0 := hUi u huU w hwU
  have hwu' : w ⬝ᵥ J *ᵥ u = 0 := hUi w hwU u huU
  have huu : u ⬝ᵥ J *ᵥ u = 0 := halt u
  have hww : w ⬝ᵥ J *ᵥ w = 0 := halt w
  obtain ⟨a, ha⟩ := dual_vec hdetT huw ![1, 0]
  have hau : a ⬝ᵥ J *ᵥ u = 1 := by rw [← dot_transpose]; exact ha 0
  have haw : a ⬝ᵥ J *ᵥ w = 0 := by rw [← dot_transpose]; exact ha 1
  have hua : u ⬝ᵥ J *ᵥ a = -1 := by rw [dot_skew hskew, hau]
  have hwa : w ⬝ᵥ J *ᵥ a = 0 := by rw [dot_skew hskew, haw, neg_zero]
  have hind : LinearIndependent K ![a, u, w] := by
    refine linearIndependent_finCons.2 ⟨huw, notMem_span_of_form J _ u a (fun i => ?_) ?_⟩
    · fin_cases i
      · exact huu
      · exact huw'
    · rw [hua]; norm_num
  obtain ⟨c, hc⟩ := dual_vec hdetT hind ![0, 0, -1]
  have hca : c ⬝ᵥ J *ᵥ a = 0 := by rw [← dot_transpose]; exact hc 0
  have hcu : c ⬝ᵥ J *ᵥ u = 0 := by rw [← dot_transpose]; exact hc 1
  have hcw : c ⬝ᵥ J *ᵥ w = -1 := by rw [← dot_transpose]; exact hc 2
  have hac : a ⬝ᵥ J *ᵥ c = 0 := by rw [dot_skew hskew, hca, neg_zero]
  have huc : u ⬝ᵥ J *ᵥ c = 0 := by rw [dot_skew hskew, hcu, neg_zero]
  have hwc : w ⬝ᵥ J *ᵥ c = 1 := by rw [dot_skew hskew, hcw, neg_neg]
  have haa : a ⬝ᵥ J *ᵥ a = 0 := halt a
  have hcc : c ⬝ᵥ J *ᵥ c = 0 := halt c
  set N := br J u w + br J w u
  have hN : N * N = 0 := by
    simp only [N, Matrix.mul_add, Matrix.add_mul, br_mul_br, huu, hww, huw', hwu', zero_smul,
      add_zero]
  refine ⟨N, hN, fun r => ?_, br J c a + br J a c, ?_, ?_⟩
  · show (((rootUnit N hN r : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ *
      J * ((rootUnit N hN r : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = J
    rw [rootUnit_val, show (1 + r • N).map (RingHom.id K) = 1 + r • N from by ext; rfl]
    refine mat_eq_of_dot fun x y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hxu : x ⬝ᵥ J *ᵥ u = -(u ⬝ᵥ J *ᵥ x) := dot_skew hskew x u
    have hxw : x ⬝ᵥ J *ᵥ w = -(w ⬝ᵥ J *ᵥ x) := dot_skew hskew x w
    simp only [N, add_mulVec, one_mulVec, smul_mulVec, br_mulVec, mulVec_add, mulVec_smul,
      dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hxu, hxw,
      huu, hww, huw', hwu']
    ring
  · have hT : ∀ x y : Fin n → K, J⁻¹ * (br J x y)ᵀ * J = -br J y x := fun x y => by
      rw [br, transpose_vecMulVec, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hskew,
        neg_mulVec, mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, br,
        neg_vecMulVec]
    rw [transpose_add, Matrix.mul_add, Matrix.add_mul, hT, hT]
    abel
  · simp only [N, Matrix.mul_add, Matrix.add_mul, br_mul_br, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, trace_add, trace_smul, trace_br, hau, haw, hua, hwa, hcu, hcw, huc, hwc,
      smul_eq_mul]
    norm_num
    exact h2

/-- **A root element of `Ω(Q)` acting nontrivially on `Sk`** (as `P6bOddImg.omega_root`): for the
same Siegel `N = u b(v, ·) - v b(u, ·)`, the form-anti-self-adjoint `Y = c b(a, ·) - a b(c, ·)` has
`tr(Y N Y N) = 2`. -/
theorem omega_root_sk (h2 : (2 : K) ≠ 0) (Q : QuadraticForm K (Fin n → K))
    (hV : (ClForm.orthogonal Q).Valid) (hW : (ClForm.orthogonal Q).WittGE 32) :
    ∃ (N : Matrix (Fin n) (Fin n) K) (hN : N * N = 0), (∀ s, rootUnit N hN s ∈ omegaG Q) ∧
      ∃ Y : Matrix (Fin n) (Fin n) K, (pm Q)⁻¹ * Yᵀ * pm Q = -Y ∧
        trace (Y * (N * Y * N)) ≠ 0 := by
  obtain ⟨U, hU, hUQ⟩ := hW
  set G := pm Q
  have hGT : Gᵀ = G := pm_transpose Q
  have hdet : IsUnit G.det := isUnit_pm_det Q hV
  have hsymm : ∀ x y : Fin n → K, x ⬝ᵥ G *ᵥ y = y ⬝ᵥ G *ᵥ x := fun x y => by
    rw [← dot_transpose, hGT]
  have hUpol : ∀ x ∈ U, ∀ y ∈ U, x ⬝ᵥ G *ᵥ y = 0 := fun x hx y hy => by
    rw [dot_pm, QuadraticMap.polar, hUQ _ (U.add_mem hx hy), hUQ x hx, hUQ y hy, sub_zero,
      sub_zero]
  -- a matrix `M` with `Q(x) = xᵀ M x`, `M + Mᵀ = G`
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
  set M : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix₂' K B with hM
  have hBM : ∀ x y, x ⬝ᵥ M *ᵥ y = B x y := fun x y => by
    rw [← Matrix.toLinearMap₂'_apply', hM, Matrix.toLinearMap₂'_toMatrix']
  have hQM : ∀ x, quadForm M x = Q x := fun x => by
    rw [quadForm, hBM, ← hB]
    rfl
  have hMG : M + Mᵀ = G := by
    refine mat_eq_of_dot fun x y => ?_
    rw [dot_pm, QuadraticMap.polar, ← hQM, ← hQM, ← hQM]
    simp only [quadForm, add_mulVec, dotProduct_add, mulVec_add, add_dotProduct]
    rw [show x ⬝ᵥ Mᵀ *ᵥ y = y ⬝ᵥ M *ᵥ x from dot_transpose M y x]
    ring
  have hpol : ∀ x y, pol M x y = x ⬝ᵥ G *ᵥ y := fun x y => by rw [pol, hMG]
  have horth : oG Q = orthSub M := by
    ext g
    change (∀ v, Q _ = Q v) ↔ ∀ x, quadForm M _ = quadForm M x
    simp only [hQM]
  -- three independent singular vectors
  obtain ⟨v₀, hv₀, hv₀0⟩ := exists_ne_zero_of_finrank (W := U) (by omega)
  obtain ⟨u, huU, w, hwU, hind3⟩ := exists_indep_three (W := U) (by omega) hv₀0
  set v := v₀
  have huv : LinearIndependent K ![u, v] := (linearIndependent_finCons.1 hind3).1
  have huu : u ⬝ᵥ G *ᵥ u = 0 := hUpol u huU u huU
  have hvv : v ⬝ᵥ G *ᵥ v = 0 := hUpol v hv₀ v hv₀
  have huv' : u ⬝ᵥ G *ᵥ v = 0 := hUpol u huU v hv₀
  have hvu' : v ⬝ᵥ G *ᵥ u = 0 := hUpol v hv₀ u huU
  -- `x` with `b(w, x) = 1`, `b(u, x) = b(v, x) = 0`
  obtain ⟨x, hx⟩ := dual_vec hdet hind3 ![1, 0, 0]
  have hwx : w ⬝ᵥ G *ᵥ x = 1 := hx 0
  have hux : u ⬝ᵥ G *ᵥ x = 0 := hx 1
  have hvx : v ⬝ᵥ G *ᵥ x = 0 := hx 2
  -- `a`, `c`
  obtain ⟨a, ha⟩ := dual_vec hdet huv ![0, 1]
  have hua : u ⬝ᵥ G *ᵥ a = 0 := ha 0
  have hva : v ⬝ᵥ G *ᵥ a = 1 := ha 1
  have hind : LinearIndependent K ![a, u, v] := by
    refine linearIndependent_finCons.2 ⟨huv, notMem_span_of_form G _ v a (fun i => ?_) ?_⟩
    · fin_cases i
      · exact hvu'
      · exact hvv
    · rw [hva]; exact one_ne_zero
  obtain ⟨c, hc⟩ := dual_vec hdet hind ![0, 1, 0]
  have hac : a ⬝ᵥ G *ᵥ c = 0 := hc 0
  have huc : u ⬝ᵥ G *ᵥ c = 1 := hc 1
  have hvc : v ⬝ᵥ G *ᵥ c = 0 := hc 2
  have hau : a ⬝ᵥ G *ᵥ u = 0 := by rw [hsymm, hua]
  have hav : a ⬝ᵥ G *ᵥ v = 1 := by rw [hsymm, hva]
  have hca : c ⬝ᵥ G *ᵥ a = 0 := by rw [hsymm, hac]
  have hcu : c ⬝ᵥ G *ᵥ u = 1 := by rw [hsymm, huc]
  have hcv : c ⬝ᵥ G *ᵥ v = 0 := by rw [hsymm, hvc]
  set N := br G u v - br G v u
  have hN : N * N = 0 := by
    simp only [N, Matrix.mul_sub, Matrix.sub_mul, br_mul_br, huu, hvv, huv', hvu', zero_smul,
      sub_zero]
  refine ⟨N, hN, fun r => ?_, br G c a - br G a c, ?_, ?_⟩
  · -- the Siegel transformation `S(u, r v)`
    have hq : ∀ y ∈ U, quadForm M y = 0 := fun y hy => by rw [hQM]; exact hUQ y hy
    have hu : quadForm M u = 0 := hq u huU
    have hv : quadForm M (r • v) = 0 := hq _ (U.smul_mem r hv₀)
    have hw : quadForm M w = 0 := hq w hwU
    have huv₁ : pol M u (r • v) = 0 := by rw [hpol, mulVec_smul, dotProduct_smul, huv', smul_zero]
    have huw : pol M u w = 0 := by rw [hpol]; exact hUpol u huU w hwU
    have hvw : pol M (r • v) w = 0 := by
      rw [hpol, dotProduct_mulVec, smul_vecMul, smul_dotProduct, ← dotProduct_mulVec,
        hUpol v hv₀ w hwU, smul_zero]
    have hux' : pol M u x = 0 := by rw [hpol, hux]
    have hvx' : pol M (r • v) x = 0 := by
      rw [hpol, dotProduct_mulVec, smul_vecMul, smul_dotProduct, ← dotProduct_mulVec, hvx,
        smul_zero]
    have hwx' : pol M w x = 1 := by rw [hpol, hwx]
    have hmem := sieg_mem_omega hu hv hw huv₁ huw hvw hux' hvx' hwx'
    have e : rootUnit N hN r = siegGL hu hv huv₁ := by
      refine Units.ext ?_
      rw [rootUnit_val, siegGL_val, sieg, hMG]
      simp only [N, br, smul_sub, Matrix.smul_vecMul, vecMulVec_smul, smul_vecMulVec]
      abel
    rw [e]
    show siegGL hu hv huv₁ ∈ ⁅oG Q, oG Q⁆
    rw [horth]
    exact hmem
  · have hT : ∀ y z : Fin n → K, G⁻¹ * (br G y z)ᵀ * G = br G z y := fun y z => by
      rw [br, transpose_vecMulVec, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hGT,
        mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, br]
    rw [transpose_sub, Matrix.mul_sub, Matrix.sub_mul, hT, hT, neg_sub]
  · simp only [N, Matrix.mul_sub, Matrix.sub_mul, br_mul_br,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_sub, trace_smul, trace_br,
      hau, hav, hcu, hcv, hua, hva, huc, hvc, smul_eq_mul]
    norm_num
    exact h2

end Roots

section Factor

open P6bOddImg

variable {K : Type} [Field K] [Fintype K] {n : ℕ} {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fintype K] [Fact p.Prime] [CharP K p] in
/-- The four-term identity for root elements over every scalar (as in `P6bOddImg.rootData`). -/
theorem four_of_root (h2 : (2 : K) ≠ 0) (F : ClForm K n) (Nm : Matrix (Fin n) (Fin n) K)
    (hN : Nm * Nm = 0) (hmem : ∀ s, rootUnit Nm hN s ∈ F.derived) (c : K) :
    ∃ g₁ g₂ g₃ : F.derived, ∀ X,
      conjRep F g₁ X - conjRep F g₂ X - conjRep F g₃ X + X = c • (Nm * X * Nm) := by
  obtain ⟨g₁, g₂, g₃, h⟩ := root_four F.derived Nm hN Set.univ (fun s _ => hmem s)
    (a := -c / 2) (b := 1) trivial trivial trivial
  refine ⟨g₁, g₂, g₃, fun X => ?_⟩
  have := h X
  rw [show -(2 * (-c / 2) * 1) = c by field_simp] at this
  exact this

omit [Fintype K] [Fact p.Prime] [CharP K p] in
theorem ne_zero_of_trace {Nm Y : Matrix (Fin n) (Fin n) K} (h : trace (Y * (Nm * Y * Nm)) ≠ 0) :
    Nm * Y * Nm ≠ 0 := fun h0 => h (by rw [h0, Matrix.mul_zero, trace_zero])

/-- **Separation for one factor** (`family:odd-image`), `p` odd, `p ∣ n`: some `y` in the
augmentation ideal kills `M` and is the identity on the values of every element of the
prime-field enveloping algebra that vanishes on `M`. For `SL` and `SU`, `y = 0` (`Mat(n, K)` is
`M`, resp. the `K`-span of `M`); for `Sp` and `Ω`, `formSep`. -/
theorem factorSep (hp : p ≠ 2) (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (hdiv : p ∣ n)
    (hf : OddFactorFacts p F) :
    ∃ y ∈ conjAugIdeal F, (∀ X ∈ adjM F, y X = 0) ∧
      ∀ β ∈ envFp (conjRep F), (∀ X ∈ adjM F, β X = 0) → ∀ X, y (β X) = β X := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero' hp
  have hn : 64 ≤ n := hS.1
  cases F with
  | linear =>
    refine ⟨0, zero_mem _, fun _ _ => rfl, fun β _ hβ0 X => ?_⟩
    rw [hβ0 X (AddSubgroup.mem_top _)]
    rfl
  | unitary σ H =>
    refine ⟨0, zero_mem _, fun _ _ => rfl, fun β hβ hβ0 X => ?_⟩
    obtain ⟨α, α', S, T, hS', hT', rfl⟩ := P6bC2Adj.exists_adjM_decomp σ H hV X
    rw [map_add, envFp_smul _ hβ, envFp_smul _ hβ, hβ0 S hS', hβ0 T hT', smul_zero, smul_zero,
      add_zero]
    rfl
  | symplectic J =>
    have hadj : ∀ X, X ∈ adjM (.symplectic J) ↔ J⁻¹ * Xᵀ * J = X := fun X => by
      rw [adjM, mem_fixedOf]; rfl
    have hinv : ∀ g, ((Cited.clBasicHom p (.symplectic J) 0 false g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)ᵀ * J *
        ((Cited.clBasicHom p (.symplectic J) 0 false g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = J := fun g => by
      have hg : (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J *
          ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = J := g.2
      simpa [Cited.clBasicHom, twistDualHom, twistHom] using hg
    have hFA := hf.formAdjoint (Or.inl ⟨J, rfl⟩) 0 false J hV.2.2 hinv
    obtain ⟨Nm, hN, hmem, Y, hY, htr⟩ := sp_root_sk h2 J hV hS.2
    have harith : n * n ≠ 2 * adjDimH (.symplectic J : ClForm K n) + 2 := by
      have h3 := Nat.div_mul_le_self (n * (n - 1)) 2
      have h4 : n * (n - 1) + n = n * n := by
        rw [← Nat.mul_succ]; congr 1; omega
      simp only [adjDimH]
      omega
    exact formSep hp _ hV J hV.2.2 (Or.inr hV.1) hadj hFA.1 hFA.2
      (formDim hp _ hV hS hdiv (fun _ => trivial) J hV.2.2 (Or.inr hV.1) hadj harith) Nm
      (four_of_root h2 _ Nm hN hmem) Y hY (ne_zero_of_trace htr)
  | orthogonal Q =>
    have hadj : ∀ X, X ∈ adjM (.orthogonal Q) ↔ (polarMat Q)⁻¹ * Xᵀ * polarMat Q = X :=
      fun X => by rw [adjM, mem_fixedOf]; rfl
    have hinv : ∀ g, ((Cited.clBasicHom p (.orthogonal Q) 0 false g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)ᵀ * polarMat Q *
        ((Cited.clBasicHom p (.orthogonal Q) 0 false g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) = polarMat Q := fun g => by
      have hg := polarMat_isometry Q g (ClForm.derived_le_full _ g.2)
      simpa [Cited.clBasicHom, twistDualHom, twistHom] using hg
    have hB := isUnit_polarMat_det Q hV
    have hBT : (polarMat Q)ᵀ = polarMat Q := pm_transpose Q
    have hFA := hf.formAdjoint (Or.inr ⟨Q, rfl⟩) 0 false (polarMat Q) hB hinv
    obtain ⟨Nm, hN, hmem, Y, hY, htr⟩ := omega_root_sk h2 Q hV hS.2
    have harith : n * n ≠ 2 * adjDimH (.orthogonal Q : ClForm K n) + 2 := by
      have h3 := Nat.div_add_mod (n * (n + 1)) 2
      have h5 := Nat.mod_lt (n * (n + 1)) (show 0 < 2 by norm_num)
      have h4 : n * (n + 1) = n * n + n := by ring
      simp only [adjDimH]
      omega
    exact formSep hp _ hV (polarMat Q) hB (Or.inl hBT) hadj hFA.1 hFA.2
      (formDim hp _ hV hS hdiv (fun _ => trivial) _ hB (Or.inl hBT) hadj harith) Nm
      (four_of_root h2 _ Nm hN hmem) Y hY (ne_zero_of_trace htr)

end Factor

section Joint

variable {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)

/-- **The joint separating element** (`family:odd-image`): some `z` in the joint
prime-field enveloping algebra of `⊕_i Mat(n_i, K_i)` is the identity on `⊕_i M_i` and annihilates (from the
left) every element of the algebra that vanishes on `⊕_i M_i`. With `y_i` of `factorSep`,
`z = 1 - Σ_i y_i`. -/
theorem exists_joint_sep (hp : p ≠ 2) (hF : ClProd.Stable Fs) (hdiv : ∀ i, p ∣ (Fs i).n)
    (hf : ∀ i, OddFactorFacts p (Fs i).form) :
    ∃ z ∈ envFp (jointConjRep Fs), (∀ X ∈ P6bC2Adj.jN Fs, z X = X) ∧
      ∀ b ∈ envFp (jointConjRep Fs), (∀ X ∈ P6bC2Adj.jN Fs, b X = 0) → z * b = 0 := by
  classical
  choose y hy hyM hyβ using fun i =>
    factorSep hp (Fs i).form (hF i).1 (hF i).2 (hdiv i) (hf i)
  have hsum : ∀ X : P6bC2Adj.JW Fs, (∑ i, liftEnd Fs i (y i)) X = fun j => y j (X j) := by
    intro X
    rw [LinearMap.sum_apply]
    simp only [liftEnd_apply]
    exact Finset.univ_sum_single fun j => y j (X j)
  refine ⟨1 - ∑ i, liftEnd Fs i (y i), sub_mem (P6bC2Adj.one_mem_envFp _)
    (sum_mem fun i _ => liftEnd_mem Fs i (hy i)), fun X hX => ?_, fun b hb hb0 => ?_⟩
  · rw [LinearMap.sub_apply, hsum, one_apply_eq_self]
    have : (fun j => y j (X j)) = 0 := funext fun j => hyM j _ (hX j trivial)
    rw [this, sub_zero]
  · obtain ⟨c, As, hAs, hdec⟩ := envFp_jointConjRep_decomp Fs hb
    refine LinearMap.ext fun X => funext fun j => ?_
    rw [mul_apply_eq_comp, LinearMap.sub_apply, hsum, one_apply_eq_self]
    simp only [Pi.sub_apply, LinearMap.zero_apply, Pi.zero_apply]
    set β : Module.End ℤ (Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) := c • 1 + As j
    have hβ : β ∈ envFp (conjRep (Fs j).form) :=
      add_mem (zsmul_mem (P6bC2Adj.one_mem_envFp _) c) (aug_le_envFp _ (hAs j))
    have hbX : ∀ X : P6bC2Adj.JW Fs, b X j = β (X j) := fun X => by
      rw [hdec X]
      simp [β]
    have hβ0 : ∀ Y ∈ adjM (Fs j).form, β Y = 0 := by
      intro Y hY
      have h := hb0 _ (P6bC2Adj.single_mem_jN Fs j hY)
      have := congrFun h j
      rw [hbX, Pi.single_eq_same] at this
      exact this
    rw [hbX, hyβ j β hβ hβ0, sub_self]

end Joint

end GroupIso.Classical.W4OddR
