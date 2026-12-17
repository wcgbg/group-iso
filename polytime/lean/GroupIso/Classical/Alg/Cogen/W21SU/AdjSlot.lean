import GroupIso.Classical.Alg.Cogen.W21SU.AdjStar
import GroupIso.Classical.CharTwo.Adjoint
import GroupIso.Classical.Alg.Cogen.W20SU.ResSS

/-!
# The adjoint slot of the standard model is injective

A helper for `W21CogenSU.su_std_models` (`family:adjoint-modules`, `family:binary-adjoint`; `family:binary-images`, the adjoint slot `V ⊗ V^{[f]} ≅ V ⊗ V^*`), namespace `GroupIso.W21CogenSU`.

The adjoint slot is the conjugation module `End_K(V)` (`slotRep_conj`), and modulo its fixed
vectors it is injective over its prime-field enveloping algebra (`adj_slot_isAInjective`):

* `n` odd: `End_K(V) = K I ⊕ sl_n(K)` with both summands `K`-simple
  (`Cited.guralnickTiep05_adjoint_absIrred`), so the module is semisimple over `F_2`
  (`conjG_isSSRep`, `isSSRep_of_sup`) and every subquotient is injective (`isAInjective_of_ss`);
* `n` even: over `K₀`, `End_K(V) = M ⊕ θ M` with `M` the Hermitian matrices of
  `family:binary-adjoint` (`exists_herm_split`), and `End_K(V)/K I ≅ (M/K₀ I)²` (`scalar_split`,
  with the centralizer `P6bOddImg.derived_centralizer`); `M/K₀ I` is injective by
  `family_binary_adjoint` (`ChainInjectives`), hence so is its square
  (`conjG_isAInjective_even`).

All proved; the cited inputs are those of `family_binary_adjoint` and
`Cited.guralnickTiep05_adjoint_absIrred`.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ} {σ : K ≃+* K}
  {H : Matrix (Fin n) (Fin n) K} {G : Type} [Group G]

local notation "UF" => ClForm.unitary σ H

theorem isSimpleSubquot_comp {k D W : Type*} [Field k] [Group D] [AddCommGroup W] [Module k W]
    {ρ : Representation k D W} (π : G →* D) (hπ : Function.Surjective π)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) : IsSimpleSubquot (ρ.comp π) N P where
  le := hs.le
  invN g x hx := hs.invN (π g) x hx
  invP g x hx := hs.invP (π g) x hx
  simple X h1 h2 hX := hs.simple X h1 h2 fun d x hx => by
    obtain ⟨g, rfl⟩ := hπ d
    exact hX g x hx

variable (ρ : G →* GL (Fin n) K) (hρ : ∀ g, ρ g ∈ suG σ H)

omit [Fintype K] in
theorem conjK_apply (g : G) (X : Matrix (Fin n) (Fin n) K) :
    conjK ρ hρ g X = (ρ g : Matrix (Fin n) (Fin n) K) * X *
      (((ρ g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := conjG_apply ρ hρ g X

/-- **For `n` odd the conjugation module is semisimple over `F_2`.** -/
theorem conjG_isSSRep (hV : (UF).Valid) (hS : (UF).Stable)
    (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) (hodd : Odd n) : IsSSRep (conjG ρ hρ) := by
  have hn : 64 ≤ n := hS.1
  have hsurj := toD_surj ρ hρ hρs
  have hn1 : (n : K) = 1 := by
    obtain ⟨m, rfl⟩ := hodd
    push_cast
    rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  have h10 : (1 : Matrix (Fin n) (Fin n) K) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩)
  -- the scalar line is simple
  have hsA : IsSimpleSubquot (conjK ρ hρ) Cited.scalarLine ⊥ := by
    refine ⟨bot_lt_iff_ne_bot.2 ?_, fun g x hx => ?_, fun g x hx => ?_, fun X _ hX2 _ => ?_⟩
    · rw [Ne, Cited.scalarLine, Submodule.span_singleton_eq_bot]; exact h10
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, conjK_apply, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    · rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
    · by_cases hX0 : X = ⊥
      · exact Or.inl hX0
      · right
        refine le_antisymm hX2 ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
        obtain ⟨x, hxX, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX0
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hX2 hxX)
        have hc : c ≠ 0 := fun h => hx0 (by rw [h, zero_smul])
        have := X.smul_mem c⁻¹ hxX
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  -- the trace-zero matrices are simple
  have hGT := Cited.guralnickTiep05_adjoint_absIrred (p := 2) (UF) hV hS (Or.inr ⟨σ, H, rfl⟩)
    0 false
  have hTS : Cited.traceZeroSub ⊓ Cited.scalarLine = (⊥ : Submodule K (Matrix (Fin n) (Fin n) K)) := by
    rw [eq_bot_iff]
    rintro X ⟨hX1, hX2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hX2
    have : Matrix.trace (c • (1 : Matrix (Fin n) (Fin n) K)) = 0 := hX1
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hn1, smul_eq_mul, mul_one] at this
    rw [this, zero_smul]; exact Submodule.zero_mem _
  obtain ⟨hlt, hinvN, -, hφ⟩ := hGT
  rw [hTS] at hlt hφ
  have hsBD : IsSimpleSubquot (Cited.clPairRep 2 (UF) 0 false 0 true) Cited.traceZeroSub ⊥ := by
    refine ⟨hlt, hinvN, fun g x hx => ?_, fun X _ hX2 hX => ?_⟩
    · rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
    · by_cases hX0 : X = ⊥
      · exact Or.inl hX0
      · right
        refine le_antisymm hX2 fun y hy => ?_
        obtain ⟨x, hxX, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX0
        obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K (Matrix (Fin n) (Fin n) K), ℓ x ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hx0 ((Module.forall_dual_apply_eq_zero_iff K x).1 hcon)
        set φ : Module.End K (Matrix (Fin n) (Fin n) K) := (ℓ x)⁻¹ • LinearMap.smulRight ℓ y
        have hφx : φ x = y := by simp [φ, hℓ]
        obtain ⟨a, ha, hax⟩ := hφ φ (fun z _ => by
          simp only [φ, LinearMap.smul_apply, LinearMap.smulRight_apply]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hy))
          (fun z hz => by rw [Submodule.mem_bot] at hz ⊢; rw [hz, map_zero])
        have key : ∀ ψ ∈ envAlg (Cited.clPairRep 2 (UF) 0 false 0 true), ψ x ∈ X := by
          intro ψ hψ
          induction hψ using Submodule.span_induction with
          | mem ψ hψ => obtain ⟨g, rfl⟩ := hψ; exact hX g x hxX
          | zero => simp
          | add a b _ _ ha hb => rw [LinearMap.add_apply]; exact X.add_mem ha hb
          | smul r a _ ha => rw [LinearMap.smul_apply]; exact X.smul_mem r ha
        have hax' := hax x (hX2 hxX)
        rw [Submodule.mem_bot, sub_eq_zero, hφx] at hax'
        rw [← hax']
        exact key a ha
  have hsB : IsSimpleSubquot (conjK ρ hρ) Cited.traceZeroSub ⊥ :=
    isSimpleSubquot_comp _ hsurj hsBD
  have hrel : ∀ (Z : Submodule K (Matrix (Fin n) (Fin n) K)),
      IsSimpleSubquot (conjK ρ hρ) Z ⊥ → ∀ X : AddSubgroup (Matrix (Fin n) (Fin n) K),
        IsInv (conjG ρ hρ) X → X ≤ Z.toAddSubgroup → ∃ Y : AddSubgroup (Matrix (Fin n) (Fin n) K),
          IsInv (conjG ρ hρ) Y ∧ Y ≤ Z.toAddSubgroup ∧ X ⊓ Y = ⊥ ∧ X ⊔ Y = Z.toAddSubgroup := by
    intro Z hZ X hX hXZ
    obtain ⟨C, hC, -, hCZ, h1, h2⟩ := W20CogenSU.exists_relCompl (conjK ρ hρ) hZ X hX
      (by rw [Submodule.bot_toAddSubgroup]; exact bot_le) hXZ
    exact ⟨C, hC, hCZ, by rw [h1, Submodule.bot_toAddSubgroup], h2⟩
  refine isSSRep_of_sup (conjG ρ hρ) _ _ (fun g x hx => hsA.invN g x hx)
    (fun g x hx => hsB.invN g x hx) ?_ (hrel _ hsA) (hrel _ hsB)
  rw [eq_top_iff]
  intro X _
  have e : X = Matrix.trace X • (1 : Matrix (Fin n) (Fin n) K) +
      (X - Matrix.trace X • (1 : Matrix (Fin n) (Fin n) K)) := by abel
  rw [e]
  refine AddSubgroup.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ?_
  change Matrix.trace (X - Matrix.trace X • (1 : Matrix (Fin n) (Fin n) K)) = 0
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hn1, smul_eq_mul,
    mul_one, sub_self]

omit [Fintype K] [CharP K 2] in
theorem mem_atIdx_fin1 {p : ℕ} (Fs : Fin 1 → ClFactor p)
    (S : AddSubgroup (Matrix (Fin (Fs 0).n) (Fin (Fs 0).n) (Fs 0).K))
    (y : ∀ j, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) : y ∈ atIdx Fs 0 S ↔ y 0 ∈ S := by
  constructor
  · intro h
    have := h 0 trivial
    simpa using this
  · intro h j _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simpa using h

/-- **For `n` even, `End_K(V)/K I` is injective** (`family_binary_adjoint`). -/
theorem conjG_isAInjective_even (hV : (UF).Valid) (hS : (UF).Stable)
    (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) (heven : Even n) :
    IsAInjective (conjG ρ hρ) (conjG ρ hρ) ⊤ (fixedSub (conjG ρ hρ)) := by
  let _ : Module (ZMod 2) K := (ZMod.algebra K 2).toModule
  have hn : 64 ≤ n := hS.1
  let F1 : ClFactor 2 := { K := K, n := n, form := ClForm.unitary σ H }
  let Fs : Fin 1 → ClFactor 2 := fun _ => F1
  have hF : ClProd.Stable Fs := fun _ => ⟨hV, hS⟩
  have hCI := (family_binary_adjoint Fs hF (fun _ => Or.inr ⟨σ, H, rfl⟩)).2.2
    (fun _ => heven) one_pos
  have h0 := (hCI.1 0).1
  have h1 := P6bC2Img.isAInjective_pi _ _ _ _ (Fin 2) h0
  let π : G →* ClProd Fs := MonoidHom.pi fun _ => toD ρ hρ
  have hπ : Function.Surjective π := by
    intro d
    obtain ⟨g, hg⟩ := toD_surj ρ hρ hρs (d 0)
    refine ⟨g, funext fun j => ?_⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact hg
  have h2 := isAInjective_comp_of_surj π hπ _ _ _ _ h1
  have hJ : ∀ g (y : ∀ j : Fin 1, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K),
      (jointConjRep Fs (π g) y) 0 = conjG ρ hρ g (y 0) := by
    intro g y
    rw [conjG_apply]
    rfl
  have hrel : ∀ c : G →₀ ℤ, (c.sum fun g k => k • ((jointConjRep Fs).comp π) g) = 0 →
      (c.sum fun g k => k • conjG ρ hρ g) = 0 := by
    intro c hc
    refine LinearMap.ext fun X => ?_
    have := congrFun (LinearMap.congr_fun hc (fun _ => X)) 0
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, LinearMap.zero_apply, Pi.zero_apply, MonoidHom.comp_apply] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hJ]
  have h3 := isAInjective_of_rel _ (conjG ρ hρ) _ _ _ hrel h2
  obtain ⟨θ, hθ⟩ : ∃ θ : K, σ θ ≠ θ := by
    by_contra hcon
    push Not at hcon
    exact hV.1 (RingEquiv.ext hcon)
  have hPinv : IsInv (conjG ρ hρ) (fixedSub (conjG ρ hρ)) := fun g w hw h => by
    change conjG ρ hρ h (conjG ρ hρ g w) = conjG ρ hρ g w
    rw [hw g, hw h]
  refine isAInjective_of_isoAdd 2 hPinv ?_ ?_ h3
  · intro g y hy i _
    have hyi := (mem_atIdx_fin1 Fs _ (y i)).1 (hy i trivial)
    refine (mem_atIdx_fin1 Fs _ _).2 ?_
    exact P6bOddImg.isInv_adjM (UF) hV (π g 0) _ hyi
  -- the isomorphism `(A, B) ↦ A + θ B`
  let Φ : (Fin 2 → ∀ j : Fin 1, Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) →+
      Matrix (Fin n) (Fin n) K :=
    { toFun := fun y => y 0 0 + θ • y 1 0
      map_zero' := by simp
      map_add' := fun y y' => by simp only [Pi.add_apply, smul_add]; abel }
  have hΦ : ∀ y, Φ y = y 0 0 + θ • y 1 0 := fun _ => rfl
  have hfixK : ∀ c : K, c • (1 : Matrix (Fin n) (Fin n) K) ∈ fixedSub (conjG ρ hρ) := by
    intro c g
    rw [conjG_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]
  refine ⟨Φ, ⟨fun _ _ => AddSubgroup.mem_top _, fun y hy => ?_, fun g y _ => ?_⟩,
    fun y hy hfix => ?_, fun X _ => ?_⟩
  · obtain ⟨-, a, ha⟩ := mem_scalM_iff.1 ((mem_atIdx_fin1 Fs _ (y 0)).1 (hy 0 trivial))
    obtain ⟨-, b, hb⟩ := mem_scalM_iff.1 ((mem_atIdx_fin1 Fs _ (y 1)).1 (hy 1 trivial))
    rw [hΦ]
    change y 0 0 + θ • y 1 0 ∈ _
    rw [show y 0 0 = a • 1 from ha, show y 1 0 = b • 1 from hb, smul_smul, ← add_smul]
    exact hfixK _
  · rw [hΦ, hΦ]
    rw [MonoidHom.comp_apply, P6bC2Img.piRep_apply, P6bC2Img.piRep_apply, hJ, hJ]
    rw [map_add, conjG_apply, conjG_apply, conjG_apply]
    have : conjG ρ hρ g (θ • y 1 0) = θ • conjG ρ hρ g (y 1 0) := by
      rw [conjG_apply, conjG_apply, Matrix.mul_smul, Matrix.smul_mul]
    rw [conjG_apply, conjG_apply] at this
    rw [this, sub_self]
    exact AddSubgroup.zero_mem _
  · -- injectivity modulo the fixed vectors
    have hcomm : ∀ x ∈ (UF).derived, (x : Matrix (Fin n) (Fin n) K) * Φ y = Φ y * x := by
      intro x hx
      obtain ⟨g, rfl⟩ := hρs x hx
      have := hfix g
      rw [conjG_apply] at this
      calc (ρ g : Matrix (Fin n) (Fin n) K) * Φ y
          = (ρ g : Matrix (Fin n) (Fin n) K) * Φ y *
            ((((ρ g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ρ g) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
        _ = Φ y * ρ g := by rw [← Matrix.mul_assoc, this]
    obtain ⟨c, hc⟩ := P6bOddImg.derived_centralizer (UF) hV hS hcomm
    have hy0 := (mem_atIdx_fin1 Fs _ (y 0)).1 (hy 0 trivial)
    have hy1 := (mem_atIdx_fin1 Fs _ (y 1)).1 (hy 1 trivial)
    obtain ⟨hA, hB⟩ := scalar_split hV hθ hy0 hy1 (c := c) (by rw [← hΦ]; exact hc)
    intro i _
    refine (mem_atIdx_fin1 Fs _ _).2 ?_
    fin_cases i
    · exact hA
    · exact hB
  · -- surjectivity
    obtain ⟨A, B, hA, hB, hAB⟩ := exists_herm_split hV hθ X
    refine ⟨fun i => if i = 0 then (fun _ => A) else (fun _ => B), fun i _ => ?_, ?_⟩
    · refine (mem_atIdx_fin1 Fs _ _).2 ?_
      fin_cases i
      · exact hA
      · exact hB
    · rw [hΦ]
      simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
      rw [hAB, sub_self]
      exact AddSubgroup.zero_mem _

include hρ in
/-- **The adjoint slot of the standard model is injective over its enveloping algebra.** -/
theorem adj_slot_isAInjective (hV : (UF).Valid) (hS : (UF).Stable)
    (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) {e : ℕ} (he : Fintype.card K = 2 ^ e) :
    IsAInjective (slotRep ρ (e / 2)) (slotRep ρ (e / 2)) ⊤ (fixedSub (slotRep ρ (e / 2))) := by
  obtain ⟨f, hef, -, -, hσf⟩ := unitary_data hV he
  have hHu : IsUnit H.det := hV.2.2.2
  have hc : IsAInjective (conjG ρ hρ) (conjG ρ hρ) ⊤ (fixedSub (conjG ρ hρ)) := by
    rcases Nat.even_or_odd n with heven | hodd
    · exact conjG_isAInjective_even ρ hρ hV hS hρs heven
    · exact isAInjective_of_ss _ (conjG_isSSRep ρ hρ hV hS hρs hodd) _ _ _
  let ψ : Matrix (Fin n) (Fin n) K ≃+ Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => X * H⁻¹
      invFun := fun Y => Y * H
      left_inv := fun X => by
        simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHu, Matrix.mul_one]
      right_inv := fun Y => by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHu, Matrix.mul_one]
      map_add' := fun X Y => Matrix.add_mul _ _ _ }
  have hψ : ∀ g X, ψ (conjG ρ hρ g X) = slotRep ρ (e / 2) g (ψ X) := fun g X =>
    (slotRep_conj ρ hρ hV hef hσf g X).symm
  have h1 := P6bC2Img.isAInjective_of_equiv (conjG ρ hρ) (conjG ρ hρ) (slotRep ρ (e / 2)) ⊤
    (fixedSub (conjG ρ hρ)) ⊤ (fixedSub (slotRep ρ (e / 2))) ψ hψ
    (fun _ => ⟨fun _ => AddSubgroup.mem_top _, fun _ => AddSubgroup.mem_top _⟩)
    (fun w => ⟨fun h g => ψ.injective (by rw [hψ]; exact h g),
      fun h g => by rw [← hψ, h g]⟩) hc
  exact isAInjective_of_rel _ _ _ _ _ (rel_of_addEquiv _ _ ψ hψ) h1

end GroupIso.W21CogenSU
