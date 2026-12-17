import GroupIso.Classical.F4Inj.IntTypes
import GroupIso.Classical.CharTwo.Adjoint

/-!
# The indecomposable injectives of `F_2 I + ⊕_i R_i` (wave F4, `Inj`)

The classification clause of `family:binary-adjoint`: "The indecomposable
injective modules are the quotient models of Lemma `family:chain-injectives`, with `p = 2`."

The algebra is the prime-field enveloping algebra `𝒜 = F_2 I + ⊕_i R_i` of `D = ∏_i D_i` on the
joint sum `⊕_i M_i` of the nonsimple adjoint components (special linear or special unitary
factors with even `n_i`); its modules are the `ℤ`-representations satisfying the relations of the
action on `⊕_i M_i` (`jointMRep`). `family_binary_adjoint_types`: every finite indecomposable
injective `𝒜`-module is isomorphic to one of the quotient models `M_i/K_i I` or `(⊕_i M_i)/P_*` of
`ChainInjectives`, and these models are injective `𝒜`-modules.

Proof (`family:cogenerators`, with the types of `family:binary-adjoint`): the comparison argument
`F4Inj.types_of_socles` reduces the claim to the simple `𝒜`-modules. A simple `𝒜`-module is a
composition factor of a power of `⊕_i M_i` (`F4Inj.simple_subquot_pow`), hence of `⊕_i M_i`
(`F4Inj.intGood_pi`), so it is trivial or isomorphic to some `H_i = M_{i,0}/K_i I`
(`F2ClMod.intGood_chain`, along the chains `K_i I < M_{i,0} < M_i` of `family_binary_adjoint`).
These are the essential socles of the models (`ChainInjectives`): `H_i` of `M_i/K_i I`, and the
trivial module `F_2 ≅ (⊕_i K_i I)/P_*` of `(⊕_i M_i)/P_*` (`Σ_i Tr_{K_i/F_2}` is onto).

All proved; the cited inputs are those of `family_binary_adjoint`.
-/

namespace GroupIso.Classical

open GroupIso.F4Inj GroupIso.F2ClMod P6bC2Adj

section BinaryTypes

variable {t : ℕ} (Fs : Fin t → ClFactor 2)

/-- The action of `D = ∏ D_i` on the joint sum `⊕_i M_i` of the adjoint components; its relations
define the modules over the prime-field enveloping algebra `F_2 I + ⊕_i R_i`. -/
noncomputable abbrev jointMRep (hF : ClProd.Stable Fs) : Representation ℤ (ClProd Fs) (jN Fs) :=
  W4OddR.subRep (jointConjRep Fs) (isInv_jN Fs hF)

theorem isInv_atIdx' (i : Fin t)
    {S : AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)}
    (hS : ∀ g, ∀ X ∈ S, conjRep (Fs i).form g X ∈ S) : IsInv (jointConjRep Fs) (atIdx Fs i S) := by
  intro g x hx
  refine (P6bC2Adj.mem_atIdx Fs).2 ⟨hS _ _ ((P6bC2Adj.mem_atIdx Fs).1 hx).1, fun j hj => ?_⟩
  rw [jointConjRep_apply, ((P6bC2Adj.mem_atIdx Fs).1 hx).2 j hj, map_zero]

theorem atIdx_mono (i : Fin t)
    {S S' : AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)} (h : S ≤ S') :
    atIdx Fs i S ≤ atIdx Fs i S' := fun _ hx =>
  (P6bC2Adj.mem_atIdx Fs).2 ⟨h ((P6bC2Adj.mem_atIdx Fs).1 hx).1, ((P6bC2Adj.mem_atIdx Fs).1 hx).2⟩

theorem atIdx_le_jN' (i : Fin t) : atIdx Fs i (adjM (Fs i).form) ≤ jN Fs := by
  intro x hx j _
  by_cases hj : j = i
  · subst hj; exact ((P6bC2Adj.mem_atIdx Fs).1 hx).1
  · rw [((P6bC2Adj.mem_atIdx Fs).1 hx).2 j hj]; exact (adjM _).zero_mem

/-- The relations of the action on `⊕_i M_i` hold on every invariant subgroup of `⊕_i M_i`. -/
theorem relOn_jointMRep (hF : ClProd.Stable Fs) {X : AddSubgroup (JW Fs)} (hX : X ≤ jN Fs) :
    W4OddR.RelOn (jointConjRep Fs) (jointMRep Fs hF) X := by
  intro c hc x hx
  have := congrArg (fun A : Module.End ℤ (jN Fs) => ((A ⟨x, hX hx⟩ : jN Fs) : JW Fs)) hc
  simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero] at this
  rw [W4OddR.finsupp_sum_apply] at this ⊢
  rw [← this]
  change _ = (jN Fs).subtype (c.sum fun g k => k • W4OddR.subRep (jointConjRep Fs) _ g ⟨x, _⟩)
  rw [map_finsuppSum]
  simp

/-- Injectivity over the algebra of the full matrix sum gives injectivity over the algebra of the
joint sum `⊕_i M_i`: a module over the latter is one over the former. -/
theorem isAInjective_jointMRep (hF : ClProd.Stable Fs) {N P : AddSubgroup (JW Fs)}
    (h : IsAInjective (jointConjRep Fs) (jointConjRep Fs) N P) :
    IsAInjective (jointMRep Fs hF) (jointConjRep Fs) N P := by
  intro U _ σ hσ U₀ hU₀ f hfN hfeq
  refine h U σ (fun c hc => hσ c ?_) U₀ hU₀ f hfN hfeq
  exact W4OddR.subRep_rel (isInv_jN Fs hF) (fun c' hc' x _ => by rw [hc']; rfl) c hc

/-- The middle factor `H_i` in the factor coordinates is the socle of `M_i/K_i I` in the joint
coordinates. -/
theorem qIso_mid (i : Fin t) :
    QIso (facRep Fs (MonoidHom.id _) i) (adjM0 (Fs i).form) (scalM (Fs i).form)
      (jointConjRep Fs) (atIdx Fs i (adjM0 (Fs i).form)) (atIdx Fs i (scalM (Fs i).form)) := by
  classical
  refine qIso_of_map (isInv_atIdx' Fs i fun g => P6bOddImg.isInv_scalM _ g)
    (AddMonoidHom.single (fun j => Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) i) (fun x hx => by
      rw [AddMonoidHom.single_apply]; exact single_mem_atIdx Fs hx) (fun x _ => ?_)
    (fun y hy => ⟨y i, ((P6bC2Adj.mem_atIdx Fs).1 hy).1, ?_⟩) (fun g x _ => ?_)
  · rw [P6bC2Adj.mem_atIdx]
    simp only [AddMonoidHom.single_apply, Pi.single_eq_same]
    exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => Pi.single_eq_of_ne hj _⟩⟩
  · rw [AddMonoidHom.single_apply, ← eq_single_of_mem_atIdx Fs hy, sub_self]
    exact AddSubgroup.zero_mem _
  · have : jointConjRep Fs g (Pi.single i x) = Pi.single i (conjRep (Fs i).form (g i) x) := by
      funext j
      rw [jointConjRep_apply]
      by_cases hj : j = i
      · subst hj; simp
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero]
    simp only [AddMonoidHom.single_apply]
    rw [this]
    have e : facRep Fs (MonoidHom.id _) i g x = conjRep (Fs i).form (g i) x := rfl
    rw [e, sub_self]
    exact AddSubgroup.zero_mem _

/-- Every simple subquotient of `⊕_i M_i` is trivial or isomorphic to some `H_i`. -/
theorem intGood_jN (hF : ClProd.Stable Fs)
    (hsimp : ∀ i, IsSimpleAdd (conjRep (Fs i).form) (adjM0 (Fs i).form) (scalM (Fs i).form)) :
    IntGood (facRep Fs (MonoidHom.id _)) (fun i => adjM0 (Fs i).form) (fun i => scalM (Fs i).form)
      (jointConjRep Fs) ⊥ (jN Fs) := by
  intro N P _ hN hs
  let σ₀ : Representation ℤ (ClProd Fs) PUnit.{1} := 1
  have hc := intGood_chain Fs (MonoidHom.id _) σ₀ (fun i => (hF i).1) Function.surjective_id
    hsimp t le_rfl
  let ι₁ : JW Fs →+ JW Fs × PUnit.{1} := AddMonoidHom.inl _ _
  have hι : ∀ g x, ι₁ (jointConjRep Fs g x) = jointRep Fs (MonoidHom.id _) σ₀ g (ι₁ x) :=
    fun g x => Prod.ext rfl (Subsingleton.elim _ _)
  obtain ⟨hs', hq⟩ := simple_map_of_injOn (Y := ⊤) ι₁ hι le_top
    (fun x _ y _ h => (Prod.ext_iff.1 h).1) hs
  refine good_of_qIso' hq hs.invN hs'.invN (hc _ _ (by rw [chainL_zero]; exact bot_le) ?_ hs')
  rw [chainL_top]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hN hx, Subsingleton.elim _ _⟩

/-- A trivial simple module of exponent `2` is `{0, s}`. -/
theorem trivial_simple_eq {D U : Type*} [Group D] [AddCommGroup U] {σ : Representation ℤ D U}
    {S : AddSubgroup U} (hS : IsSimpleAdd σ S ⊥) (ht : ∀ g, ∀ y ∈ S, σ g y - y ∈ (⊥ : AddSubgroup U))
    (hU : ∀ x : U, 2 • x = 0) {s : U} (hs : s ∈ S) (hs0 : s ≠ 0) : ∀ y ∈ S, y = 0 ∨ y = s := by
  have hfix : ∀ g, ∀ y ∈ S, σ g y = y := fun g y hy => by
    have := ht g y hy; rwa [AddSubgroup.mem_bot, sub_eq_zero] at this
  have hZ : AddSubgroup.zmultiples s = S := by
    rcases hS.simple (AddSubgroup.zmultiples s) bot_le
      ((AddSubgroup.zmultiples_le).2 hs) (by
        rintro g _ ⟨k, rfl⟩
        exact ⟨k, by simp only [map_zsmul, hfix g s hs]⟩) with h | h
    · exfalso
      have : s ∈ AddSubgroup.zmultiples s := AddSubgroup.mem_zmultiples s
      rw [h, AddSubgroup.mem_bot] at this
      exact hs0 this
    · exact h
  intro y hy
  rw [← hZ] at hy
  obtain ⟨k, rfl⟩ := hy
  have h2 : (2 : ℤ) • s = 0 := by rw [two_zsmul, ← two_nsmul]; exact hU s
  have hk : k • s = (k % 2) • s := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k 2]
    have : (2 * (k / 2)) • s = 0 := by rw [mul_comm, ← smul_smul, h2, smul_zero]
    rw [add_zsmul, this, add_zero]
  show k • s = 0 ∨ k • s = s
  rw [hk]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left; rw [h, zero_zsmul]
  · right; rw [h, one_zsmul]

/-- **The trivial simple module is the socle `(⊕_i K_i I)/P_*` of `(⊕_i M_i)/P_*`.** -/
theorem qIso_triv (hF : ClProd.Stable Fs)
    (hlin : ∀ i, (Fs i).form = .linear ∨ ∃ σ H, (Fs i).form = .unitary σ H) (ht : 0 < t)
    {U : Type*} [AddCommGroup U] {σ : Representation ℤ (ClProd Fs) U} {S : AddSubgroup U}
    (hS : IsSimpleAdd σ S ⊥) (htriv : ∀ g, ∀ y ∈ S, σ g y - y ∈ (⊥ : AddSubgroup U))
    (hU : ∀ x : U, 2 • x = 0) :
    QIso (jointConjRep Fs) (AddSubgroup.pi Set.univ fun i => scalM (Fs i).form) (traceDen Fs)
      σ S ⊥ := by
  classical
  obtain ⟨s, hsS, hs0⟩ : ∃ s ∈ S, s ≠ 0 := by
    obtain ⟨s, hs, hs0⟩ := IsConcreteLE.exists_of_lt hS.lt
    exact ⟨s, hs, fun h => hs0 (by rw [h]; exact AddSubgroup.zero_mem _)⟩
  have hS01 := trivial_simple_eq hS htriv hU hsS hs0
  have hn : ∀ j, 0 < (Fs j).n := fun j => by have := (hF j).2.1; omega
  -- the trace functional `x ↦ Σ_j Tr(x_j[0,0])`
  let ent : ∀ j, JW Fs →+ (Fs j).K := fun j =>
    { toFun := fun x => x j ⟨0, hn j⟩ ⟨0, hn j⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let τ : JW Fs →+ ZMod 2 := ∑ j, (trDef (Fs j)).comp (ent j)
  have hτ : ∀ x, τ x = ∑ j, trDef (Fs j) (x j ⟨0, hn j⟩ ⟨0, hn j⟩) := fun x => by
    simp only [τ, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_comp, Function.comp_apply]; rfl
  have h2s : (zmultiplesHom U s) (2 : ℤ) = 0 := by
    rw [zmultiplesHom_apply, two_zsmul, ← two_nsmul]; exact hU s
  let ℓ : ZMod 2 →+ U := ZMod.lift 2 ⟨zmultiplesHom U s, h2s⟩
  have hℓ0 : ℓ 0 = 0 := map_zero ℓ
  have hℓ1 : ℓ 1 = s := by
    have : ((1 : ℤ) : ZMod 2) = 1 := Int.cast_one
    rw [← this, ZMod.lift_coe]; simp
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hℓ : ∀ z : ZMod 2, ℓ z = 0 ↔ z = 0 := fun z => by
    rcases h01 z with rfl | rfl
    · exact ⟨fun _ => rfl, fun _ => hℓ0⟩
    · exact ⟨fun h => absurd (hℓ1 ▸ h) hs0, fun h => absurd h one_ne_zero⟩
  have hℓS : ∀ z, ℓ z ∈ S := fun z => by
    rcases h01 z with rfl | rfl
    · exact hℓ0 ▸ S.zero_mem
    · exact (show ℓ 1 ∈ S from hℓ1 ▸ hsS)
  -- the scalar tuples
  have hscal : ∀ x ∈ AddSubgroup.pi Set.univ (fun i => scalM (Fs i).form),
      ∃ c : ∀ j, (Fs j).K, (∀ j, c j ∈ defField (Fs j).form) ∧
        x = fun j => c j • (1 : Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K) := by
    intro x hx
    have h := fun j => (mem_scalM_iff (Fs j).form (hF j).1 (hn j)).1 (hx j trivial)
    choose c hc hcx using h
    exact ⟨c, hc, funext hcx⟩
  have hτc : ∀ c : ∀ j, (Fs j).K,
      τ (fun j => c j • (1 : Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K)) =
        ∑ j, trDef (Fs j) (c j) := fun c => by
    rw [hτ]; simp
  refine qIso_of_map (fun g x hx => by
      rw [AddSubgroup.mem_bot] at hx ⊢; rw [hx, map_zero]) (ℓ.comp τ) (fun x _ => hℓS _)
    (fun x hx => ?_) (fun y hy => ?_) (fun g x hx => ?_)
  · obtain ⟨c, hc, rfl⟩ := hscal x hx
    rw [AddSubgroup.mem_bot, AddMonoidHom.comp_apply, hℓ, hτc]
    constructor
    · intro h0; exact smul_one_mem_traceDen Fs c hc h0
    · intro hmem
      obtain ⟨c', -, hs', hx'⟩ := exists_of_mem_traceDen Fs hmem
      rw [← hτc, hx', hτc]; exact hs'
  · rcases hS01 y hy with rfl | rfl
    · exact ⟨0, AddSubgroup.zero_mem _, by simp⟩
    · obtain ⟨i₀⟩ : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
      obtain ⟨c, hc, hc1⟩ := P6bC2Adj.trDef_surj (Fs i₀) (hF i₀).1 (hlin i₀) 1
      let c' : ∀ j, (Fs j).K := Pi.single i₀ c
      have hc' : ∀ j, c' j ∈ defField (Fs j).form := fun j => by
        by_cases hj : j = i₀
        · subst hj; simpa [c'] using hc
        · simp only [c', Pi.single_eq_of_ne hj]
          rw [← P6bC2Adj.mem_defSub]; exact zero_mem _
      refine ⟨fun j => c' j • (1 : Matrix (Fin (Fs j).n) (Fin (Fs j).n) (Fs j).K),
        fun j _ => (mem_scalM_iff (Fs j).form (hF j).1 (hn j)).2 ⟨c' j, hc' j, rfl⟩, ?_⟩
      rw [AddMonoidHom.comp_apply, hτc, Finset.sum_eq_single i₀ (fun j _ hj => by
        simp [c', Pi.single_eq_of_ne hj]) (by simp)]
      simp only [c', Pi.single_eq_same, hc1, hℓ1, sub_self]
      exact AddSubgroup.zero_mem _
  · have hfix : jointConjRep Fs g x = x := funext fun j =>
      scalM_le_fixedSub (Fs j).form (hx j trivial) (g j)
    rw [hfix, AddMonoidHom.comp_apply]
    have := htriv g _ (hℓS (τ x))
    rw [AddSubgroup.mem_bot, sub_eq_zero] at this ⊢
    exact this.symm

/-- **The simple modules over `F_2 I + ⊕_i R_i`** (`family:binary-adjoint`): each is isomorphic to the
essential socle of one of the quotient models — `H_i` of `M_i/K_i I`, or the trivial module
`(⊕_i K_i I)/P_*` of `(⊕_i M_i)/P_*`. -/
theorem binary_adjoint_simple_types (hF : ClProd.Stable Fs)
    (hlin : ∀ i, (Fs i).form = .linear ∨ ∃ σ H, (Fs i).form = .unitary σ H)
    (heven : ∀ i, Even (Fs i).n) (ht : 0 < t)
    {U : Type} [AddCommGroup U] (σ : Representation ℤ (ClProd Fs) U)
    (hσ : ∀ c : ClProd Fs →₀ ℤ, (c.sum fun g k => k • jointMRep Fs hF g) = 0 →
      (c.sum fun g k => k • σ g) = 0) (hU : ∀ x : U, 2 • x = 0)
    {S : AddSubgroup U} (hS : IsSimpleAdd σ S ⊥) :
    (∃ i, QIso (jointConjRep Fs) (atIdx Fs i (adjM0 (Fs i).form))
      (atIdx Fs i (scalM (Fs i).form)) σ S ⊥) ∨
    QIso (jointConjRep Fs) (AddSubgroup.pi Set.univ fun i => scalM (Fs i).form) (traceDen Fs)
      σ S ⊥ := by
  have hsimp : ∀ i, IsSimpleAdd (conjRep (Fs i).form) (adjM0 (Fs i).form) (scalM (Fs i).form) :=
    fun i => (((family_binary_adjoint Fs hF hlin).1 i).1 (heven i)).2.2.1
  obtain ⟨N', P', hN'le, hs', hq⟩ := simple_subquot_pow (jointConjRep Fs) (jW_p Fs)
    (isInv_jN Fs hF) σ hU hσ hS
  have hgood := intGood_pi (τ := jN Fs) (fun g x hx => by
      rw [AddSubgroup.mem_bot] at hx ⊢; rw [hx, map_zero]) (isInv_jN Fs hF) bot_le
    (intGood_jN Fs hF hsimp) N' P' (fun y hy => by
      have : y = 0 := funext fun x => AddSubgroup.mem_bot.1 (hy x trivial)
      rw [this]; exact P'.zero_mem) hN'le hs'
  rcases hgood with htr | ⟨i, hi⟩
  · exact Or.inr (qIso_triv Fs hF hlin ht hS (hq.trivial hs'.invN hS.invN htr) hU)
  · left
    refine ⟨i, ((qIso_mid Fs i).symm.trans hi.symm fun g x hx =>
      P6bOddImg.isInv_adjM0 _ (hF i).1 (g i) x hx).trans hq hs'.invN⟩

/-- **`family:binary-adjoint`, the indecomposable injectives** (`family:binary-adjoint`): for special
linear and special unitary factors in characteristic 2, all with even `n_i` (`0 < t`), every finite
indecomposable injective module over the prime-field enveloping algebra `F_2 I + ⊕_i R_i` of the
joint sum `⊕_i M_i` (a representation satisfying the relations of `jointMRep`) is isomorphic to one
of the quotient models of `family:chain-injectives`: some `M_i/K_i I`, or `(⊕_i M_i)/P_*`.
Conversely these models are injective over that algebra (`family_binary_adjoint_types_inj`). -/
theorem family_binary_adjoint_types (hF : ClProd.Stable Fs)
    (hlin : ∀ i, (Fs i).form = .linear ∨ ∃ σ H, (Fs i).form = .unitary σ H)
    (heven : ∀ i, Even (Fs i).n) (ht : 0 < t)
    (U : Type) [AddCommGroup U] [Finite U] (σ : Representation ℤ (ClProd Fs) U)
    (hσ : ∀ c : ClProd Fs →₀ ℤ, (c.sum fun g k => k • jointMRep Fs hF g) = 0 →
      (c.sum fun g k => k • σ g) = 0)
    (hinj : IsAInjective (jointMRep Fs hF) σ ⊤ ⊥) (hind : IsIndecAdd σ) :
    (∃ i, QIso σ ⊤ ⊥ (jointConjRep Fs) (atIdx Fs i (adjM (Fs i).form))
      (atIdx Fs i (scalM (Fs i).form))) ∨
    QIso σ ⊤ ⊥ (jointConjRep Fs) (jN Fs) (traceDen Fs) := by
  classical
  have hci := (family_binary_adjoint Fs hF hlin).2.2 heven ht
  have hch := fun i => ((family_binary_adjoint Fs hF hlin).1 i).1 (heven i)
  -- `U` has exponent 2
  have hU : ∀ x : U, 2 • x = 0 := by
    have h1 : ((Finsupp.single (1 : ClProd Fs) (2 : ℤ)).sum fun g k => k • jointMRep Fs hF g) =
        0 := by
      rw [Finsupp.sum_single_index (by simp), map_one]
      refine LinearMap.ext fun x => Subtype.ext ?_
      change ((2 : ℤ) • (x : JW Fs)) = 0
      rw [two_zsmul, ← two_nsmul]; exact jW_p Fs x
    have h2 := hσ _ h1
    rw [Finsupp.sum_single_index (by simp), map_one] at h2
    intro x
    have := LinearMap.congr_fun h2 x
    simpa [two_zsmul, ← two_nsmul] using this
  -- the models, indexed by `Option (Fin t)` (`none`: the trivial-type injective)
  let N : Option (Fin t) → AddSubgroup (JW Fs) := fun j =>
    j.elim (jN Fs) fun i => atIdx Fs i (adjM (Fs i).form)
  let P : Option (Fin t) → AddSubgroup (JW Fs) := fun j =>
    j.elim (traceDen Fs) fun i => atIdx Fs i (scalM (Fs i).form)
  let E : Option (Fin t) → AddSubgroup (JW Fs) := fun j =>
    j.elim (AddSubgroup.pi Set.univ fun i => scalM (Fs i).form) fun i =>
      atIdx Fs i (adjM0 (Fs i).form)
  have hPinv0 : IsInv (jointConjRep Fs) (traceDen Fs) := fun g x hx => by
    rw [traceDen_le_fixedSub Fs hx g]; exact hx
  have hEinv0 : IsInv (jointConjRep Fs) (AddSubgroup.pi Set.univ fun i => scalM (Fs i).form) :=
    fun g x hx j _ => P6bOddImg.isInv_scalM _ (g j) _ (hx j trivial)
  have hPE0 : traceDen Fs ≤ AddSubgroup.pi Set.univ fun i => scalM (Fs i).form := by
    intro x hx
    obtain ⟨c, hc, -, rfl⟩ := exists_of_mem_traceDen Fs hx
    have hn : ∀ j, 0 < (Fs j).n := fun j => by have := (hF j).2.1; omega
    exact fun j _ => (mem_scalM_iff (Fs j).form (hF j).1 (hn j)).2 ⟨c j, hc j, rfl⟩
  have hNle : ∀ j, N j ≤ jN Fs := by
    rintro (_ | i)
    · exact le_rfl
    · exact atIdx_le_jN' Fs i
  obtain ⟨j, hj⟩ := types_of_socles (jointMRep Fs hF) (jointConjRep Fs) (jW_p Fs) N P E
    (by
      rintro (_ | i)
      · exact isInv_jN Fs hF
      · exact isInv_atIdx' Fs i fun g => P6bOddImg.isInv_adjM _ (hF i).1 g)
    (by
      rintro (_ | i)
      · exact hPinv0
      · exact isInv_atIdx' Fs i fun g => P6bOddImg.isInv_scalM _ g)
    (by
      rintro (_ | i)
      · exact hEinv0
      · exact isInv_atIdx' Fs i fun g => P6bOddImg.isInv_adjM0 _ (hF i).1 g)
    (by
      rintro (_ | i)
      · exact hPE0
      · exact atIdx_mono Fs i (hch i).1.le)
    (by
      rintro (_ | i)
      · exact fun x hx j _ => (hx j trivial).1
      · exact atIdx_mono Fs i inf_le_left)
    (by
      rintro (_ | i) X hX hlt hle
      · exact hci.2.1.2 X hX hlt hle
      · exact (hci.1 i).2 X hX hlt hle)
    (fun j => relOn_jointMRep Fs hF (hNle j))
    (by
      rintro (_ | i)
      · exact isAInjective_jointMRep Fs hF hci.2.1.1
      · exact isAInjective_jointMRep Fs hF (hci.1 i).1)
    σ hU hσ hinj hind (fun S hS => by
      rcases binary_adjoint_simple_types Fs hF hlin heven ht σ hσ hU hS with ⟨i, hi⟩ | h0
      · exact ⟨some i, hi⟩
      · exact ⟨none, h0⟩)
  rcases j with _ | i
  · exact Or.inr hj
  · exact Or.inl ⟨i, hj⟩

/-- The quotient models of `family:chain-injectives` are injective over the algebra
`F_2 I + ⊕_i R_i` of the joint sum `⊕_i M_i` (from `family_binary_adjoint`). -/
theorem family_binary_adjoint_types_inj (hF : ClProd.Stable Fs)
    (hlin : ∀ i, (Fs i).form = .linear ∨ ∃ σ H, (Fs i).form = .unitary σ H)
    (heven : ∀ i, Even (Fs i).n) (ht : 0 < t) :
    (∀ i, IsAInjective (jointMRep Fs hF) (jointConjRep Fs) (atIdx Fs i (adjM (Fs i).form))
      (atIdx Fs i (scalM (Fs i).form))) ∧
    IsAInjective (jointMRep Fs hF) (jointConjRep Fs) (jN Fs) (traceDen Fs) := by
  have hci := (family_binary_adjoint Fs hF hlin).2.2 heven ht
  exact ⟨fun i => isAInjective_jointMRep Fs hF (hci.1 i).1,
    isAInjective_jointMRep Fs hF hci.2.1.1⟩

end BinaryTypes

end GroupIso.Classical
