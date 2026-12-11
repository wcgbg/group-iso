import GroupIso.Classical.W4SqR.CompDisj
import GroupIso.Classical.Tools
import GroupIso.Cited.Structural.SteinbergLectures
import Mathlib.LinearAlgebra.Trace

/-!
# Composition-disjointness and the two-sided Chinese remainder argument over a field

Helpers for `W17Cogen.envCoverK_fqOut_linear` (`family:binary-images`: "Disjoint composition types
separate by the two-sided Chinese remainder argument"), namespace `GroupIso.W20CogenSL`. Abstract
statements over a field `k` and a group `G`.

* `compDisjoint_comp_surj`: composition-disjointness passes to a group mapping onto `G`.
* `exists_sep_pair`: for composition-disjoint finite-dimensional representations `ρ`, `ρ'` of a
  finite group, some element of `k[G]` acts as `1` on `ρ` and as `0` on `ρ'`
  (`family:joint-enveloping-splitting` for `ρ ⊕ ρ'`).
* `exists_sep_family`: the same for two finite families, pairwise composition-disjoint
  (`z = 1 - ∏_s (1 - ∏_t c_{st})`).
* `compDisjoint_of_full_le`: a representation with full enveloping algebra (absolutely irreducible
  over `k`) is composition-disjoint from a representation of the same dimension that has a proper
  nonzero invariant subspace.
* `compDisjoint_of_full_trace`: two representations with full enveloping algebras are
  composition-disjoint when the traces of some `g` differ.

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical

section Surj

variable {k G H W W' : Type*} [Field k] [Group G] [Group H] [AddCommGroup W] [Module k W]
  [AddCommGroup W'] [Module k W']

theorem isSimpleSubquot_of_comp {ρ : Representation k G W} (σ : H →* G)
    (hσ : Function.Surjective σ) {N P : Submodule k W} (hs : IsSimpleSubquot (ρ.comp σ) N P) :
    IsSimpleSubquot ρ N P where
  le := hs.le
  invN g x hx := by obtain ⟨h, rfl⟩ := hσ g; exact hs.invN h x hx
  invP g x hx := by obtain ⟨h, rfl⟩ := hσ g; exact hs.invP h x hx
  simple X hPX hXN hX := hs.simple X hPX hXN fun h x hx => hX (σ h) x hx

/-- **Composition-disjointness passes to a group mapping onto `G`.** -/
theorem compDisjoint_comp_surj (σ : H →* G) (hσ : Function.Surjective σ)
    {ρ : Representation k G W} {ρ' : Representation k G W'} {U : Submodule k W}
    {U' : Submodule k W'} (h : CompDisjoint ρ U ρ' U') :
    CompDisjoint (ρ.comp σ) U (ρ'.comp σ) U' := by
  intro N P N' P' hN hN' hs hs' ⟨f, hfN, hfP, hfs, hfe⟩
  refine h N P N' P' hN hN' (isSimpleSubquot_of_comp σ hσ hs) (isSimpleSubquot_of_comp σ hσ hs')
    ⟨f, hfN, hfP, hfs, fun g x hx => ?_⟩
  obtain ⟨h, rfl⟩ := hσ g
  exact hfe h x hx

end Surj

/-! ### The two-sided Chinese remainder argument -/

section CRT

variable {k G W W' : Type*} [Field k] [Group G] [Finite G] [AddCommGroup W] [Module k W]
  [FiniteDimensional k W] [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']

/-- **Separation of two composition-disjoint representations in the group algebra**
(`family:joint-enveloping-splitting` for `ρ ⊕ ρ'`): some `c ∈ k[G]` acts as the identity on `ρ`
and as `0` on `ρ'`. -/
theorem exists_sep_pair (ρ : Representation k G W) (ρ' : Representation k G W')
    (h : CompDisjoint ρ ⊤ ρ' ⊤) :
    ∃ c : MonoidAlgebra k G, ρ.asAlgebraHom c = 1 ∧ ρ'.asAlgebraHom c = 0 := by
  classical
  set σ := ρ.prod ρ'
  set U : Submodule k (W × W') := LinearMap.range (LinearMap.inl k W W')
  set V : Submodule k (W × W') := LinearMap.range (LinearMap.inr k W W')
  have hUV : IsCompl U V := LinearMap.isCompl_range_inl_inr
  have hU : ∀ g, ∀ x ∈ U, σ g x ∈ U := by
    rintro g _ ⟨w, rfl⟩
    exact ⟨ρ g w, by simp [σ]⟩
  have hV : ∀ g, ∀ x ∈ V, σ g x ∈ V := by
    rintro g _ ⟨w, rfl⟩
    exact ⟨ρ' g w, by simp [σ]⟩
  have hdisj : CompDisjoint σ U σ V := by
    have h1 : CompDisjoint σ ((⊤ : Submodule k W).map (LinearMap.inl k W W')) ρ' ⊤ :=
      W4SqR.compDisjoint_map_left _ LinearMap.inl_injective (fun g x => by simp [σ]) h
    have h2 := W4SqR.compDisjoint_map_right (ρ₁ := ρ') (ρ := σ) (ρ' := σ)
      (U' := (⊤ : Submodule k W).map
      (LinearMap.inl k W W')) (LinearMap.inr k W W') LinearMap.inr_injective
      (fun g x => by simp [σ]) h1
    rw [Submodule.map_top, Submodule.map_top] at h2
    exact h2
  obtain ⟨hproj, -, -⟩ := family_joint_enveloping_splitting σ U V hU hV hUV hdisj
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hproj
  have hcx : ∀ x, (c.sum fun g a => a • σ g x) = (U.subtype ∘ₗ U.projectionOnto V hUV) x :=
    fun x => by simp only [← hc, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  have hact : ∀ (τ : Representation k G W) x, τ.asAlgebraHom (MonoidAlgebra.ofCoeff c) x =
      c.sum fun g a => a • τ g x := by
    intro τ x
    rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, MonoidAlgebra.coeff_ofCoeff]
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  have hact' : ∀ x, ρ'.asAlgebraHom (MonoidAlgebra.ofCoeff c) x =
      c.sum fun g a => a • ρ' g x := by
    intro x
    rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, MonoidAlgebra.coeff_ofCoeff]
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  refine ⟨MonoidAlgebra.ofCoeff c, LinearMap.ext fun w => ?_, LinearMap.ext fun w => ?_⟩
  · have hw : ((w, 0) : W × W') ∈ U := ⟨w, rfl⟩
    have h0 := hcx (w, 0)
    rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_left hUV ⟨_, hw⟩] at h0
    have := congrArg Prod.fst h0
    simp only [Finsupp.sum, Prod.fst_sum, Prod.smul_fst] at this
    rw [hact, one_apply_eq_self]
    simpa [Finsupp.sum, σ] using this
  · have hw : ((0, w) : W × W') ∈ V := ⟨w, rfl⟩
    have h0 := hcx (0, w)
    rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_right hUV ⟨_, hw⟩] at h0
    have := congrArg Prod.snd h0
    simp only [Finsupp.sum, Prod.snd_sum, Prod.smul_snd] at this
    rw [hact', LinearMap.zero_apply]
    simpa [Finsupp.sum, σ] using this

/-- A list product in a ring with a zero factor vanishes after any ring map. -/
theorem prod_map_eq_zero {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (l : List R)
    (h : ∃ x ∈ l, φ x = 0) : φ l.prod = 0 := by
  rw [map_list_prod]
  exact List.prod_eq_zero (by obtain ⟨x, hx, hx0⟩ := h; exact hx0 ▸ List.mem_map_of_mem hx)

/-- **Separation of two finite families** (the two-sided Chinese remainder argument, `family:binary-images`): if every `P s` is composition-disjoint from every `Q t`, some `z ∈ k[G]` acts as the
identity on every `P s` and as `0` on every `Q t`. -/
theorem exists_sep_family {ι κ : Type*} [Fintype ι] [Fintype κ] (P : ι → Representation k G W)
    (Q : κ → Representation k G W) (h : ∀ s t, CompDisjoint (P s) ⊤ (Q t) ⊤) :
    ∃ z : MonoidAlgebra k G, (∀ s, (P s).asAlgebraHom z = 1) ∧ ∀ t, (Q t).asAlgebraHom z = 0 := by
  classical
  choose c hc using fun s t => exists_sep_pair (P s) (Q t) (h s t)
  -- `y_s = ∏_t c_{st}`
  let y : ι → MonoidAlgebra k G := fun s => ((Finset.univ : Finset κ).toList.map (c s)).prod
  have hy1 : ∀ s, (P s).asAlgebraHom (y s) = 1 := by
    intro s
    simp only [y, map_list_prod, List.map_map]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    exact (hc s t).1
  have hy0 : ∀ s t, (Q t).asAlgebraHom (y s) = 0 := fun s t =>
    prod_map_eq_zero (Q t).asAlgebraHom.toRingHom _
      ⟨c s t, List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ t)), (hc s t).2⟩
  refine ⟨1 - ((Finset.univ : Finset ι).toList.map fun s => 1 - y s).prod, fun s => ?_,
    fun t => ?_⟩
  · rw [map_sub, map_one]
    have : (P s).asAlgebraHom.toRingHom
        (((Finset.univ : Finset ι).toList.map fun s => 1 - y s).prod) = 0 :=
      prod_map_eq_zero _ _ ⟨1 - y s, List.mem_map_of_mem (Finset.mem_toList.2
        (Finset.mem_univ s)), by simp [hy1 s]⟩
    rw [show (P s).asAlgebraHom (((Finset.univ : Finset ι).toList.map fun s => 1 - y s).prod) = 0
      from this, sub_zero]
  · rw [map_sub, map_one, map_list_prod, List.map_map]
    rw [List.prod_eq_one fun x hx => ?_, sub_self]
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    simp [hy0 s t]

end CRT

/-! ### Composition-disjointness from absolute irreducibility -/

section Full

variable {k G W W' : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
  [AddCommGroup W'] [Module k W']

/-- With full enveloping algebra, the only invariant subspaces are `⊥` and `⊤`. -/
theorem inv_eq_bot_or_top {ρ : Representation k G W} (hfull : envAlg ρ = ⊤) (X : Submodule k W)
    (hX : ∀ g, ∀ x ∈ X, ρ g x ∈ X) : X = ⊥ ∨ X = ⊤ := by
  by_contra hne
  push Not at hne
  obtain ⟨x, hxX, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne.1
  apply hne.2
  rw [eq_top_iff]
  intro y _
  -- some endomorphism sends `x` to `y`; it lies in the span of `ρ(G)`
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.End k W, φ x = y := by
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual k W, ℓ x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hx0 ((Module.forall_dual_apply_eq_zero_iff k x).1 hcon)
    refine ⟨(ℓ x)⁻¹ • LinearMap.smulRight ℓ y, ?_⟩
    simp [hℓ]
  have hmem : φ ∈ envAlg ρ := by rw [hfull]; trivial
  have key : ∀ ψ ∈ envAlg ρ, ψ x ∈ X := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem ψ hψ => obtain ⟨g, rfl⟩ := hψ; exact hX g x hxX
    | zero => simp
    | add a b _ _ ha hb => rw [LinearMap.add_apply]; exact X.add_mem ha hb
    | smul r a _ ha => rw [LinearMap.smul_apply]; exact X.smul_mem r ha
  rw [← hφ]
  exact key φ hmem

/-- A simple subquotient of a representation with full enveloping algebra is `⊤/⊥`. -/
theorem simpleSubquot_eq_of_full {ρ : Representation k G W} (hfull : envAlg ρ = ⊤)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) : N = ⊤ ∧ P = ⊥ := by
  rcases inv_eq_bot_or_top hfull N hs.invN with hN | hN
  · exact absurd (hs.le.trans_le hN.le) not_lt_bot
  rcases inv_eq_bot_or_top hfull P hs.invP with hP | hP
  · exact ⟨hN, hP⟩
  · exact absurd (hs.le.trans_le (hN ▸ hP.ge)) (lt_irrefl _)

variable [FiniteDimensional k W] [FiniteDimensional k W']

omit [FiniteDimensional k W] in
/-- **A representation with full enveloping algebra is composition-disjoint from one of the same
dimension with a proper nonzero invariant subspace**: an isomorphic simple subquotient of the
second would have its full dimension, hence be all of it, which is not simple. -/
theorem compDisjoint_of_full_le {ρ : Representation k G W} {ρ' : Representation k G W'}
    (hfull : envAlg ρ = ⊤) (hdim : Module.finrank k W' ≤ Module.finrank k W)
    (S : Submodule k W') (hS : ∀ g, ∀ x ∈ S, ρ' g x ∈ S) (hS0 : S ≠ ⊥) (hS1 : S ≠ ⊤) :
    CompDisjoint ρ ⊤ ρ' ⊤ := by
  rintro N P N' P' - - hs hs' ⟨f, hfN, hfP, -, -⟩
  obtain ⟨rfl, rfl⟩ := simpleSubquot_eq_of_full hfull hs
  -- `f` is injective with image in `N'` modulo `P'`
  set q : W' →ₗ[k] W' ⧸ P' := P'.mkQ
  have hinj : Function.Injective (q ∘ₗ f) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    exact (hfP x trivial).1 hx
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := Submodule.finrank_quotient_add_finrank P'
  have h3 := Submodule.finrank_le P'
  have hP' : Module.finrank k P' = 0 := by omega
  have hP'b : P' = ⊥ := Submodule.finrank_eq_zero.1 hP'
  -- `N' = ⊤`: the image of `f` lies in `N'`
  have hN' : N' = ⊤ := by
    have hrange : LinearMap.range f ≤ N' := by rintro _ ⟨x, rfl⟩; exact hfN x trivial
    have hfi : Function.Injective f := by
      intro x y hxy
      apply hinj
      simp [hxy]
    have h4 := LinearMap.finrank_range_of_inj hfi
    have h5 := Submodule.finrank_mono hrange
    have h6 := Submodule.finrank_le N'
    exact Submodule.eq_top_of_finrank_eq (by omega)
  subst hP'b hN'
  rcases hs'.simple S bot_le le_top hS with h | h
  · exact hS0 h
  · exact hS1 h

omit [FiniteDimensional k W] [FiniteDimensional k W'] in
/-- An isomorphism of `⊤/⊥` subquotients is a linear equivalence intertwining the actions. -/
theorem trace_eq_of_subquotIso {ρ : Representation k G W} {ρ' : Representation k G W'}
    (h : SubquotIso ρ ⊤ ⊥ ρ' ⊤ ⊥) (g : G) :
    LinearMap.trace k W (ρ g) = LinearMap.trace k W' (ρ' g) := by
  obtain ⟨f, -, hfP, hfs, hfe⟩ := h
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    exact (hfP x trivial).1 (by simpa using hx)
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, -, hx⟩ := hfs y trivial
    exact ⟨x, by simpa [sub_eq_zero] using hx⟩
  let e : W ≃ₗ[k] W' := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  have hconj : e.conj (ρ g) = ρ' g := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hsurj y
    have := hfe g x trivial
    rw [Submodule.mem_bot, sub_eq_zero] at this
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change f (ρ g (e.symm (e x))) = _
    rw [LinearEquiv.symm_apply_apply, this]
  rw [← hconj, LinearMap.trace_conj']

omit [FiniteDimensional k W] [FiniteDimensional k W'] in
/-- **Two representations with full enveloping algebras are composition-disjoint when the traces of
some element differ.** -/
theorem compDisjoint_of_full_trace {ρ : Representation k G W} {ρ' : Representation k G W'}
    (hfull : envAlg ρ = ⊤) (hfull' : envAlg ρ' = ⊤) (g : G)
    (htr : LinearMap.trace k W (ρ g) ≠ LinearMap.trace k W' (ρ' g)) :
    CompDisjoint ρ ⊤ ρ' ⊤ := by
  intro N P N' P' _ _ hs hs' hiso
  obtain ⟨rfl, rfl⟩ := simpleSubquot_eq_of_full hfull hs
  obtain ⟨rfl, rfl⟩ := simpleSubquot_eq_of_full hfull' hs'
  exact htr (trace_eq_of_subquotIso hiso g)

end Full

end GroupIso.W20CogenSL
