import GroupIso.ThreeTensor.TTI2.Deep.G7P.Charge

/-!
# Distinct simple constituents of a direct sum of simple modules

Elementary module theory for the measure `ν` of `tensor:tensor-details` ("the dimension of one copy
of each distinct selected natural module; repeated occurrences are counted once"), in the form
`W14G7P.typeSum` (the largest total dimension of a family of pairwise non-isomorphic nontrivial
simple invariant subquotients, `W14G7P.SimpleSQ`, `W14G7P.IsoSQ`), for a family `σ` of linear maps
of a vector space `W` over a field:

* `isoSQ_id`, `isoSQ_trans`, `isoSQ_symm`: isomorphism of invariant subquotients is induced by the
  identity in the second isomorphism theorem, transitive, and symmetric;
* `finrank_eq_of_isoSQ`: isomorphic subquotients have the same dimension;
* `isoSQ_of_simpleSQ` (Jordan–Hölder for a direct sum of simple modules): if `W` is the direct sum
  of invariant simple submodules `O a` (in the form: `F i = ⨆_{a < i} O a`, `F n = ⊤`,
  `O a ⊓ F a = ⊥`), every simple invariant subquotient is isomorphic to some `O a`;
* `typeSum_eq`: if moreover every `O a` is nontrivial, `typeSum σ` is the sum of the dimensions of
  one `O a` from each isomorphism class.

Not a numbered environment.
-/

namespace GroupIso.W17Nu

open Module GroupIso.W14G7P

section Abstract

variable {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] {σ : ι → (W →ₗ[K] W)}

variable (σ) in
/-- `M` is invariant under every `σ i`. -/
def Inv (M : Submodule K W) : Prop := ∀ i, ∀ u ∈ M, σ i u ∈ M

theorem inv_bot : Inv σ ⊥ := fun i u hu => by
  rw [(Submodule.mem_bot K).1 hu, map_zero]; exact Submodule.zero_mem _

theorem inv_top : Inv σ ⊤ := fun _ _ _ => Submodule.mem_top

theorem inv_sup {M N : Submodule K W} (hM : Inv σ M) (hN : Inv σ N) : Inv σ (M ⊔ N) := by
  intro i u hu
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
  rw [map_add]; exact Submodule.add_mem_sup (hM i y hy) (hN i z hz)

theorem inv_inf {M N : Submodule K W} (hM : Inv σ M) (hN : Inv σ N) : Inv σ (M ⊓ N) :=
  fun i u hu => ⟨hM i u hu.1, hN i u hu.2⟩

theorem inv_iSup {α : Sort*} {M : α → Submodule K W} (h : ∀ a, Inv σ (M a)) :
    Inv σ (⨆ a, M a) := by
  intro i u hu
  exact Submodule.iSup_induction M (motive := fun x => σ i x ∈ ⨆ a, M a) hu
    (fun a x hx => Submodule.mem_iSup_of_mem a (h a i x hx))
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)

/-! ### Isomorphism of subquotients -/

/-- **The second isomorphism theorem**: `U/L ≅ U'/L'` through the identity when `U ≤ U'`,
`U ⊓ L' = L` and `U ⊔ L' = U'`. -/
theorem isoSQ_id {L U L' U' : Submodule K W} (hU : U ≤ U') (hcap : U ⊓ L' = L)
    (hsup : U ⊔ L' = U') : IsoSQ σ L U L' U' := by
  refine ⟨LinearMap.id, fun u hu => hU hu, fun u hu => ⟨fun h => ?_, fun h => ?_⟩,
    fun u' hu' => ?_, fun i u _ => ?_⟩
  · rw [← hcap]; exact ⟨hu, h⟩
  · have : u ∈ U ⊓ L' := hcap ▸ h
    exact this.2
  · rw [← hsup] at hu'
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hu'
    exact ⟨y, hy, by simpa using hz⟩
  · simp

theorem isoSQ_trans {L U L' U' L'' U'' : Submodule K W} (hU : Inv σ U) (hU' : Inv σ U')
    (h1 : IsoSQ σ L U L' U') (h2 : IsoSQ σ L' U' L'' U'') : IsoSQ σ L U L'' U'' := by
  obtain ⟨φ, m1, k1, s1, e1⟩ := h1
  obtain ⟨φ', m2, k2, s2, e2⟩ := h2
  refine ⟨φ'.comp φ, fun u hu => m2 _ (m1 u hu), fun u hu => ?_, fun u'' hu'' => ?_,
    fun i u hu => ?_⟩
  · simp only [LinearMap.comp_apply]; rw [k2 _ (m1 u hu)]; exact k1 u hu
  · obtain ⟨u', hu', hd⟩ := s2 u'' hu''
    obtain ⟨u, hu, hd'⟩ := s1 u' hu'
    refine ⟨u, hu, ?_⟩
    have hmem : u' - φ u ∈ U' := Submodule.sub_mem _ hu' (m1 u hu)
    have h3 : φ' (u' - φ u) ∈ L'' := (k2 _ hmem).2 hd'
    have e : u'' - φ' (φ u) = (u'' - φ' u') + φ' (u' - φ u) := by rw [map_sub]; abel
    simp only [LinearMap.comp_apply]; rw [e]; exact Submodule.add_mem _ hd h3
  · simp only [LinearMap.comp_apply]
    have hA : φ (σ i u) - σ i (φ u) ∈ U' :=
      Submodule.sub_mem _ (m1 _ (hU i u hu)) (hU' i _ (m1 u hu))
    have h3 : φ' (φ (σ i u) - σ i (φ u)) ∈ L'' := (k2 _ hA).2 (e1 i u hu)
    have e : φ' (φ (σ i u)) - σ i (φ' (φ u)) =
        φ' (φ (σ i u) - σ i (φ u)) + (φ' (σ i (φ u)) - σ i (φ' (φ u))) := by
      rw [map_sub]; abel
    rw [e]; exact Submodule.add_mem _ h3 (e2 i _ (m1 u hu))

/-- **A lift of the inverse isomorphism**: for `U/L ≅ U'/L'` (through `φ`), a linear map `ψ` of `W`
sending `U'` into `U` with `φ (ψ u') ≡ u' (mod L')`. -/
theorem exists_inv_lift {L U L' U' : Submodule K W} {φ : W →ₗ[K] W}
    (k1 : ∀ u ∈ U, φ u ∈ L' ↔ u ∈ L) (s1 : ∀ u' ∈ U', ∃ u ∈ U, u' - φ u ∈ L') :
    ∃ ψ : W →ₗ[K] W, ∀ u' ∈ U', ψ u' ∈ U ∧ φ (ψ u') - u' ∈ L' := by
  set LU : Submodule K U := L.comap U.subtype with hLU
  obtain ⟨T, hT⟩ := LU.exists_isCompl
  set Φ : T →ₗ[K] W ⧸ L' := L'.mkQ ∘ₗ φ ∘ₗ U.subtype ∘ₗ T.subtype with hΦ
  have hinj : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    have h1 : φ ((t : U) : W) ∈ L' := by
      simpa [hΦ, Submodule.Quotient.mk_eq_zero] using ht
    have h2 : ((t : U) : W) ∈ L := (k1 _ (t : U).2).1 h1
    have h3 : (t : U) ∈ LU ⊓ T := ⟨h2, t.2⟩
    rw [hT.inf_eq_bot, Submodule.mem_bot] at h3
    exact Subtype.ext h3
  obtain ⟨g, hg⟩ := Φ.exists_leftInverse_of_injective hinj
  refine ⟨U.subtype ∘ₗ T.subtype ∘ₗ g ∘ₗ L'.mkQ, fun u' hu' => ⟨(g (L'.mkQ u') : U).2, ?_⟩⟩
  obtain ⟨u, hu, hd⟩ := s1 u' hu'
  have hmem : (⟨u, hu⟩ : U) ∈ LU ⊔ T := by rw [hT.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨l, hl, t, ht, hlt⟩ := Submodule.mem_sup.1 hmem
  have hlL : ((l : U) : W) ∈ L := hl
  have hφl : φ ((l : U) : W) ∈ L' := (k1 _ (l : U).2).2 hlL
  have hu_eq : u = (l : W) + (t : W) := by
    have := congrArg Subtype.val hlt; simpa using this.symm
  have hΦt : Φ ⟨t, ht⟩ = L'.mkQ u' := by
    simp only [hΦ, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    have e : φ (t : W) - u' = φ ((l : U) : W) + φ u - u' - φ ((l : U) : W) - φ (t : W) +
        φ (t : W) + φ (t : W) - φ u := by abel
    have e2 : φ u = φ ((l : U) : W) + φ (t : W) := by rw [hu_eq, map_add]
    have : φ (t : W) - u' = -(u' - φ u) - φ ((l : U) : W) := by rw [e2]; abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ hd) hφl
  have hgt : g (L'.mkQ u') = ⟨t, ht⟩ := by
    rw [← hΦt]
    exact congrArg (fun F => F ⟨t, ht⟩) hg
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  rw [hgt]
  have := hΦt
  simp only [hΦ, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply] at this
  exact (Submodule.Quotient.eq L').1 this

theorem isoSQ_symm {L U L' U' : Submodule K W} (hU : Inv σ U) (hU' : Inv σ U') (hL' : Inv σ L')
    (h : IsoSQ σ L U L' U') : IsoSQ σ L' U' L U := by
  obtain ⟨φ, m1, k1, s1, e1⟩ := h
  obtain ⟨ψ, hψ⟩ := exists_inv_lift k1 s1
  refine ⟨ψ, fun u' hu' => (hψ u' hu').1, fun u' hu' => ⟨fun h => ?_, fun h => ?_⟩,
    fun u hu => ⟨φ u, m1 u hu, ?_⟩, fun i u' hu' => ?_⟩
  · have h1 : φ (ψ u') ∈ L' := (k1 _ (hψ u' hu').1).2 h
    have : u' = φ (ψ u') - (φ (ψ u') - u') := by abel
    rw [this]; exact Submodule.sub_mem _ h1 (hψ u' hu').2
  · have h1 : φ (ψ u') ∈ L' := by
      have : φ (ψ u') = (φ (ψ u') - u') + u' := by abel
      rw [this]; exact Submodule.add_mem _ (hψ u' hu').2 h
    exact (k1 _ (hψ u' hu').1).1 h1
  · obtain ⟨hψU, hψd⟩ := hψ (φ u) (m1 u hu)
    have hmem : u - ψ (φ u) ∈ U := Submodule.sub_mem _ hu hψU
    refine (k1 _ hmem).1 ?_
    have : φ (u - ψ (φ u)) = -(φ (ψ (φ u)) - φ u) := by rw [map_sub]; abel
    rw [this]; exact Submodule.neg_mem _ hψd
  · obtain ⟨a1, a2⟩ := hψ (σ i u') (hU' i u' hu')
    obtain ⟨b1, b2⟩ := hψ u' hu'
    have hmem : ψ (σ i u') - σ i (ψ u') ∈ U := Submodule.sub_mem _ a1 (hU i _ b1)
    refine (k1 _ hmem).1 ?_
    have e : φ (ψ (σ i u') - σ i (ψ u')) = (φ (ψ (σ i u')) - σ i u') -
        (φ (σ i (ψ u')) - σ i (φ (ψ u'))) - σ i (φ (ψ u') - u') := by
      rw [map_sub, map_sub]; abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ a2 (e1 i _ b1)) (hL' i _ b2)

/-- **Isomorphic subquotients have the same dimension.** -/
theorem finrank_eq_of_isoSQ [FiniteDimensional K W] {L U L' U' : Submodule K W} (hLU : L ≤ U)
    (hLU' : L' ≤ U') (h : IsoSQ σ L U L' U') :
    finrank K U - finrank K L = finrank K U' - finrank K L' := by
  obtain ⟨φ, m1, k1, s1, -⟩ := h
  -- `Φ : U → W/L'`, `u ↦ φ u + L'`, with kernel `L` and image `U'/L'`
  set Φ : U →ₗ[K] W ⧸ L' := L'.mkQ ∘ₗ φ ∘ₗ U.subtype with hΦ
  set Ψ : U' →ₗ[K] W ⧸ L' := L'.mkQ ∘ₗ U'.subtype with hΨ
  have hker : LinearMap.ker Φ = L.comap U.subtype := by
    ext u
    simp only [LinearMap.mem_ker, hΦ, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact k1 _ u.2
  have hker' : LinearMap.ker Ψ = L'.comap U'.subtype := by
    ext u
    simp [hΨ, Submodule.Quotient.mk_eq_zero]
  have hrange : LinearMap.range Φ = LinearMap.range Ψ := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      exact ⟨⟨φ u, m1 _ u.2⟩, rfl⟩
    · rintro _ ⟨u', rfl⟩
      obtain ⟨u, hu, hd⟩ := s1 u' u'.2
      refine ⟨⟨u, hu⟩, ?_⟩
      simp only [hΦ, hΨ, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq]
      have : φ u - (u' : W) = -((u' : W) - φ u) := by abel
      rw [this]; exact Submodule.neg_mem _ hd
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [hker, (Submodule.comapSubtypeEquivOfLe hLU).finrank_eq] at h1
  rw [hker', (Submodule.comapSubtypeEquivOfLe hLU').finrank_eq] at h2
  rw [hrange] at h1
  omega

/-! ### Jordan–Hölder for a direct sum of simple modules -/

variable (σ) in
/-- `O` is a simple invariant submodule: nonzero, and every invariant submodule of it is `⊥` or
`O`. -/
structure SimpleSub (O : Submodule K W) : Prop where
  inv : Inv σ O
  ne : O ≠ ⊥
  simple : ∀ M : Submodule K W, Inv σ M → M ≤ O → M = ⊥ ∨ M = O

/-- The partial sums `F i = ⨆_{a < i} O a`. -/
def partSum {n : ℕ} (O : Fin n → Submodule K W) (i : ℕ) : Submodule K W :=
  ⨆ (a : Fin n) (_ : a.val < i), O a

theorem partSum_zero {n : ℕ} (O : Fin n → Submodule K W) : partSum O 0 = ⊥ := by
  simp [partSum]

theorem partSum_succ {n : ℕ} (O : Fin n → Submodule K W) (a : Fin n) :
    partSum O (a.val + 1) = partSum O a.val ⊔ O a := by
  apply le_antisymm
  · refine iSup₂_le fun b hb => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | hb
    · exact le_sup_of_le_left (le_iSup₂_of_le b hb le_rfl)
    · have : b = a := Fin.ext hb
      subst this; exact le_sup_right
  · refine sup_le (iSup₂_le fun b hb => le_iSup₂_of_le b (by omega) le_rfl)
      (le_iSup₂_of_le a (by omega) le_rfl)

theorem partSum_mono {n : ℕ} (O : Fin n → Submodule K W) {i j : ℕ} (h : i ≤ j) :
    partSum O i ≤ partSum O j :=
  iSup₂_le fun b hb => le_iSup₂_of_le b (by omega) le_rfl

theorem inv_partSum {n : ℕ} {O : Fin n → Submodule K W} (hO : ∀ a, Inv σ (O a)) (i : ℕ) :
    Inv σ (partSum O i) :=
  inv_iSup fun a => inv_iSup fun _ => hO a

/-- **Every simple invariant subquotient of a direct sum of simple invariant submodules is
isomorphic to one of them** (Jordan–Hölder). -/
theorem isoSQ_of_simpleSQ {n : ℕ} {O : Fin n → Submodule K W} (hO : ∀ a, SimpleSub σ (O a))
    (htop : partSum O n = ⊤) (hdisj : ∀ a : Fin n, O a ⊓ partSum O a.val = ⊥)
    {L U : Submodule K W} (hs : SimpleSQ σ L U) : ∃ a, IsoSQ σ L U ⊥ (O a) := by
  classical
  set F := partSum O with hF
  have hFi : ∀ i, Inv σ (F i) := inv_partSum fun a => (hO a).inv
  have hex : ∃ i, U ≤ L ⊔ F i := ⟨n, by rw [htop, sup_top_eq]; exact le_top⟩
  set i := Nat.find hex with hi
  have hPi : U ≤ L ⊔ F i := Nat.find_spec hex
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0, hF, partSum_zero, sup_bot_eq] at hPi
    exact (lt_irrefl _ (lt_of_lt_of_le hs.lt hPi))
  have hin : i ≤ n := Nat.find_min' hex (by rw [htop, sup_top_eq]; exact le_top)
  set a : Fin n := ⟨i - 1, by omega⟩ with ha
  have hai : a.val + 1 = i := by simp [ha]; omega
  have hlt : a.val < i := by simp only [ha]; omega
  have hnP : ¬ U ≤ L ⊔ F a.val := Nat.find_min hex hlt
  have hsucc : F i = F a.val ⊔ O a := by rw [← hai]; exact partSum_succ O a
  have hPa : U ≤ L ⊔ F (a.val + 1) := by rw [hai]; exact hPi
  rw [hai] at hPa
  -- (a) `U ⊓ (L ⊔ F a) = L`
  have hA : U ⊓ (L ⊔ F a.val) = L := by
    rcases hs.simple (U ⊓ (L ⊔ F a.val)) (inv_inf hs.invU (inv_sup hs.invL (hFi _)))
      (le_inf hs.lt.le le_sup_left) inf_le_left with h | h
    · exact h
    · exact absurd (h ▸ inf_le_right) hnP
  -- (b) `F (a+1) ⊓ (L ⊔ F a) = F a`
  have hB : F i ⊓ (L ⊔ F a.val) = F a.val := by
    rcases (hO a).simple ((L ⊔ F a.val) ⊓ O a) (inv_inf (inv_sup hs.invL (hFi _)) (hO a).inv)
      inf_le_right with h | h
    · rw [hsucc, sup_inf_assoc_of_le (O a) (le_sup_right : F a.val ≤ L ⊔ F a.val), inf_comm, h,
        sup_bot_eq]
    · exfalso
      have hOa : O a ≤ L ⊔ F a.val := h ▸ inf_le_left
      apply hnP
      calc U ≤ L ⊔ F i := hPi
        _ = L ⊔ (F a.val ⊔ O a) := by rw [hsucc]
        _ ≤ L ⊔ F a.val := sup_le (le_sup_left) (sup_le le_sup_right hOa)
  -- (c) `U ⊔ F a = L ⊔ F (a+1)`
  have hC : U ⊔ F a.val = L ⊔ F i := by
    apply le_antisymm
    · exact sup_le hPi (le_sup_of_le_right (partSum_mono O (by omega)))
    · rcases (hO a).simple ((U ⊔ F a.val) ⊓ O a) (inv_inf (inv_sup hs.invU (hFi _)) (hO a).inv)
        inf_le_right with h | h
      · exfalso
        apply hnP
        have hle : L ⊔ F a.val ≤ U ⊔ F a.val := sup_le_sup_right hs.lt.le _
        have e : (U ⊔ F a.val) ⊓ ((L ⊔ F a.val) ⊔ O a) =
            (L ⊔ F a.val) ⊔ ((U ⊔ F a.val) ⊓ O a) := by
          rw [inf_comm, sup_inf_assoc_of_le (O a) hle, inf_comm]
        rw [h, sup_bot_eq] at e
        have hU2 : U ⊔ F a.val ≤ (L ⊔ F a.val) ⊔ O a := by
          calc U ⊔ F a.val ≤ L ⊔ F i :=
                sup_le hPi (le_sup_of_le_right (partSum_mono O (by omega)))
            _ = (L ⊔ F a.val) ⊔ O a := by rw [hsucc, sup_assoc]
        rw [← e]
        exact le_trans le_sup_left (le_inf le_rfl hU2)
      · have hOa : O a ≤ U ⊔ F a.val := h ▸ inf_le_left
        rw [hsucc]
        exact sup_le (le_trans hs.lt.le le_sup_left) (sup_le le_sup_right hOa)
  -- the isomorphisms through the identity
  have i1 : IsoSQ σ L U (L ⊔ F a.val) (U ⊔ F a.val) :=
    isoSQ_id le_sup_left hA (by rw [← sup_assoc, sup_eq_left.2 hs.lt.le])
  have i2 : IsoSQ σ ⊥ (O a) (F a.val) (F i) :=
    isoSQ_id (by rw [hsucc]; exact le_sup_right) (hdisj a) (by rw [hsucc, sup_comm])
  have i3 : IsoSQ σ (F a.val) (F i) (L ⊔ F a.val) (U ⊔ F a.val) := by
    refine isoSQ_id ?_ hB ?_
    · rw [hC]; exact le_sup_right
    · rw [hC, sup_comm, sup_assoc, sup_eq_right.2 (partSum_mono O (by omega))]
  have i23 : IsoSQ σ ⊥ (O a) (L ⊔ F a.val) (U ⊔ F a.val) :=
    isoSQ_trans (hO a).inv (hFi i) i2 i3
  exact ⟨a, isoSQ_trans hs.invU (inv_sup hs.invU (hFi _)) i1
    (isoSQ_symm (hO a).inv (inv_sup hs.invU (hFi _)) (inv_sup hs.invL (hFi _)) i23)⟩

/-! ### The sum of the distinct types -/

/-- One representative of each isomorphism class of the `O a`: those not isomorphic to an earlier
one. -/
noncomputable def repsO {n : ℕ} (O : Fin n → Submodule K W) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun a => ∀ b : Fin n, b < a → ¬ IsoSQ σ ⊥ (O b) ⊥ (O a)

theorem mem_repsO {n : ℕ} {O : Fin n → Submodule K W} {a : Fin n} :
    a ∈ repsO (σ := σ) O ↔ ∀ b : Fin n, b < a → ¬ IsoSQ σ ⊥ (O b) ⊥ (O a) := by
  classical
  simp [repsO]

/-- Every `O a` is isomorphic to a representative. -/
theorem exists_repsO {n : ℕ} {O : Fin n → Submodule K W} (hO : ∀ a, Inv σ (O a)) (a : Fin n) :
    ∃ b ∈ repsO (σ := σ) O, IsoSQ σ ⊥ (O b) ⊥ (O a) := by
  classical
  have hex : ∃ k, ∃ b : Fin n, b.val = k ∧ IsoSQ σ ⊥ (O b) ⊥ (O a) :=
    ⟨a.val, a, rfl, isoSQ_id le_rfl (by simp) (by simp)⟩
  obtain ⟨b, hb, hiso⟩ := Nat.find_spec hex
  refine ⟨b, mem_repsO.2 fun c hc hcb => ?_, hiso⟩
  have : Nat.find hex ≤ c.val := Nat.find_min' hex ⟨c, rfl, isoSQ_trans (hO c) (hO b) hcb hiso⟩
  have : c.val < b.val := hc
  omega

/-- **The sum of the distinct types**: if `W` is the direct sum of simple nontrivial invariant
submodules `O a`, then `typeSum σ` is the sum of the dimensions of one `O a` from each
isomorphism class. -/
theorem typeSum_eq [FiniteDimensional K W] {n : ℕ} {O : Fin n → Submodule K W}
    (hO : ∀ a, SimpleSub σ (O a)) (hnt : ∀ a, ∃ i, ∃ u ∈ O a, σ i u ≠ u)
    (htop : partSum O n = ⊤) (hdisj : ∀ a : Fin n, O a ⊓ partSum O a.val = ⊥) :
    typeSum σ = ∑ a ∈ repsO (σ := σ) O, finrank K (O a) := by
  classical
  have hsq : ∀ a, SimpleSQ σ ⊥ (O a) := fun a =>
    ⟨fun i u hu => by rw [(Submodule.mem_bot K).1 hu, map_zero]; exact Submodule.zero_mem _,
      (hO a).inv, bot_lt_iff_ne_bot.2 (hO a).ne,
      fun M hM _ hMO => (hO a).simple M hM hMO,
      by obtain ⟨i, u, hu, hne⟩ := hnt a
         exact ⟨i, u, hu, fun h => hne (sub_eq_zero.1 ((Submodule.mem_bot K).1 h))⟩⟩
  -- isomorphism between two `O a` is symmetric
  have hsymm : ∀ a b, IsoSQ σ ⊥ (O a) ⊥ (O b) → IsoSQ σ ⊥ (O b) ⊥ (O a) := fun a b h =>
    isoSQ_symm (hO a).inv (hO b).inv inv_bot h
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · -- the representatives form an admissible family
    set r := repsO (σ := σ) O with hr
    let e := r.equivFin
    refine ⟨r.card, fun _ => ⊥, fun j => O (e.symm j : Fin n), fun j => hsq _, ?_, ?_⟩
    · intro j j' hjj'
      by_contra hne
      have hne' : (e.symm j : Fin n) ≠ (e.symm j' : Fin n) := by
        intro h; exact hne (e.symm.injective (Subtype.ext h))
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact (mem_repsO.1 (e.symm j').2) _ hlt hjj'
      · exact (mem_repsO.1 (e.symm j).2) _ hlt (hsymm _ _ hjj')
    · simp only [finrank_bot, Nat.sub_zero]
      rw [← Finset.sum_coe_sort r]
      exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
  · -- every admissible family has at most this total dimension
    rintro m ⟨k, L, U, hsimp, hdist, rfl⟩
    have hiso : ∀ j, ∃ b ∈ repsO (σ := σ) O, IsoSQ σ (L j) (U j) ⊥ (O b) := by
      intro j
      obtain ⟨a, ha⟩ := isoSQ_of_simpleSQ hO htop hdisj (hsimp j)
      obtain ⟨b, hb, hba⟩ := exists_repsO (fun a => (hO a).inv) a
      exact ⟨b, hb, isoSQ_trans (hsimp j).invU (hO a).inv ha (hsymm _ _ hba)⟩
    choose f hf hfi using hiso
    have hinj : Function.Injective f := by
      intro j j' h
      apply hdist j j'
      have h2 := hfi j'
      rw [← h] at h2
      exact isoSQ_trans (hsimp j).invU (hO _).inv (hfi j)
        (isoSQ_symm (hsimp j').invU (hO _).inv inv_bot h2)
    have hdim : ∀ j, finrank K (U j) - finrank K (L j) = finrank K (O (f j)) := by
      intro j
      have := finrank_eq_of_isoSQ (hsimp j).lt.le bot_le (hfi j)
      simpa using this
    simp only [hdim]
    rw [← Finset.sum_image (f := fun b => finrank K (O b)) (s := Finset.univ) (g := f)
      (fun j _ j' _ h => hinj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb; exact hf j)
      (fun _ _ _ => Nat.zero_le _)

/-! ### A direct sum given by embeddings and projections -/

section Decomp

variable {n : ℕ} {M : Fin n → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module K (M a)]
  (emb : ∀ a, M a →ₗ[K] W) (prj : ∀ a, W →ₗ[K] M a)

/-- **`W` is the direct sum of the images of the `emb a`**, with projections `prj a`. -/
structure Decomp : Prop where
  pi : ∀ a v, prj a (emb a v) = v
  po : ∀ a b, a ≠ b → ∀ v, prj b (emb a v) = 0
  sum : ∀ w, ∑ a, emb a (prj a w) = w

variable {emb prj} (hD : Decomp emb prj) {J : Type*} {c : J → ι} (hc : Function.Surjective c)
  {τ : ∀ a, J → (M a →ₗ[K] M a)} (heq : ∀ a j v, σ (c j) (emb a v) = emb a (τ a j v))
include hD

theorem Decomp.inj (a : Fin n) : Function.Injective (emb a) := fun v w h => by
  rw [← hD.pi a v, ← hD.pi a w, h]

theorem Decomp.top : partSum (fun a => LinearMap.range (emb a)) n = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [← hD.sum w]
  exact Submodule.sum_mem _ fun a _ =>
    (le_iSup₂_of_le a a.2 le_rfl : LinearMap.range (emb a) ≤ _) (LinearMap.mem_range_self _ _)

theorem Decomp.disj (a : Fin n) :
    LinearMap.range (emb a) ⊓ partSum (fun a => LinearMap.range (emb a)) a.val = ⊥ := by
  rw [eq_bot_iff]
  rintro w ⟨⟨v, rfl⟩, hw⟩
  have hle : partSum (fun a => LinearMap.range (emb a)) a.val ≤ LinearMap.ker (prj a) :=
    iSup₂_le fun b hb => by
      rintro _ ⟨u, rfl⟩
      exact hD.po b a (fun h => by rw [h] at hb; exact lt_irrefl _ hb) u
  have h0 : prj a (emb a v) = 0 := hle hw
  rw [hD.pi] at h0
  rw [h0, map_zero]; exact Submodule.zero_mem _

omit hD in
include hc heq in
theorem inv_range (a : Fin n) : Inv σ (LinearMap.range (emb a)) := by
  rintro i _ ⟨v, rfl⟩
  obtain ⟨j, rfl⟩ := hc i
  rw [heq]; exact LinearMap.mem_range_self _ _

include hc heq in
theorem Decomp.simpleSub (a : Fin n)
    (hirr : ∀ N : Submodule K (M a), (∀ j, ∀ v ∈ N, τ a j v ∈ N) → N = ⊥ ∨ N = ⊤)
    (hnt : ∃ j v, τ a j v ≠ v) : SimpleSub σ (LinearMap.range (emb a)) := by
  refine ⟨inv_range hc heq a, ?_, fun M' hM' hle => ?_⟩
  · obtain ⟨j, v, hv⟩ := hnt
    intro h
    have : emb a v ∈ LinearMap.range (emb a) := LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot, ← map_zero (emb a)] at this
    rw [hD.inj a this, map_zero] at hv
    exact hv rfl
  · rcases hirr (M'.comap (emb a)) (fun j v hv => by
      show emb a (τ a j v) ∈ M'
      rw [← heq]; exact hM' _ _ hv) with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨v, rfl⟩ := hle hx
      have : v ∈ M'.comap (emb a) := hx
      rw [h, Submodule.mem_bot] at this
      rw [this, map_zero]; exact Submodule.zero_mem _
    · right
      refine le_antisymm hle ?_
      rintro _ ⟨v, rfl⟩
      have : v ∈ M'.comap (emb a) := h ▸ Submodule.mem_top
      exact this

include heq in
theorem Decomp.nontriv (a : Fin n) (hnt : ∃ j v, τ a j v ≠ v) :
    ∃ i, ∃ u ∈ LinearMap.range (emb a), σ i u ≠ u := by
  obtain ⟨j, v, hv⟩ := hnt
  refine ⟨c j, emb a v, LinearMap.mem_range_self _ _, fun h => hv (hD.inj a ?_)⟩
  rw [← heq]; exact h

include hc heq in
/-- **Isomorphism of two summands** is an isomorphism of the modules `M a`, `M b` intertwining the
actions `τ`. -/
theorem Decomp.iso_iff (a b : Fin n) :
    IsoSQ σ ⊥ (LinearMap.range (emb a)) ⊥ (LinearMap.range (emb b)) ↔
      ∃ e : M a ≃ₗ[K] M b, ∀ j v, e (τ a j v) = τ b j (e v) := by
  constructor
  · rintro ⟨φ, m1, k1, s1, e1⟩
    have hφ : ∀ v, emb b (prj b (φ (emb a v))) = φ (emb a v) := by
      intro v
      obtain ⟨u, hu⟩ := m1 _ (LinearMap.mem_range_self _ v)
      rw [← hu, hD.pi]
    set E : M a →ₗ[K] M b := prj b ∘ₗ φ ∘ₗ emb a with hE
    have hinj : Function.Injective E := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h1 : φ (emb a v) = 0 := by
        rw [← hφ]; simp only [hE, LinearMap.comp_apply] at hv; rw [hv, map_zero]
      have h2 := (k1 _ (LinearMap.mem_range_self _ v)).1 (by rw [h1]; exact Submodule.zero_mem _)
      rw [Submodule.mem_bot] at h2
      exact hD.inj a (by rw [h2, map_zero])
    have hsurj : Function.Surjective E := by
      intro v'
      obtain ⟨u, ⟨v, rfl⟩, hd⟩ := s1 _ (LinearMap.mem_range_self _ v')
      rw [Submodule.mem_bot, sub_eq_zero] at hd
      exact ⟨v, by simp only [hE, LinearMap.comp_apply]; rw [← hd, hD.pi]⟩
    refine ⟨LinearEquiv.ofBijective E ⟨hinj, hsurj⟩, fun j v => ?_⟩
    simp only [LinearEquiv.ofBijective_apply, hE, LinearMap.comp_apply]
    have h3 := e1 (c j) _ (LinearMap.mem_range_self _ v)
    rw [Submodule.mem_bot, sub_eq_zero, heq] at h3
    rw [h3]
    conv_lhs => rw [← hφ v]
    rw [heq, hD.pi]
  · rintro ⟨e, he⟩
    refine ⟨emb b ∘ₗ e.toLinearMap ∘ₗ prj a, fun u hu => ?_, fun u hu => ?_, fun u' hu' => ?_,
      fun i u hu => ?_⟩
    · exact LinearMap.mem_range_self _ _
    · obtain ⟨v, rfl⟩ := hu
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hD.pi, Submodule.mem_bot]
      constructor
      · intro h
        have : e v = 0 := hD.inj b (by rw [h, map_zero])
        rw [e.map_eq_zero_iff.1 this, map_zero]
      · intro h
        rw [← map_zero (emb a)] at h
        rw [hD.inj a h, map_zero, map_zero]
    · obtain ⟨v', rfl⟩ := hu'
      refine ⟨emb a (e.symm v'), LinearMap.mem_range_self _ _, ?_⟩
      simp [hD.pi]
    · obtain ⟨v, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hc i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mem_bot]
      rw [heq, hD.pi, hD.pi, he, heq, sub_self]

theorem Decomp.finrank_range [∀ a, FiniteDimensional K (M a)] (a : Fin n) :
    finrank K (LinearMap.range (emb a)) = finrank K (M a) :=
  LinearMap.finrank_range_of_inj (hD.inj a)

include hc heq in
/-- **`typeSum` of a direct sum of simple nontrivial summands**: the sum of the dimensions of one
`M a` from each isomorphism class of the actions `τ`. -/
theorem Decomp.typeSum_eq [FiniteDimensional K W] [∀ a, FiniteDimensional K (M a)]
    (hirr : ∀ a, ∀ N : Submodule K (M a), (∀ j, ∀ v ∈ N, τ a j v ∈ N) → N = ⊥ ∨ N = ⊤)
    (hnt : ∀ a, ∃ j v, τ a j v ≠ v) :
    typeSum σ = ∑ a ∈ repsO (σ := σ) (fun a => LinearMap.range (emb a)), finrank K (M a) := by
  rw [GroupIso.W17Nu.typeSum_eq (fun a => hD.simpleSub hc heq a (hirr a) (hnt a))
    (fun a => hD.nontriv heq a (hnt a)) hD.top hD.disj]
  exact Finset.sum_congr rfl fun a _ => hD.finrank_range a

end Decomp

end Abstract

end GroupIso.W17Nu
