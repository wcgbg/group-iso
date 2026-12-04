import GroupIso.MatrixGroup.LC.LocalAlg

/-!
# `thm:large-component`, item 1: transport lemmas

Elementary facts used to identify the local component (`matrix:local-structural-input-its-construction`), all proved:

* `isQuasisimple_of_mulEquiv`, `card_center_quot_of_mulEquiv`: quasisimplicity and the order of
  the central quotient are invariant under isomorphism.
* `isStandardModule_transport`: a standard module stays standard under an isomorphism of groups
  and a compatible linear isomorphism of modules (`matrix:step-1-invariant-subspaces-imprimitive-systems`).
* `eq_top_of_subnormal_quasisimple`: a quasisimple subnormal subgroup of a quasisimple group is
  the whole group (components are subnormal, `app:matrix-layer`).
* `quotGrp_spec`: the permutation group listed by `app:matrix-layer` for a component has the
  order of its central quotient.
-/

namespace GroupIso.MatrixGroup.LC

open Subgroup

/-! ### Quasisimple groups -/

theorem isQuasisimple_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : IsQuasisimple G) : IsQuasisimple H := by
  refine ⟨?_, ?_⟩
  · have := congrArg (Subgroup.map e.toMonoidHom) h.1
    rw [_root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective] at this
    rw [_root_.commutator_def]
    exact this
  · have hc : (Subgroup.center G).map e.toMonoidHom = Subgroup.center H :=
      Subgroup.map_center_eq e
    have := h.2
    exact (QuotientGroup.congr _ _ e hc).symm.isSimpleGroup

/-- The order of the central quotient is invariant under isomorphism. -/
theorem card_center_quot_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (G ⧸ Subgroup.center G) = Nat.card (H ⧸ Subgroup.center H) :=
  Nat.card_congr (QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)).toEquiv

/-- A subnormal subgroup of a quasisimple group is the whole group or central. -/
theorem subnormal_eq_top_or_le_center {G : Type*} [Group G] (hG : IsQuasisimple G)
    {N : Subgroup G} (hN : N.IsSubnormal) : N = ⊤ ∨ N ≤ Subgroup.center G := by
  induction hN with
  | top => exact Or.inl rfl
  | step H K hle _ hHK ih =>
    rcases ih with rfl | hK
    · have hHn : H.Normal := ⟨fun n hn g => by
        have := hHK.conj_mem ⟨n, trivial⟩ (by rw [Subgroup.mem_subgroupOf]; exact hn) ⟨g, trivial⟩
        rwa [Subgroup.mem_subgroupOf] at this⟩
      by_cases htop : H = ⊤
      · exact Or.inl htop
      · exact Or.inr (hG.le_center_of_normal hHn htop)
    · exact Or.inr (hle.trans hK)

/-- **A quasisimple subnormal subgroup of a quasisimple group is the whole group.** -/
theorem eq_top_of_subnormal_quasisimple {G : Type*} [Group G] (hG : IsQuasisimple G)
    {T : Subgroup G} (hT : IsQuasisimple T) (hsub : T.IsSubnormal) : T = ⊤ := by
  rcases subnormal_eq_top_or_le_center hG hsub with h | h
  · exact h
  · exfalso
    obtain ⟨x, hx, y, hy, hxy⟩ := hT.exists_ne_comm
    have h1 : (⟨x, hx⟩ : T) ∈ Subgroup.center T := by
      rw [Subgroup.mem_center_iff]
      intro z
      have := Subgroup.mem_center_iff.1 (h hx) z
      exact Subtype.ext this
    have := Subgroup.mem_center_iff.1 h1 ⟨y, hy⟩
    exact hxy (congrArg Subtype.val this).symm

/-! ### Standard modules -/

section Standard

variable {p : ℕ} {G G' X Y : Type*} [Group G] [Group G'] [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup Y] [Module (ZMod p) Y]

theorem isClassicalNatural_transport {a₀ w : ℕ} (σ : G' ≃* G) (e : X ≃ₗ[ZMod p] Y)
    {ρ : G →* (X →ₗ[ZMod p] X)} {ρ' : G' →* (Y →ₗ[ZMod p] Y)}
    (h : ∀ g y, ρ' g y = e (ρ (σ g) (e.symm y))) (hρ : IsClassicalNatural a₀ w ρ) :
    IsClassicalNatural a₀ w ρ' := by
  obtain ⟨K, fK, fiK, aK, a, e₀, T, hT, h1, h2⟩ := hρ
  refine ⟨K, fK, fiK, aK, a, e.symm.trans e₀, T, hT, fun g' => ?_, fun t ht => ?_⟩
  · obtain ⟨t, ht, hy⟩ := h1 (σ g')
    refine ⟨t, ht, fun y => ?_⟩
    rw [← hy y]
    simp [h]
  · obtain ⟨g, hg⟩ := h2 t ht
    refine ⟨σ.symm g, fun y => ?_⟩
    rw [← hg y]
    simp [h]

theorem isFullyDeletedModule_transport {m : ℕ} (σ : G' ≃* G) (e : X ≃ₗ[ZMod p] Y)
    {ρ : G →* (X →ₗ[ZMod p] X)} {ρ' : G' →* (Y →ₗ[ZMod p] Y)}
    (h : ∀ g y, ρ' g y = e (ρ (σ g) (e.symm y))) (hρ : IsFullyDeletedModule ρ m) :
    IsFullyDeletedModule ρ' m := by
  obtain ⟨ι, π, hmap, hker, hπ⟩ := hρ
  refine ⟨σ.trans ι, e.toLinearMap ∘ₗ π, ?_, ?_, fun g x hx => ?_⟩
  · rw [Submodule.map_comp, hmap, Submodule.map_top, LinearEquiv.range]
  · rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot]
    exact hker
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MulEquiv.trans_apply]
    rw [hπ (σ g) x hx, h]
    simp

/-- **Standard modules are invariant under isomorphism** (`matrix:step-1-invariant-subspaces-imprimitive-systems`). -/
theorem isStandardModule_transport (σ : G' ≃* G) (e : X ≃ₗ[ZMod p] Y)
    {ρ : G →* (X →ₗ[ZMod p] X)} {ρ' : G' →* (Y →ₗ[ZMod p] Y)}
    (h : ∀ g y, ρ' g y = e (ρ (σ g) (e.symm y))) (hρ : IsStandardModule ρ) :
    IsStandardModule ρ' := by
  rcases hρ with hc | ⟨m, hm⟩
  · exact Or.inl (isClassicalNatural_transport σ e h hc)
  · exact Or.inr ⟨m, isFullyDeletedModule_transport σ e h hm⟩

end Standard

/-! ### The central quotients listed by `app:matrix-layer` -/

/-- The permutation group listed for a component presents its central quotient: it is a valid
permutation group whose order is `|Q/Z(Q)|`. -/
theorem quotGrp_spec {p d : ℕ} {A : Subgroup (GLin (ZMod p) (Vec p d))} {out : LayerOut}
    (hL : LayerSpec A out) {c : LayerEntry} (hc : c ∈ out) :
    (quotGrp c).Valid ∧ Nat.card (quotGrp c).G =
      Nat.card (↥(matGroup p d c.1) ⧸ Subgroup.center ↥(matGroup p d c.1)) := by
  obtain ⟨φ, hker, hrep⟩ := hL.quotient c hc
  have hlifts := (hL.lifts c hc).1
  -- the listed images of the generators
  have hgen : ∀ j (hj : j < c.1.length), ∃ g : matGroup p d c.1,
      ((g : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d c.1[j] ∧
        PermRep c.2.2.1 (c.2.2.2.getD j []) (φ g) := by
    intro j hj
    obtain ⟨-, g, -, hg⟩ := hlifts c.1[j] (List.getElem_mem hj)
    have hgm : g ∈ matGroup p d c.1 := Subgroup.subset_closure ⟨_, List.getElem_mem hj, hg⟩
    exact ⟨⟨g, hgm⟩, hg, hrep j hj ⟨g, hgm⟩ hg⟩
  have hmem : ∀ l ∈ c.2.2.2.take c.1.length, ∃ j, ∃ hj : j < c.1.length, l = c.2.2.2.getD j [] := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    rw [List.length_take] at hj
    refine ⟨j, by omega, ?_⟩
    rw [List.getElem_take, List.getD_eq_getElem _ _ (by omega)]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := hmem l hl
    obtain ⟨g, -, hg⟩ := hgen j hj
    exact ⟨_, hg⟩
  · have hG : (quotGrp c).G = φ.range := by
      apply le_antisymm
      · refine (Subgroup.closure_le _).2 ?_
        rintro σ ⟨l, hl, hσ⟩
        obtain ⟨j, hj, rfl⟩ := hmem l hl
        obtain ⟨g, -, hg⟩ := hgen j hj
        rw [hσ.unique hg]
        exact ⟨g, rfl⟩
      · rw [MonoidHom.range_eq_map]
        have htop : (⊤ : Subgroup (matGroup p d c.1)) = Subgroup.closure
            (((↑) : matGroup p d c.1 → GLin (ZMod p) (Vec p d)) ⁻¹'
              {g | ∃ M ∈ c.1, (g : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d M}) :=
          (Subgroup.closure_closure_coe_preimage).symm
        rw [htop, MonoidHom.map_closure]
        refine (Subgroup.closure_le _).2 ?_
        rintro _ ⟨g, ⟨M, hM, hgM⟩, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hM
        obtain ⟨g', hg'1, hg'2⟩ := hgen j hj
        have : g = g' := Subtype.ext (Units.ext (hgM.trans hg'1.symm))
        subst this
        by_cases hjl : j < c.2.2.2.length
        · refine Subgroup.subset_closure ⟨c.2.2.2.getD j [], ?_, hg'2⟩
          have hj2 : j < (c.2.2.2.take c.1.length).length := by rw [List.length_take]; omega
          have h3 : (c.2.2.2.take c.1.length)[j] = c.2.2.2.getD j [] := by
            rw [List.getElem_take, List.getD_eq_getElem _ _ hjl]
          show _ ∈ c.2.2.2.take c.1.length
          rw [← h3]
          exact List.getElem_mem hj2
        · have hm : c.2.2.1 = 0 := by
            have := hg'2.1
            rw [List.getD_eq_default _ _ (by omega)] at this
            simpa using this.symm
          have : φ g = 1 := by
            ext i
            exact absurd i.2 (by omega)
          rw [this]
          exact Subgroup.one_mem _
    rw [hG, ← hker]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv.symm

end GroupIso.MatrixGroup.LC

/-! ### Central quotients under central surjections -/

namespace GroupIso.MatrixGroup.LC

/-- A surjection with central kernel from a quasisimple group identifies the central quotients:
an element whose image is central has central commutators, and the commutator map with it is a
homomorphism from the perfect group into the centre, hence trivial (`app:matrix-links`, `thm:large-component`). -/
theorem card_center_quot_eq_of_surj {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (hG : IsQuasisimple G) (hker : f.ker ≤ Subgroup.center G) :
    Nat.card (G ⧸ Subgroup.center G) = Nat.card (H ⧸ Subgroup.center H) := by
  set ψ := (QuotientGroup.mk' (Subgroup.center H)).comp f with hψ
  have hψs : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp hf
  have hkerψ : ψ.ker = Subgroup.center G := by
    apply le_antisymm
    · intro x hx
      have hx' : f x ∈ Subgroup.center H := by
        rw [MonoidHom.mem_ker, hψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff] at hx
        exact hx
      have hc : ∀ y, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center G := fun y => hker (by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
          ← Subgroup.mem_center_iff.1 hx' (f y)]
        group)
      let c : G →* Subgroup.center G :=
        { toFun := fun y => ⟨x * y * x⁻¹ * y⁻¹, hc y⟩
          map_one' := by ext; simp
          map_mul' := fun y z => by
            ext
            have hw := Subgroup.mem_center_iff.1 (hc z) y⁻¹
            simp only [Subgroup.coe_mul]
            calc x * (y * z) * x⁻¹ * (y * z)⁻¹ =
                x * y * x⁻¹ * ((x * z * x⁻¹ * z⁻¹) * y⁻¹) := by group
              _ = x * y * x⁻¹ * (y⁻¹ * (x * z * x⁻¹ * z⁻¹)) := by rw [hw]
              _ = x * y * x⁻¹ * y⁻¹ * (x * z * x⁻¹ * z⁻¹) := by group }
      have hle : commutator G ≤ c.ker := Group.Abelianization.commutator_le_ker c
      rw [hG.1] at hle
      rw [Subgroup.mem_center_iff]
      intro y
      have h1 : c y = 1 := hle (Subgroup.mem_top y)
      have h2 : x * y * x⁻¹ * y⁻¹ = 1 := congrArg Subtype.val h1
      have h3 : x * y = y * x := by
        calc x * y = x * y * x⁻¹ * y⁻¹ * (y * x) := by group
          _ = y * x := by rw [h2, one_mul]
      exact h3.symm
    · intro z hz
      rw [MonoidHom.mem_ker, hψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact Subgroup.map_center_le_center hf ⟨z, hz, rfl⟩
  exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hkerψ.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψs)).toEquiv

/-- **A factor and its block image have the same central quotient order** (`app:matrix-links`, `thm:large-component`: "a unique diagonal factor maps onto `S_i`. Its simple central quotient is isomorphic
to `S_i/Z(S_i)`"). If `Q/O` and `A/K` are quasisimple, `O ≤ K`, and `Q K = A`, then
`|(Q/O)/Z| = |(A/K)/Z|`. -/
theorem centralQuotCard_eq_of_sup {G : Type*} [Group G] {Q O A K : Subgroup G} (hQA : Q ≤ A)
    (hOK : O ≤ K) (hKA : K ≤ A) (himg : Q ⊔ K = A) (hQ : IsQuasisimpleMod Q O)
    (hA : IsQuasisimpleMod A K) : centralQuotCard Q O = centralQuotCard A K := by
  obtain ⟨-, hNO, hqQ⟩ := hQ
  obtain ⟨-, hNK, hqA⟩ := hA
  unfold centralQuotCard
  rw [dite_eq_left_of_eq_true (eq_true hNO), dite_eq_left_of_eq_true (eq_true hNK)]
  let f : Q ⧸ O.subgroupOf Q →* A ⧸ K.subgroupOf A :=
    QuotientGroup.map _ _ (Subgroup.inclusion hQA) (fun x hx => by
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
      exact hOK (Subgroup.mem_subgroupOf.1 hx))
  have hsurj : Function.Surjective f := by
    intro a
    induction a using QuotientGroup.induction_on with
    | H a =>
      have htop : Q.subgroupOf A ⊔ K.subgroupOf A = ⊤ := by
        rw [← Subgroup.subgroupOf_sup hQA hKA, himg, Subgroup.subgroupOf_self]
      have ha : a ∈ Q.subgroupOf A ⊔ K.subgroupOf A := htop ▸ Subgroup.mem_top a
      obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 ha
      refine ⟨QuotientGroup.mk ⟨y, Subgroup.mem_subgroupOf.1 hy⟩, ?_⟩
      show QuotientGroup.mk (Subgroup.inclusion hQA ⟨y, _⟩) = _
      rw [QuotientGroup.eq]
      have : (Subgroup.inclusion hQA ⟨(y : G), Subgroup.mem_subgroupOf.1 hy⟩)⁻¹ * (y * z) = z := by
        apply Subtype.ext; simp
      rw [this]; exact hz
  have hker : f.ker ≤ Subgroup.center (Q ⧸ O.subgroupOf Q) := by
    apply hqQ.le_center_of_normal (MonoidHom.normal_ker f)
    intro htop
    have hall : ∀ a : A ⧸ K.subgroupOf A, a = 1 := by
      intro a
      obtain ⟨x, rfl⟩ := hsurj a
      exact (MonoidHom.mem_ker).1 (htop ▸ Subgroup.mem_top x)
    obtain ⟨a, b, hab⟩ := hqA.2.toNontrivial.exists_pair_ne
    apply hab
    induction a using QuotientGroup.induction_on with
    | H a =>
    induction b using QuotientGroup.induction_on with
    | H b => rw [hall a, hall b]
  exact card_center_quot_eq_of_surj f hsurj hqQ hker

end GroupIso.MatrixGroup.LC
