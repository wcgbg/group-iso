import GroupIso.Classical.W4PrA.TwoGlue

/-!
# Two positions in one factor: the reduction to the two-position statement

`two_factors_12`, `two_factors_13`, `two_factors_23` (`tensor:binary-insertion-support`), in the namespace
`GroupIso.W4PrA`; see `TwoGlue.lean`.
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section Map

variable {K : Type} [Field K] {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]

theorem map3_comp (A A' : V₁ →ₗ[K] V₁) (B B' : V₂ →ₗ[K] V₂) (C C' : V₃ →ₗ[K] V₃)
    (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    TensorProduct.map A (TensorProduct.map B C) (TensorProduct.map A' (TensorProduct.map B' C') u)
      = TensorProduct.map (A ∘ₗ A') (TensorProduct.map (B ∘ₗ B') (C ∘ₗ C')) u := by
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← TensorProduct.map_comp]

theorem sl₃_map (f : V₃ →ₗ[K] K) (A : V₁ →ₗ[K] V₁) (B : V₂ →ₗ[K] V₂)
    (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    sl₃ f (TensorProduct.map A (TensorProduct.map B LinearMap.id) u) =
      TensorProduct.map A B (sl₃ f u) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul y z => simp [sl₃_tmul]

theorem sl₂_map (f : V₂ →ₗ[K] K) (A : V₁ →ₗ[K] V₁) (C : V₃ →ₗ[K] V₃)
    (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    sl₂ f (TensorProduct.map A (TensorProduct.map LinearMap.id C) u) =
      TensorProduct.map A C (sl₂ f u) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul y z => simp [sl₂_tmul]

theorem sl₁_map (f : V₁ →ₗ[K] K) (B : V₂ →ₗ[K] V₂) (C : V₃ →ₗ[K] V₃)
    (u : V₁ ⊗[K] (V₂ ⊗[K] V₃)) :
    sl₁ f (TensorProduct.map LinearMap.id (TensorProduct.map B C) u) =
      TensorProduct.map B C (sl₁ f u) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x yz => simp [sl₁]

end Map

section Glue

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- The projections `E(g)`, `g` of order dividing three in a `Rich` factor, have no common
nonzero kernel vector on a slot module of that factor. -/
theorem sep_slot {i' : Fin t} (hR : Rich (Fm i')) (r : ℕ) (d : Bool) (x : Fin (ns i') → K)
    (hx : ∀ g : (Fm i').derived, g ^ 3 = 1 →
      eP (sRep (Fm := Fm) 2 (i', r, d) (Pi.mulSingle i' g)) x = 0) : x = 0 := by
  by_contra hx0
  obtain ⟨g, hg, hg3, hmv⟩ := rich_twistDual hR r d hx0
  have hg3' : (⟨g, hg⟩ : (Fm i').derived) ^ 3 = 1 := Subtype.ext (by simpa using hg3)
  apply hmv
  have hcube : sRep (Fm := Fm) 2 (i', r, d) (Pi.mulSingle i' ⟨g, hg⟩) *
      sRep (Fm := Fm) 2 (i', r, d) (Pi.mulSingle i' ⟨g, hg⟩) *
      sRep (Fm := Fm) 2 (i', r, d) (Pi.mulSingle i' ⟨g, hg⟩) = 1 := by
    rw [← map_mul, ← map_mul, ← pow_two, ← pow_succ, ← Pi.mulSingle_pow, hg3', Pi.mulSingle_one,
      map_one]
  have := fix_of_sq_add _ hcube (hx _ hg3')
  simpa [sRep, basicRep_mulSingle_self] using this

/-- **Case: the first two positions in one factor.** -/
theorem two_factors_12 (hR : ∀ i, Rich (Fm i)) {i i' : Fin t} (hii' : i ≠ i') (r₁ : ℕ)
    (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i') → K))))
    (hP : ∀ g, ∀ x ∈ P, cubeRep (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i', r₃, d₃)) g x ∈ P)
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i', r₃, d₃)) P)
    (hpair : PairInvStmt (Fm := Fm) i r₁ d₁ r₂ d₂) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i', r₃, d₃)) := by
  set ρ₁ := sRep (Fm := Fm) 2 (i, r₁, d₁)
  set ρ₂ := sRep (Fm := Fm) 2 (i, r₂, d₂)
  set ρ₃ := sRep (Fm := Fm) 2 (i', r₃, d₃)
  set β := Pi.basisFun K (Fin (ns i'))
  -- the slices are killed by the admissible pairs
  have key : ∀ u ∈ P, ∀ c, PairKilled (Fm := Fm) i r₁ d₁ r₂ d₂ (sl₃ (β.coord c) u) := by
    intro u hu c g₀ g₁ h0 h1 h01 h10
    set E₀ := eP (ρ₁ (Pi.mulSingle i g₀))
    set E₁ := eP (ρ₂ (Pi.mulSingle i g₁))
    have hy : TensorProduct.map E₀ (TensorProduct.map E₁ LinearMap.id) u = 0 := by
      refine sep_lTensor (fun a : {g : (Fm i').derived // g ^ 3 = 1} =>
        LinearMap.lTensor _ (eP (ρ₃ (Pi.mulSingle i' a.1)))) ?_ _ fun a => ?_
      · intro z hz
        exact sep_lTensor _ (fun x hx => sep_slot (hR i') r₃ d₃ x fun g hg => hx ⟨g, hg⟩) z hz
      · show TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id _)
          (TensorProduct.map E₀ (TensorProduct.map E₁ LinearMap.id) u) = 0
        rw [map3_comp]
        simp only [LinearMap.id_comp, LinearMap.comp_id]
        exact hW _ (adm3_mix hii' g₀ g₁ a.1 h0 h1 a.2 h01 h10) u hu
    rw [← sl₃_map, hy, map_zero]
  set S : Submodule K ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K)) :=
    Submodule.span K {v | ∃ u ∈ P, ∃ c, v = sl₃ (β.coord c) u}
  have hgen : ∀ u ∈ P, ∀ c, sl₃ (β.coord c) u ∈ S := fun u hu c =>
    Submodule.subset_span ⟨u, hu, c, rfl⟩
  have hSinv : ∀ x : (Fm i).derived, ∀ v ∈ S, (ρ₁.tprod ρ₂) (Pi.mulSingle i x) v ∈ S := by
    intro x v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, hu, c, rfl⟩ := hv
      have h3 : ρ₃ (Pi.mulSingle i x) = 1 := basicRep_mulSingle_ne (Ne.symm hii') _ _ _
      have := hgen _ (hP (Pi.mulSingle i x) u hu) c
      rwa [cube_apply_eq, h3, show (1 : Module.End K (Fin (ns i') → K)) = LinearMap.id from rfl,
        sl₃_map, ← Representation.tprod_apply] at this
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact S.smul_mem c ha
  have hSkill : ∀ v ∈ S, PairKilled (Fm := Fm) i r₁ d₁ r₂ d₂ v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, hu, c, rfl⟩ := hv
      exact key u hu c
    | zero => intro g₀ g₁ _ _ _ _; simp
    | add a b _ _ ha hb =>
      intro g₀ g₁ h0 h1 h01 h10; rw [map_add, ha g₀ g₁ h0 h1 h01 h10, hb g₀ g₁ h0 h1 h01 h10,
        add_zero]
    | smul c a _ ha =>
      intro g₀ g₁ h0 h1 h01 h10; rw [map_smul, ha g₀ g₁ h0 h1 h01 h10, smul_zero]
  have hSle := hpair S hSinv hSkill
  intro u hu
  rw [recon₃ β u]
  refine Submodule.sum_mem _ fun c _ => ?_
  have hmem : sl₃ (β.coord c) u ∈ pB₃ ρ₁ ρ₂ := hSle (hgen u hu c)
  refine ⟨(0, 0, ⟨_, hmem⟩ ⊗ₜ β c), ?_⟩
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.map_zero, zero_add]

/-- **Case: the first and third positions in one factor.** -/
theorem two_factors_13 (hR : ∀ i, Rich (Fm i)) {i i' : Fin t} (hii' : i ≠ i') (r₁ : ℕ)
    (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i') → K) ⊗[K] (Fin (ns i) → K))))
    (hP : ∀ g, ∀ x ∈ P, cubeRep (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i', r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) g x ∈ P)
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i', r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P)
    (hpair : PairInvStmt (Fm := Fm) i r₁ d₁ r₃ d₃) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i', r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) := by
  set ρ₁ := sRep (Fm := Fm) 2 (i, r₁, d₁)
  set ρ₂ := sRep (Fm := Fm) 2 (i', r₂, d₂)
  set ρ₃ := sRep (Fm := Fm) 2 (i, r₃, d₃)
  set β := Pi.basisFun K (Fin (ns i'))
  have key : ∀ u ∈ P, ∀ b, PairKilled (Fm := Fm) i r₁ d₁ r₃ d₃ (sl₂ (β.coord b) u) := by
    intro u hu b g₀ g₁ h0 h1 h01 h10
    set E₀ := eP (ρ₁ (Pi.mulSingle i g₀))
    set E₂ := eP (ρ₃ (Pi.mulSingle i g₁))
    have hy : TensorProduct.map E₀ (TensorProduct.map LinearMap.id E₂) u = 0 := by
      refine sep_lTensor (fun a : {g : (Fm i').derived // g ^ 3 = 1} =>
        LinearMap.rTensor _ (eP (ρ₂ (Pi.mulSingle i' a.1)))) ?_ _ fun a => ?_
      · intro z hz
        exact sep_rTensor _ (fun x hx => sep_slot (hR i') r₂ d₂ x fun g hg => hx ⟨g, hg⟩) z hz
      · show TensorProduct.map LinearMap.id (TensorProduct.map _ LinearMap.id)
          (TensorProduct.map E₀ (TensorProduct.map LinearMap.id E₂) u) = 0
        rw [map3_comp]
        have hA := adm3_perm (adm3_mix hii' g₀ g₁ a.1 h0 h1 a.2 h01 h10) (Equiv.swap 1 2)
        have e : (![Pi.mulSingle i g₀, Pi.mulSingle i g₁, Pi.mulSingle i' a.1] ∘
            (Equiv.swap (1 : Fin 3) 2) : Fin 3 → KProd K ns Fm) =
            ![Pi.mulSingle i g₀, Pi.mulSingle i' a.1, Pi.mulSingle i g₁] := by
          funext j; fin_cases j <;> rfl
        rw [e] at hA
        simp only [LinearMap.id_comp, LinearMap.comp_id]
        exact hW _ hA u hu
    rw [← sl₂_map, hy, map_zero]
  set S : Submodule K ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K)) :=
    Submodule.span K {v | ∃ u ∈ P, ∃ b, v = sl₂ (β.coord b) u}
  have hgen : ∀ u ∈ P, ∀ b, sl₂ (β.coord b) u ∈ S := fun u hu b =>
    Submodule.subset_span ⟨u, hu, b, rfl⟩
  have hSinv : ∀ x : (Fm i).derived, ∀ v ∈ S, (ρ₁.tprod ρ₃) (Pi.mulSingle i x) v ∈ S := by
    intro x v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, hu, b, rfl⟩ := hv
      have h2 : ρ₂ (Pi.mulSingle i x) = 1 := basicRep_mulSingle_ne (Ne.symm hii') _ _ _
      have := hgen _ (hP (Pi.mulSingle i x) u hu) b
      rwa [cube_apply_eq, h2, show (1 : Module.End K (Fin (ns i') → K)) = LinearMap.id from rfl,
        sl₂_map, ← Representation.tprod_apply] at this
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact S.smul_mem c ha
  have hSkill : ∀ v ∈ S, PairKilled (Fm := Fm) i r₁ d₁ r₃ d₃ v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, hu, b, rfl⟩ := hv
      exact key u hu b
    | zero => intro g₀ g₁ _ _ _ _; simp
    | add a b _ _ ha hb =>
      intro g₀ g₁ h0 h1 h01 h10; rw [map_add, ha g₀ g₁ h0 h1 h01 h10, hb g₀ g₁ h0 h1 h01 h10,
        add_zero]
    | smul c a _ ha =>
      intro g₀ g₁ h0 h1 h01 h10; rw [map_smul, ha g₀ g₁ h0 h1 h01 h10, smul_zero]
  have hSle := hpair S hSinv hSkill
  intro u hu
  rw [recon₂ β u]
  refine Submodule.sum_mem _ fun b _ => ?_
  have hmem : sl₂ (β.coord b) u ∈ pB₂ ρ₁ ρ₃ := hSle (hgen u hu b)
  refine ⟨(0, ⟨_, hmem⟩ ⊗ₜ β b, 0), ?_⟩
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.map_zero, zero_add, add_zero]

/-- **Case: the last two positions in one factor.** -/
theorem two_factors_23 (hR : ∀ i, Rich (Fm i)) {i i' : Fin t} (hii' : i ≠ i') (r₁ : ℕ)
    (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool)
    (P : Submodule K ((Fin (ns i') → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hP : ∀ g, ∀ x ∈ P, cubeRep (sRep (Fm := Fm) 2 (i', r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) g x ∈ P)
    (hW : TriKilled (sRep (Fm := Fm) 2 (i', r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P)
    (hpair : PairInvStmt (Fm := Fm) i r₂ d₂ r₃ d₃) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 (i', r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) := by
  set ρ₁ := sRep (Fm := Fm) 2 (i', r₁, d₁)
  set ρ₂ := sRep (Fm := Fm) 2 (i, r₂, d₂)
  set ρ₃ := sRep (Fm := Fm) 2 (i, r₃, d₃)
  set β := Pi.basisFun K (Fin (ns i'))
  have key : ∀ u ∈ P, ∀ a, PairKilled (Fm := Fm) i r₂ d₂ r₃ d₃ (sl₁ (β.coord a) u) := by
    intro u hu a g₀ g₁ h0 h1 h01 h10
    set E₁ := eP (ρ₂ (Pi.mulSingle i g₀))
    set E₂ := eP (ρ₃ (Pi.mulSingle i g₁))
    have hy : TensorProduct.map LinearMap.id (TensorProduct.map E₁ E₂) u = 0 := by
      refine sep_rTensor (fun a : {g : (Fm i').derived // g ^ 3 = 1} =>
        eP (ρ₁ (Pi.mulSingle i' a.1)))
        (fun x hx => sep_slot (hR i') r₁ d₁ x fun g hg => hx ⟨g, hg⟩) _ fun a => ?_
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map, LinearMap.comp_id]
      have hA := adm3_perm (adm3_mix hii' g₀ g₁ a.1 h0 h1 a.2 h01 h10)
        ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 2))
      have e : (![Pi.mulSingle i g₀, Pi.mulSingle i g₁, Pi.mulSingle i' a.1] ∘
          ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 2)) : Fin 3 → KProd K ns Fm) =
          ![Pi.mulSingle i' a.1, Pi.mulSingle i g₀, Pi.mulSingle i g₁] := by
        funext j; fin_cases j <;> rfl
      rw [e] at hA
      exact hW _ hA u hu
    rw [← sl₁_map, hy, map_zero]
  set S : Submodule K ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K)) :=
    Submodule.span K {v | ∃ u ∈ P, ∃ a, v = sl₁ (β.coord a) u}
  have hgen : ∀ u ∈ P, ∀ a, sl₁ (β.coord a) u ∈ S := fun u hu a =>
    Submodule.subset_span ⟨u, hu, a, rfl⟩
  have hSinv : ∀ x : (Fm i).derived, ∀ v ∈ S, (ρ₂.tprod ρ₃) (Pi.mulSingle i x) v ∈ S := by
    intro x v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, hu, a, rfl⟩ := hv
      have h1 : ρ₁ (Pi.mulSingle i x) = 1 := basicRep_mulSingle_ne (Ne.symm hii') _ _ _
      have := hgen _ (hP (Pi.mulSingle i x) u hu) a
      rwa [cube_apply_eq, h1, show (1 : Module.End K (Fin (ns i') → K)) = LinearMap.id from rfl,
        sl₁_map, ← Representation.tprod_apply] at this
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact S.smul_mem c ha
  have hSkill : ∀ v ∈ S, PairKilled (Fm := Fm) i r₂ d₂ r₃ d₃ v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, hu, a, rfl⟩ := hv
      exact key u hu a
    | zero => intro g₀ g₁ _ _ _ _; simp
    | add a b _ _ ha hb =>
      intro g₀ g₁ h0 h1 h01 h10; rw [map_add, ha g₀ g₁ h0 h1 h01 h10, hb g₀ g₁ h0 h1 h01 h10,
        add_zero]
    | smul c a _ ha =>
      intro g₀ g₁ h0 h1 h01 h10; rw [map_smul, ha g₀ g₁ h0 h1 h01 h10, smul_zero]
  have hSle := hpair S hSinv hSkill
  intro u hu
  rw [recon₁ β u]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hmem : sl₁ (β.coord a) u ∈ pB₁ ρ₂ ρ₃ := hSle (hgen u hu a)
  refine ⟨(β a ⊗ₜ ⟨_, hmem⟩, 0, 0), ?_⟩
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.lTensor_tmul,
    Submodule.subtype_apply, LinearMap.map_zero, add_zero]

end Glue

end GroupIso.W4PrA
