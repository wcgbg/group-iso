import GroupIso.Classical.Alg.Cogen.W20SU.Semilin
import GroupIso.Classical.BinaryTransport
import GroupIso.Classical.Alg.Defs

/-!
# Prime-field simple subquotients of a module over a finite field

A helper for `W20CogenSU.su_fqOut_injective_models` (the prime-field restriction of scalars in
`family:binary-images`, `family:combined-characteristic-two-action`, and the composition-disjoint separation of
`family:binary-images`), namespace `GroupIso.W20CogenSU`.

Let `K` be a finite field of characteristic `p` and `X` a finite-dimensional `K`-space with a
`K`-linear action of a group `G`. Restriction of scalars to `F_p` keeps a `K`-simple subquotient
`Z₁/Z₀` semisimple: every invariant additive subgroup between `Z₀` and `Z₁` has an invariant
complement (`exists_relCompl`; `Z₁` is the sum of the `K`-multiples of a minimal invariant
subgroup, which are isomorphic to it). Every `F_p`-simple subquotient `N/P` of `X` lies over a
`K`-simple subquotient `Z₁/Z₀` (`exists_Kfactor`: `N ≤ P + Z₁` and `N ∩ (P + Z₀) = P`), and from
it one gets equivariant additive maps `Z₁ → N/P` that are nonzero (`exists_toSimple`) and
`N/P → Z₁/Z₀` that are injective (`exists_ofSimple`). Combined with the semilinear decomposition
(`Semilin.lean`), an isomorphism of `F_p`-simple subquotients of two such spaces `X`, `Y` yields a
Frobenius-semilinear equivariant bijection between `K`-simple subquotients
(`exists_semilin_iso`).

* `exists_addProj`, `exists_addCompl_le`: projections and complements of `F_p`-subspaces.
* `exists_relCompl`, `exists_Kfactor`, `exists_toSimple`, `exists_ofSimple`.
* `exists_semilin_iso`.

All proved; no citation.
-/

namespace GroupIso.W20CogenSU

open GroupIso.Classical

/-! ### Projections and complements of `F_p`-subspaces -/

section Proj

variable {X : Type*} [AddCommGroup X]

/-- **A projection onto `U` killing `V`**, for `U ∩ V = 0` (in characteristic `p`, additive
subgroups are `F_p`-subspaces). -/
theorem exists_addProj (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] (U V : AddSubgroup X)
    (h : U ⊓ V = ⊥) :
    ∃ π : X →+ X, (∀ x, π x ∈ U) ∧ (∀ u ∈ U, π u = u) ∧ ∀ v ∈ V, π v = 0 := by
  set U' := AddSubgroup.toZModSubmodule p U
  set V' := AddSubgroup.toZModSubmodule p V
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl (U' ⊔ V')
  have hUV : ∀ x, x ∈ U' → x ∈ V' → x = 0 := fun x hu hv => by
    have : x ∈ U ⊓ V := ⟨hu, hv⟩
    rw [h] at this
    exact this
  have hc : IsCompl U' (V' ⊔ E) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxU hxW
      obtain ⟨v, hv, e, he, rfl⟩ := Submodule.mem_sup.1 hxW
      have he0 : e = 0 := by
        have : e ∈ (U' ⊔ V') ⊓ E := ⟨by
          have : e = (v + e) - v := by abel
          rw [this]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left hxU) (Submodule.mem_sup_right hv), he⟩
        rw [hE.inf_eq_bot] at this
        exact (Submodule.mem_bot _).1 this
      subst he0
      rw [add_zero] at hxU ⊢
      exact hUV v hxU hv
    · rw [codisjoint_iff, ← sup_assoc]
      exact hE.sup_eq_top
  refine ⟨(U'.projection _ hc).toAddMonoidHom,
    fun x => Submodule.projection_apply_mem hc x, fun u hu => ?_, fun v hv => ?_⟩
  · exact Submodule.projection_apply_of_mem_left hc hu
  · exact Submodule.projection_apply_of_mem_right hc (Submodule.mem_sup_left hv)

/-- **A complement of `A` inside `B`**, for `A ≤ B`. -/
theorem exists_addCompl_le (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] (A B : AddSubgroup X)
    (h : A ≤ B) :
    ∃ A₀ : AddSubgroup X, A₀ ≤ B ∧ A ⊓ A₀ = ⊥ ∧ A ⊔ A₀ = B := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (AddSubgroup.toZModSubmodule p A)
  refine ⟨(C ⊓ AddSubgroup.toZModSubmodule p B).toAddSubgroup, fun x hx => hx.2, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨hxA, hxC, -⟩
    have : x ∈ AddSubgroup.toZModSubmodule p A ⊓ C := ⟨hxA, hxC⟩
    rw [hC.inf_eq_bot] at this
    exact this
  · apply le_antisymm (sup_le h fun x (hx : x ∈ C ⊓ AddSubgroup.toZModSubmodule p B) => hx.2)
    intro x hx
    have hx' : x ∈ AddSubgroup.toZModSubmodule p A ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hx'
    have hcB : c ∈ B := by
      have : c = (a + c) - a := by abel
      rw [this]
      exact B.sub_mem hx (h ha)
    exact AddSubgroup.add_mem_sup ha ⟨hc, hcB⟩

end Proj

/-! ### Invariant subgroups -/

section Inv

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]
  (ρ : Representation k G W)

theorem isInv_sup' {A B : AddSubgroup W} (hA : IsInv ρ A) (hB : IsInv ρ B) : IsInv ρ (A ⊔ B) := by
  intro g x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hx
  rw [map_add]
  exact AddSubgroup.add_mem_sup (hA g a ha) (hB g b hb)

theorem isInv_inf' {A B : AddSubgroup W} (hA : IsInv ρ A) (hB : IsInv ρ B) : IsInv ρ (A ⊓ B) :=
  fun g x hx => ⟨hA g x hx.1, hB g x hx.2⟩

theorem isInv_toAddSubgroup {Z : Submodule k W} (hZ : ∀ g, ∀ x ∈ Z, ρ g x ∈ Z) :
    IsInv ρ Z.toAddSubgroup := hZ

end Inv

/-! ### Semisimplicity of the restriction of a `K`-simple subquotient -/

section Compl

variable {K G X : Type*} [Field K] [Group G] [AddCommGroup X] [Module K X]

/-- Multiplication by `l`, as an additive map. -/
def smulHom (l : K) : X →+ X where
  toFun x := l • x
  map_zero' := smul_zero l
  map_add' := smul_add l

@[simp] theorem smulHom_apply (l : K) (x : X) : smulHom l x = l • x := rfl

theorem finite_addSubgroup [Finite X] : Finite (AddSubgroup X) :=
  Finite.of_injective (fun H : AddSubgroup X => (H : Set X)) SetLike.coe_injective

theorem finite_submodule [Finite X] : Finite (Submodule K X) :=
  Finite.of_injective (fun H : Submodule K X => (H : Set X)) SetLike.coe_injective

/-- **The restriction of scalars of a `K`-simple subquotient is semisimple**: for `Z₁/Z₀`
`K`-simple and `Z₀ ≤ B ≤ Z₁` invariant, there is an invariant `C` with `Z₀ ≤ C ≤ Z₁`,
`B ∩ C = Z₀` and `B + C = Z₁`. -/
theorem exists_relCompl [Finite X] (ρ : Representation K G X) {Z₁ Z₀ : Submodule K X}
    (hS : IsSimpleSubquot ρ Z₁ Z₀) (B : AddSubgroup X) (hBi : IsInv (toIntRep ρ) B)
    (h0 : Z₀.toAddSubgroup ≤ B) (h1 : B ≤ Z₁.toAddSubgroup) :
    ∃ C : AddSubgroup X, IsInv (toIntRep ρ) C ∧ Z₀.toAddSubgroup ≤ C ∧ C ≤ Z₁.toAddSubgroup ∧
      B ⊓ C = Z₀.toAddSubgroup ∧ B ⊔ C = Z₁.toAddSubgroup := by
  classical
  have := finite_addSubgroup (X := X)
  have hZ0i : IsInv (toIntRep ρ) Z₀.toAddSubgroup := hS.invP
  have hZ1i : IsInv (toIntRep ρ) Z₁.toAddSubgroup := hS.invN
  set S : Set (AddSubgroup X) := {C | IsInv (toIntRep ρ) C ∧ Z₀.toAddSubgroup ≤ C ∧
    C ≤ Z₁.toAddSubgroup ∧ B ⊓ C = Z₀.toAddSubgroup} with hSdef
  have hZ0S : Z₀.toAddSubgroup ∈ S := ⟨hZ0i, le_rfl, hS.le.le, inf_eq_right.2 h0⟩
  obtain ⟨C, hCS, hCmax⟩ := S.toFinite.exists_maximal ⟨_, hZ0S⟩
  refine ⟨C, hCS.1, hCS.2.1, hCS.2.2.1, hCS.2.2.2, ?_⟩
  by_contra hne
  have hlt : B ⊔ C < Z₁.toAddSubgroup := lt_of_le_of_ne (sup_le h1 hCS.2.2.1) hne
  -- a minimal invariant subgroup strictly above `Z₀`
  set T : Set (AddSubgroup X) := {U | IsInv (toIntRep ρ) U ∧ Z₀.toAddSubgroup < U ∧
    U ≤ Z₁.toAddSubgroup} with hTdef
  have hZ1T : Z₁.toAddSubgroup ∈ T := ⟨hZ1i, hS.le, le_rfl⟩
  obtain ⟨U₀, hU₀, hU₀min⟩ := T.toFinite.exists_minimal ⟨_, hZ1T⟩
  -- some multiple `l • U₀` is not inside `B + C`
  have hex : ∃ l : K, ¬ U₀.map (smulHom l) ≤ B ⊔ C := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    set W : Submodule K X := Submodule.span K (U₀ : Set X)
    have hW : ∀ x ∈ W, ∀ μ : K, μ • x ∈ B ⊔ C := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact fun μ => hall μ ⟨x, hx, rfl⟩
      | zero => exact fun μ => by rw [smul_zero]; exact zero_mem _
      | add x y _ _ hx hy => exact fun μ => by rw [smul_add]; exact add_mem (hx μ) (hy μ)
      | smul a x _ hx => exact fun μ => by rw [smul_smul]; exact hx _
    have hWinv : ∀ g, ∀ x ∈ W, ρ g x ∈ W := by
      intro g x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (hU₀.1 g x hx)
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x _ hx => rw [map_smul]; exact W.smul_mem a hx
    have hZ0W : Z₀ ≤ W := fun z hz => Submodule.subset_span (hU₀.2.1.le hz)
    have hWZ1 : W ≤ Z₁ := Submodule.span_le.2 fun x hx => hU₀.2.2 hx
    rcases hS.simple W hZ0W hWZ1 hWinv with h | h
    · obtain ⟨x, hxU, hxZ⟩ := IsConcreteLE.exists_of_lt hU₀.2.1
      exact hxZ (h ▸ Submodule.subset_span hxU)
    · apply lt_irrefl (B ⊔ C)
      refine lt_of_lt_of_le hlt fun x hx => ?_
      have hxW : x ∈ W := by rw [h]; exact hx
      simpa using hW x hxW 1
  obtain ⟨l, hl⟩ := hex
  have hl0 : l ≠ 0 := by
    rintro rfl
    apply hl
    rintro _ ⟨x, -, rfl⟩
    simp only [smulHom_apply, zero_smul]
    exact zero_mem _
  set U₁ := U₀.map (smulHom l) with hU₁
  have hmemU₁ : ∀ u ∈ U₀, l • u ∈ U₁ := fun u hu => ⟨u, hu, rfl⟩
  have hU₁inv : IsInv (toIntRep ρ) U₁ := by
    rintro g _ ⟨u, hu, rfl⟩
    simp only [smulHom_apply, toIntRep_apply, map_smul]
    exact hmemU₁ _ (hU₀.1 g u hu)
  have hU₁Z1 : U₁ ≤ Z₁.toAddSubgroup := by
    rintro _ ⟨u, hu, rfl⟩
    exact Z₁.smul_mem l (hU₀.2.2 hu)
  -- `U₁ ∩ (B + C) = Z₀`
  have hY : U₁ ⊓ (B ⊔ C) ≤ Z₀.toAddSubgroup := by
    set Y' : AddSubgroup X := (U₁ ⊓ (B ⊔ C)).comap (smulHom l)
    have hY'inv : IsInv (toIntRep ρ) Y' := by
      intro g x hx
      change l • ρ g x ∈ U₁ ⊓ (B ⊔ C)
      rw [← map_smul]
      exact isInv_inf' _ hU₁inv (isInv_sup' _ hBi hCS.1) g _ hx
    have hZ0Y' : Z₀.toAddSubgroup ≤ Y' := fun z hz =>
      ⟨hmemU₁ z (hU₀.2.1.le hz), AddSubgroup.mem_sup_right (hCS.2.1 (Z₀.smul_mem l hz))⟩
    have hY'U0 : Y' ≤ U₀ := by
      intro x hx
      obtain ⟨u, hu, hux⟩ := hx.1
      have : u = x := smul_right_injective X hl0 hux
      exact this ▸ hu
    by_cases heq : Y' = Z₀.toAddSubgroup
    · intro y hy
      have hy' : l⁻¹ • y ∈ Y' := by
        change l • l⁻¹ • y ∈ U₁ ⊓ (B ⊔ C)
        rwa [smul_smul, mul_inv_cancel₀ hl0, one_smul]
      rw [heq] at hy'
      have := Z₀.smul_mem l hy'
      rwa [smul_smul, mul_inv_cancel₀ hl0, one_smul] at this
    · exfalso
      have hY'T : Y' ∈ T := ⟨hY'inv, lt_of_le_of_ne hZ0Y' (Ne.symm heq), hY'U0.trans hU₀.2.2⟩
      have hU0Y' : U₀ ≤ Y' := hU₀min hY'T hY'U0
      apply hl
      rintro _ ⟨u, hu, rfl⟩
      exact (hU0Y' hu).2
  -- `C + U₁` contradicts the maximality of `C`
  have hC'S : C ⊔ U₁ ∈ S := by
    refine ⟨isInv_sup' _ hCS.1 hU₁inv, hCS.2.1.trans le_sup_left, sup_le hCS.2.2.1 hU₁Z1, ?_⟩
    apply le_antisymm
    · rintro x ⟨hxB, hxC⟩
      obtain ⟨c, hc, u, hu, rfl⟩ := AddSubgroup.mem_sup.1 hxC
      have huZ : u ∈ Z₀.toAddSubgroup := by
        refine hY ⟨hu, ?_⟩
        have : u = (c + u) - c := by abel
        rw [this]
        exact AddSubgroup.sub_mem _ (AddSubgroup.mem_sup_left hxB) (AddSubgroup.mem_sup_right hc)
      rw [← hCS.2.2.2]
      exact ⟨hxB, C.add_mem hc (hCS.2.1 huZ)⟩
    · exact le_inf h0 (hCS.2.1.trans le_sup_left)
  have hle := hCmax hC'S le_sup_left
  apply hl
  exact (le_sup_right.trans hle).trans le_sup_right

/-- **An `F_p`-simple subquotient lies over a `K`-simple subquotient**: for `N/P` simple over
`F_p`, there are invariant `K`-subspaces `Z₀ < Z₁` with `Z₁/Z₀` `K`-simple, `N ≤ P + Z₁` and
`N ∩ (P + Z₀) = P`. -/
theorem exists_Kfactor [Finite X] (ρ : Representation K G X) (N P : AddSubgroup X)
    (h : IsSimpleAdd (toIntRep ρ) N P) :
    ∃ Z₁ Z₀ : Submodule K X, IsSimpleSubquot ρ Z₁ Z₀ ∧ N ≤ P ⊔ Z₁.toAddSubgroup ∧
      N ⊓ (P ⊔ Z₀.toAddSubgroup) = P := by
  classical
  have := finite_submodule (K := K) (X := X)
  set S : Set (Submodule K X) := {Z | (∀ g, ∀ x ∈ Z, ρ g x ∈ Z) ∧ N ≤ P ⊔ Z.toAddSubgroup}
  have htop : (⊤ : Submodule K X) ∈ S :=
    ⟨fun _ _ _ => Submodule.mem_top (R := K), fun x _ =>
      AddSubgroup.mem_sup_right (show x ∈ (⊤ : Submodule K X).toAddSubgroup from
        Submodule.mem_top (R := K))⟩
  obtain ⟨Z₁, hZ₁, hZ₁min⟩ := S.toFinite.exists_minimal ⟨_, htop⟩
  have hbot : ⊥ < Z₁ := by
    refine bot_lt_iff_ne_bot.2 fun h0 => ?_
    have := hZ₁.2
    rw [h0, Submodule.bot_toAddSubgroup, sup_bot_eq] at this
    exact h.lt.not_ge this
  set T : Set (Submodule K X) := {Z | (∀ g, ∀ x ∈ Z, ρ g x ∈ Z) ∧ Z < Z₁}
  have hbotT : (⊥ : Submodule K X) ∈ T := ⟨fun g x hx => by
    rw [(Submodule.mem_bot (R := K)).1 hx, map_zero]; exact zero_mem _, hbot⟩
  obtain ⟨Z₀, hZ₀, hZ₀max⟩ := T.toFinite.exists_maximal ⟨_, hbotT⟩
  have hS : IsSimpleSubquot ρ Z₁ Z₀ := by
    refine ⟨hZ₀.2, hZ₁.1, hZ₀.1, fun W h0 h1 hW => ?_⟩
    by_cases hW1 : W = Z₁
    · exact Or.inr hW1
    · exact Or.inl (le_antisymm (hZ₀max ⟨hW, lt_of_le_of_ne h1 hW1⟩ h0) h0)
  refine ⟨Z₁, Z₀, hS, hZ₁.2, ?_⟩
  have hinv : IsInv (toIntRep ρ) (N ⊓ (P ⊔ Z₀.toAddSubgroup)) :=
    isInv_inf' _ h.invN (isInv_sup' _ h.invP hZ₀.1)
  rcases h.simple _ (le_inf h.lt.le le_sup_left) inf_le_left hinv with h' | h'
  · exact h'
  · exfalso
    have hN : N ≤ P ⊔ Z₀.toAddSubgroup := h' ▸ inf_le_right
    exact hZ₀.2.not_ge (hZ₁min ⟨hZ₀.1, hN⟩ hZ₀.2.le)

end Compl

end GroupIso.W20CogenSU
