import GroupIso.Classical.OddWhole.UnitaryRadical

/-!
# `family:odd-whole-hom`, special unitary factors: from the parabolic to the group

Glue of the proof of `GroupIso.Classical.odd_whole_hom_unitary` (`family:odd-whole-hom`), namespace
`GroupIso.Classical.P6Unit`:

* `h1Zero_parab_of`: a module with `H^1(Levi) = 0`, the center property and the odd property
  (`UnitaryRadProps.lean`) has `H^1(P₀) = 0`: normalize a cocycle on the Levi, subtract the
  coboundary given by the center property, then the one given by the odd property; the result
  vanishes on the Levi, on the elements `u(X, 0)` and on the center, hence on `u(X, B) =
  u(X, 0) u(0, B)` and on `P₀`.
* `h1Zero_of_relIndex`: restriction to a subgroup of index prime to `p` is injective on `H^1`
  ("the parabolic index is prime to `p`", `family:odd-whole-hom`; `group:restriction-average`).
-/

namespace GroupIso.Classical.P6Unit

open Matrix GroupIso.Classical

section Glue

variable {K : Type} [Field K] {m k : ℕ}

theorem cocOn_sub_cob {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type*} [AddCommGroup W]
    [Module K W] {ρ : Representation K (GL ι K) W} {S : Subgroup (GL ι K)} {c : GL ι K → W}
    (hc : CocOn ρ S c) (b : W) : CocOn ρ S (fun g => c g - (ρ g b - b)) := by
  intro g hg h hh
  simp only [hc g hg h hh, map_mul, mul_apply_eq_comp, map_sub]
  abel

/-- `H^1(P₀, W) = 0` from `H^1(Levi, W) = 0` and the two radical properties. -/
theorem h1Zero_parab_of (σ : K ≃+* K) (h2 : (2 : K) ≠ 0) (HZ : Matrix (Fin k) (Fin k) K)
    {W : Type*} [AddCommGroup W] [Module K W] (ρ : Representation K (GL (Idx m k) K) W)
    (hL : H1Zero (ρ.comp (leviSub m k σ).subtype)) (hC : RadCenterProp ρ σ HZ)
    (hO : RadOddProp ρ σ HZ) : H1Zero (ρ.comp (parab m k σ HZ).subtype) := by
  rw [h1Zero_comp_iff] at hL ⊢
  intro c hc
  have hLP := leviSub_le_parab (m := m) (k := k) σ HZ
  obtain ⟨b₁, hb₁⟩ := hL c fun g hg h hh => hc g (hLP hg) h (hLP hh)
  set c₁ : GL (Idx m k) K → W := fun g => c g - (ρ g b₁ - b₁) with hc₁def
  have hc₁ : CocOn ρ (parab m k σ HZ) c₁ := cocOn_sub_cob hc b₁
  have hc₁L : ∀ g ∈ leviSub m k σ, c₁ g = 0 := fun g hg => by simp [hc₁def, hb₁ g hg]
  obtain ⟨b₂, hb₂L, hb₂C⟩ := hC c₁ hc₁ hc₁L
  set c₂ : GL (Idx m k) K → W := fun g => c₁ g - (ρ g b₂ - b₂) with hc₂def
  have hc₂ : CocOn ρ (parab m k σ HZ) c₂ := cocOn_sub_cob hc₁ b₂
  have hc₂L : ∀ g ∈ leviSub m k σ, c₂ g = 0 := fun g hg => by
    simp [hc₂def, hc₁L g hg, hb₂L g hg]
  have hc₂C : ∀ g ∈ centerSet σ, c₂ g = 0 := fun g hg => by
    simp [hc₂def, hb₂C g hg]
  obtain ⟨D, hDL, hDC, hDX⟩ := hO c₂ hc₂ hc₂L hc₂C
  set c₃ : GL (Idx m k) K → W := fun g => c₂ g - (ρ g D - D) with hc₃def
  have hc₃ : CocOn ρ (parab m k σ HZ) c₃ := cocOn_sub_cob hc₂ D
  have hc₃L : ∀ g ∈ leviSub m k σ, c₃ g = 0 := fun g hg => by
    simp [hc₃def, hc₂L g hg, hDL g hg]
  have hc₃C : ∀ g ∈ centerSet σ, c₃ g = 0 := fun g hg => by
    simp [hc₃def, hc₂C g hg, hDC g hg]
  have hc₃X : ∀ g ∈ radXSet σ HZ, c₃ g = 0 := fun g hg => by
    simp [hc₃def, hDX g hg]
  have hc₃R : ∀ g ∈ radSet σ HZ, c₃ g = 0 := by
    rintro g ⟨X, B, hB, hg⟩
    have hgX : radGL σ h2 HZ X 0 ∈ radXSet σ HZ := ⟨X, rfl⟩
    have hgB : (centerGL B : GL (Idx m k) K) ∈ centerSet σ := ⟨B, hB, rfl⟩
    have hdec : g = radGL σ h2 HZ X 0 * centerGL B :=
      Units.ext (by rw [hg, Units.val_mul]; exact radMat_decomp σ HZ X B)
    rw [hdec, hc₃ _ (radSet_subset_parab σ HZ (radXSet_subset_radSet σ HZ hgX)) _
      (radSet_subset_parab σ HZ (centerSet_subset_radSet σ HZ hgB)), hc₃X _ hgX, hc₃C _ hgB,
      map_zero, add_zero]
  have hc₃0 : ∀ g ∈ parab m k σ HZ, c₃ g = 0 :=
    cocOn_eq_zero_of_closure hc₃ (by
      rintro g (hg | hg)
      · exact hc₃L g hg
      · exact hc₃R g hg)
  refine ⟨b₁ + b₂ + D, fun g hg => ?_⟩
  have h0 : c g - (ρ g b₁ - b₁) - (ρ g b₂ - b₂) - (ρ g D - D) = 0 := hc₃0 g hg
  rw [map_add, map_add]
  calc c g = (c g - (ρ g b₁ - b₁) - (ρ g b₂ - b₂) - (ρ g D - D)) +
        ((ρ g b₁ - b₁) + (ρ g b₂ - b₂) + (ρ g D - D)) := by abel
    _ = ρ g b₁ + ρ g b₂ + ρ g D - (b₁ + b₂ + D) := by rw [h0, zero_add]; abel

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- `AllH1` for the parabolic from the Levi and the two radical properties. -/
theorem allH1_parab (σ : K ≃+* K) (h2 : (2 : K) ≠ 0) (HZ : Matrix (Fin k) (Fin k) K)
    (hL : AllH1 p (leviSub m k σ))
    (hC : (∀ (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool),
        RadCenterProp (m := m) (pairRepI p r₁ d₁ r₂ d₂) σ HZ) ∧
      ∀ (r : ℕ) (d : Bool), RadCenterProp (m := m) (vecRepI p r d) σ HZ)
    (hO : (∀ (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ) (d₂ : Bool),
        RadOddProp (m := m) (pairRepI p r₁ d₁ r₂ d₂) σ HZ) ∧
      ∀ (r : ℕ) (d : Bool), RadOddProp (m := m) (vecRepI p r d) σ HZ) :
    AllH1 p (parab m k σ HZ) :=
  ⟨fun r₁ d₁ r₂ d₂ => h1Zero_parab_of σ h2 HZ _ (hL.1 r₁ d₁ r₂ d₂) (hC.1 r₁ d₁ r₂ d₂)
      (hO.1 r₁ d₁ r₂ d₂),
    fun r d => h1Zero_parab_of σ h2 HZ _ (hL.2 r d) (hC.2 r d) (hO.2 r d)⟩

/-- Restriction to a subgroup of index prime to `p` is injective on `H^1`. -/
theorem h1Zero_of_relIndex {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type*} [AddCommGroup W]
    [Module K W] (ρ : Representation K (GL ι K) W) {P Γ : Subgroup (GL ι K)} (hle : P ≤ Γ)
    (hidx : (P.relIndex Γ).Coprime p) (h : H1Zero (ρ.comp P.subtype)) :
    H1Zero (ρ.comp Γ.subtype) := by
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).one_lt.ne'
  have hne : (P.subgroupOf Γ).index ≠ 0 := by
    intro h0
    rw [Subgroup.relIndex, h0, Nat.coprime_zero_left] at hidx
    exact hp1 hidx
  have : (P.subgroupOf Γ).FiniteIndex := ⟨hne⟩
  have hK : ((P.subgroupOf Γ).index : K) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff K p] at h0
    have := Nat.Coprime.coprime_dvd_left h0 hidx
    exact hp1 ((Nat.coprime_self p).1 this)
  exact h1Zero_of_finiteIndex (ρ.comp Γ.subtype) (P.subgroupOf Γ) hK
    (h1Zero_of_equiv _ _ (Subgroup.subgroupOfEquivOfLe hle) (AddEquiv.refl _) (fun _ _ => rfl) h)

/-- `AllH1` passes from a subgroup of index prime to `p`. -/
theorem allH1_of_relIndex {ι : Type} [Fintype ι] [DecidableEq ι] {P Γ : Subgroup (GL ι K)}
    (hle : P ≤ Γ) (hidx : (P.relIndex Γ).Coprime p) (h : AllH1 p P) : AllH1 p Γ :=
  ⟨fun r₁ d₁ r₂ d₂ => h1Zero_of_relIndex _ hle hidx (h.1 r₁ d₁ r₂ d₂),
    fun r d => h1Zero_of_relIndex _ hle hidx (h.2 r d)⟩

end Glue

end GroupIso.Classical.P6Unit
