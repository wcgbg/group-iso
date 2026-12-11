import GroupIso.Classical.W4OddR.SumSimple
import GroupIso.Classical.P6bC2Adj.Inj
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear algebra over `F_p` for equivariant embeddings of subquotients

Helpers for `chain_injectives_embedding` (`family:chain-injectives`, `family:matrix-enveloping-algebras-injective-quotients`),
namespace `GroupIso.Classical.W4OddR`. Groups of exponent `p` are `F_p`-vector spaces
(`AddCommGroup.zmodModule`), so additive maps extend from subgroups (`exists_extend_hom`),
complementary subgroups have projections (`exists_proj`), surjections onto a subgroup have
additive sections (`exists_section`), and a vector outside a subgroup is detected by a functional
(`exists_functional`). For `EmbedsAdd` (an equivariant embedding of `N/P` into `N'/P'`):
restriction to a smaller subquotient with the same kernel (`EmbedsAdd.restrict`), and extension by
an invariant subgroup `V` meeting `N` inside `P` (`EmbedsAdd.sup`: `N/P` embeds, hence so does
`(N + V)/(P + V) ≅ N/P`).

All proved, without cited axioms.
-/

namespace GroupIso.Classical.W4OddR

open Matrix

variable {p : ℕ} [Fact p.Prime]

section Lin

variable {W W' : Type*} [AddCommGroup W] [AddCommGroup W']

section Aux

/-- `exists_extend_hom` for a given `F_p`-structure. -/
theorem exists_extend_hom_aux [Module (ZMod p) W] [Module (ZMod p) W'] (Z : AddSubgroup W)
    (φ : Z →+ W') :
    ∃ F : W →+ W', ∀ z : Z, F z = φ z := by
  let Z' : Submodule (ZMod p) W := AddSubgroup.toZModSubmodule p Z
  let φ' : Z' →+ W' :=
    { toFun := fun u => φ ⟨u.1, u.2⟩
      map_zero' := map_zero φ
      map_add' := fun u v => map_add φ ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ }
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (AddMonoidHom.toZModLinearMap p φ')
  exact ⟨F.toAddMonoidHom, fun z => LinearMap.congr_fun hF ⟨z.1, z.2⟩⟩

/-- `exists_proj` for a given `F_p`-structure. -/
theorem exists_proj_aux [Module (ZMod p) W] {Z Y : AddSubgroup W} (h : Z ⊓ Y = ⊥) :
    ∃ π : W →+ W, (∀ z ∈ Z, π z = z) ∧ (∀ y ∈ Y, π y = 0) ∧ ∀ x, π x ∈ Z := by
  let Z' : Submodule (ZMod p) W := AddSubgroup.toZModSubmodule p Z
  let Y' : Submodule (ZMod p) W := AddSubgroup.toZModSubmodule p Y
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Z' ⊔ Y')
  have hc : IsCompl Z' (Y' ⊔ Q) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro z hz hz'
      obtain ⟨y, hy, q, hq, rfl⟩ := Submodule.mem_sup.1 hz'
      have hq0 : q ∈ (Z' ⊔ Y') ⊓ Q := by
        refine ⟨?_, hq⟩
        have : q = (y + q) - y := by abel
        rw [this]
        exact sub_mem (Submodule.mem_sup_left hz) (Submodule.mem_sup_right hy)
      rw [hQ.inf_eq_bot, Submodule.mem_bot] at hq0
      subst hq0
      rw [add_zero] at hz ⊢
      have : y ∈ Z ⊓ Y := ⟨hz, hy⟩
      rwa [h, AddSubgroup.mem_bot] at this
    · rw [codisjoint_iff, ← sup_assoc]
      exact hQ.sup_eq_top
  let π := Z'.subtype ∘ₗ Submodule.projectionOnto Z' (Y' ⊔ Q) hc
  refine ⟨π.toAddMonoidHom, fun z hz => ?_, fun y hy => ?_, fun x => (Submodule.projectionOnto Z'
    (Y' ⊔ Q) hc x).2⟩
  · change ((Submodule.projectionOnto Z' (Y' ⊔ Q) hc ((⟨z, hz⟩ : Z') : W) : Z') : W) = z
    rw [Submodule.projectionOnto_apply_left]
  · change ((Submodule.projectionOnto Z' (Y' ⊔ Q) hc y : Z') : W) = 0
    rw [Submodule.projectionOnto_apply_of_mem_right hc (Submodule.mem_sup_left hy)]
    rfl

/-- `exists_section` for given `F_p`-structures. -/
theorem exists_section_aux [Module (ZMod p) W] [Module (ZMod p) W'] (φ : W →+ W')
    {T : AddSubgroup W} {Y : AddSubgroup W'}
    (hY : Y ≤ T.map φ) : ∃ s : W' →+ W, ∀ y ∈ Y, s y ∈ T ∧ φ (s y) = y := by
  let φ' : W →ₗ[ZMod p] W' := AddMonoidHom.toZModLinearMap p φ
  let Y' : Submodule (ZMod p) W' := AddSubgroup.toZModSubmodule p Y
  let A : Submodule (ZMod p) W := AddSubgroup.toZModSubmodule p T ⊓ Y'.comap φ'
  let ψ : A →ₗ[ZMod p] Y' := LinearMap.codRestrict Y' (φ' ∘ₗ A.subtype) fun a => a.2.2
  have hψ : LinearMap.range ψ = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, hy⟩
    obtain ⟨t, ht, hty⟩ := hY hy
    refine ⟨⟨t, ht, ?_⟩, Subtype.ext hty⟩
    change φ t ∈ Y
    rw [hty]
    exact hy
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective ψ hψ
  obtain ⟨s, hs⟩ := LinearMap.exists_extend (A.subtype ∘ₗ g)
  refine ⟨s.toAddMonoidHom, fun y hy => ?_⟩
  have hsy : s y = (g ⟨y, hy⟩ : W) := LinearMap.congr_fun hs ⟨y, hy⟩
  change s y ∈ T ∧ φ (s y) = y
  rw [hsy]
  refine ⟨(g ⟨y, hy⟩).2.1, ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨y, hy⟩)

/-- `exists_functional` for a given `F_p`-structure. -/
theorem exists_functional_aux [Module (ZMod p) W] {Z : AddSubgroup W} {z : W} (hz : z ∉ Z) :
    ∃ ℓ : W →+ ZMod p, (∀ x ∈ Z, ℓ x = 0) ∧ ℓ z = 1 := by
  let Z' : Submodule (ZMod p) W := AddSubgroup.toZModSubmodule p Z
  obtain ⟨f, hfz, hfZ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := Z') hz inferInstance
  refine ⟨((f z)⁻¹ • f).toAddMonoidHom, fun x hx => ?_, ?_⟩
  · have : f x ∈ Z'.map f := ⟨x, hx, rfl⟩
    rw [hfZ, Submodule.mem_bot] at this
    change (f z)⁻¹ * f x = 0
    rw [this, mul_zero]
  · change (f z)⁻¹ * f z = 1
    exact inv_mul_cancel₀ hfz

end Aux

/-- **Extension of additive maps** from a subgroup, for groups of exponent `p`. -/
theorem exists_extend_hom (hW : ∀ x : W, p • x = 0) (hW' : ∀ x : W', p • x = 0)
    (Z : AddSubgroup W) (φ : Z →+ W') : ∃ F : W →+ W', ∀ z : Z, F z = φ z :=
  @exists_extend_hom_aux p _ W W' _ _ (AddCommGroup.zmodModule hW) (AddCommGroup.zmodModule hW')
    Z φ

/-- **Projections**: if `Z ⊓ Y = ⊥`, some additive `π` is the identity on `Z`, zero on `Y`, and
takes values in `Z`. -/
theorem exists_proj (hW : ∀ x : W, p • x = 0) {Z Y : AddSubgroup W} (h : Z ⊓ Y = ⊥) :
    ∃ π : W →+ W, (∀ z ∈ Z, π z = z) ∧ (∀ y ∈ Y, π y = 0) ∧ ∀ x, π x ∈ Z :=
  @exists_proj_aux p _ W _ (AddCommGroup.zmodModule hW) Z Y h

/-- **Sections**: if `Y ≤ φ(T)`, some additive `s` sends every `y ∈ Y` into `T` with
`φ(s y) = y`. -/
theorem exists_section (hW : ∀ x : W, p • x = 0) (hW' : ∀ x : W', p • x = 0) (φ : W →+ W')
    {T : AddSubgroup W} {Y : AddSubgroup W'} (hY : Y ≤ T.map φ) :
    ∃ s : W' →+ W, ∀ y ∈ Y, s y ∈ T ∧ φ (s y) = y :=
  @exists_section_aux p _ W W' _ _ (AddCommGroup.zmodModule hW) (AddCommGroup.zmodModule hW')
    φ T Y hY

/-- **Functionals**: a vector outside a subgroup is detected by an `F_p`-valued functional
vanishing on the subgroup. -/
theorem exists_functional (hW : ∀ x : W, p • x = 0) {Z : AddSubgroup W} {z : W} (hz : z ∉ Z) :
    ∃ ℓ : W →+ ZMod p, (∀ x ∈ Z, ℓ x = 0) ∧ ℓ z = 1 :=
  @exists_functional_aux p _ W _ (AddCommGroup.zmodModule hW) Z z hz

end Lin

section Embeds

variable {D W W' : Type*} [Group D] [AddCommGroup W] [AddCommGroup W']
  {ρ : Representation ℤ D W} {ρ' : Representation ℤ D W'}

/-- Restriction of an embedding of subquotients to a smaller subquotient with the same kernel. -/
theorem EmbedsAdd.restrict {A₁ A₂ B₁ B₂ : AddSubgroup W} {N P : AddSubgroup W'}
    (h : EmbedsAdd ρ A₁ A₂ ρ' N P) (h₁ : B₁ ≤ A₁) (h₂ : B₂ ≤ A₂) (h₃ : B₁ ⊓ A₂ ≤ B₂) :
    EmbedsAdd ρ B₁ B₂ ρ' N P := by
  obtain ⟨f, hN, hP, hP', heq⟩ := h
  exact ⟨f, fun x hx => hN x (h₁ hx), fun x hx hfx => h₃ ⟨hx, hP x (h₁ hx) hfx⟩,
    fun x hx => hP' x (h₂ hx), fun g x hx => heq g x (h₁ hx)⟩

/-- **Extension by an invariant subgroup**: if `A₁/A₂` embeds in `N/P` and the invariant `V`
meets `A₁` inside `A₂`, then `(A₁ + V)/(A₂ + V)` embeds in `N/P`. The map is first corrected by a
map into `P` so that it vanishes on `A₂`, then composed with a projection onto a complement of
`A₁ ⊓ V` in `A₁` along `V`. -/
theorem EmbedsAdd.sup [Finite W] (hW : ∀ x : W, p • x = 0) (hW' : ∀ x : W', p • x = 0)
    {A₁ A₂ V : AddSubgroup W} {N P : AddSubgroup W'} (hPinv : IsInv ρ' P) (hPN : P ≤ N)
    (hA₁ : IsInv ρ A₁) (hV : IsInv ρ V) (h : EmbedsAdd ρ A₁ A₂ ρ' N P) (h₂₁ : A₂ ≤ A₁)
    (hcap : A₁ ⊓ V ≤ A₂) : EmbedsAdd ρ (A₁ ⊔ V) (A₂ ⊔ V) ρ' N P := by
  obtain ⟨f, hN, hP, hP', heq⟩ := h
  -- correct `f` by a map into `P` agreeing with `f` on `A₂`
  have hPtor : ∀ x : P, p • x = 0 := fun x => Subtype.ext (by simp [hW' x.1])
  obtain ⟨H, hH⟩ := exists_extend_hom hW hPtor A₂
    { toFun := fun a => ⟨f a.1, hP' a.1 a.2⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b => Subtype.ext (map_add f a.1 b.1) }
  set f₀ : W →+ W' := f - P.subtype.comp H with hf₀
  have hf₀P : ∀ x, f₀ x - f x ∈ P := fun x => by
    simp only [hf₀, AddMonoidHom.sub_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      AddSubgroup.coe_subtype, sub_sub_cancel_left]
    exact neg_mem (H x).2
  have hf₀A₂ : ∀ x ∈ A₂, f₀ x = 0 := fun x hx => by
    simp only [hf₀, AddMonoidHom.sub_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      AddSubgroup.coe_subtype]
    rw [hH ⟨x, hx⟩]
    exact sub_self _
  -- a complement of `A₁ ⊓ V` in `A₁`, and the projection onto it along `V`
  obtain ⟨A, hAA₁, hAc, hAs⟩ := P6bOddImg.exists_compl_le hW (inf_le_left : A₁ ⊓ V ≤ A₁)
  have hAV : A ⊓ V = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxA, hxV⟩
    have : x ∈ A ⊓ (A₁ ⊓ V) := ⟨hxA, hAA₁ hxA, hxV⟩
    rwa [hAc] at this
  obtain ⟨π, hπA, hπV, -⟩ := exists_proj hW hAV
  set f' := f₀.comp π with hf'
  have hf'A₁ : ∀ x ∈ A₁, f' x = f₀ x := fun x hx => by
    rw [← hAs] at hx
    obtain ⟨a, ha, c, hc, rfl⟩ := AddSubgroup.mem_sup.1 hx
    simp only [hf', AddMonoidHom.coe_comp, Function.comp_apply, map_add, hπA a ha,
      hπV c hc.2, map_zero, add_zero, hf₀A₂ c (hcap hc)]
  have hf'V : ∀ x ∈ V, f' x = 0 := fun x hx => by
    simp only [hf', AddMonoidHom.coe_comp, Function.comp_apply, hπV x hx, map_zero]
  have hf'sum : ∀ a ∈ A₁, ∀ v ∈ V, f' (a + v) = f₀ a := fun a ha v hv => by
    rw [map_add, hf'A₁ a ha, hf'V v hv, add_zero]
  refine ⟨f', fun x hx => ?_, fun x hx hfx => ?_, fun x hx => ?_, fun g x hx => ?_⟩
  · obtain ⟨a, ha, v, hv, rfl⟩ := AddSubgroup.mem_sup.1 hx
    rw [hf'sum a ha v hv]
    have : f₀ a = f a + (f₀ a - f a) := by abel
    rw [this]
    exact add_mem (hN a ha) (hPN (hf₀P a))
  · obtain ⟨a, ha, v, hv, rfl⟩ := AddSubgroup.mem_sup.1 hx
    rw [hf'sum a ha v hv] at hfx
    have : f a ∈ P := by
      have : f a = f₀ a - (f₀ a - f a) := by abel
      rw [this]
      exact sub_mem hfx (hf₀P a)
    exact AddSubgroup.add_mem_sup (hP a ha this) hv
  · obtain ⟨a, ha, v, hv, rfl⟩ := AddSubgroup.mem_sup.1 hx
    rw [hf'sum a (h₂₁ ha) v hv, hf₀A₂ a ha]
    exact zero_mem _
  · obtain ⟨a, ha, v, hv, rfl⟩ := AddSubgroup.mem_sup.1 hx
    rw [map_add, hf'sum _ (hA₁ g a ha) _ (hV g v hv), hf'sum a ha v hv]
    have e : f₀ (ρ g a) - ρ' g (f₀ a) = (f (ρ g a) - ρ' g (f a)) + (f₀ (ρ g a) - f (ρ g a)) -
        ρ' g (f₀ a - f a) := by rw [map_sub]; abel
    rw [e]
    exact sub_mem (add_mem (heq g a ha) (hf₀P _)) (hPinv g _ (hf₀P a))

end Embeds

end GroupIso.Classical.W4OddR
