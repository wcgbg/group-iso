import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import GroupIso.Classical.Basic

/-!
# Sections and maps defined modulo a subgroup over `F_p`

Linear-algebra helpers for `W19CogenTy.envCoverK_fqOut_unitary` (`family:representation-reduction`),
namespace `GroupIso.W20CogenSU`. Over `F_p` additive maps are linear, so surjections onto
subspaces have additive sections (`exists_section`), a sum of two subspaces has an additive
projection onto the first one along the second (`exists_proj`), and a map that is equivariant
modulo an invariant subgroup `P` and kills the kernel of an equivariant map `φ` modulo `P`
factors through `φ` modulo `P` (`exists_factor`).

All proved.
-/

namespace GroupIso.W20CogenSU

open GroupIso.Classical

variable {p : ℕ} [Fact p.Prime]

/-- **Additive sections over `F_p`**: for an additive map `φ : U → V` of `F_p`-vector spaces and a
subgroup `U₀ ≤ U`, there is an additive `s : V → U` with `s(v) ∈ U₀` and `φ(s v) = v` for every
`v ∈ φ(U₀)`. -/
theorem exists_section {U V : Type*} [AddCommGroup U] [Module (ZMod p) U] [AddCommGroup V]
    [Module (ZMod p) V] (φ : U →+ V) (U₀ : AddSubgroup U) :
    ∃ s : V →+ U, ∀ v ∈ U₀.map φ, s v ∈ U₀ ∧ φ (s v) = v := by
  set φL : U →ₗ[ZMod p] V := φ.toZModLinearMap p
  set U₀L : Submodule (ZMod p) U := AddSubgroup.toZModSubmodule p U₀
  set S : Submodule (ZMod p) V := U₀L.map φL
  let r : U₀L →ₗ[ZMod p] S :=
    (φL.domRestrict U₀L).codRestrict S (fun x => ⟨x, x.2, rfl⟩)
  have hr : LinearMap.range r = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨v, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨g, hg⟩ := r.exists_rightInverse_of_surjective hr
  obtain ⟨G, hG⟩ := LinearMap.exists_extend (U₀L.subtype.comp g)
  refine ⟨G.toAddMonoidHom, fun v hv => ?_⟩
  have hvS : v ∈ S := by
    obtain ⟨x, hx, rfl⟩ := hv
    exact ⟨x, hx, rfl⟩
  have e1 : G v = (g ⟨v, hvS⟩ : U) := by
    have := congrArg (fun F => F ⟨v, hvS⟩) hG
    simpa using this
  have e2 : r (g ⟨v, hvS⟩) = ⟨v, hvS⟩ := by
    have := congrArg (fun F => F ⟨v, hvS⟩) hg
    simpa using this
  refine ⟨?_, ?_⟩
  · change G v ∈ U₀
    rw [e1]
    exact (g ⟨v, hvS⟩).2
  · change φ (G v) = v
    rw [e1]
    exact congrArg Subtype.val e2

/-- **Projection onto a summand of a sum of subspaces**: for subgroups `Z, Y` of an `F_p`-vector
space there is an additive `s` with `s(w) ∈ Z` and `w - s(w) ∈ Y` for every `w ∈ Z + Y`. -/
theorem exists_proj {W : Type*} [AddCommGroup W] [Module (ZMod p) W] (Z Y : AddSubgroup W) :
    ∃ s : W →+ W, ∀ w ∈ Z ⊔ Y, s w ∈ Z ∧ w - s w ∈ Y := by
  obtain ⟨s', hs'⟩ := exists_section (p := p) (AddMonoidHom.coprod (AddMonoidHom.id W)
    (AddMonoidHom.id W)) (Z.prod Y)
  refine ⟨(AddMonoidHom.fst W W).comp s', fun w hw => ?_⟩
  obtain ⟨z, hz, y, hy, rfl⟩ := AddSubgroup.mem_sup.1 hw
  obtain ⟨h1, h2⟩ := hs' (z + y) ⟨(z, y), ⟨hz, hy⟩, rfl⟩
  refine ⟨h1.1, ?_⟩
  have e : (s' (z + y)).1 + (s' (z + y)).2 = z + y := h2
  have : z + y - (s' (z + y)).1 = (s' (z + y)).2 := sub_eq_of_eq_add' e.symm
  simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_fst, Function.comp_apply]
  rw [this]
  exact h1.2

/-- **Factoring a map through an equivariant map, modulo an invariant subgroup.** Let
`φ : U → V` be equivariant, `U₀ ≤ U` invariant, `P ≤ T` invariant, and `F : U → T` equivariant on
`U₀` modulo `P` and sending `ker φ ∩ U₀` into `P`. Then there is an additive `e : V → T` with
`e(φ u) ≡ F(u)` modulo `P` on `U₀`, equivariant modulo `P` on `φ(U₀)`, and with values among
those of `F`. -/
theorem exists_factor {G U V T : Type*} [Group G] [AddCommGroup U] [Module (ZMod p) U]
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup T]
    (σU : Representation ℤ G U) (σV : Representation ℤ G V) (σT : Representation ℤ G T)
    (φ : U →+ V) (hφ : ∀ g u, φ (σU g u) = σV g (φ u))
    (U₀ : AddSubgroup U) (hU₀ : IsInv σU U₀) (P : AddSubgroup T) (hP : IsInv σT P)
    (F : U →+ T) (hF : ∀ g, ∀ u ∈ U₀, F (σU g u) - σT g (F u) ∈ P)
    (hker : ∀ u ∈ U₀, φ u = 0 → F u ∈ P) :
    ∃ e : V →+ T, (∀ u ∈ U₀, e (φ u) - F u ∈ P) ∧
      (∀ g, ∀ v ∈ U₀.map φ, e (σV g v) - σT g (e v) ∈ P) ∧ ∀ v, ∃ u, e v = F u := by
  obtain ⟨s, hs⟩ := exists_section (p := p) φ U₀
  have h1 : ∀ u ∈ U₀, F (s (φ u)) - F u ∈ P := by
    intro u hu
    obtain ⟨hsU, hsφ⟩ := hs (φ u) ⟨u, hu, rfl⟩
    rw [← map_sub]
    exact hker _ (U₀.sub_mem hsU hu) (by rw [map_sub, hsφ, sub_self])
  refine ⟨F.comp s, h1, ?_, fun v => ⟨s v, rfl⟩⟩
  rintro g _ ⟨u, hu, rfl⟩
  simp only [AddMonoidHom.coe_comp, Function.comp_apply]
  have a1 := h1 _ (hU₀ g u hu)
  rw [hφ] at a1
  have a2 := hF g u hu
  have a3 := hP g _ (h1 u hu)
  rw [map_sub] at a3
  have := P.add_mem (P.add_mem a1 a2) (P.neg_mem a3)
  convert this using 1
  abel

end GroupIso.W20CogenSU
