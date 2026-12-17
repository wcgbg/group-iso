import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Group

/-!
# Group extensions with abelian kernel and their 2-cocycles

`prelim:group-extensions`, following [GQ17]. An extension `A ↪ G ↠ D` is given by a surjection
`π : G →* D` whose kernel `A` is abelian. A section `s : D → G` (`π ∘ s = id`) determines

  `f_s(g, h) = s(g) s(h) s(gh)⁻¹ ∈ A`,

and `D` acts on `A` by `g · a = s(g) a s(g)⁻¹` (independent of `s`, as `A` is abelian).

* `extCocycle_mem`: `f_s` takes values in `A`;
* `extCocycle_cocycle`: the 2-cocycle identity
  `f(g,h) f(gh,k) = (g · f(h,k)) f(g,hk)`, written multiplicatively;
* `extCocycle_normalised`: `f_s` is normalised when `s(1) = 1`;
* `extCocycle_change`: changing the section by `u : D → A` multiplies `f_s` by the coboundary
  `u(g) (g · u(h)) u(gh)⁻¹`;
* `exists_hom_section_iff`: the extension splits exactly when `f_s` is a coboundary.
-/

namespace GroupIso

variable {G D : Type*} [Group G] [Group D] (π : G →* D)

/-- The 2-cocycle `f_s(g, h) = s(g) s(h) s(gh)⁻¹` of a section `s`. -/
def extCocycle (s : D → G) (g h : D) : G := s g * s h * (s (g * h))⁻¹

/-- The conjugation action `g · a = s(g) a s(g)⁻¹` of `D` on the kernel, via a section. -/
def extAct (s : D → G) (g : D) (a : G) : G := s g * a * (s g)⁻¹

variable {π}

theorem extCocycle_mem {s : D → G} (hs : ∀ g, π (s g) = g) (g h : D) :
    extCocycle s g h ∈ π.ker := by
  simp [extCocycle, MonoidHom.mem_ker, hs]

/-- The 2-cocycle identity (`prelim:group-extensions`), multiplicatively. It holds in `G` itself. -/
theorem extCocycle_cocycle (s : D → G) (g h k : D) :
    extCocycle s g h * extCocycle s (g * h) k =
      extAct s g (extCocycle s h k) * extCocycle s g (h * k) := by
  simp only [extCocycle, extAct, mul_assoc]
  group

/-- A section with `s(1) = 1` gives a normalised cocycle. -/
theorem extCocycle_normalised {s : D → G} (hs1 : s 1 = 1) (g : D) :
    extCocycle s 1 g = 1 ∧ extCocycle s g 1 = 1 := by
  simp [extCocycle, hs1]

/-- The action on an abelian kernel does not depend on the section. -/
theorem extAct_indep (hA : ∀ a ∈ π.ker, ∀ b ∈ π.ker, a * b = b * a) {s s' : D → G}
    (hs : ∀ g, π (s g) = g) (hs' : ∀ g, π (s' g) = g) (g : D) {a : G} (ha : a ∈ π.ker) :
    extAct s g a = extAct s' g a := by
  have hu : s' g * (s g)⁻¹ ∈ π.ker := by simp [MonoidHom.mem_ker, hs, hs']
  have hconj : s g * a * (s g)⁻¹ ∈ π.ker := (π.normal_ker).conj_mem a ha (s g)
  have := hA _ hu _ hconj
  simp only [extAct]
  calc s g * a * (s g)⁻¹ = (s g * a * (s g)⁻¹ * (s' g * (s g)⁻¹)) * (s' g * (s g)⁻¹)⁻¹ := by
        group
    _ = (s' g * (s g)⁻¹ * (s g * a * (s g)⁻¹)) * (s' g * (s g)⁻¹)⁻¹ := by rw [this]
    _ = s' g * a * (s' g)⁻¹ := by group

/-- Changing the section `s` to `s' = u · s` with `u` valued in the kernel multiplies the
cocycle by the coboundary `u(g) (g · u(h)) u(gh)⁻¹` (`prelim:group-extensions`). -/
theorem extCocycle_change (hA : ∀ a ∈ π.ker, ∀ b ∈ π.ker, a * b = b * a) {s : D → G}
    (hs : ∀ g, π (s g) = g) {u : D → G} (hu : ∀ g, u g ∈ π.ker) (g h : D) :
    extCocycle (fun x => u x * s x) g h =
      u g * extAct s g (u h) * (u (g * h))⁻¹ * extCocycle s g h := by
  have hf := extCocycle_mem hs g h
  have hc := hA _ hf _ (inv_mem (hu (g * h)))
  simp only [extCocycle, extAct] at hc ⊢
  calc u g * s g * (u h * s h) * (u (g * h) * s (g * h))⁻¹
      = u g * (s g * u h * (s g)⁻¹) * (s g * s h * (s (g * h))⁻¹ * (u (g * h))⁻¹) := by group
    _ = u g * (s g * u h * (s g)⁻¹) * ((u (g * h))⁻¹ * (s g * s h * (s (g * h))⁻¹)) := by
        rw [hc]
    _ = _ := by group

/-- **Splitting** (`prelim:group-extensions`): the extension has a homomorphic section exactly when the
cocycle of a section `s` is a coboundary. -/
theorem exists_hom_section_iff (hA : ∀ a ∈ π.ker, ∀ b ∈ π.ker, a * b = b * a) {s : D → G}
    (hs : ∀ g, π (s g) = g) :
    (∃ σ : D →* G, ∀ g, π (σ g) = g) ↔
      ∃ u : D → G, (∀ g, u g ∈ π.ker) ∧
        ∀ g h, extCocycle s g h = (u g * extAct s g (u h) * (u (g * h))⁻¹)⁻¹ := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun x => σ x * (s x)⁻¹, fun x => by simp [MonoidHom.mem_ker, hs, hσ], fun g h => ?_⟩
    have := extCocycle_change hA hs (u := fun x => σ x * (s x)⁻¹)
      (fun x => by simp [MonoidHom.mem_ker, hs, hσ]) g h
    have h1 : extCocycle (fun x => σ x * (s x)⁻¹ * s x) g h = 1 := by
      simp [extCocycle]
    rw [h1] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  · rintro ⟨u, hu, hf⟩
    have h1 : ∀ g h, extCocycle (fun x => u x * s x) g h = 1 := fun g h => by
      rw [extCocycle_change hA hs hu, hf, mul_inv_cancel]
    refine ⟨{ toFun := fun x => u x * s x, map_one' := ?_, map_mul' := fun g h => ?_ },
      fun g => by
        show π (u g * s g) = g
        simp [hs, MonoidHom.mem_ker.1 (hu g)]⟩
    · have := h1 1 1
      simp only [extCocycle, mul_one] at this
      exact mul_right_cancel (a := u 1 * s 1) (by rw [mul_inv_eq_one.1 this, one_mul])
    · have := h1 g h
      simp only [extCocycle] at this
      exact (mul_inv_eq_one.1 this).symm

end GroupIso
