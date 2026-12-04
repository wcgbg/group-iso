import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.Group

/-!
# The presentation identity for kernels

`prelim:homomorphism-kernels` ([Luks92, Lemma 4.2]), as used in the proof of `transport:local-size` ("Evaluate the presentation relators and the generator-correction words on these
preimages. Close their translation span under conjugation by the generators of `E_0`. The same
kernel identity identifies this span with `E_0 ∩ M`").

Let `S = ⟨xs⟩ ≤ Γ` and `π : Γ → Q`. Suppose `π(S) = ⟨x_1, …, x_t | R⟩`, `e_i ∈ S` are lifts of the
`x_i`, every listed generator `u` of `S` satisfies `u w_u(e)⁻¹ ∈ K` for some `w_u(e) ∈ ⟨e_i⟩`,
every relator evaluates into `K` on the lifts, and `K ≤ ker π` is normalized by `S`. Then every
element of `S ∩ ker π` lies in `K`.

* `lift_mem_of_relators`: words in the normal closure of the relators evaluate into `K`.
* `mem_of_ker`: the identity.
-/

namespace GroupIso.W4DMisc

variable {Γ Q : Type*} [Group Γ] [Group Q]

/-- Words in the normal closure of relators that evaluate into `K` on lifts in `S` evaluate into
`K`, when `S` normalizes `K`. -/
theorem lift_mem_of_relators {S K : Subgroup Γ} (hK : ∀ s ∈ S, ∀ k ∈ K, s * k * s⁻¹ ∈ K) {t : ℕ}
    (e : Fin t → Γ) (he : ∀ i, e i ∈ S) (R : Set (FreeGroup (Fin t)))
    (hR : ∀ r ∈ R, FreeGroup.lift e r ∈ K) :
    ∀ w ∈ Subgroup.normalClosure R, FreeGroup.lift e w ∈ K := by
  have hrange : ∀ g, FreeGroup.lift e g ∈ S := by
    intro g
    have : (FreeGroup.lift e).range ≤ S := by
      rw [FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact he i
    exact this ⟨g, rfl⟩
  let N : Subgroup (FreeGroup (Fin t)) := K.comap (FreeGroup.lift e)
  have : N.Normal := ⟨fun n hn g => by
    show FreeGroup.lift e (g * n * g⁻¹) ∈ K
    rw [map_mul, map_mul, map_inv]
    exact hK _ (hrange g) _ hn⟩
  have hle : Subgroup.normalClosure R ≤ N := Subgroup.normalClosure_le_normal hR
  exact fun w hw => hle hw

/-- **The presentation identity** ([Luks92, Lemma 4.2], `prelim:homomorphism-kernels`). -/
theorem mem_of_ker (π : Γ →* Q) {S K : Subgroup Γ} (hKπ : ∀ k ∈ K, π k = 1)
    (hK : ∀ s ∈ S, ∀ k ∈ K, s * k * s⁻¹ ∈ K) {t : ℕ} (e : Fin t → Γ) (he : ∀ i, e i ∈ S)
    (hpres : ∀ w : FreeGroup (Fin t), FreeGroup.lift (fun i => π (e i)) w = 1 →
      FreeGroup.lift e w ∈ K)
    (xs : List Γ) (hS : S = Subgroup.closure {x | x ∈ xs})
    (hcorr : ∀ x ∈ xs, ∃ y ∈ Subgroup.closure (Set.range e), x * y⁻¹ ∈ K) :
    ∀ s ∈ S, π s = 1 → s ∈ K := by
  have hES : Subgroup.closure (Set.range e) ≤ S := by
    rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact he i
  -- every element of `S` is an element of `⟨e⟩` modulo `K`
  have hmod : ∀ s ∈ S, ∃ y ∈ Subgroup.closure (Set.range e), s * y⁻¹ ∈ K := by
    intro s hs
    rw [hS] at hs
    induction hs using Subgroup.closure_induction with
    | mem x hx => exact hcorr x hx
    | one => exact ⟨1, Subgroup.one_mem _, by simp⟩
    | mul a b ha hb iha ihb =>
      obtain ⟨y₁, hy₁, h₁⟩ := iha
      obtain ⟨y₂, hy₂, h₂⟩ := ihb
      refine ⟨y₁ * y₂, Subgroup.mul_mem _ hy₁ hy₂, ?_⟩
      have h3 := hK y₁ (hES hy₁) _ h₂
      have : a * b * (y₁ * y₂)⁻¹ = (a * y₁⁻¹) * (y₁ * (b * y₂⁻¹) * y₁⁻¹) := by group
      rw [this]
      exact K.mul_mem h₁ h3
    | inv a ha iha =>
      obtain ⟨y, hy, h⟩ := iha
      refine ⟨y⁻¹, Subgroup.inv_mem _ hy, ?_⟩
      have haS : a ∈ S := by rw [hS]; exact ha
      have h3 := hK a⁻¹ (S.inv_mem haS) _ (K.inv_mem h)
      have : a⁻¹ * y⁻¹⁻¹ = a⁻¹ * (a * y⁻¹)⁻¹ * a⁻¹⁻¹ := by group
      rw [this]
      exact h3
  intro s hs hπ
  obtain ⟨y, hy, hsy⟩ := hmod s hs
  rw [← FreeGroup.range_lift_eq_closure] at hy
  obtain ⟨w, rfl⟩ := hy
  have hπy : FreeGroup.lift (fun i => π (e i)) w = 1 := by
    have h1 : π (s * (FreeGroup.lift e w)⁻¹) = 1 := hKπ _ hsy
    rw [map_mul, map_inv, hπ, one_mul, inv_eq_one] at h1
    rw [← h1]
    exact (FreeGroup.lift_unique (π.comp (FreeGroup.lift e)) (fun x => by simp)).symm
  have hyK := hpres w hπy
  have : s = (s * (FreeGroup.lift e w)⁻¹) * FreeGroup.lift e w := by group
  rw [this]
  exact K.mul_mem hsy hyK

end GroupIso.W4DMisc
