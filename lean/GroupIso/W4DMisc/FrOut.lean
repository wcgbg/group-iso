import GroupIso.Deg2.R4b.PairAct

/-!
# Projecting a transporter answer

`transport:frames` (proof of `transport:frames`): "Projecting the complete transporter in
`H × GL(E)` onto `H` thus gives exactly the desired subspace transporter, including its full
stabilizer and all original action kernels." For a faithful action `Φ` of `G₀ × Sym(Ω)` on
`X ⊔ Ω` whose group is `Φ(G₀ × H)`, and transporters `T'` upstairs and `T` downstairs with
`Φ(g, h) ∈ T' → h ∈ T` and `h ∈ T → ∃ g, Φ(g, h) ∈ T'`, the answer for `T'` restricted to `Ω`
is an answer for `T` (`transOutSpec_proj`).
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2.R4b

/-- The answer restricted to the last `m` points. -/
def projOut (nE : ℕ) (o : TransOut) : TransOut :=
  o.map fun wg => (projL nE wg.1, wg.2.map (projL nE))

theorem forall₂_imp_mem' {α β : Type*} {R S : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hRS : ∀ a b, b ∈ l₂ → R a b → S a b) : List.Forall₂ S l₁ l₂ := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons (hRS _ _ (List.mem_cons_self ..) hab)
      (ih fun a b hb h => hRS a b (List.mem_cons_of_mem _ hb) h)

theorem transOutSpec_proj {G₀ : Type*} [Group G₀] {m nE : ℕ}
    (Φ : G₀ × Equiv.Perm (Fin m) →* Equiv.Perm (Fin (nE + m))) (hΦ : Function.Injective Φ)
    (hproj : ∀ x l, PermRep (nE + m) l (Φ x) → PermRep m (projL nE l) x.2)
    (H : Subgroup (Equiv.Perm (Fin m))) (H' : Subgroup (Equiv.Perm (Fin (nE + m))))
    (hH' : ∀ x, Φ x ∈ H' ↔ x.2 ∈ H) (hrange : ∀ σ ∈ H', ∃ x, Φ x = σ)
    (T : Set (Equiv.Perm (Fin m))) (T' : Set (Equiv.Perm (Fin (nE + m))))
    (h1 : ∀ x, x.2 ∈ H → Φ x ∈ T' → x.2 ∈ T) (h2 : ∀ h ∈ H, h ∈ T → ∃ g, Φ (g, h) ∈ T')
    (out : TransOut) (hout : TransOutSpec H' T' out) : TransOutSpec H T (projOut nE out) := by
  rcases out with _ | ⟨w, gs⟩
  · intro h hH hT
    obtain ⟨g, hg⟩ := h2 h hH hT
    exact hout _ ((hH' _).2 hH) hg
  · obtain ⟨w', hw, hwH, hwT, gs', hgs, hgsH, hcl⟩ := hout
    obtain ⟨x₀, rfl⟩ := hrange w' hwH
    have hx₀H : x₀.2 ∈ H := (hH' _).1 hwH
    have hpre : ∀ σ ∈ gs', ∃ x, Φ x = σ := fun σ hσ => hrange σ (hgsH σ hσ)
    choose! pre hpre' using hpre
    refine ⟨x₀.2, hproj _ _ hw, hx₀H, h1 _ hx₀H hwT, gs'.map fun σ => (pre σ).2, ?_, ?_, ?_⟩
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine forall₂_imp_mem' hgs fun l σ hσ hl => ?_
      rw [← hpre' σ hσ] at hl
      exact hproj _ _ hl
    · intro g hg
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hg
      have := hgsH σ hσ
      rw [← hpre' σ hσ, hH'] at this
      exact this
    · -- the stabilizers
      have hcl' : Subgroup.closure {g | g ∈ gs'} =
          (Subgroup.closure {x | x ∈ gs'.map pre}).map Φ := by
        rw [MonoidHom.map_closure]
        congr 1
        ext σ
        simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_map]
        constructor
        · intro hσ; exact ⟨pre σ, ⟨σ, hσ, rfl⟩, hpre' σ hσ⟩
        · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩; rw [hpre' τ hτ]; exact hτ
      have hcl2 : Subgroup.closure {g | g ∈ gs'.map fun σ => (pre σ).2} =
          (Subgroup.closure {x | x ∈ gs'.map pre}).map (MonoidHom.snd _ _) := by
        rw [MonoidHom.map_closure]
        congr 1
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_map, MonoidHom.coe_snd]
        constructor
        · rintro ⟨σ, hσ, rfl⟩; exact ⟨pre σ, ⟨σ, hσ, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩; exact ⟨σ, hσ, rfl⟩
      intro h
      rw [hcl2]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hΦy : Φ y ∈ Subgroup.closure {g | g ∈ gs'} := by
          rw [hcl']; exact ⟨y, hy, rfl⟩
        obtain ⟨hyH, hyT⟩ := (hcl (Φ y)).1 hΦy
        have hy2 : y.2 ∈ H := (hH' _).1 hyH
        refine ⟨hy2, ?_⟩
        rw [← map_mul] at hyT
        exact h1 (x₀ * y) (H.mul_mem hx₀H hy2) hyT
      · rintro ⟨hH, hT⟩
        obtain ⟨g, hg⟩ := h2 _ (H.mul_mem hx₀H hH) hT
        let y : G₀ × Equiv.Perm (Fin m) := (x₀.1⁻¹ * g, h)
        have hyΦ : Φ y ∈ Subgroup.closure {g | g ∈ gs'} := by
          refine (hcl _).2 ⟨(hH' _).2 hH, ?_⟩
          rw [← map_mul]
          convert hg using 2
          ext1 <;> simp [y]
        rw [hcl'] at hyΦ
        obtain ⟨y', hy', hyy⟩ := hyΦ
        exact ⟨y, hΦ hyy ▸ hy', rfl⟩

end GroupIso.W4DMisc
