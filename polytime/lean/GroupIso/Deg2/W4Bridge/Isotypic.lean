import GroupIso.GroupIsoSec.ModuleTransport.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# A module that is a direct sum of irreducible modules of a cover

Module theory for the natural modules of the active factors in the local step of the proof of
`thm:deg3` (`tensor:completing-equation-m`; the standard modules of
`thm:large-component`(1),(4), `thm:large-component`). Not a numbered environment; all
proved.

Let `θ : G → GL(a, p)` and suppose `F_p^a ≅ ⊕_t N_t` additively, where a second group `Cv` acts on
each `N_t` by additive maps `ψ_t x`, every `N_t` is irreducible (no invariant additive subgroups
but `0` and `N_t`), and the elements of `G` and `Cv` that are related (`rel g x`) induce the same
transformation. If every `g` is related to some `x` and every `x` to some `g`, then

* `socle_eq_top`: `F_p^a` is the sum of its simple `θ`-submodules;
* `simple_iso`: every simple `θ`-submodule `X` is isomorphic, equivariantly, to one of the `N_t`.
-/

namespace GroupIso.W4Bridge

open GroupIso.GroupIsoSec.ModAlg Matrix

variable {G Cv : Type*} [Monoid G] {a p : ℕ} [Fact p.Prime]
  (θ : G →* Matrix (Fin a) (Fin a) (ZMod p)) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {N : ι → Type*} [∀ t, AddCommGroup (N t)]
  (e : (Fin a → ZMod p) ≃+ ((t : ι) → N t)) (ψ : (t : ι) → Cv → (N t →+ N t))
  (rel : G → Cv → Prop)

/-- The hypotheses: related elements act in the same way, and the relation is total in both
directions. -/
structure CoverRel : Prop where
  act : ∀ g x, rel g x → ∀ v, e (θ g *ᵥ v) = fun t => ψ t x (e v t)
  ofG : ∀ g, ∃ x, rel g x
  ofCv : ∀ x, ∃ g, rel g x

/-- Every `N_t` is irreducible under `Cv`. -/
def IrredN : Prop :=
  ∀ t (W : AddSubgroup (N t)), (∀ x, ∀ w ∈ W, ψ t x w ∈ W) → W = ⊥ ∨ W = ⊤

variable {θ e ψ rel}

/-- The summand `S_t = e⁻¹(N_t)`. -/
def summand (e : (Fin a → ZMod p) ≃+ ((t : ι) → N t)) (t : ι) :
    Submodule (ZMod p) (Fin a → ZMod p) :=
  AddSubgroup.toZModSubmodule p
    { carrier := {v | ∀ s ≠ t, e v s = 0}
      add_mem' := fun {v w} hv hw s hs => by rw [map_add, Pi.add_apply, hv s hs, hw s hs, add_zero]
      zero_mem' := fun s _ => by rw [map_zero, Pi.zero_apply]
      neg_mem' := fun {v} hv s hs => by rw [map_neg, Pi.neg_apply, hv s hs, neg_zero] }

/-- An additive subgroup, as a submodule over `F_p`. -/
abbrev toSub (W : AddSubgroup (Fin a → ZMod p)) : Submodule (ZMod p) (Fin a → ZMod p) :=
  AddSubgroup.toZModSubmodule p W

omit [Fintype ι] in
/-- **Each summand is simple** when it is nonzero. -/
theorem summand_simple (hc : CoverRel θ e ψ rel) (hirr : IrredN ψ) (t : ι)
    (hne : summand e t ≠ ⊥) : IsSimpleSub θ (summand e t) := by
  have hinv : Invariant θ (summand e t) := by
    intro g v hv s hs
    obtain ⟨x, hx⟩ := hc.ofG g
    rw [hc.act g x hx v]
    show ψ s x (e v s) = 0
    rw [hv s hs, map_zero]
  refine ⟨hinv, hne, fun W hW hle => ?_⟩
  -- the image of `W` in `N_t`
  let W' : AddSubgroup (N t) := (W.toAddSubgroup.map e.toAddMonoidHom).map (Pi.evalAddMonoidHom N t)
  have hW' : ∀ x, ∀ w ∈ W', ψ t x w ∈ W' := by
    rintro x _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨g, hg⟩ := hc.ofCv x
    refine ⟨e (θ g *ᵥ v), ⟨θ g *ᵥ v, hW g v hv, rfl⟩, ?_⟩
    show e (θ g *ᵥ v) t = ψ t x (e v t)
    rw [hc.act g x hg v]
  -- elements of the summand are determined by their `t`-component
  have hdet : ∀ v w, v ∈ summand e t → w ∈ summand e t → e v t = e w t → v = w := by
    intro v w hv hw h
    apply e.injective
    funext s
    by_cases hs : s = t
    · subst hs; exact h
    · rw [hv s hs, hw s hs]
  rcases hirr t W' hW' with h | h
  · left
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    have hv0 : e v t ∈ W' := ⟨e v, ⟨v, hv, rfl⟩, rfl⟩
    rw [h, AddSubgroup.mem_bot] at hv0
    exact hdet v 0 (hle hv) (Submodule.zero_mem _) (by rw [hv0, map_zero, Pi.zero_apply])
  · right
    refine le_antisymm hle fun v hv => ?_
    have hvt : e v t ∈ W' := by rw [h]; exact AddSubgroup.mem_top _
    obtain ⟨_, ⟨w, hw, rfl⟩, hwv⟩ := hvt
    rwa [hdet v w hv (hle hw) hwv.symm]

/-- The summands span. -/
theorem iSup_summand : ⨆ t, summand e t = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ t, e.symm (Pi.single t (e v t)) := by
    apply e.injective
    rw [map_sum]
    simp only [AddEquiv.apply_symm_apply]
    exact (Finset.univ_sum_single (e v)).symm
  rw [hv]
  refine Submodule.sum_mem _ fun t _ => Submodule.mem_iSup_of_mem t ?_
  intro s hs
  rw [AddEquiv.apply_symm_apply, Pi.single_eq_of_ne hs]

/-- **The module is semisimple**: the socle is everything. -/
theorem socle_eq_top (hc : CoverRel θ e ψ rel) (hirr : IrredN ψ) : socle θ = ⊤ := by
  rw [eq_top_iff, ← iSup_summand (e := e)]
  refine iSup_le fun t => ?_
  by_cases h : summand e t = ⊥
  · rw [h]; exact bot_le
  · exact le_sSup (summand_simple hc hirr t h)

omit [Fintype ι] [DecidableEq ι] in
/-- **A simple submodule is isomorphic to one of the summands**, equivariantly: the projection to
`N_t`, for a `t` on which it does not vanish. -/
theorem simple_iso (hc : CoverRel θ e ψ rel) (hirr : IrredN ψ)
    {X : Submodule (ZMod p) (Fin a → ZMod p)} (hX : IsSimpleSub θ X) :
    ∃ t, ∃ φ : X ≃+ N t, ∀ g x, rel g x → ∀ (v : X) (hv : θ g *ᵥ (v : Fin a → ZMod p) ∈ X),
      φ ⟨θ g *ᵥ v, hv⟩ = ψ t x (φ v) := by
  obtain ⟨hinv, hne, hmin⟩ := hX
  obtain ⟨v₀, hv₀, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have : e v₀ ≠ 0 := by
    intro h; exact hv₀0 (e.injective (by rw [h, map_zero]))
  obtain ⟨t, ht⟩ : ∃ t, e v₀ t ≠ 0 := by
    by_contra hall
    push Not at hall
    exact this (funext hall)
  -- the projection
  let φ₀ : X →+ N t := (Pi.evalAddMonoidHom N t).comp (e.toAddMonoidHom.comp X.subtype.toAddMonoidHom)
  have hφ₀ : ∀ v : X, φ₀ v = e v t := fun v => rfl
  -- injective: the kernel is an invariant submodule of `X` not containing `v₀`
  have hinj : Function.Injective φ₀ := by
    let Kr : Submodule (ZMod p) (Fin a → ZMod p) := toSub
      { carrier := {v | v ∈ X ∧ e v t = 0}
        add_mem' := fun {v w} hv hw => ⟨X.add_mem hv.1 hw.1, by
          rw [map_add, Pi.add_apply, hv.2, hw.2, add_zero]⟩
        zero_mem' := ⟨X.zero_mem, by rw [map_zero, Pi.zero_apply]⟩
        neg_mem' := fun {v} hv => ⟨X.neg_mem hv.1, by rw [map_neg, Pi.neg_apply, hv.2, neg_zero]⟩ }
    have hKinv : Invariant θ Kr := by
      intro g v hv
      obtain ⟨x, hx⟩ := hc.ofG g
      refine ⟨hinv g v hv.1, ?_⟩
      show e (θ g *ᵥ v) t = 0
      rw [hc.act g x hx v]
      show ψ t x (e v t) = 0
      rw [hv.2, map_zero]
    rcases hmin Kr hKinv (fun v hv => hv.1) with h | h
    · rw [injective_iff_map_eq_zero]
      intro v hv
      have : (v : Fin a → ZMod p) ∈ Kr := ⟨v.2, hv⟩
      rw [h, Submodule.mem_bot] at this
      exact Subtype.ext this
    · exfalso
      have : v₀ ∈ Kr := by rw [h]; exact hv₀
      exact ht this.2
  -- surjective: the image is an invariant nonzero additive subgroup
  have hsurj : Function.Surjective φ₀ := by
    have hW : ∀ x, ∀ w ∈ φ₀.range, ψ t x w ∈ φ₀.range := by
      rintro x _ ⟨v, rfl⟩
      obtain ⟨g, hg⟩ := hc.ofCv x
      refine ⟨⟨θ g *ᵥ v, hinv g v v.2⟩, ?_⟩
      rw [hφ₀, hφ₀]
      show e (θ g *ᵥ (v : Fin a → ZMod p)) t = _
      rw [hc.act g x hg v]
    rcases hirr t φ₀.range hW with h | h
    · exfalso
      have : φ₀ ⟨v₀, hv₀⟩ ∈ φ₀.range := ⟨_, rfl⟩
      rw [h, AddSubgroup.mem_bot] at this
      exact ht this
    · intro w
      have : w ∈ φ₀.range := by rw [h]; exact AddSubgroup.mem_top _
      exact this
  refine ⟨t, AddEquiv.ofBijective φ₀ ⟨hinj, hsurj⟩, fun g x hx v hv => ?_⟩
  show e (θ g *ᵥ (v : Fin a → ZMod p)) t = ψ t x (e v t)
  rw [hc.act g x hx v]

end GroupIso.W4Bridge
