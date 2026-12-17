import GroupIso.Classical.W4OddR.Emb.Good

/-!
# From vector-by-vector detection to an embedding in one target model

Helpers for `chain_injectives_embedding` (`family:chain-injectives`, `family:matrix-enveloping-algebras-injective-quotients`),
namespace `GroupIso.Classical.W4OddR`.

* `embeds_of_local`: if every `x ∈ N \ P` is detected by an equivariant (modulo `C_x`) additive
  map `f_x : B → B_x` into an odd-characteristic target model `B_x/C_x` with `f_x(P) ≤ C_x`, then
  `N/P` embeds in the direct sum `⊕_x B_x / ⊕_x C_x`, again a target model (`family:odd-target-models`;
  relations in `C` may involve different summands). This is the step "`family:cogenerator` embeds
  `N/P` in a sum of copies" of `family:chain-injectives`, with one copy per vector.
* `exists_monolithic`: for `x ∈ N \ P`, a maximal invariant `P' ≥ P` in `N` avoiding `x`; every
  invariant subgroup of `N` strictly above `P'` contains `x`, so `N/P'` has an essential simple
  socle containing `x`.

All proved, without cited axioms.
-/

namespace GroupIso.Classical.W4OddR

open Matrix

section Mono

variable {D W : Type*} [Group D] [AddCommGroup W]

/-- **A maximal invariant subgroup avoiding a vector.** -/
theorem exists_monolithic [Finite W] (ρ : Representation ℤ D W) {N P : AddSubgroup W}
    (hP : IsInv ρ P) (hPN : P ≤ N) {x : W} (hxP : x ∉ P) :
    ∃ P' : AddSubgroup W, IsInv ρ P' ∧ P ≤ P' ∧ P' ≤ N ∧ x ∉ P' ∧
      ∀ X : AddSubgroup W, IsInv ρ X → P' ≤ X → X ≤ N → X ≠ P' → x ∈ X := by
  obtain ⟨P', ⟨hP'inv, hPP', hP'N, hxP'⟩, hmax⟩ := Set.Finite.exists_maximal
    (s := {X : AddSubgroup W | IsInv ρ X ∧ P ≤ X ∧ X ≤ N ∧ x ∉ X}) (Set.toFinite _)
    ⟨P, hP, le_rfl, hPN, hxP⟩
  refine ⟨P', hP'inv, hPP', hP'N, hxP', fun X hX hP'X hXN hne => ?_⟩
  by_contra hxX
  exact hne (le_antisymm (hmax ⟨hX, hPP'.trans hP'X, hXN, hxX⟩ hP'X) hP'X)

end Mono

section Local

variable {p t : ℕ} [Fact p.Prime] {Fs : Fin t → ClFactor p}

/-- `x` is detected by an equivariant map (modulo `C`) into a target model, vanishing on `P`
modulo `C`. -/
def LocalEmb (Hs : HomSum Fs) (N P : AddSubgroup Hs.B) (x : Hs.B) : Prop :=
  ∃ (Mo : OddTargetModel Fs) (f : Hs.B →+ Mo.B), (∀ y ∈ P, f y ∈ Mo.C) ∧
    (∀ g, ∀ y ∈ N, f (Hs.rep g y) - Mo.rep g (f y) ∈ Mo.C) ∧ f x ∉ Mo.C

/-- **Direct sums of target models.** If every vector of `N \ P` is detected (`LocalEmb`), then
`N/P` embeds in one odd-characteristic target model. -/
theorem embeds_of_local (Hs : HomSum Fs) {N P : AddSubgroup Hs.B}
    (h : ∀ x ∈ N, x ∉ P → LocalEmb Hs N P x) :
    ∃ Mo : OddTargetModel Fs, EmbedsAdd Hs.rep N P Mo.rep ⊤ Mo.C := by
  classical
  let T := {x : Hs.B // x ∈ N ∧ x ∉ P}
  choose Mo f hfP hfeq hfx using fun x : T => h x.1 x.2.1 x.2.2
  let σ := Σ x : T, Fin (Mo x).s
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let Hs' : HomSum Fs :=
    { s := Fintype.card σ
      L := fun j => (Mo (e j).1).L (e j).2
      field := fun j => inferInstance
      fintype := fun j => inferInstance
      charP := fun j => inferInstance
      a := fun j => (Mo (e j).1).a (e j).2
      b := fun j => (Mo (e j).1).b (e j).2
      ρX := fun j => (Mo (e j).1).ρX (e j).2
      ρY := fun j => (Mo (e j).1).ρY (e j).2
      basicX := fun j => (Mo (e j).1).basicX (e j).2
      basicY := fun j => (Mo (e j).1).basicY (e j).2 }
  let Φ : (∀ x : T, (Mo x).B) →+ Hs'.B :=
    { toFun := fun z j => z (e j).1 (e j).2
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hΦinj : ∀ z, Φ z = 0 → z = 0 := by
    intro z hz
    have h0 : ∀ τ : σ, z τ.1 τ.2 = 0 := fun τ => by
      have : z (e (e.symm τ)).1 (e (e.symm τ)).2 = 0 := congrFun hz (e.symm τ)
      rwa [show e (e.symm τ) = τ from e.apply_symm_apply τ] at this
    funext x k
    exact h0 ⟨x, k⟩
  have hΦrep : ∀ g z, Hs'.rep g (Φ z) = Φ (fun x => (Mo x).rep g (z x)) := fun _ _ => rfl
  let C : AddSubgroup Hs'.B := (AddSubgroup.pi Set.univ fun x => (Mo x).C).map Φ
  have hC : C ≤ Hs'.sigma := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ∀ x, z x ∈ (Mo x).toHomSum.sigma := fun x => (Mo x).C_le (hz x trivial)
    refine AddSubgroup.mem_inf.2 ⟨fun j _ => ?_, fun g => ?_⟩
    · exact (AddSubgroup.mem_inf.1 (hz' (e j).1)).1 (e j).2 trivial
    · rw [hΦrep]
      congr 1
      funext x
      exact (AddSubgroup.mem_inf.1 (hz' x)).2 g
  let F : Hs.B →+ Hs'.B := Φ.comp (AddMonoidHom.pi fun x => f x)
  have hF : ∀ y, F y = Φ (fun x => f x y) := fun _ => rfl
  have hmemC : ∀ y, (∀ x, f x y ∈ (Mo x).C) → F y ∈ C := fun y hy =>
    ⟨fun x => f x y, fun x _ => hy x, rfl⟩
  refine ⟨⟨Hs', C, hC⟩, F, fun _ _ => AddSubgroup.mem_top _, fun y hy hFy => ?_,
    fun y hy => hmemC y fun x => hfP x y hy, fun g y hy => ?_⟩
  · by_contra hyP
    obtain ⟨z, hz, hzF⟩ := hFy
    have hz' : z = fun x => f x y := by
      have := hΦinj (z - fun x => f x y) (by rw [map_sub, hzF, hF, sub_self])
      exact sub_eq_zero.1 this
    have := hz ⟨y, hy, hyP⟩ trivial
    rw [hz'] at this
    exact hfx ⟨y, hy, hyP⟩ this
  · change Φ (fun x => f x (Hs.rep g y)) - Hs'.rep g (Φ fun x => f x y) ∈ C
    rw [hΦrep, ← map_sub]
    exact ⟨_, fun x _ => hfeq x g y hy, rfl⟩

end Local

end GroupIso.Classical.W4OddR
