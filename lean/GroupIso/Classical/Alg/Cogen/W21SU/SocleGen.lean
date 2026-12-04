import GroupIso.Classical.Alg.Cogen.W21SU.Std
import GroupIso.Classical.Alg.Cogen.W21SU.Sub
import GroupIso.Classical.Alg.Cogen.W20SU.Descent

/-!
# Embedding simple subquotients along a filtration

A helper for `W21CogenSU.su_std_socle` (`family:combined-characteristic-two-action`, `family:binary-images`: "every simple
subquotient [...] occurs in the socle of an injective model"), namespace `GroupIso.W21CogenSU`.

Let `R` be a representation of `G` on an abelian group `W`, and `ρ : G → GL_n(K)`. Call an
invariant pair `N ≤ M` *good* (`GoodFac`) if every simple subquotient `X₁/X₀` without type images
(`StdNoType`) that lies over `M/N` (`X₁ ≤ X₀ + M` and `X₁ ∩ (X₀ + N) = X₀`) embeds into `W/W^G`.
This is the Jordan–Hölder argument of the paper, one filtration step at a time:

* `goodFac_trans`: goodness composes along a filtration `L ≤ N ≤ M` (a simple subquotient lying
  over `M/L` lies over `M/N` or over `N/L`), and `goodFac_self`, `goodFac_top_bot`: the trivial
  step and the conclusion for the whole module;
* `goodFac_triv`: a trivial factor `M/N` is good (a simple subquotient lying over it is trivial,
  hence of type);
* `goodFac_embed`: a `K`-simple factor `M/N` that embeds into a subquotient `Z/Q` of `W` with
  `Q ⊆ W^G` is good (`W20CogenSU.exists_ofSimple`: a prime-field simple subquotient lying over a
  `K`-simple factor embeds into it);
* `goodFac_nat`: a `K`-simple factor that is an image of the natural module is good (a simple
  subquotient lying over it is an image of the natural module, `W20CogenSU.exists_toSimple`, hence
  of type).

All proved; no citation.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical Matrix

section Gen

variable {G W W' W'' : Type*} [Group G] [AddCommGroup W] [AddCommGroup W'] [AddCommGroup W'']

/-- **Embeddings of subquotients compose.** -/
theorem embedsAdd_trans {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'}
    {ρ'' : Representation ℤ G W''} {N P : AddSubgroup W} {N' P' : AddSubgroup W'}
    {N'' P'' : AddSubgroup W''} (h₁ : EmbedsAdd ρ N P ρ' N' P')
    (h₂ : EmbedsAdd ρ' N' P' ρ'' N'' P'') : EmbedsAdd ρ N P ρ'' N'' P'' := by
  obtain ⟨f, hfN, hfinj, hfP, hfeq⟩ := h₁
  obtain ⟨h, hhN, hhinj, hhP, hheq⟩ := h₂
  refine ⟨h.comp f, fun x hx => hhN _ (hfN x hx), fun x hx hx' => hfinj x hx
    (hhinj _ (hfN x hx) hx'), fun x hx => hhP _ (hfP x hx), fun g x hx => ?_⟩
  have e : h (f (ρ g x)) - ρ'' g (h (f x)) =
      h (f (ρ g x) - ρ' g (f x)) + (h (ρ' g (f x)) - ρ'' g (h (f x))) := by
    rw [map_sub]; abel
  simp only [AddMonoidHom.coe_comp, Function.comp_apply]
  rw [e]
  exact P''.add_mem (hhP _ (hfeq g x hx)) (hheq g _ (hfN x hx))

/-- The identity embeds `N/P` into `W/P`. -/
theorem embedsAdd_self (ρ : Representation ℤ G W) (N P : AddSubgroup W) :
    EmbedsAdd ρ N P ρ ⊤ P :=
  ⟨AddMonoidHom.id W, fun _ _ => AddSubgroup.mem_top _, fun _ _ h => h, fun _ h => h,
    fun g x _ => by simp⟩

/-- **An embedding into a subquotient with fixed denominator gives an embedding into `W/W^G`**,
for a simple subquotient without fixed vectors. -/
theorem embedsAdd_top_of (R : Representation ℤ G W) {X₁ X₀ Z Q : AddSubgroup W}
    (hs : IsSimpleAdd R X₁ X₀) (h1 : ∀ v ∈ X₁, (∀ g, R g v - v ∈ X₀) → v ∈ X₀)
    (hemb : EmbedsAdd R X₁ X₀ R Z Q) (hQ : Q ≤ fixedSub R) :
    EmbedsAdd R X₁ X₀ R ⊤ (fixedSub R) := by
  obtain ⟨f, -, hfinj, hfP, hfeq⟩ := hemb
  refine ⟨f, fun _ _ => AddSubgroup.mem_top _, fun x hx hfx => ?_, fun x hx => hQ (hfP x hx),
    fun g x hx => hQ (hfeq g x hx)⟩
  let Y : AddSubgroup W := X₁ ⊓ (fixedSub R).comap f
  have hY : IsInv R Y := by
    intro g y hy
    refine ⟨hs.invN g y hy.1, ?_⟩
    change f (R g y) ∈ fixedSub R
    have e : f (R g y) = (f (R g y) - R g (f y)) + R g (f y) := by abel
    rw [e]
    refine (fixedSub R).add_mem (hQ (hfeq g y hy.1)) ?_
    have hfy : f y ∈ fixedSub R := hy.2
    rw [hfy g]
    exact hfy
  have hXY : X₀ ≤ Y := fun y hy => ⟨hs.lt.le hy, hQ (hfP y hy)⟩
  rcases hs.simple Y hXY inf_le_left hY with h | h
  · have : x ∈ Y := ⟨hx, hfx⟩
    rwa [h] at this
  · exfalso
    obtain ⟨v, hv1, hv0⟩ := IsConcreteLE.exists_of_lt hs.lt
    refine hv0 (h1 v hv1 fun g => ?_)
    have hvY : v ∈ Y := by rw [h]; exact hv1
    have hfv : f v ∈ fixedSub R := hvY.2
    refine hfinj _ (X₁.sub_mem (hs.invN g v hv1) hv1) ?_
    have e : f (R g v - v) = f (R g v) - R g (f v) := by rw [map_sub, hfv g]
    rw [e]
    exact hfeq g v hv1

variable {K : Type*} [Field K] {n : ℕ}

/-- **A good filtration step**: every simple subquotient without type images lying over `M/N`
embeds into `W/W^G`. -/
def GoodFac (ρ : G →* GL (Fin n) K) (R : Representation ℤ G W) (M N : AddSubgroup W) : Prop :=
  ∀ X₁ X₀ : AddSubgroup W, IsSimpleAdd R X₁ X₀ → StdNoType ρ R X₁ X₀ → X₁ ≤ X₀ ⊔ M →
    X₁ ⊓ (X₀ ⊔ N) = X₀ → EmbedsAdd R X₁ X₀ R ⊤ (fixedSub R)

variable (ρ : G →* GL (Fin n) K) {R : Representation ℤ G W}

/-- **Good steps compose along a filtration.** -/
theorem goodFac_trans {M N L : AddSubgroup W} (hN : IsInv R N) (h₁ : GoodFac ρ R M N)
    (h₂ : GoodFac ρ R N L) : GoodFac ρ R M L := by
  intro X₁ X₀ hs hT hM hL
  have hY : IsInv R (X₁ ⊓ (X₀ ⊔ N)) := isInv_inf hs.invN (isInv_sup hs.invP hN)
  rcases hs.simple _ (le_inf hs.lt.le le_sup_left) inf_le_left hY with h | h
  · exact h₁ X₁ X₀ hs hT hM h
  · exact h₂ X₁ X₀ hs hT (h ▸ inf_le_right) hL

theorem goodFac_self (M : AddSubgroup W) : GoodFac ρ R M M := by
  intro X₁ X₀ hs _ hM hL
  exfalso
  rw [inf_eq_left.2 hM] at hL
  exact hs.lt.ne hL.symm

/-- **The whole module is good**: every simple subquotient without type images embeds. -/
theorem goodFac_top_bot (h : GoodFac ρ R ⊤ ⊥) :
    ∀ X₁ X₀ : AddSubgroup W, IsSimpleAdd R X₁ X₀ → StdNoType ρ R X₁ X₀ →
      EmbedsAdd R X₁ X₀ R ⊤ (fixedSub R) :=
  fun X₁ X₀ hs hT => h X₁ X₀ hs hT (by rw [sup_top_eq]; exact le_top)
    (by rw [sup_bot_eq, inf_eq_right.2 hs.lt.le])

/-- **A trivial factor is good**: a simple subquotient lying over it is trivial. -/
theorem goodFac_triv {M N : AddSubgroup W} (htriv : ∀ c ∈ M, ∀ g, R g c - c ∈ N) :
    GoodFac ρ R M N := by
  intro X₁ X₀ hs hT hM hL
  exfalso
  obtain ⟨x, hx1, hx0⟩ := IsConcreteLE.exists_of_lt hs.lt
  refine hx0 (hT.1 x hx1 fun g => ?_)
  obtain ⟨a, ha, c, hc, rfl⟩ := AddSubgroup.mem_sup.1 (hM hx1)
  have hc1 : c ∈ X₁ := by
    have := X₁.sub_mem hx1 (hs.lt.le ha)
    simpa using this
  have h2 : R g c - c ∈ X₁ ⊓ (X₀ ⊔ N) :=
    ⟨X₁.sub_mem (hs.invN g c hc1) hc1, AddSubgroup.mem_sup_right (htriv c hc g)⟩
  rw [hL] at h2
  have := X₀.add_mem (X₀.sub_mem (hs.invP g a ha) ha) h2
  rw [map_add]
  convert this using 1
  abel

variable [Module K W] [Finite W]

/-- **A `K`-simple factor embedding into a subquotient with fixed denominator is good.** -/
theorem goodFac_embed (p : ℕ) [Fact p.Prime] [CharP K p] (ρK : Representation K G W)
    (hR : toIntRep ρK = R) {M N : Submodule K W} (hs : IsSimpleSubquot ρK M N)
    {Z Q : AddSubgroup W} (hemb : EmbedsAdd R M.toAddSubgroup N.toAddSubgroup R Z Q)
    (hQ : Q ≤ fixedSub R) : GoodFac ρ R M.toAddSubgroup N.toAddSubgroup := by
  subst hR
  intro X₁ X₀ hsX hT hM hL
  obtain ⟨κ, h1, h2, h3, h4⟩ := W20CogenSU.exists_ofSimple p ρK hsX hs hM hL
  have hκ : EmbedsAdd (toIntRep ρK) X₁ X₀ (toIntRep ρK) M.toAddSubgroup N.toAddSubgroup :=
    ⟨κ, h1, h4, h2, h3⟩
  exact embedsAdd_top_of _ hsX hT.1 (embedsAdd_trans hκ hemb) hQ

/-- **A `K`-simple factor that is an image of the natural module is good**: a simple subquotient
lying over it is an image of the natural module, which `StdNoType` excludes. -/
theorem goodFac_nat (p : ℕ) [Fact p.Prime] [CharP K p] (ρK : Representation K G W)
    (hR : toIntRep ρK = R) {M N : Submodule K W} (hs : IsSimpleSubquot ρK M N)
    (ψ : (Fin n → K) →+ W) (hψM : ∀ v, ψ v ∈ M)
    (hψeq : ∀ g v, ψ ((ρ g : Matrix (Fin n) (Fin n) K) *ᵥ v) - ρK g (ψ v) ∈ N)
    (hψs : ∀ c ∈ M, ∃ v, ψ v - c ∈ N) : GoodFac ρ R M.toAddSubgroup N.toAddSubgroup := by
  subst hR
  intro X₁ X₀ hsX hT hM hL
  exfalso
  obtain ⟨π, hπM, hπN, hπeq, x, hxM, hx⟩ := W20CogenSU.exists_toSimple p ρK hsX hs hM hL
  have hT2 := hT.2 (π.comp ψ) (fun v => hπM _ (hψM v)) (fun g v => by
    have e : π (ψ ((ρ g : Matrix (Fin n) (Fin n) K) *ᵥ v)) - toIntRep ρK g (π (ψ v)) =
        π (ψ ((ρ g : Matrix (Fin n) (Fin n) K) *ᵥ v) - ρK g (ψ v)) +
          (π (ρK g (ψ v)) - ρK g (π (ψ v))) := by
      rw [map_sub, toIntRep_apply]; abel
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [e]
    exact X₀.add_mem (hπN _ (hψeq g v)) (hπeq g _ (hψM v)))
  obtain ⟨v, hv⟩ := hψs x hxM
  apply hx
  have e : π x = π (ψ v) - π (ψ v - x) := by rw [map_sub]; abel
  rw [e]
  exact X₀.sub_mem (hT2 v) (hπN _ hv)

end Gen

end GroupIso.W21CogenSU
