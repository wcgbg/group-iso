import GroupIso.Classical.Pairing.InsertionSupport
import GroupIso.Classical.Pairing.CubicB
import GroupIso.Classical.F1ClCoh.DetSum
import GroupIso.Classical.P6bDerTr.Subquot

/-!
# `tensor:insertion-support` componentwise, with fixed multiplicities

`tensor:insertion-support`: "These assertions apply componentwise with fixed multiplicities." For a finite
direct sum `T = ⊕_l T_l` of cubic products `T_l = T_{l,1} ⊗ T_{l,2} ⊗ T_{l,3}` of slot modules
(repetitions allowed, so the multiplicities are fixed), with `J(T) = ⊕_l J(T_l)`:

* clause (i) holds componentwise by definition (each `𝒥_{T_l}` is injective);
* clause (ii), containment: a `D`-submodule `P ≤ T` all of whose composition factors occur in
  degree at most two lies in `J(T)` (each projection of `P` is such a submodule of `T_l`);
* clause (ii), socle: no simple submodule of `T/J(T)` occurs in degree at most two (it is
  isomorphic to a simple submodule of some `T_l/J(T_l)`).

`tensor_insertion_support_sum`. Helpers: `projSubquot` (a simple subquotient of `T_l` below the
projection of `P` is isomorphic to one of `T` below `P`) and `simpleSubquot_proj` (a simple
subquotient `S/J(T)` of `T` is isomorphic to a simple subquotient `S_l/J(T_l)` of a component).

Not a numbered environment of its own.
-/

namespace GroupIso.F4Alg8

open GroupIso.Classical GroupIso.F1ClCoh

section Generic

variable {K G : Type} [Field K] [Group G] {ι : Type} {V : ι → Type}
  [∀ l, AddCommGroup (V l)] [∀ l, Module K (V l)] (ρ : ∀ l, Representation K G (V l))

/-- **Pulling a subquotient of a component back below `P`**: for an invariant `P ≤ ⊕_l V_l` and a
simple subquotient `N/Q` of `V_l` with `N ≤ π_l(P)`, the subquotient
`(P ∩ π_l⁻¹ N)/(P ∩ π_l⁻¹ Q)` of `⊕_l V_l` lies below `P`, is simple, and is isomorphic to `N/Q`. -/
theorem projSubquot (P : Submodule K (∀ l, V l)) (hP : ∀ g, ∀ x ∈ P, sumRep ρ g x ∈ P) (l : ι)
    {N Q : Submodule K (V l)} (hNQ : IsSimpleSubquot (ρ l) N Q)
    (hN : N ≤ P.map (LinearMap.proj l)) :
    IsSimpleSubquot (sumRep ρ) (P ⊓ N.comap (LinearMap.proj l)) (P ⊓ Q.comap (LinearMap.proj l)) ∧
      SubquotIso (ρ l) N Q (sumRep ρ) (P ⊓ N.comap (LinearMap.proj l))
        (P ⊓ Q.comap (LinearMap.proj l)) := by
  have hQN : Q ≤ N := hNQ.le.le
  have hinvN : ∀ g, ∀ x ∈ P ⊓ N.comap (LinearMap.proj l),
      sumRep ρ g x ∈ P ⊓ N.comap (LinearMap.proj l) := fun g x hx =>
    ⟨hP g x hx.1, by simpa using hNQ.invN g _ hx.2⟩
  have hinvQ : ∀ g, ∀ x ∈ P ⊓ Q.comap (LinearMap.proj l),
      sumRep ρ g x ∈ P ⊓ Q.comap (LinearMap.proj l) := fun g x hx =>
    ⟨hP g x hx.1, by simpa using hNQ.invP g _ hx.2⟩
  have hiso : SubquotIso (sumRep ρ) (P ⊓ N.comap (LinearMap.proj l))
      (P ⊓ Q.comap (LinearMap.proj l)) (ρ l) N Q := by
    refine ⟨LinearMap.proj l, fun x hx => hx.2, fun x hx => ⟨fun h => ⟨hx.1, h⟩, fun h => h.2⟩,
      fun y hy => ?_, fun g x _ => by simp⟩
    obtain ⟨x, hxP, rfl⟩ := hN hy
    exact ⟨x, ⟨hxP, hy⟩, by simp⟩
  have hiso' := subquotIso_symm hinvN hNQ.invN hNQ.invP hiso
  refine ⟨P6bDerTr.isSimpleSubquot_of_iso hNQ hinvN hinvQ
    (inf_le_inf_left _ (Submodule.comap_mono hQN)) hiso', hiso'⟩

/-- **A simple subquotient over the direct sum of invariant submodules comes from a component**:
if `S/⊕_l J_l` is simple for `⊕_l V_l`, then for some `l` the projection gives
`S/⊕_l J_l ≅ (π_l(S) + J_l)/J_l`, a simple subquotient of `V_l`. -/
theorem simpleSubquot_proj [Fintype ι] (J : ∀ l, Submodule K (V l))
    (hJ : ∀ l g, ∀ x ∈ J l, ρ l g x ∈ J l) {S : Submodule K (∀ l, V l)}
    (hS : IsSimpleSubquot (sumRep ρ) S (Submodule.pi Set.univ J)) :
    ∃ l, IsSimpleSubquot (ρ l) (S.map (LinearMap.proj l) ⊔ J l) (J l) ∧
      SubquotIso (ρ l) (S.map (LinearMap.proj l) ⊔ J l) (J l) (sumRep ρ) S
        (Submodule.pi Set.univ J) := by
  obtain ⟨x₀, hx₀S, hx₀J⟩ := IsConcreteLE.exists_of_lt hS.le
  obtain ⟨l, hl⟩ : ∃ l, x₀ l ∉ J l := by
    by_contra h
    push Not at h
    exact hx₀J fun l _ => h l
  refine ⟨l, ?_⟩
  have hSl : ∀ g, ∀ x ∈ S.map (LinearMap.proj l) ⊔ J l,
      ρ l g x ∈ S.map (LinearMap.proj l) ⊔ J l := by
    intro g x hx
    obtain ⟨a, ⟨s, hs, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    refine Submodule.add_mem_sup ⟨sumRep ρ g s, hS.invN g s hs, ?_⟩ (hJ l g b hb)
    simp
  -- the kernel of `S → V_l / J_l` is `⊕ J`
  have hker : ∀ x ∈ S, x l ∈ J l → x ∈ Submodule.pi Set.univ J := by
    intro x hxS hxl
    let X : Submodule K (∀ l, V l) := S ⊓ (J l).comap (LinearMap.proj l)
    have hXinv : ∀ g, ∀ y ∈ X, sumRep ρ g y ∈ X := fun g y hy =>
      ⟨hS.invN g y hy.1, by simpa using hJ l g _ hy.2⟩
    have hJX : Submodule.pi Set.univ J ≤ X := fun y hy =>
      ⟨hS.le.le hy, by simpa using hy l (Set.mem_univ l)⟩
    rcases hS.simple X hJX inf_le_left hXinv with h | h
    · rw [← h]
      exact ⟨hxS, hxl⟩
    · exact absurd (by rw [← h] at hx₀S; exact hx₀S.2) hl
  have hiso : SubquotIso (sumRep ρ) S (Submodule.pi Set.univ J) (ρ l)
      (S.map (LinearMap.proj l) ⊔ J l) (J l) := by
    refine ⟨LinearMap.proj l, fun x hx => Submodule.mem_sup_left ⟨x, hx, rfl⟩,
      fun x hx => ⟨hker x hx, fun h => h l (Set.mem_univ l)⟩, fun y hy => ?_,
      fun g x _ => by simp⟩
    obtain ⟨a, ⟨s, hs, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨s, hs, ?_⟩
    show s l - (s l + b) ∈ J l
    rw [show s l - (s l + b) = -b by abel]
    exact (J l).neg_mem hb
  have hJinv : ∀ g, ∀ x ∈ Submodule.pi Set.univ J, sumRep ρ g x ∈ Submodule.pi Set.univ J :=
    fun g x hx l' _ => by simpa using hJ l' g _ (hx l' (Set.mem_univ l'))
  refine ⟨P6bDerTr.isSimpleSubquot_of_iso hS hSl (hJ l) le_sup_right hiso,
    subquotIso_symm hS.invN hSl (hJ l) hiso⟩

end Generic

end GroupIso.F4Alg8

namespace GroupIso.Classical

open GroupIso.F4Alg8 GroupIso.F1ClCoh

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {t : ℕ}
  {ns : Fin t → ℕ} {Fm : ∀ i, ClForm K (ns i)}

/-- **`tensor:insertion-support`, componentwise with fixed multiplicities** (`tensor:insertion-support`).
Let `D = KProd K ns Fm` be in the stable range and let `T = ⊕_{l < m} T_l` with
`T_l = T_{l,1} ⊗ T_{l,2} ⊗ T_{l,3}` cubic products of slot modules (the triples `S l` may repeat,
which fixes the multiplicities), and `J(T) = ⊕_l J(T_l)`. Then

* (i) every pairing map `𝒥_{T_l}` is injective;
* (ii) if every simple subquotient below a `D`-submodule `P ≤ T` occurs in degree at most two, then
  `P ≤ J(T)`; and no simple submodule of `T/J(T)` occurs in degree at most two. -/
theorem tensor_insertion_support_sum (hF : KProd.InRange Fm 64 32) {m : ℕ}
    (S : Fin m → Slot t × Slot t × Slot t) :
    let ρT := sumRep fun l => cubeRep (sRep (Fm := Fm) p (S l).1) (sRep (Fm := Fm) p (S l).2.1)
      (sRep (Fm := Fm) p (S l).2.2)
    let J := Submodule.pi Set.univ fun l => pairingSub (sRep (Fm := Fm) p (S l).1)
      (sRep (Fm := Fm) p (S l).2.1) (sRep (Fm := Fm) p (S l).2.2)
    (∀ l, Function.Injective (pairingMap (sRep (Fm := Fm) p (S l).1)
      (sRep (Fm := Fm) p (S l).2.1) (sRep (Fm := Fm) p (S l).2.2))) ∧
    (∀ P : Submodule K _, (∀ g, ∀ x ∈ P, ρT g x ∈ P) →
      (∀ N Q, N ≤ P → IsSimpleSubquot ρT N Q → OccursDeg2 (p := p) ρT N Q) → P ≤ J) ∧
    (∀ S' : Submodule K _, IsSimpleSubquot ρT S' J → ¬OccursDeg2 (p := p) ρT S' J) := by
  intro ρT J
  let ρ := fun l => cubeRep (sRep (Fm := Fm) p (S l).1) (sRep (Fm := Fm) p (S l).2.1)
    (sRep (Fm := Fm) p (S l).2.2)
  have hcomp := fun l => tensor_insertion_support (p := p) hF (S l).1 (S l).2.1 (S l).2.2
  have hJinv : ∀ l g, ∀ x ∈ pairingSub (sRep (Fm := Fm) p (S l).1) (sRep (Fm := Fm) p (S l).2.1)
      (sRep (Fm := Fm) p (S l).2.2), ρ l g x ∈ pairingSub (sRep (Fm := Fm) p (S l).1)
        (sRep (Fm := Fm) p (S l).2.1) (sRep (Fm := Fm) p (S l).2.2) :=
    fun l g x hx => pairingSub_invariant _ _ _ g hx
  refine ⟨fun l => (hcomp l).1, fun P hP hocc => ?_, fun S' hS' hocc => ?_⟩
  · -- containment, componentwise
    intro x hx l _
    have hPl : ∀ g, ∀ y ∈ P.map (LinearMap.proj l), ρ l g y ∈ P.map (LinearMap.proj l) := by
      rintro g _ ⟨z, hz, rfl⟩
      exact ⟨ρT g z, hP g z hz, by simp [ρT, ρ]⟩
    have hle := (hcomp l).2.1 (P.map (LinearMap.proj l)) hPl fun N Q hN hNQ => by
      obtain ⟨hs, hiso⟩ := projSubquot ρ P hP l hNQ hN
      obtain ⟨s₁, s₂, N', P', hsimp, hiso'⟩ := hocc _ _ inf_le_left hs
      exact ⟨s₁, s₂, N', P', hsimp, subquotIso_trans hs.le.le hiso hiso'⟩
    exact hle ⟨x, hx, rfl⟩
  · -- the socle
    obtain ⟨l, hs, hiso⟩ := simpleSubquot_proj ρ _ hJinv hS'
    obtain ⟨s₁, s₂, N', P', hsimp, hiso'⟩ := hocc
    exact (hcomp l).2.2 _ hs ⟨s₁, s₂, N', P', hsimp, subquotIso_trans hS'.le.le hiso hiso'⟩

end GroupIso.Classical
