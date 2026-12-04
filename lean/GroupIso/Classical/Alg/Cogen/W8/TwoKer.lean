import GroupIso.Classical.Alg.Cogen.W7.KerMain

/-!
# The kernel presentation from a spanning family of maps

A helper for `W7Cogen.twoModel_core` (`family:representation-reduction`), namespace `GroupIso.W8Cogen`.

`family:representation-reduction`: "The ambient degree-one module is semisimple, so `ker π` is a direct sum of
the same simple types. For each such type `U`, solve intertwining equations for a basis of
`Hom_D(U, ker π)`, and successively choose maps whose images are not contained in the sum already
constructed." The algorithm `W7Cogen.kerAlg` does this; `W7Cogen.kerAlg_spec` proves it correct
when `ker π` is known to have some presentation. Here the hypothesis is the semisimplicity itself
in the form used by the greedy choice: `ker π` is spanned, modulo `den(I)`, by the images of the
maps `U → ker π` from the trivial, natural and dual types (`KerSpanned`). Then the computed list
satisfies the three kernel clauses of the specification (`kerAlg_clauses`).
-/

namespace GroupIso.W8Cogen

open GroupIso.Classical GroupIso.W7Cogen Matrix

variable (I : ReprRedInst) [Fact I.p.Prime] (o : ReprRedOut)
  (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p))

/-- **`ker π` is spanned by maps from the kernel types**: every vector of the numerator of `I` that
`π` sends into the denominator of `E` lies in the span of the denominator of `I` and of the images
of the maps `U_τ → ker π` (`W7Cogen.HomK`) from the trivial line and the natural modules of the
factors and their duals. -/
def KerSpanned : Prop :=
  ∀ y ∈ I.numOf o.modI, I.matMap o.modE.dim o.modI.dim o.pi y ∈ I.denOf o.modE →
    y ∈ Submodule.span (ZMod I.p) ((I.denOf o.modI : Set (Fin o.modI.dim → ZMod I.p)) ∪
      {v | ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) ∧
        ∃ X, HomK I o ρI τ X ∧ ∃ x, v = X *ᵥ x})

/-- **The kernel clauses for the computed presentation** (`family:representation-reduction`): if `ker π` is
spanned by maps from the kernel types, the list `kerAlg I o` satisfies the three kernel clauses of
the specification (summands are equivariant maps into `ker π`, they span `ker π` and form a direct
sum modulo `den(I)`). The proof is that of `W7Cogen.kerAlg_spec`, with `KerSpanned` in place of
a given presentation. -/
theorem kerAlg_clauses (hI : I.Valid) (h1 : I.PresRep o.modI ρI)
    (h4 : IsInv (matRepZ ρI) (I.denOf o.modI)) (hs : KerSpanned I o ρI) :
    (∀ e ∈ kerAlg I o, (∀ u, e.1 = some u → u.1 < I.t) ∧
      MapsAdd (I.kerRep e) ⊤ ⊥ (matRepZ ρI) (I.numOf o.modI) (I.denOf o.modI)
        (I.kerEmb o.modI.dim e) ∧
      ∀ x, I.matMap o.modE.dim o.modI.dim o.pi (I.kerEmb o.modI.dim e x) ∈ I.denOf o.modE) ∧
    (∀ y ∈ I.numOf o.modI, I.matMap o.modE.dim o.modI.dim o.pi y ∈ I.denOf o.modE →
      ∃ xs : ∀ e : Fin (kerAlg I o).length, Fin (I.kerDim (kerAlg I o)[e]) → ZMod I.p,
        y - ∑ e, I.kerEmb o.modI.dim (kerAlg I o)[e] (xs e) ∈ I.denOf o.modI) ∧
    (∀ xs : ∀ e : Fin (kerAlg I o).length, Fin (I.kerDim (kerAlg I o)[e]) → ZMod I.p,
      ∑ e, I.kerEmb o.modI.dim (kerAlg I o)[e] (xs e) ∈ I.denOf o.modI → ∀ e, xs e = 0) := by
  set L := kerItemsT I.p I.dims I.gens o.modI.dim o.modE.dim o.modI.act o.modI.A o.modI.B o.modE.B
    o.pi
  have hL := fun it (hit : it ∈ L) => (mem_kerItemsT I o it).1 hit
  have hinit : Inv I o ρI (([] : List (Option (ℕ × Bool) × ℕ × FMat)), o.modI.B) :=
    ⟨by simp, fun y => by rw [mem_rng_nil]; exact Iff.rfl, indep_nil I o⟩
  obtain ⟨⟨ha, hb, hc⟩, hP, hle⟩ := fold_inv I o hI ρI h1 h4 L hL _ hinit
  set S := (L.foldl (kerStep I.p o.modI.dim) ([], o.modI.B)).2
  have hker : kerAlg I o = (L.foldl (kerStep I.p o.modI.dim) ([], o.modI.B)).1 := rfl
  -- the image of every map from a kernel type lies in the final span
  have hhom : ∀ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) →
      ∀ X, HomK I o ρI τ X → ∀ x, X *ᵥ x ∈ spanVecs (decFp I.p) o.modI.dim S := by
    intro τ hτ X hX
    have hsol := (solTy_iff_homK I o hI ρI h1 h4 τ hτ X).2 hX
    have hspan := mem_span_solMats hsol
    refine Submodule.span_induction (p := fun X _ => ∀ x, X *ᵥ x ∈
      spanVecs (decFp I.p) o.modI.dim S) ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨Y, hY, rfl⟩ x
      exact hP (τ, I.udim τ, Y) ((mem_kerItemsT I o _).2 ⟨τ, hτ, Y, hY, rfl⟩) x
    · intro x; simp
    · intro X X' _ _ hX hX' x
      rw [Matrix.add_mulVec]
      exact Submodule.add_mem _ (hX x) (hX' x)
    · intro c X _ hX x
      rw [Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (hX x)
  refine ⟨fun e he => ?_, fun y hy hπ => ?_, hc⟩
  · rw [hker] at he
    exact (ha e he).1
  · have hyS : y ∈ spanVecs (decFp I.p) o.modI.dim S := by
      refine Submodule.span_le.2 ?_ (hs y hy hπ)
      rintro v (hv | ⟨τ, hτ, X, hX, x, rfl⟩)
      · exact hle hv
      · exact hhom τ hτ X hX x
    exact (hb y).1 hyS

/-- **Some kernel presentation exists** when `ker π` is spanned by maps from the kernel types
(`kerAlg_clauses`, with the list `kerAlg I o`). -/
theorem exists_ker_clauses (hI : I.Valid) (h1 : I.PresRep o.modI ρI)
    (h4 : IsInv (matRepZ ρI) (I.denOf o.modI)) (hs : KerSpanned I o ρI) :
    ∃ K : List (Option (ℕ × Bool) × ℕ × FMat),
    (∀ e ∈ K, (∀ u, e.1 = some u → u.1 < I.t) ∧
      MapsAdd (I.kerRep e) ⊤ ⊥ (matRepZ ρI) (I.numOf o.modI) (I.denOf o.modI)
        (I.kerEmb o.modI.dim e) ∧
      ∀ x, I.matMap o.modE.dim o.modI.dim o.pi (I.kerEmb o.modI.dim e x) ∈ I.denOf o.modE) ∧
    (∀ y ∈ I.numOf o.modI, I.matMap o.modE.dim o.modI.dim o.pi y ∈ I.denOf o.modE →
      ∃ xs : ∀ e : Fin K.length, Fin (I.kerDim K[e]) → ZMod I.p,
        y - ∑ e, I.kerEmb o.modI.dim K[e] (xs e) ∈ I.denOf o.modI) ∧
    (∀ xs : ∀ e : Fin K.length, Fin (I.kerDim K[e]) → ZMod I.p,
      ∑ e, I.kerEmb o.modI.dim K[e] (xs e) ∈ I.denOf o.modI → ∀ e, xs e = 0) :=
  ⟨kerAlg I o, kerAlg_clauses I o ρI hI h1 h4 hs⟩

end GroupIso.W8Cogen
