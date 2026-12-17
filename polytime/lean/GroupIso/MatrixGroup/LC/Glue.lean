import GroupIso.MatrixGroup.LC.Defs

/-!
# `thm:large-component`: the selected product from generators

`thm:large-component` (item 3) and `thm:large-component` (item 4: "For every block `W_i` on which `D` acts
nontrivially"), proof `thm:large-component`. Facts about the selected product used by the proof of
`thm_large_component`, all proved:

* `liftGroup_flatMap`, `liftsOK_flatMap`: the concatenated generators of a list of factors
  generate the product of the factors (modulo `O_p(H)`), and are lifts in `H`.
* `selectedD_eq_filter`: if a Boolean test decides `IsSelected` on the factors, the generators of
  the factors passing the test generate `D = D(C)` (`thm:large-component`).
* `selectedD_le_blockKer_iff`: `D` acts trivially on the block `W_s` exactly when `s` lies in the
  support of no selected factor (item 2: `supp(Q_I) = I`).
-/

namespace GroupIso.MatrixGroup.LC

variable {p d : ℕ} (H : Subgroup (GLin (ZMod p) (Vec p d))) (o : FlagOut)

theorem matGroup_le_of_subset {gs hs : List FMat} (h : ∀ M ∈ gs, M ∈ hs) :
    matGroup p d gs ≤ matGroup p d hs :=
  Subgroup.closure_mono fun _ ⟨M, hM, e⟩ => ⟨M, h M hM, e⟩

/-- The concatenated generators of a list of factors generate, modulo `O_p(H)`, the product of
the factors. -/
theorem liftGroup_flatMap (L : List FactorOut) :
    liftGroup H (L.flatMap (·.2.1)) = opc H ⊔ ⨆ f ∈ L, factorQ H f := by
  unfold liftGroup
  apply le_antisymm
  · refine sup_le ?_ le_sup_left
    unfold matGroup
    refine (Subgroup.closure_le _).2 ?_
    rintro g ⟨M, hM, e⟩
    obtain ⟨f, hf, hMf⟩ := List.mem_flatMap.1 hM
    have h1 : g ∈ factorQ H f := by
      unfold factorQ liftGroup
      exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨M, hMf, e⟩)
    have h2 : factorQ H f ≤ ⨆ f ∈ L, factorQ H f := le_iSup₂_of_le f hf le_rfl
    exact Subgroup.mem_sup_right (h2 h1)
  · refine sup_le le_sup_right (iSup₂_le fun f hf => ?_)
    unfold factorQ liftGroup
    refine sup_le ?_ le_sup_right
    have hsub : ∀ M ∈ f.2.1, M ∈ L.flatMap (·.2.1) := fun M hM => List.mem_flatMap.2 ⟨f, hf, hM⟩
    exact le_sup_of_le_left (matGroup_le_of_subset (p := p) (d := d) hsub)

/-- Generators collected from factors with lifts in `H` are lifts in `H`. -/
theorem liftsOK_flatMap (L : List FactorOut) (h : ∀ f ∈ L, LiftsOK p d H f.2.1) :
    LiftsOK p d H (L.flatMap (·.2.1)) := by
  intro M hM
  obtain ⟨f, hf, hMf⟩ := List.mem_flatMap.1 hM
  exact h f hf M hMf

/-- **The generators of `D`** (`thm:large-component`). If a Boolean test decides `IsSelected` on the
listed factors, the generators of the factors passing it generate `D = D(C)` modulo `O_p(H)`. -/
theorem selectedD_eq_filter (C_star : ℕ) (loc : List LocalOut) (fac : List FactorOut)
    (sel : FactorOut → Bool) (hsel : ∀ f ∈ fac, sel f = true ↔ IsSelected H o C_star loc f) :
    liftGroup H ((fac.filter sel).flatMap (·.2.1)) = selectedD H o C_star loc fac := by
  rw [liftGroup_flatMap, selectedD]
  congr 1
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    obtain ⟨hfac, hs⟩ := List.mem_filter.1 hf
    exact le_iSup₂_of_le f hfac (le_iSup_of_le ((hsel f hfac).1 hs) le_rfl)
  · refine iSup₂_le fun f hf => iSup_le fun hs => ?_
    exact le_iSup₂_of_le f (List.mem_filter.2 ⟨hf, (hsel f hf).2 hs⟩) le_rfl

/-- **`D` acts trivially on a block exactly when the block is in the support of no selected
factor** (`thm:large-component` with item 2, `supp(Q_I) = I`). -/
theorem selectedD_le_blockKer_iff [Fact p.Prime] (hS : FlagOut.Spec p d o H) {c₀ C_star : ℕ}
    {loc : List LocalOut} {fac : List FactorOut} (hfac : FactorSpec H o c₀ loc fac) {s : ℕ}
    (hs : s < FlagOut.t o) :
    selectedD H o C_star loc fac ≤ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) ↔
      ∀ f ∈ fac, IsSelected H o C_star loc f → s ∉ f.1 := by
  constructor
  · intro hle f hf hsel hsf
    refine (hfac.supp f hf s hs).1 hsf (le_trans ?_ hle)
    exact le_sup_of_le_right (le_iSup₂_of_le f hf (le_iSup_of_le hsel le_rfl))
  · intro h
    refine sup_le (flag_opc_le_blockKer H o hS s hs) (iSup₂_le fun f hf => iSup_le fun hsel => ?_)
    by_contra hne
    exact h f hf hsel ((hfac.supp f hf s hs).2 hne)

end GroupIso.MatrixGroup.LC
