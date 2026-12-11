import GroupIso.Deg2.R1.GradeSrc

/-!
# The representations of the grade

`transport:the-induced-flag`, `rewrite:step-flag`. In adapted coordinates the matrices of a module are block upper
triangular for the levels (`Adapted.tri`), so the diagonal blocks of a level form a
representation (`triHom`, `compF_mul_of`): the composition factor. The instance of the grade
(`gInst0`) has these representations (`grade_rep`), and the coordinate selection of the grade is
equivariant on `Z_{θ+1}` (`grade_equivariant`), so it satisfies `ProjHyp` (`grade_projHyp`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg

section Comp

variable {K : Type*} [CommRing K]

/-- **Compression is multiplicative** when the products of entries through unselected coordinates
vanish. -/
theorem compF_mul_of {n m : ℕ} {sl : ℕ → ℕ} (hlt : ∀ a < m, sl a < n)
    (hinj : ∀ a < m, ∀ b < m, sl a = sl b → a = b) {A B : Matrix (Fin n) (Fin n) K}
    (hAB : ∀ a < m, ∀ b < m, ∀ l < n, mv A (sl a) l * mv B l (sl b) ≠ 0 → ∃ a' < m, l = sl a') :
    compF (A * B) m sl = compF A m sl * compF B m sl := by
  ext a b
  simp only [compF, Matrix.of_apply, Matrix.mul_apply]
  rw [mv, dite_eq_left ⟨hlt a a.2, hlt b b.2⟩, Matrix.mul_apply]
  let sF : Fin m → Fin n := fun a' => ⟨sl a', hlt a' a'.2⟩
  have hinjF : Function.Injective sF := fun x y h =>
    Fin.ext (hinj x x.2 y y.2 (congrArg Fin.val h))
  have h1 : ∑ l : Fin n, A ⟨sl a, hlt a a.2⟩ l * B l ⟨sl b, hlt b b.2⟩ =
      ∑ l ∈ Finset.univ.image sF, A ⟨sl a, hlt a a.2⟩ l * B l ⟨sl b, hlt b b.2⟩ := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_).symm
    by_contra hne
    obtain ⟨a', ha', he⟩ := hAB a a.2 b b.2 l l.2 (by
      rw [mv, dite_eq_left ⟨hlt a a.2, l.2⟩, mv, dite_eq_left ⟨l.2, hlt b b.2⟩]
      exact hne)
    exact hl (Finset.mem_image.2 ⟨⟨a', ha'⟩, Finset.mem_univ _, Fin.ext he.symm⟩)
  rw [h1, Finset.sum_image fun x _ y _ h => hinjF h]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [mv, dite_eq_left ⟨hlt a a.2, hlt a' a'.2⟩, mv, dite_eq_left ⟨hlt a' a'.2, hlt b b.2⟩]

variable {G : Type*} [Group G]

/-- **The compressed representation** of a block triangular representation. -/
def triHom {n m : ℕ} (φ : G →* Matrix (Fin n) (Fin n) K) (sl : ℕ → ℕ) (hlt : ∀ a < m, sl a < n)
    (hinj : ∀ a < m, ∀ b < m, sl a = sl b → a = b)
    (hφ : ∀ g h, ∀ a < m, ∀ b < m, ∀ l < n, mv (φ g) (sl a) l * mv (φ h) l (sl b) ≠ 0 →
      ∃ a' < m, l = sl a') : G →* Matrix (Fin m) (Fin m) K where
  toFun g := compF (φ g) m sl
  map_one' := by rw [map_one]; exact compF_one hlt hinj
  map_mul' g h := by rw [map_mul]; exact compF_mul_of hlt hinj (hφ g h)

end Comp

variable {R : RootPar} {g : CallSt} {lv : List (List ℕ)} {θ : ℕ}

/-- The products of entries of an adapted call through the coordinates outside a level vanish. -/
theorem grade_tri (ha : Adapted R g lv)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod R.p)}
    (hρ : g.1.RepOK (decFp R.p) ρ) (j : ℕ) (x y : g.1.H) :
    ∀ a < gDn g lv θ j, ∀ b < gDn g lv θ j, ∀ l < g.1.d (gOm g θ j),
      mv (ρ (gOm g θ j) x) (gSel g lv θ j a) l * mv (ρ (gOm g θ j) y) l (gSel g lv θ j b) ≠ 0 →
        ∃ a' < gDn g lv θ j, l = gSel g lv θ j a' := by
  intro a ha' b hb l hl hne
  by_cases hj : j < (gMods g θ).length
  · rw [gDn_eq hj] at ha' hb
    have hma := mem_selLv.1 (selLv_getD_mem ha')
    have hmb := mem_selLv.1 (selLv_getD_mem hb)
    have h1 : levAt lv (gOm g θ j) (gSel g lv θ j a) ≤ levAt lv (gOm g θ j) l := by
      by_contra hlt
      exact left_ne_zero_of_mul hne (ha.tri ρ hρ _ x _ _ (by omega))
    have h2 : levAt lv (gOm g θ j) l ≤ levAt lv (gOm g θ j) (gSel g lv θ j b) := by
      by_contra hlt
      exact right_ne_zero_of_mul hne (ha.tri ρ hρ _ y _ _ (by omega))
    have hmem : l ∈ selLv g lv ((gMods g θ).getD j (0, 0)) := by
      refine mem_selLv.2 ⟨hl, ?_⟩
      have e1 : levAt lv (gOm g θ j) (gSel g lv θ j a) = ((gMods g θ).getD j (0, 0)).2 := hma.2
      have e2 : levAt lv (gOm g θ j) (gSel g lv θ j b) = ((gMods g θ).getD j (0, 0)).2 := hmb.2
      show levAt lv (gOm g θ j) l = _
      omega
    obtain ⟨a', ha'', hae⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨a', by rw [gDn_eq hj]; exact ha'', ?_⟩
    unfold gSel
    rw [List.getD_eq_getElem _ _ ha'', hae]
  · rw [gDn_eq_zero hj] at ha'
    omega

/-- **The representations of the grade**: the diagonal blocks. -/
noncomputable def gRep (ha : Adapted R g lv)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod R.p)}
    (hρ : g.1.RepOK (decFp R.p) ρ) (j : ℕ) :
    g.1.H →* Matrix (Fin (gDn g lv θ j)) (Fin (gDn g lv θ j)) (ZMod R.p) :=
  triHom (ρ (gOm g θ j)) (gSel g lv θ j) (gSelLt j) (fun a ha' b hb he => gSelInj j a b ha' hb he)
    (grade_tri ha hρ j)

theorem gRep_apply (ha : Adapted R g lv)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod R.p)}
    (hρ : g.1.RepOK (decFp R.p) ρ) (j : ℕ) (h : g.1.H) :
    gRep (θ := θ) ha hρ j h = compF (ρ (gOm g θ j) h) (gDn g lv θ j) (gSel g lv θ j) := rfl

theorem facComp_gRep [Fact R.p.Prime] (ha : Adapted R g lv)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod R.p)}
    (hρ : g.1.RepOK (decFp R.p) ρ) (h : g.1.H) :
    FacComp g.1.d (gDn g lv θ) (gOm g θ) (gSel g lv θ) (fun i => ρ i h)
      (fun j => gRep (θ := θ) ha hρ j h) := by
  intro j a b haj hbj
  refine ⟨mv_compF _ _ haj hbj, ?_⟩
  simp only
  rw [inv_of_hom, inv_of_hom, gRep_apply, mv_compF _ _ haj hbj]

end GroupIso.Deg2.R1
