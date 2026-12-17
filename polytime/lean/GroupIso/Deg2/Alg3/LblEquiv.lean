import GroupIso.Deg2.Alg3.LblCover
import GroupIso.Deg2.Alg3.ChildDefs

/-!
# The label projection commutes with the group

`transport:selected-coordinates-splitting-parameter`: `pr_A` commutes with the action of the set stabilizer `H_A`. For a call whose
group stabilizes the selected blocks (`BlkStab`), the coordinate selection of the label projection
is equivariant on all of `Z` (`lbl_equiv`), so its kernel is invariant (`lbl_ker_inv`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.GroupIsoSec.CohomAlg

variable {R : RootPar} {g : CallSt} {i : ℕ} {S : List (ℕ × ℕ)}

theorem memL_iff {S : List (ℕ × ℕ)} {l : ℕ × ℕ} : memL S l = true ↔ l ∈ S := by
  simp only [memL, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨y, hy, h1, h2⟩; rwa [show l = y from Prod.ext h1.symm h2.symm]
  · intro h; exact ⟨l, h, rfl, rfl⟩

/-- **The label projection is equivariant on `Z`**, for the compressed representations. -/
theorem lbl_equiv [Fact R.p.Prime] (hf : Pre g R) (hst : BlkStab R g i S)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod R.p)}
    (hρ : g.1.RepOK (decFp R.p) ρ) (h : g.1.H) (z : Fin g.1.D → ZMod R.p) :
    ∃ L' : Matrix (Fin (lblInst g i S).D) (Fin (lblInst g i S).D) (ZMod R.p),
      prLbl R g i S ((g.1.L ρ h).mulVec z) = L'.mulVec (prLbl R g i S z) := by
  have hp := planOK_of_pre hf
  have hD := D_lt_capOf hf
  have hsrc := srcList_eq (i := i) (S := S) hp hD
  have hcap : ∀ c < g.1.shape.length, compDim g.1.d (g.1.shape.getD c []) ≤ capOf g := fun c hc =>
    (FpA.compDim_le_shapeDim _ _ _ (getD_mem_of_lt hc [])).trans hD.le
  have hrel := recRel_plan (i := i) (S := S) hp (by unfold capOf; omega) hcap
  have hsl := selLt_plan (i := i) (S := S) hp
  have hsi := selInj_plan (f := g) (i := i) (S := S)
  have hfp : g.1.field.p = R.p := by rw [hf.field]; rfl
  have hrow : RowStable g.1.d (dN g i S) (omN g i S) (selN g i S) ρ := fun j g' a ha l hl hne =>
    selBlock_plan hf hst hρ g' j a l ha (Or.inl hne)
  refine ⟨shapeMat R.p (dN g i S) (fun j => compHom hsl hsi ρ hrow j h) (newShape g i S), ?_⟩
  show prL (shapeDim g.1.d g.1.shape) (shapeDim (dN g i S) (newShape g i S))
      (srcList (lblData g) i S (capOf g))
      ((shapeMat g.1.field.p g.1.d (fun i => ρ i h) g.1.shape).mulVec z) =
    (shapeMat R.p (dN g i S) (fun j => compHom hsl hsi ρ hrow j h)
      (newShape g i S)).mulVec (prL (shapeDim g.1.d g.1.shape)
        (shapeDim (dN g i S) (newShape g i S)) (srcList (lblData g) i S (capOf g)) z)
  rw [hsrc, hfp]
  have hsb := selBlock_plan hf hst hρ h
  exact prL_mulVec _ (fun k hk => srcS_lt hsl hrel.shapeRel hk)
    (fun k hk k' hk' he => srcS_inj hsl hsi hrel.shapeRel hk hk' he) _ _
    (fun k hk k' hk' => mv_shapeMat_srcS hsl (facComp_compHom hsl hsi ρ hrow h)
      hrel.shapeRel hk hk') z
    (fun k hk l _ hne => shapeMat_support hsl hsb hrel.shapeRel hk (left_ne_zero_of_mul hne))

/-- **The kernel of the label projection is invariant.** -/
theorem lbl_ker_inv [Fact R.p.Prime] (hf : Pre g R) (hst : BlkStab R g i S)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod R.p)}
    (hρ : g.1.RepOK (decFp R.p) ρ) (h : g.1.H) :
    (LinearMap.ker (prLbl R g i S)).map (Matrix.toLin' (g.1.L ρ h)) ≤
      LinearMap.ker (prLbl R g i S) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨L', hL'⟩ := lbl_equiv hf hst hρ h z
  have hz' : prLbl R g i S z = 0 := hz
  show prLbl R g i S ((Matrix.toLin' (g.1.L ρ h)) z) = 0
  rw [Matrix.toLin'_apply, hL', hz', Matrix.mulVec_zero]

/-- The kernel of a coordinate selection, by coordinates. -/
theorem mem_ker_prL {K : Type*} [CommRing K] {D D' : ℕ} {sl : List ℕ} (hlen : sl.length = D')
    {z : Fin D → K} : z ∈ LinearMap.ker (prL D D' sl) ↔ ∀ s ∈ sl, vv z s = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h s hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have := congrFun h ⟨k, hlen ▸ hk⟩
    rwa [prL_apply, List.getD_eq_getElem _ _ hk] at this
  · intro h
    funext k
    rw [prL_apply]
    exact h _ (getD_mem_of_lt (hlen ▸ k.2) 0)

/-- The kernel of the label projection, by coordinates. -/
theorem mem_ker_prLbl (hf : Pre g R) {z : Fin g.1.D → ZMod R.p} :
    z ∈ LinearMap.ker (prLbl R g i S) ↔ ∀ s ∈ srcAOf g i S, vv z s = 0 :=
  mem_ker_prL (lblInst_srcLen hf)

end GroupIso.Deg2.Alg3
