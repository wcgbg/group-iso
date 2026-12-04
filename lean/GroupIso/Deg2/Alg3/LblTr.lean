import GroupIso.Deg2.Alg3.LblCall

/-!
# The label projection of a call: transporter and dimension

`transport:selected-coordinates-splitting-parameter` (the quotient map `q_A`), `deg2:quotient-affine-data` (a quotient call returns all elements
satisfying the projected equation) and `transport:r3-selected-summands-exact-fibers` (`transport:reset`, injectivity). For the child
call state `lblCall` of a label projection:

* `lblCall_grp`: the same group;
* `lblCall_tr_sub`: its transporter contains that of the parent;
* `lblCall_tr_eq`: they are equal when the projection is injective on `N/P`;
* `lblCall_mOf`: its dimension is `dim pr(N) - dim pr(P)`.
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

variable {R : RootPar} {g : CallSt} {i : ℕ} {S : List (ℕ × ℕ)}

theorem lblCall_grp (r m : ℕ) : grp (lblCall r g i S) m = grp g m := rfl

/-- The projection of the label projection, on `Z = F_p^D`. -/
abbrev prLbl (R : RootPar) (g : CallSt) (i : ℕ) (S : List (ℕ × ℕ)) :
    (Fin g.1.D → ZMod R.p) →ₗ[ZMod R.p] (Fin (lblInst g i S).D → ZMod R.p) :=
  prL g.1.D (lblInst g i S).D (srcList (lblData g) i S (capOf g))

theorem lblInst_xlen (hf : Pre g R) : (lblInst g i S).x.length = (lblInst g i S).D := by
  have hsrc := srcList_eq (i := i) (S := S) (planOK_of_pre hf) (D_lt_capOf hf)
  show (selV (srcList (lblData g) i S (capOf g)) g.1.x).length = _
  rw [selV, List.length_map, hsrc, List.length_map, List.length_range]
  rfl

/-- The spans of the basis-reduced instance are those of the projected instance. -/
theorem lblInstB_spans (hf : Pre g R) :
    (lblInstB g i S).Nsp (decFp R.p) = (lblInst g i S).Nsp (decFp R.p) ∧
      (lblInstB g i S).Psp (decFp R.p) = (lblInst g i S).Psp (decFp R.p) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : g.1.field.p = R.p := by rw [hf.field]; rfl
  have hx := lblInst_xlen (i := i) (S := S) hf
  constructor
  · show spanVecs (decFp R.p) (lblInst g i S).D
      (FpLA.spanBasis g.1.field.p (lblInst g i S).x.length (lblInst g i S).N) = _
    rw [hp, hx, FpLA.spanBasis_span]; rfl
  · show spanVecs (decFp R.p) (lblInst g i S).D
      (FpLA.spanBasis g.1.field.p (lblInst g i S).x.length (lblInst g i S).P) = _
    rw [hp, hx, FpLA.spanBasis_span]; rfl

/-- **The transporter of the label projection** (`deg2:quotient-affine-data`, `transport:r3-selected-summands-exact-fibers`): it contains
the transporter of the parent, and equals it when the projection is injective on `N/P`. -/
theorem lblCall_tr (h : LblHyp R g i S) (hpre : Pre (lblCall R.r g i S) R) :
    tr g R.m ⊆ tr (lblCall R.r g i S) R.m ∧
      ((∀ n ∈ g.1.Nsp (decFp R.p), prLbl R g i S n ∈ (g.1.Psp (decFp R.p)).map (prLbl R g i S) →
          n ∈ g.1.Psp (decFp R.p)) → tr (lblCall R.r g i S) R.m = tr g R.m) := by
  have hf := h.pre
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hbud : R.p ^ (newDims (lblData g) i S).sum ≤ g.1.budget := by
    have h1 := hpre.valid.budget
    have hfp : (lblCall R.r g i S).1.field = FieldPres.prime R.p := hpre.field
    rw [hfp] at h1
    have h2 : R.p ^ (lblCall R.r g i S).1.dims.sum ≤ (lblCall R.r g i S).1.budget := by
      simpa [FieldPres.prime, FieldPres.deg] using h1
    exact h2
  have hJ := lblInst_projHyp hf h.stab hbud
  have hspans := lblInstB_spans (i := i) (S := S) hf
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := g
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  have hv := hf.valid
  obtain ⟨ρ, ch, hρ, hch⟩ := exists_pair hf
  obtain ⟨ρ', ch', hρ', hch', hsub, heq⟩ := projInst_trans hJ hv hρ hch
  have htr := tr_eq_trans hf hρ hch
  have hch'' : (instM (lblCall R.r (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y,
      bud⟩, bk) i S) R.m).CocycleOK (decFp (pOf (lblCall R.r (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims,
      reps, shape, P, N, c, x, y, bud⟩, bk) i S))) ρ' ch' := by
    obtain ⟨h1, h2, h3⟩ := hch'
    refine ⟨fun g' => ?_, fun g' h' => ?_, fun j hj σ hσ => ?_⟩
    · show ch' g' ∈ (lblInstB _ i S).Nsp (decFp R.p)
      rw [hspans.1]; exact h1 g'
    · show _ ∈ (lblInstB _ i S).Psp (decFp R.p)
      rw [hspans.2]; exact h2 g' h'
    · show _ ∈ (lblInstB _ i S).Psp (decFp R.p)
      rw [hspans.2]; exact h3 j hj σ hσ
  have htr' := tr_eq_trans hpre (ρ := ρ') (ch := ch') hρ' hch''
  have hTr : (instM (lblCall R.r (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y,
      bud⟩, bk) i S) R.m).Trans (decFp (pOf (lblCall R.r (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims,
      reps, shape, P, N, c, x, y, bud⟩, bk) i S))) ρ' ch' =
      (lblInst (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) i S).Trans
        (decFp R.p) ρ' ch' := by
    ext σ
    simp only [QTMTInst.Trans, Set.mem_ofPred_eq]
    refine exists_congr fun h' => and_congr_right fun _ => ?_
    show _ ∈ (lblInstB _ i S).Psp (decFp R.p) ↔ _
    rw [hspans.2]
    rfl
  have htrC := htr'.trans hTr
  rw [htrC, htr]
  exact ⟨hsub, fun hinj => (Set.Subset.antisymm (heq hinj) hsub)⟩

theorem lblInst_srcLen (hf : Pre g R) :
    (srcList (lblData g) i S (capOf g)).length = (lblInst g i S).D := by
  rw [srcList_eq (planOK_of_pre hf) (D_lt_capOf hf), List.length_map, List.length_range]; rfl

theorem lblInst_srcLt (hf : Pre g R) : ∀ s ∈ srcList (lblData g) i S (capOf g), s < g.1.D := by
  have hp := planOK_of_pre hf
  have hD := D_lt_capOf hf
  have hcap : ∀ c < g.1.shape.length, compDim g.1.d (g.1.shape.getD c []) ≤ capOf g := fun c hc =>
    (FpA.compDim_le_shapeDim _ _ _ (getD_mem_of_lt hc [])).trans hD.le
  have hrel := recRel_plan (i := i) (S := S) hp (by unfold capOf; omega) hcap
  intro s hs
  rw [srcList_eq hp hD] at hs
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
  exact srcS_lt (selLt_plan hp) hrel.shapeRel (List.mem_range.1 hk)

theorem lblInst_N (hf : Pre g R) :
    (lblInst g i S).Nsp (decFp R.p) = (g.1.Nsp (decFp R.p)).map (prLbl R g i S) :=
  spanVecs_selV _ (lblInst_srcLen hf) (lblInst_srcLt hf) _

theorem lblInst_P (hf : Pre g R) :
    (lblInst g i S).Psp (decFp R.p) = (g.1.Psp (decFp R.p)).map (prLbl R g i S) :=
  spanVecs_selV _ (lblInst_srcLen hf) (lblInst_srcLt hf) _

/-- **The dimension of the label projection**: `dim pr(N) - dim pr(P)`. -/
theorem lblCall_mOf (hf : Pre g R) :
    mOf (lblCall R.r g i S) =
      Module.finrank (ZMod R.p) ((g.1.Nsp (decFp R.p)).map (prLbl R g i S)) -
        Module.finrank (ZMod R.p) ((g.1.Psp (decFp R.p)).map (prLbl R g i S)) := by
  have hspans := lblInstB_spans (i := i) (S := S) hf
  rw [← lblInst_N hf, ← lblInst_P hf, ← hspans.1, ← hspans.2]
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := g
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  rfl

end GroupIso.Deg2.Alg3
