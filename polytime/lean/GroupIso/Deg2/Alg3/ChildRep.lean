import GroupIso.Deg2.Alg3.LblEquiv

/-!
# The children of step R3: representations and stable blocks

`deg2:quotient-affine-data` (the data of a subgroup, restricted from the parent) and `rewrite:step-evaluate`. The
representations of a fibre call are the restrictions of those of the parent (`rep_fibCall`), so
the set stabilizer `⟨gA⟩ ≤ H_A` of `sel_stab` (`StabIn`) gives stable blocks for the labels `A`
and for their complement `I_i \ A` in every call whose group lies in `⟨gA⟩`.
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

variable {R : RootPar}

/-- **The representations of a fibre call are restrictions** of those of the parent. -/
theorem rep_fibCall {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb) {f : CallSt}
    {F : List FVec} {a : List ℕ} {gs : List (List ℕ)} (hf : Pre f R) (hF : FibHyp R f F a gs)
    {ρ1 : (μ : ℕ) → (fibCall memb (f, F, (a, gs))).1.H →*
      Matrix (Fin ((fibCall memb (f, F, (a, gs))).1.d μ))
        (Fin ((fibCall memb (f, F, (a, gs))).1.d μ)) (ZMod R.p)}
    (hρ1 : (fibCall memb (f, F, (a, gs))).1.RepOK (decFp R.p) ρ1) :
    ∃ ρ : (μ : ℕ) → f.1.H →* Matrix (Fin (f.1.d μ)) (Fin (f.1.d μ)) (ZMod R.p),
      f.1.RepOK (decFp R.p) ρ ∧ ∀ μ (h : (fibCall memb (f, F, (a, gs))).1.H) (hh : h.1 ∈ f.1.H),
        ρ1 μ h = ρ μ ⟨h.1, hh⟩ := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  have : Fact R.p.Prime := ⟨hf.prime⟩
  revert ρ1 hρ1
  set I : QTMTInst := ⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩
  intro ρ1 hρ1
  have hv : I.ValidOver (decFp R.p) R.r := hf.valid
  have hIf : I.field = FieldPres.prime R.p := rfl
  have hFI : FibIn I R.p F a gs := ⟨hF.sub.wf, hF.sub.P_le, hF.sub.le_N, hF.sub.inv, hF.a_mem,
    hF.gs_perm, hF.gs_mem, hF.a_mod, hF.gs_mod⟩
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hρJ := resRep_ok hv hIf hmemb hFI hρ (memb := memb)
  have he : ρ1 = resRep (fibInst_H_le hFI) ρ := rep_unique hρ1 hρJ
  refine ⟨ρ, hρ, fun μ h hh => ?_⟩
  rw [he]
  rfl

/-- A call with the bookkeeping and tensor structure of `f` and new group, matrices and data. -/
def upd (f : CallSt) (G : List (List ℕ)) (Rp : List (List FMat)) (P N C : List FVec)
    (X Y : FVec) : CallSt :=
  ({ f.1 with
    gens := G
    reps := Rp
    P := P
    N := N
    c := C
    x := X
    y := Y }, f.2)

variable {f : CallSt} {i : ℕ} {A : List (ℕ × ℕ)} {gA G : List (List ℕ)} {Rp : List (List FMat)}
  {P N C : List FVec} {X Y : FVec}

/-- The representations of the updated call are restrictions of those of `f` (on the subgroup
`⟨G⟩ ≤ H`). -/
def ResOf (R : RootPar) (f : CallSt) (G : List (List ℕ)) (Rp : List (List FMat)) (P N C : List FVec)
    (X Y : FVec) (hle : (upd f G Rp P N C X Y).1.H ≤ f.1.H) : Prop :=
  ∀ ρ' : (μ : ℕ) → (upd f G Rp P N C X Y).1.H →* Matrix (Fin (f.1.d μ)) (Fin (f.1.d μ)) (ZMod R.p),
    (upd f G Rp P N C X Y).1.RepOK (decFp R.p) ρ' →
    ∃ ρ : (μ : ℕ) → f.1.H →* Matrix (Fin (f.1.d μ)) (Fin (f.1.d μ)) (ZMod R.p),
      f.1.RepOK (decFp R.p) ρ ∧ ∀ μ (h : (upd f G Rp P N C X Y).1.H), ρ' μ h = ρ μ ⟨h.1, hle h.2⟩

theorem stab_lbl_lt (hA : ∀ l ∈ A, l ∈ lblSet f i) {μ β : ℕ} (hμ : μ < nmod f) (h : (μ, β) ∈ A) :
    β < (blocksOf f μ).length := by
  have := hA _ h
  simp only [lblSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
    Finset.mem_image] at this
  rcases this with ⟨ν, -, α, hα, he⟩ | h2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact hα
  · split_ifs at h2 with hb
    · rw [Finset.mem_singleton] at h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      omega
    · simp at h2

/-- **The labels `A` have stable blocks** in a call whose group lies in `⟨gA⟩ ≤ H_A`. -/
theorem blkStab_A (hA : ∀ l ∈ A, l ∈ lblSet f i) (hst : StabIn f R i A gA)
    {hle : (upd f G Rp P N C X Y).1.H ≤ f.1.H}
    (hG : ∀ h ∈ (upd f G Rp P N C X Y).1.H, h ∈ genGroup f.1.m gA)
    (hres : ResOf R f G Rp P N C X Y hle) : BlkStab R (upd f G Rp P N C X Y) i A := by
  intro ρ' hρ' h μ hμ hk hu α hα hs
  obtain ⟨ρ, hρ, heq⟩ := hres ρ' hρ'
  obtain ⟨β, hβ, hmap⟩ := hst ρ hρ ⟨h.1, hle h.2⟩ (hG _ h.2) μ α (memL_iff.1 hs) hμ hk hu
  rw [← heq μ h] at hmap
  exact ⟨β, stab_lbl_lt hA hμ hβ, memL_iff.2 hβ, hmap⟩

/-- **The labels `I_i \ A` have stable blocks** in a call whose group lies in `⟨gA⟩ ≤ H_A`:
an element maps a block outside `A` to a block outside `A`, since its inverse maps blocks of `A`
to blocks of `A`. -/
theorem blkStab_compl (hf : Pre f R) (hA : ∀ l ∈ A, l ∈ lblSet f i) (hst : StabIn f R i A gA)
    {hle : (upd f G Rp P N C X Y).1.H ≤ f.1.H}
    (hG : ∀ h ∈ (upd f G Rp P N C X Y).1.H, h ∈ genGroup f.1.m gA)
    (hres : ResOf R f G Rp P N C X Y hle) :
    BlkStab R (upd f G Rp P N C X Y) i (compS f i A) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  intro ρ' hρ' h μ hμ hk hu α hα hs
  obtain ⟨ρ, hρ, heq⟩ := hres ρ' hρ'
  set hh : f.1.H := ⟨h.1, hle h.2⟩
  have hsA : memL A (μ, α) = false := by
    simp only [compS, memL_iff, List.mem_filter, Bool.not_eq_true'] at hs
    exact hs.2
  obtain ⟨hsum, hpos, haux⟩ := hf.aux μ hμ hk
  obtain ⟨β, hβ, hmap⟩ := (haux ρ hρ).1 hh α hα
  have hmap0 := hmap
  rw [← heq μ h] at hmap0
  refine ⟨β, hβ, ?_, hmap0⟩
  simp only [compS, memL_iff, List.mem_filter, Bool.not_eq_true']
  refine ⟨(Stab.mem_lbl f i _).2 ?_, ?_⟩
  · simp only [lblSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image]
    exact Or.inl ⟨μ, ⟨hμ, hk, hu⟩, β, hβ, rfl⟩
  · by_contra hcon
    rw [Bool.not_eq_false] at hcon
    have hhinv : (hh⁻¹ : f.1.H).1 ∈ genGroup f.1.m gA := (genGroup f.1.m gA).inv_mem (hG _ h.2)
    obtain ⟨β', hβ'A, hmap'⟩ := hst ρ hρ hh⁻¹ hhinv μ β (memL_iff.1 hcon) hμ hk hu
    have hback := map_inv_of_map (M := ρ μ hh) (M' := ρ μ hh⁻¹)
      (by rw [← map_mul, inv_mul_cancel, map_one]) hmap
    rw [hmap'] at hback
    have := Stab.blockSub_inj (p := R.p) hsum hpos (stab_lbl_lt hA hμ hβ'A) hback
    subst this
    rw [memL_iff.2 hβ'A] at hsA
    exact absurd hsA (by simp)

end GroupIso.Deg2.Alg3
