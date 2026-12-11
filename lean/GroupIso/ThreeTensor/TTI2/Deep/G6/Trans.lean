import GroupIso.ThreeTensor.TTI2.Deep.G6.Defs
import GroupIso.ThreeTensor.TTI2.Deep.Img

/-!
# Step G6: the translated comparison has the same transporter

The last assertion of `tensor:affine-normalization` (proof of `tensor:change-origin-h`):
"The update `(tensor:origin-update)` preserves the complete transporter and the source
stabilizer, with the same group and argument spaces", for every change of origin `b ∈ Z`. The
coordinate map `v ↦ v + b` satisfies `ρ_h(v + b) + c_h^b = ρ_h(v) + c_h + b`.

* `tInst_valid`: the translated comparison `tInst I b` (`TTI2/Deep/G6/Defs.lean`) of a valid
  instance with `P = 0` is valid (with `N := Z`), and the translation lift `c_h + b - ρ_h(b)` is
  a cocycle consistent with its listed translations;
* `tr_tInst`: its transporter is that of the call (and so is its source stabilizer, which is
  read from the transporter);
* `tinv_tInst`: it satisfies the invariant `TInv` of the calls;
* `locCorrect_transfer`, `g5Keep_transfer`, `carriesOrig_tInst`, `imgCard_tInst`: the
  specifications of a local step at the translated comparison give those at the call.
-/

namespace GroupIso.W9Deep

open Matrix
open GroupIso.Deg2.Alg (CallSt grp tr pOf instM trans_unique L_mul)
open GroupIso.Deg2.Alg2 (affSub qGenData parQ QRel qGenData_rel decVec_affSub wf_affSub xlen_eq')
open GroupIso.Deg2.Alg2.FpA (vecAddP vecNegP unitV decVec_vecAddP decVec_vecNegP decVec_unitV
  wellFormed_vecAddP)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan FibIn plQ plR SplitOK instM_eq
  callOK_valid)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (imgCard origCard G5Keep)

/-! ### Validity -/

section Valid

variable {p : ℕ} [Fact p.Prime]

/-- The unit vectors span `F_p^D`. -/
theorem spanVecs_units (D : ℕ) : spanVecs (decFp p) D ((List.range D).map (unitV D)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨unitV D k, List.mem_map.2 ⟨k, List.mem_range.2 k.2, rfl⟩, ?_⟩)
  rw [decVec_unitV D k k.2]
  ext i
  simp only [Pi.single_apply, Fin.eta]
  by_cases h : i = k
  · subst h; simp
  · rw [ite_eq_right_iff.2 (fun h1 => absurd h1 h), ite_eq_right_iff.2 (fun h1 => absurd h1.symm h)]

omit [Fact p.Prime] in
theorem wellFormed_unitV (hp : 1 < p) (D k : ℕ) : WellFormedVec p 1 D (unitV D k) := by
  refine ⟨by simp [unitV], fun e he => ?_⟩
  simp only [unitV, List.mem_map, List.mem_range] at he
  obtain ⟨i, -, rfl⟩ := he
  refine ⟨rfl, fun a ha => ?_⟩
  simp only [List.mem_singleton] at ha
  subst ha
  split_ifs <;> omega

variable {I : QTMTInst} (hv : I.ValidOver (decFp p) 3) (hp : I.field.p = p)
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
  (hρ : I.RepOK (decFp p) ρ) {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch)

include hv hp hρ hch in
/-- The data of the listed generator `j` represent it. -/
theorem gData_rel {j : ℕ} (hj : j < I.gens.length) {σ : Equiv.Perm (Fin I.m)}
    (hσ : PermRep I.m I.gens[j] σ) :
    QRel I p ρ ch (gData I j) ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := by
  obtain ⟨gs, hgs, h2⟩ := qGenData_rel hv hp hρ hch
  have hlen : (qGenData I).length = I.gens.length := by simp [qGenData]
  have hlen' : gs.length = I.gens.length := by rw [← h2.length_eq, hlen]
  have hj1 : j < (qGenData I).length := by rw [hlen]; exact hj
  have hj2 : j < gs.length := by rw [hlen']; exact hj
  have hrel := List.forall₂_iff_get.1 h2 |>.2 j hj1 hj2
  have hval : (gs[j] : Equiv.Perm (Fin I.m)) = σ := by
    have := congrArg (fun l => l[j]?) hgs
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj2,
      List.getElem?_eq_getElem hj] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [this, GroupIso.decPerm_eq hσ]
  have hg : gs[j] = ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := Subtype.ext hval
  rw [gData, List.getD_eq_getElem _ _ hj1, ← hg]
  exact hrel

include hv hp in
/-- Negation of listed vectors, with the length of the listed source. -/
theorem decVec_negX (u : FVec) :
    decVec (decFp p) I.D (vecNegP I.field.p I.x.length u) = -decVec (decFp p) I.D u := by
  rw [hp, xlen_eq' hv]; exact decVec_vecNegP _ _

variable (hP : I.P = [])
include hv hp hP

omit [Fact p.Prime] hv hp in
theorem Psp_tInst (b : FVec) : (tInst I b).Psp (decFp p) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hP p

omit hP hp in
theorem Nsp_tInst (b : FVec) : (tInst I b).Nsp (decFp p) = ⊤ := by
  show spanVecs (decFp p) I.D ((List.range I.x.length).map (unitV I.x.length)) = ⊤
  rw [xlen_eq' hv]; exact spanVecs_units I.D

include hρ hch in
/-- **The translation lift of the translated comparison**: `c_h^b = c_h + b - ρ_h(b)` is a cocycle
consistent with the listed translations of `tInst I b`. -/
theorem cocycleOK_tInst (b : FVec) :
    (tInst I b).CocycleOK (decFp p) ρ (fun h => ch h + decVec (decFp p) I.D b -
      (I.L ρ h) *ᵥ decVec (decFp p) I.D b) := by
  have hD : I.x.length = I.D := xlen_eq' hv
  have hPI : I.Psp (decFp p) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hP p
  have hPb := Psp_tInst (p := p) hP b
  set bh := decVec (decFp p) I.D b with hbh
  refine ⟨fun h => by rw [Nsp_tInst hv b]; exact trivial, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · have key : ∀ g h : I.H, ch (g * h) + bh - (I.L ρ (g * h)) *ᵥ bh -
        ((ch g + bh - (I.L ρ g) *ᵥ bh) + (I.L ρ g) *ᵥ (ch h + bh - (I.L ρ h) *ᵥ bh)) = 0 := by
      intro g h
      have e := hch.2.1 g h
      rw [hPI, Submodule.mem_bot, sub_eq_zero] at e
      rw [e, L_mul I ρ hp, ← mulVec_mulVec, mulVec_sub, mulVec_add]
      abel
    show _ ∈ (tInst I b).Psp (decFp p)
    rw [hPb, Submodule.mem_bot]
    exact key g h
  · show _ ∈ (tInst I b).Psp (decFp p)
    rw [hPb, Submodule.mem_bot]
    have hrel := gData_rel hv hp hρ hch hj hσ
    have hdc := hrel.2.2
    rw [hPI, Submodule.mem_bot, sub_eq_zero] at hdc
    have hjc : j < ((List.range I.gens.length).map fun s =>
        affSub (parQ I) (gData I s) (vecNegP I.field.p I.x.length b)
          (vecNegP I.field.p I.x.length b)).length := by
      rw [List.length_map, List.length_range]; exact hj
    show ch _ + bh - (I.L ρ _) *ᵥ bh - decVec (decFp p) I.D (((List.range I.gens.length).map
      fun s => affSub (parQ I) (gData I s) (vecNegP I.field.p I.x.length b)
        (vecNegP I.field.p I.x.length b)).getD j []) = 0
    have key : ∀ x : I.H, ch x + bh - (I.L ρ x) *ᵥ bh -
        ((I.L ρ x) *ᵥ (-bh) + ch x - -bh) = 0 := fun x => by rw [mulVec_neg]; abel
    rw [List.getD_eq_getElem _ _ hjc, List.getElem_map, List.getElem_range,
      decVec_affSub hv hp hrel.1, hdc, decVec_negX hv hp]
    exact key _

/-- **The translated comparison is valid**: with `P = 0`, `N := Z` and the listed translations
`c_s^b`, it is a valid degree-3 instance over `F_p`. -/
theorem tInst_valid (hdeg : I.field.deg = 1) (b : FVec) : (tInst I b).ValidOver (decFp p) 3 := by
  have hD : I.x.length = I.D := xlen_eq' hv
  have hPb := Psp_tInst (p := p) hP b
  have hNt := Nsp_tInst hv b
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  refine ⟨hv.perms, hv.reps_len, hv.reps_wf, hv.rep, hv.factors, hv.degree, ?_, ?_, ?_, ?_,
    ?_, ?_, hv.budget⟩
  · intro v hvm
    show WellFormedVec I.field.p I.field.deg I.D v
    rw [hdeg, hp]
    simp only [tInst, hP, List.nil_append, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hvm
    rcases hvm with ((⟨k, -, rfl⟩ | ⟨s, -, rfl⟩) | rfl | rfl)
    · rw [← hD]; exact wellFormed_unitV hp1 _ _
    · exact wf_affSub hv hp _ _ _
    · rw [← hD, hp]; exact wellFormed_vecAddP _ _ _
    · rw [← hD, hp]; exact wellFormed_vecAddP _ _ _
  · rw [hPb]; exact bot_le
  · intro ρ' _ h
    refine ⟨by rw [hNt]; exact le_top, by rw [hPb, Submodule.map_bot]⟩
  · intro ρ' hρ'
    obtain ⟨ch', hch'⟩ := hv.cocycle ρ' hρ'
    exact ⟨_, cocycleOK_tInst hv hp hρ' hch' hP b⟩
  · rw [hNt]; trivial
  · rw [hNt]; trivial

omit hP

/-- **The transporter of the translated comparison** (`tensor:change-origin-h`): for the
representation `ρ` and the translation lift `ch` of `I`, the lift `c_h + b - ρ_h(b)` of the
translated comparison gives the same transporter. -/
theorem trans_tInst (b : FVec) :
    (tInst I b).Trans (decFp p) ρ (fun h => ch h + decVec (decFp p) I.D b -
      (I.L ρ h) *ᵥ decVec (decFp p) I.D b) = I.Trans (decFp p) ρ ch := by
  ext σ
  simp only [QTMTInst.Trans, Set.mem_ofPred_eq]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  have hD : I.x.length = I.D := xlen_eq' hv
  have hx : decVec (decFp p) I.D (vecAddP I.field.p I.x.length I.x b) =
      decVec (decFp p) I.D I.x + decVec (decFp p) I.D b := by
    rw [hp, hD, decVec_vecAddP]
  have hy : decVec (decFp p) I.D (vecAddP I.field.p I.x.length I.y b) =
      decVec (decFp p) I.D I.y + decVec (decFp p) I.D b := by
    rw [hp, hD, decVec_vecAddP]
  show (I.L ρ h) *ᵥ decVec (decFp p) I.D (vecAddP I.field.p I.x.length I.x b) +
      (ch h + decVec (decFp p) I.D b - (I.L ρ h) *ᵥ decVec (decFp p) I.D b) -
      decVec (decFp p) I.D (vecAddP I.field.p I.x.length I.y b) ∈ I.Psp (decFp p) ↔ _
  rw [hx, hy, mulVec_add]
  have e : (I.L ρ h) *ᵥ decVec (decFp p) I.D I.x + (I.L ρ h) *ᵥ decVec (decFp p) I.D b +
      (ch h + decVec (decFp p) I.D b - (I.L ρ h) *ᵥ decVec (decFp p) I.D b) -
      (decVec (decFp p) I.D I.y + decVec (decFp p) I.D b) =
      (I.L ρ h) *ᵥ decVec (decFp p) I.D I.x + ch h - decVec (decFp p) I.D I.y := by abel
  rw [e]

end Valid

/-! ### The transporter of a call -/

section Tr

variable {p : ℕ} [Fact p.Prime]

/-- The transporter of a valid instance is that of any consistent pair. -/
theorem forall_trans_iff {J : QTMTInst} (hv : J.ValidOver (decFp p) 3) (hp : J.field.p = p)
    {ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)}
    (hρ : J.RepOK (decFp p) ρ) {ch : J.H → Fin J.D → ZMod p} (hch : J.CocycleOK (decFp p) ρ ch)
    (σ : Equiv.Perm (Fin J.m)) :
    (∀ ρ' ch', J.RepOK (decFp p) ρ' → J.CocycleOK (decFp p) ρ' ch' →
      σ ∈ J.Trans (decFp p) ρ' ch') ↔ σ ∈ J.Trans (decFp p) ρ ch := by
  refine ⟨fun h => h ρ ch hρ hch, fun h ρ' ch' hρ' hch' => ?_⟩
  rw [trans_unique hv hp hρ' hρ hch' hch]
  exact h

end Tr

variable {R : TRoot}

/-- The transporter of the translated comparison, for an instance. -/
theorem tr_tInst_inst {I : QTMTInst} (bk : GroupIso.Deg2.Alg.Book) (hpr : I.field.p.Prime)
    (hv : I.ValidOver (decFp I.field.p) 3) (hP : I.P = []) (hdeg : I.field.deg = 1) (b : FVec) :
    tr (tInst I b, bk) I.m = tr (I, bk) I.m := by
  have : Fact I.field.p.Prime := ⟨hpr⟩
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  have hvt := tInst_valid hv rfl hP hdeg b
  ext σ
  change (∀ ρ' ch', (tInst I b).RepOK (decFp I.field.p) ρ' →
      (tInst I b).CocycleOK (decFp I.field.p) ρ' ch' →
        σ ∈ (tInst I b).Trans (decFp I.field.p) ρ' ch') ↔
    (∀ ρ' ch', I.RepOK (decFp I.field.p) ρ' → I.CocycleOK (decFp I.field.p) ρ' ch' →
      σ ∈ I.Trans (decFp I.field.p) ρ' ch')
  refine (forall_trans_iff hvt rfl hρ (cocycleOK_tInst hv rfl hρ hch hP b) σ).trans ?_
  refine Iff.trans ?_ (forall_trans_iff hv rfl hρ hch σ).symm
  rw [trans_tInst hv rfl (ρ := ρ) (ch := ch) b]
  exact Iff.rfl

/-- **The translated comparison has the transporter of the call** (`tensor:affine-normalization`, `tensor:change-origin-h`), for every change of origin `b`. -/
theorem tr_tInst {f : CallSt} (hf : CallOK R f) (hP : f.1.P = []) (b : FVec) :
    tr (tInst f.1 b, f.2) R.m = tr f R.m := by
  have hdeg : f.1.field.deg = 1 := by rw [hf.1.2.1]; rfl
  have hv : f.1.ValidOver (decFp f.1.field.p) 3 := hf.1.2.2
  rw [← hf.2]
  exact tr_tInst_inst f.2 hf.1.1 hv hP hdeg b

theorem tr_tCall {f : CallSt} (hf : CallOK R f) (hP : f.1.P = []) (C : ℕ) :
    tr (tCall C f) R.m = tr f R.m := tr_tInst hf hP _

/-- **The translated comparison satisfies the invariant of the calls.** -/
theorem tinv_tInst {f : CallSt} (hf : TInv R f) (b : FVec) : TInv R (tInst f.1 b, f.2) := by
  have hdeg : f.1.field.deg = 1 := by rw [hf.ok.1.2.1]; rfl
  have hv : f.1.ValidOver (decFp f.1.field.p) 3 := hf.ok.1.2.2
  have : Fact f.1.field.p.Prime := ⟨hf.ok.1.1⟩
  have hD : f.1.x.length = f.1.D := xlen_eq' hv
  refine ⟨⟨⟨hf.ok.1.1, hf.ok.1.2.1, tInst_valid hv rfl hf.P_nil hdeg b⟩, hf.ok.2⟩, hf.mods,
    hf.shape, hf.P_nil, hf.m_le, hf.p_le, hf.gens_le, ?_, ?_, ?_⟩
  · show ((List.range f.1.gens.length).map _).length ≤ _
    rw [List.length_map, List.length_range]; exact hf.gens_le
  · show ((List.range f.1.x.length).map _).length ≤ f.1.D + R.L
    rw [List.length_map, List.length_range, hD]; exact Nat.le_add_right _ _
  · rcases hf.book with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.len, h.rest, h.dim_le, h.ref_le, h.pd_le⟩

theorem tinv_tCall {f : CallSt} (hf : TInv R f) (C : ℕ) : TInv R (tCall C f) := tinv_tInst hf _

/-! ### Transfer of the specifications from the translated comparison -/

theorem postT_transfer {f g : CallSt} (hg : grp g R.m = grp f R.m) (ht : tr g R.m = tr f R.m)
    (o : TransOut) : PostT R g o ↔ PostT R f o := by
  unfold PostT; rw [hg, ht]

theorem plQ_transfer {f g : CallSt} {pl : TPlan} {j : ℕ} (hj : j < pl.2.length) :
    plQ g pl j = plQ f pl j := by
  simp only [plQ, List.getD_eq_getElem _ _ hj]

/-- A correct plan at a call `g` with the group and the transporter of `f` is a correct plan at
`f`, for fibre builders that agree. -/
theorem splitOK_transfer {Inv : CallSt → Prop} {fibA fibB : FibIn → CallSt} {f g : CallSt}
    (hg : grp g R.m = grp f R.m) (ht : tr g R.m = tr f R.m)
    (hfib : ∀ j a gs, fibA (g, j, (a, gs)) = fibB (f, j, (a, gs))) {pl : TPlan}
    (h : SplitOK R Inv fibA g pl) : SplitOK R Inv fibB f pl := by
  have hq : ∀ j < pl.1.length, plQ g pl j = plQ f pl j := fun j hj =>
    plQ_transfer (by rw [h.len]; exact hj)
  have hq0 := hq 0 h.pos
  refine ⟨h.pos, h.len, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hq0, ← hg]; exact h.le
  · intro j hj
    obtain ⟨r, hr, hrg⟩ := h.reps j hj
    exact ⟨r, hr, hg ▸ hrg⟩
  · intro x hx
    rw [← ht] at hx
    obtain ⟨j, hj, r, hr, hrx⟩ := h.cover x hx
    exact ⟨j, hj, r, hr, by rw [← hq0]; exact hrx⟩
  · intro j hj
    obtain ⟨h1, h2, h3⟩ := h.quot j hj
    rw [← hq j hj, ← hq0]
    exact ⟨h1, h2, fun r hr x hx hrx => h3 r hr x hx (ht ▸ hrx)⟩
  · intro j hj a gs hpost
    rw [← hq j hj] at hpost
    obtain ⟨h1, h2, h3⟩ := h.fib j hj a gs hpost
    rw [← hfib]
    refine ⟨h1, h2, fun r a' hr ha' => ?_⟩
    rw [h3 r a' hr ha', ht]

/-- **A correct local output at the translated comparison is correct at the call.** -/
theorem locCorrect_transfer {Inv : CallSt → Prop} {fibA fibB : FibIn → CallSt} {f g : CallSt}
    (hg : grp g R.m = grp f R.m) (ht : tr g R.m = tr f R.m)
    (hfib : ∀ j a gs, fibA (g, j, (a, gs)) = fibB (f, j, (a, gs))) {o : TLoc}
    (h : LocCorrect R Inv fibA g o) : LocCorrect R Inv fibB f o :=
  ⟨fun ho => (postT_transfer hg ht _).1 (h.1 ho), fun pl hpl =>
    splitOK_transfer hg ht hfib (h.2 pl hpl)⟩

/-- **The children of a plan at the translated comparison keep the reference dimensions and the
prime of the call.** -/
theorem g5Keep_transfer {gA gB : CallSt → TLoc} {fibA fibB : FibIn → CallSt} {f g : CallSt}
    (hb : g.2 = f.2) (hpf : pOf g = pOf f) (hg : grp g R.m = grp f R.m)
    (ht : tr g R.m = tr f R.m) (hgo : gB f = gA g)
    (hfib : ∀ j a gs, fibA (g, j, (a, gs)) = fibB (f, j, (a, gs)))
    (h : G5Keep R gA fibA g) : G5Keep R gB fibB f := by
  intro pl hpl
  rw [hgo] at hpl
  obtain ⟨h1, h2⟩ := h pl hpl
  have hq : ∀ j, plQ g pl j = plQ f pl j ∨ (plQ g pl j = g ∧ plQ f pl j = f) := by
    intro j
    by_cases hj : j < pl.2.length
    · exact Or.inl (plQ_transfer hj)
    · right
      simp only [plQ, List.getD_eq_default _ _ (Nat.le_of_not_lt hj), and_self]
  refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
  · rcases hq j with e | ⟨-, e⟩
    · rw [← e, ← hb, ← hpf]; exact h1 j hj
    · rw [e]; exact ⟨rfl, rfl⟩
  · rw [← hfib, ← hb, ← hpf]
    refine h2 j hj a gs ?_
    rcases hq j with e | ⟨e1, e2⟩
    · rw [e]; exact hpost
    · rw [e1]; rw [e2] at hpost; exact (postT_transfer hg ht _).2 hpost

/-- The translated comparison carries the original spaces of the call. -/
theorem carriesOrig_tCall {C : ℕ} {f q : CallSt} (h : CarriesOrig R (tCall C f) q) :
    CarriesOrig R f q := ⟨h.len, h.field, h.dim, h.le, h.act⟩

theorem imgCard_tCall (C : ℕ) (f : CallSt) (K : Subgroup (Equiv.Perm (Fin R.m))) :
    imgCard R (tCall C f) K = imgCard R f K := rfl

theorem origCard_tCall (C : ℕ) (f : CallSt) : origCard R (tCall C f) = origCard R f := rfl

end GroupIso.W9Deep
