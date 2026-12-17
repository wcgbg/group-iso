import GroupIso.Deg2.R2.ConvPres
import GroupIso.Deg2.R2b.StructJoint

/-!
# The conversion: the active factors moved by the selected classical product

`rewrite:step-evaluate` (step R2(d) of `rewrite:common-algorithm`: "keep in `U` the modules on which
`D` acts nontrivially"). The selected classical product is `D = ⟨dg⟩ O_p(H_J)` (`liftGroup`), for
the listed lifts `dg` of `thm:large-component` (item 3, `DSpec`), inside the joint matrix image
`H_J` of the call (`jointInst`). On the block `jBlock f i` of an irreducible active factor `U_i`
the `p`-core `O_p(H_J)` acts trivially (its fixed vectors form a nonzero invariant subspace), so
`D` acts nontrivially exactly when some listed lift moves some unit vector of the block.

* `fixSub W`, `not_movedBy_iff`: the pointwise fixer of a subspace;
* `opc_le_fixSub`: `O_p(H)` fixes every irreducible `H`-invariant subspace pointwise;
* `movedBy_liftGroup_iff`: the test by the listed lifts and the unit vectors of a block;
* `fixesB`, `movedB` (with `movedB_polyTime`): the test on lists; `movedB_iff`: its correctness on
  the calls of step R2.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup GroupIso.Deg2.Alg2.FpA Matrix
  Turing.MultiTapeTM ComputableInPolyTime

/-! ### Pointwise fixers -/

section Fix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The elements of `GL(V)` fixing every vector of `W`. -/
def fixSub (W : Submodule K V) : Subgroup (GLin K V) where
  carrier := {g | ∀ w ∈ W, (g : V →ₗ[K] V) w = w}
  mul_mem' := fun {a b} ha hb w hw => by
    show ((a * b : GLin K V) : V →ₗ[K] V) w = w
    rw [Units.val_mul, mul_apply_eq_comp, hb w hw, ha w hw]
  one_mem' := fun w _ => rfl
  inv_mem' := fun {a} ha w hw => by
    have h := ha w hw
    calc ((a⁻¹ : GLin K V) : V →ₗ[K] V) w =
        ((a⁻¹ : GLin K V) : V →ₗ[K] V) (((a : GLin K V) : V →ₗ[K] V) w) := by rw [h]
      _ = w := by
        rw [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        rfl

theorem not_movedBy_iff {D : Subgroup (GLin K V)} {W : Submodule K V} :
    ¬ MovedBy D W ↔ D ≤ fixSub W := by
  unfold MovedBy
  push Not
  rfl

end Fix

/-- `O_p(H)` is normal in `H`. -/
theorem opc_conj' {p d : ℕ} (H : Subgroup (GLin (ZMod p) (Vec p d))) :
    ∀ h ∈ H, ∀ x ∈ opc H, h * x * h⁻¹ ∈ opc H := by
  rintro h hh _ ⟨y, hy, rfl⟩
  exact ⟨⟨h, hh⟩ * y * ⟨h, hh⟩⁻¹, (pCore_normal _ _).conj_mem y hy ⟨h, hh⟩, rfl⟩

theorem isPGroup_opc {p d : ℕ} (H : Subgroup (GLin (ZMod p) (Vec p d))) :
    IsPGroup p (opc H) :=
  (isPGroup_pCore p H).map H.subtype

/-- **`O_p(H)` acts trivially on an irreducible invariant subspace** (`thm:group-1`, in the
proof of `thm:group-1`, whose item 1 is at `thm:group-1`: a finite `p`-group acting in
characteristic `p` fixes a nonzero vector, and the fixed vectors of `O_p(H)` form an
`H`-invariant subspace). -/
theorem opc_le_fixSub {p d : ℕ} [Fact p.Prime] (H : Subgroup (GLin (ZMod p) (Vec p d)))
    (W : Submodule (ZMod p) (Vec p d))
    (hinv : ∀ h ∈ H, ∀ w ∈ W, (h : Vec p d →ₗ[ZMod p] Vec p d) w ∈ W)
    (hirr : ∀ W' ≤ W, (∀ h ∈ H, ∀ w ∈ W', (h : Vec p d →ₗ[ZMod p] Vec p d) w ∈ W') →
      W' = ⊥ ∨ W' = W) :
    opc H ≤ fixSub W := by
  have hPH : opc H ≤ H := by rintro _ ⟨y, -, rfl⟩; exact y.2
  let F : Submodule (ZMod p) (Vec p d) :=
    { carrier := {w | w ∈ W ∧ ∀ x ∈ opc H, (x : Vec p d →ₗ[ZMod p] Vec p d) w = w}
      add_mem' := fun {a b} ha hb => ⟨W.add_mem ha.1 hb.1, fun x hx => by
        rw [map_add, ha.2 x hx, hb.2 x hx]⟩
      zero_mem' := ⟨W.zero_mem, fun x _ => map_zero _⟩
      smul_mem' := fun c a ha => ⟨W.smul_mem c ha.1, fun x hx => by
        rw [map_smul, ha.2 x hx]⟩ }
  have hFW : F ≤ W := fun w hw => hw.1
  have hFinv : ∀ h ∈ H, ∀ w ∈ F, (h : Vec p d →ₗ[ZMod p] Vec p d) w ∈ F := by
    intro h hh w hw
    refine ⟨hinv h hh w hw.1, fun x hx => ?_⟩
    have hc : h⁻¹ * x * h⁻¹⁻¹ ∈ opc H := opc_conj' H h⁻¹ (H.inv_mem hh) x hx
    rw [inv_inv] at hc
    have e := hw.2 _ hc
    have e2 : ((h * (h⁻¹ * x * h) : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) w =
        (h : Vec p d →ₗ[ZMod p] Vec p d) w := by
      rw [Units.val_mul, mul_apply_eq_comp, e]
    rw [show h * (h⁻¹ * x * h) = x * h by group, Units.val_mul, mul_apply_eq_comp] at e2
    exact e2
  rcases hirr F hFW hFinv with hbot | htop
  · rcases eq_or_ne W ⊥ with hW | hW
    · intro x _ w hw
      rw [hW, Submodule.mem_bot] at hw
      rw [hw, map_zero]
    · obtain ⟨v, hvW, hv0, hfix⟩ := exists_fixed_mod (p := p) (opc H) (isPGroup_opc H)
        (L := ⊥) (U := W) (bot_lt_iff_ne_bot.2 hW) (fun g hg u hu => hinv g (hPH hg) u hu)
        (fun g _ u hu => by rw [Submodule.mem_bot] at hu ⊢; rw [hu, map_zero])
      exfalso
      have hvF : v ∈ F := ⟨hvW, fun x hx => by
        have := hfix x hx
        rw [Submodule.mem_bot, sub_eq_zero] at this
        exact this⟩
      rw [hbot, Submodule.mem_bot] at hvF
      exact hv0 (by rw [hvF]; exact Submodule.zero_mem _)
  · intro x hx w hw
    have : w ∈ F := by rw [htop]; exact hw
    exact this.2 x hx

/-! ### The test by the listed lifts -/

section Test

variable {p d : ℕ}

theorem single_mem_blockSub {bs : List ℕ} {i : ℕ} {k : Fin d} (hk : inBlock bs i k) :
    (Pi.single k 1 : Vec p d) ∈ blockSub p d bs i := by
  simp only [blockSub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]
  intro k' hk'
  have hne : k' ≠ k := fun h => hk' (h ▸ hk)
  exact Pi.single_eq_of_ne hne 1

/-- A linear map fixing the unit vectors of a block fixes the block. -/
theorem fix_blockSub {bs : List ℕ} {i : ℕ} (g : Vec p d →ₗ[ZMod p] Vec p d)
    (hg : ∀ k : Fin d, inBlock bs i k → g (Pi.single k 1) = Pi.single k 1) :
    ∀ w ∈ blockSub p d bs i, g w = w := by
  intro w hw
  simp only [blockSub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply] at hw
  have e : w = ∑ k : Fin d, w k • (Pi.single k 1 : Vec p d) := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  by_cases hk : inBlock bs i k
  · rw [hg k hk]
  · rw [hw k hk, zero_smul, zero_smul]

/-- **The test by the listed lifts.** For `D = ⟨dg⟩ O_p(H)` and an irreducible `H`-invariant
block, `D` acts nontrivially on the block exactly when a listed lift moves one of its unit
vectors. -/
theorem movedBy_liftGroup_iff [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))}
    {dg : List FMat} (hlifts : LiftsOK p d H dg) {bs : List ℕ} {i : ℕ}
    (hinv : ∀ h ∈ H, ∀ w ∈ blockSub p d bs i,
      (h : Vec p d →ₗ[ZMod p] Vec p d) w ∈ blockSub p d bs i)
    (hirr : ∀ W' ≤ blockSub p d bs i, (∀ h ∈ H, ∀ w ∈ W', (h : Vec p d →ₗ[ZMod p] Vec p d) w ∈ W') →
      W' = ⊥ ∨ W' = blockSub p d bs i) :
    MovedBy (liftGroup H dg) (blockSub p d bs i) ↔
      ∃ M ∈ dg, ∃ k : Fin d, inBlock bs i k ∧
        matLin p d M (Pi.single k 1) ≠ Pi.single k 1 := by
  constructor
  · intro hmov
    by_contra hno
    push Not at hno
    apply (not_movedBy_iff.2 _) hmov
    refine sup_le ?_ (opc_le_fixSub H _ hinv hirr)
    refine (Subgroup.closure_le _).2 fun g hg => ?_
    obtain ⟨M, hM, hgM⟩ := hg
    show ∀ w ∈ blockSub p d bs i, (g : Vec p d →ₗ[ZMod p] Vec p d) w = w
    rw [hgM]
    exact fix_blockSub _ fun k hk => hno M hM k hk
  · rintro ⟨M, hM, k, hk, hne⟩
    obtain ⟨-, g, -, hg⟩ := hlifts M hM
    refine ⟨g, le_sup_left (a := matGroup p d dg) (Subgroup.subset_closure ⟨M, hM, hg⟩),
      _, single_mem_blockSub hk, ?_⟩
    rw [hg]
    exact hne

/-- The listed matrix `M` fixes the unit vector `e_k` of `F_p^d`. -/
def fixesB (p d : ℕ) (M : FMat) (k : ℕ) : Bool :=
  (List.range d).all fun r => md p (elt M r k) == md p (if r == k then 1 else 0)

theorem fixesB_iff [Fact p.Prime] (M : FMat) (k : Fin d) :
    fixesB p d M k = true ↔ matLin p d M (Pi.single k 1) = Pi.single k 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hmd : ∀ x, md p x = x % p := fun x => show (if 0 < p then x % p else 0) = _ from ite_eq_left hp
  unfold fixesB matLin
  rw [List.all_eq_true, Matrix.toLin'_apply, Matrix.mulVec_single_one, funext_iff]
  constructor
  · intro h r
    have hr := h r (List.mem_range.2 r.2)
    rw [beq_iff_eq, hmd, hmd] at hr
    show ((((M.getD r []).getD k []).headD 0 : ℕ) : ZMod p) = (Pi.single k (1 : ZMod p) : Fin d → ZMod p) r
    have e : ((((M.getD r []).getD k []).headD 0 : ℕ) : ZMod p) =
        (((if (r : ℕ) == (k : ℕ) then 1 else 0 : ℕ)) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 hr
    rw [e]
    by_cases hrk : r = k
    · subst hrk; simp
    · have : ((r : ℕ) == (k : ℕ)) = false := by
        rw [beq_eq_false_iff_ne]; exact fun h => hrk (Fin.ext h)
      rw [this, Pi.single_eq_of_ne hrk]; simp
  · intro h r hr
    have hr' := h ⟨r, List.mem_range.1 hr⟩
    change ((((M.getD r []).getD k []).headD 0 : ℕ) : ZMod p) = _ at hr'
    rw [beq_iff_eq, hmd, hmd]
    refine (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_
    rw [show elt M r k = ((M.getD r []).getD k []).headD 0 from rfl, hr']
    by_cases hrk : r = (k : ℕ)
    · have : (⟨r, List.mem_range.1 hr⟩ : Fin d) = k := Fin.ext hrk
      rw [this]; simp [hrk]
    · have hne : (⟨r, List.mem_range.1 hr⟩ : Fin d) ≠ k := fun h => hrk (congrArg Fin.val h)
      rw [Pi.single_eq_of_ne hne]
      have : (r == (k : ℕ)) = false := by rw [beq_eq_false_iff_ne]; exact hrk
      simp [this]

end Test

/-! ### The test on the input of the conversion -/

/-- The listed lifts of `D` move a unit vector of the block of the factor module `i`. -/
def movedB (x : ConvIn) (i : ℕ) : Bool :=
  x.2.2.1.2.2.1.any fun M => (List.range (origDim x.1)).any fun k =>
    decide (JP.off (jpOf x.1) i ≤ k) && decide (k < JP.off (jpOf x.1) (i + 1)) &&
      !fixesB x.1.1.field.p (origDim x.1) M k

section PolyTime

theorem fixesB_polyTime : ComputableInPolyTime (fun q : ℕ × ℕ × FMat × ℕ =>
    fixesB q.1 q.2.1 q.2.2.1 q.2.2.2) (encPair encUnary (encPair encUnary (encPair encFMat encUnary)))
    encBool := by
  unfold fixesB
  polytime

theorem movedB_polyTime : ComputableInPolyTime (fun q : ConvIn × ℕ => movedB q.1 q.2)
    (encPair encConvIn encUnary) encBool := by
  have hjp : ComputableInPolyTime (fun q : ConvIn × ℕ => jpOf q.1.1) (encPair encConvIn encUnary)
      encJP := jpOf_polyTime.comp (by polytime)
  have hp : ComputableInPolyTime (fun q : ConvIn × ℕ => q.1.1.1.field.p)
      (encPair encConvIn encUnary) encUnary := cpOf_polyTime.comp (by polytime)
  have hd : ComputableInPolyTime (fun q : ConvIn × ℕ => origDim q.1.1)
      (encPair encConvIn encUnary) encUnary := by unfold origDim; polytime
  have hdg : ComputableInPolyTime (fun q : ConvIn × ℕ => q.1.2.2.1.2.2.1)
      (encPair encConvIn encUnary) (encList encFMat) := by polytime
  have hlo : ComputableInPolyTime (fun q : ConvIn × ℕ => JP.off (jpOf q.1.1) q.2)
      (encPair encConvIn encUnary) encUnary := off_polyTime' hjp (snd _ _)
  have hhi : ComputableInPolyTime (fun q : ConvIn × ℕ => JP.off (jpOf q.1.1) (q.2 + 1))
      (encPair encConvIn encUnary) encUnary := off_polyTime' hjp (by polytime)
  have hf := fixesB_polyTime
  have inner : ComputableInPolyTime (fun r : (ConvIn × ℕ) × FMat =>
      (List.range (origDim r.1.1.1)).any fun k =>
        decide (JP.off (jpOf r.1.1.1) r.1.2 ≤ k) && decide (k < JP.off (jpOf r.1.1.1) (r.1.2 + 1)) &&
          !fixesB r.1.1.1.1.field.p (origDim r.1.1.1) r.2 k)
      (encPair (encPair encConvIn encUnary) encFMat) encBool := by
    have hd' := hd.comp (fst (encPair encConvIn encUnary) encFMat)
    have hlo' := hlo.comp (fst (encPair encConvIn encUnary) encFMat)
    have hhi' := hhi.comp (fst (encPair encConvIn encUnary) encFMat)
    have hp' := hp.comp (fst (encPair encConvIn encUnary) encFMat)
    have hf' : ComputableInPolyTime (fun s : ((ConvIn × ℕ) × FMat) × ℕ =>
        fixesB s.1.1.1.1.1.field.p (origDim s.1.1.1.1) s.1.2 s.2)
        (encPair (encPair (encPair encConvIn encUnary) encFMat) encUnary) encBool :=
      hf.comp (g := fun s : ((ConvIn × ℕ) × FMat) × ℕ =>
        (s.1.1.1.1.1.field.p, origDim s.1.1.1.1, s.1.2, s.2))
        ((hp'.comp (fst _ _)).prod ((hd'.comp (fst _ _)).prod ((snd _ _).comp (fst _ _) |>.prod
          (snd _ _))))
    have hlo'' := hlo'.comp (fst (encPair (encPair encConvIn encUnary) encFMat) encUnary)
    have hhi'' := hhi'.comp (fst (encPair (encPair encConvIn encUnary) encFMat) encUnary)
    polytime
  unfold movedB
  polytime

end PolyTime

/-! ### Correctness on the calls of step R2 -/

theorem movedB_eq_any (x : ConvIn) (i : ℕ) :
    movedB x i = true ↔ ∃ M ∈ x.2.2.1.2.2.1, ∃ k < origDim x.1,
      JP.off (jpOf x.1) i ≤ k ∧ k < JP.off (jpOf x.1) (i + 1) ∧
        fixesB x.1.1.field.p (origDim x.1) M k = false := by
  unfold movedB
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨M, hM, k, hk, ⟨h1, h2⟩, h3⟩; exact ⟨M, hM, k, hk, h1, h2, h3⟩
  · rintro ⟨M, hM, k, hk, h1, h2, h3⟩; exact ⟨M, hM, k, hk, ⟨h1, h2⟩, h3⟩

/-- **The test is correct**: on a call with irreducible active factors and the output of
`thm:large-component` on its joint matrix image, `movedB` holds for the active factor `i` exactly
when the selected classical product `D` acts nontrivially on its block. -/
theorem movedB_iff {R : RootPar} {f : CallSt} (hf : Pre f R) (hB : R.Bounds)
    (hirr : IrredActive f R) {o : FlagOut} {comp : LargeCompOut} {alt : AltDomOut} {c₀ Cstar : ℕ}
    (hcomp : LargeCompSpec (jointInst f).H o c₀ Cstar comp) {i : ℕ} (hi : i < nmod f)
    (hk : kindOf f i = 0) :
    movedB (f, o, comp, alt) i = true ↔
      MovedBy (liftGroup (jointInst f).H comp.2.2.1) (jBlock f i) := by
  classical
  obtain ⟨r, p, mm, d, L, fb, kap, cstab, Cs, wk⟩ := R
  have hp : f.1.field.p = p := by rw [hf.field]; rfl
  subst hp
  have : Fact f.1.field.p.Prime := ⟨hf.prime⟩
  have hvd : vOf f ≤ origDim f := by
    have h1 := hf.dimBudget
    have hd : origDim f = d := hf.d_eq
    have h2 : kap * vOf f ≤ kap * d := le_trans (Nat.le_add_left _ _) h1
    rw [hd]
    exact Nat.le_of_mul_le_mul_left h2 (by have := hB.one_le_kap; simp at this; omega)
  obtain ⟨ρf, hρf⟩ := hf.valid.rep
  have hirr' := hirr ρf hρf i hi hk
  have hrange := GroupIso.Deg2.R2bStruct.range_emb hvd hi hk
  have hlifts : LiftsOK f.1.field.p (origDim f) (jointInst f).H comp.2.2.1 := hcomp.item3.lifts
  have hinv : ∀ h ∈ GroupIso.Deg2.R2bStruct.HJ f, ∀ w ∈ jBlock f i,
      (h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) w ∈
        jBlock f i := by
    rw [← hrange]
    exact GroupIso.Deg2.R2bStruct.emb_invariant hvd hi hk
  have hirrJ : ∀ W' ≤ jBlock f i, (∀ h ∈ GroupIso.Deg2.R2bStruct.HJ f, ∀ w ∈ W',
      (h : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) w ∈ W') →
      W' = ⊥ ∨ W' = jBlock f i := by
    intro W' hW' hWinv
    rw [← hrange] at hW' ⊢
    exact GroupIso.Deg2.R2bStruct.emb_irreducible hvd hρf hf.valid.perms hf.valid.reps_len hi hk
      hirr' W' hW' hWinv
  have key := movedBy_liftGroup_iff hlifts hinv hirrJ
  refine (movedB_eq_any _ _).trans (Iff.trans ?_ key.symm)
  have hoff : ∀ k : ℕ, inBlock (jDims f) i k ↔
      JP.off (jpOf f) i ≤ k ∧ k < JP.off (jpOf f) (i + 1) := by
    intro k
    unfold inBlock
    rw [GroupIso.Deg2.R2bStruct.take_jDims_sum i (by omega),
      GroupIso.Deg2.R2bStruct.take_jDims_sum (i + 1) (by omega)]
  constructor
  · rintro ⟨M, hM, k, hk1, hk2, hk3⟩
    refine ⟨M, hM, ⟨k, hk1⟩, (hoff k).2 ⟨hk2, hk3.1⟩, fun heq => ?_⟩
    have := (fixesB_iff M ⟨k, hk1⟩).2 heq
    rw [hk3.2] at this
    exact Bool.false_ne_true this
  · rintro ⟨M, hM, k, hk1, hk2⟩
    obtain ⟨h1, h2⟩ := (hoff k).1 hk1
    exact ⟨M, hM, k, k.2, h1, h2, Bool.eq_false_iff.2 fun h => hk2 ((fixesB_iff M k).1 h)⟩

end GroupIso.Deg2.W3Convert
