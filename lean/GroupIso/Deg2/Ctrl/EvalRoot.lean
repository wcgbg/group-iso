import GroupIso.Deg2.Ctrl.EvalRootPre
import GroupIso.Deg2.Ctrl.EvalRootPT
import GroupIso.Deg2.Alg3.LblPreAux

/-!
# The root call of `transport:tree-general` on the evaluation problem: its invariants

`transport:tree-general` (proof of `transport:tree-general`), `transport:alternating-dominance-inherited-control` (alternating-dominance and
inherited control) and `transport:degree-two-evaluation`. For a valid instance of `quadratic:evaluation-problem`, the root
call `rootE r κ I` satisfies the invariants `Pre` for the root parameters `evalPar`
(`pre_rootE`): the catalogue modules have their summands as coordinate blocks, permuted by `H`
with stabilizer images of order at most `p^{β d}` (`evaluation:controlled-catalogue`), a semilinear
line is one block with image of order at most `e p^e ≤ p^{2e}` (`evaluation:semilinear-line`), the
joint auxiliary image is a quotient of the joint catalogue image, hence alternating-dominant
(`transport:hereditary`), and the dimension budget holds because every module is counted once. It
has at most two active factors per summand (`activeLe2_rootE`), and its complete answers are
complete answers for the instance (`spec_of_post_rootE`). These prove `eval_root'`.
-/

namespace GroupIso.Deg2.W4Eval

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.Deg2.R1
  GroupIso.Deg2.W3Convert GroupIso.Deg2.W3Eval GroupIso.GroupIsoSec.ModAlg

variable {r kap cstab Cstar κ β C : ℕ} {I : EvalQTMTInst}

/-! ### One block -/

theorem inBlock_single {n k : ℕ} (hk : k < n) : inBlock [n] 0 k := by
  simp [inBlock, hk]

theorem blockSub_single {p n : ℕ} : blockSub p n [n] 0 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [Stab.mem_blockSub]
  intro k hk
  exact absurd (inBlock_single k.2) hk

theorem blockPart_single {p n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    blockPart [n] 0 M = M := by
  ext k l
  unfold blockPart
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨inBlock_single k.2, inBlock_single l.2⟩)]

theorem filter_length_le_of_imp' {X : Type*} {p q : X → Bool} (c : List X)
    (h : ∀ x ∈ c, p x = true → q x = true) : (c.filter p).length ≤ (c.filter q).length := by
  induction c with
  | nil => simp
  | cons a c ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a (List.mem_cons_self ..)
    simp only [List.filter_cons]
    by_cases h1 : p a = true
    · simp [h1, ha h1, ih']
    · by_cases h2 : q a = true
      · simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
      · simp only [h1, h2, Bool.false_eq_true, ite_false]; exact ih'

/-! ### The representations of the root call -/

/-- The basis matrix of the module `i`, at the instance. -/
noncomputable abbrev bE (I : EvalQTMTInst) (i : ℕ) :
    Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) (ZMod I.base.field.p) :=
  decMat (decFp I.base.field.p) (I.base.d i) (I.base.d i) ((adE I).getD i ([], [], [])).1

/-- The inverse basis matrix of the module `i`, at the instance. -/
noncomputable abbrev biE (I : EvalQTMTInst) (i : ℕ) :
    Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) (ZMod I.base.field.p) :=
  decMat (decFp I.base.field.p) (I.base.d i) (I.base.d i) ((adE I).getD i ([], [], [])).2.1

theorem bE_mul_biE (hI : I.ValidAny r κ β C) (i : ℕ) : bE I i * biE I i = 1 :=
  (invOK_adE (kap := 0) hI (rootPar r 0 0 0 I.base) rfl).inv i

theorem biE_mul_bE (hI : I.ValidAny r κ β C) (i : ℕ) : biE I i * bE I i = 1 :=
  mul_eq_one_comm.1 (bE_mul_biE hI i)

/-- The representations of the root call are the conjugates of those of the instance. -/
theorem rep_rootE (hI : I.ValidAny r κ β C) (hkap : 1 ≤ kap) (hr : 1 ≤ r)
    {ρ' : (i : ℕ) → (rootE r kap I).1.H →*
      Matrix (Fin ((rootE r kap I).1.d i)) (Fin ((rootE r kap I).1.d i)) (ZMod I.base.field.p)}
    (hρ' : (rootE r kap I).1.RepOK (decFp I.base.field.p) ρ') :
    ∃ ρ0 : (i : ℕ) → I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) (ZMod I.base.field.p),
      I.base.RepOK (decFp I.base.field.p) ρ0 ∧ ∀ i h, ρ' i h = biE I i * ρ0 i h * bE I i := by
  have hf0 := pre_root (cstab := 0) (Cstar := 0) hI.base hkap hr
  have had := invOK_adE (kap := kap) hI (rootPar r kap 0 0 I.base) rfl
  obtain ⟨ρ0, hρ0⟩ := hf0.valid.rep
  refine ⟨ρ0, hρ0, fun i h => ?_⟩
  have e := rep_unique hρ' (bcI_rep hf0 had hρ0)
  rw [e]
  rfl

/-! ### The basis matrices of the catalogue modules and the other modules -/

theorem bE_cat {t : ℕ} (ht : t < I.cat.nR) (hi : I.s + t < I.base.dims.length) :
    bE I (I.s + t) = catB I.base.field.p (I.base.d (I.s + t)) (I.cat.summands.getD t []) := by
  unfold bE
  rw [adE_getD hi, adCat, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
  simp only [Nat.add_sub_cancel_left]
  rfl

theorem bE_other [Fact I.base.field.p.Prime] {i : ℕ} (hi : i < I.base.dims.length) (hc : ¬(I.s ≤ i ∧ i < I.s + I.cat.nR)) :
    bE I i = 1 ∧ biE I i = 1 := by
  unfold bE biE
  rw [adE_getD hi, adCat, ite_eq_right_of_eq_false _ _ (eq_false hc)]
  exact ⟨FpA.decMat_idMatP _, FpA.decMat_idMatP _⟩

theorem cat_internal' [Fact I.base.field.p.Prime] {ρ} (hcat : CatalogueOK I.base.field.p I.base.m I.base.gens
    I.base.dims I.s I.cat ρ κ β C) {t : ℕ} (ht : t < I.cat.nR) :
    DirectSum.IsInternal (Rsum I.base.field.p (I.base.d (I.s + t)) (I.cat.summands.getD t [])) ∧
      ∀ α, Rsum I.base.field.p (I.base.d (I.s + t)) (I.cat.summands.getD t []) α ≠ ⊥ :=
  hcat.2.2.1 t ht

/-! ### The auxiliary modules of the root call -/

/-- **The auxiliary modules of the root call** (`AuxOK`, `transport:factors-selected-summands-call`, `quadratic:flow`, with
`evaluation:controlled-catalogue` and `evaluation:semilinear-line`). -/
theorem auxOK_rootE (hI : I.ValidAny r κ β C) (hkap : 1 ≤ kap) (hr : 1 ≤ r) (R : RootPar)
    (hRp : R.p = I.base.field.p) (hcs : β + 2 ≤ R.cstab) (hRd : R.d = I.base.dims.sum) :
    AuxOK (rootE r kap I) R := by
  obtain ⟨r', p', m', d', L', fb', kap', cstab, Cs', wk⟩ := R
  dsimp only at hRp hcs hRd ⊢
  subst hRp hRd
  intro i hi hk
  have hi' : i < I.base.dims.length := hi
  rw [kindOf_rootE hi'] at hk
  have hk' := hk
  unfold kindE at hk'
  split_ifs at hk' with hsu
  obtain ⟨hsi, -⟩ := hsu
  obtain ⟨⟨hpr, hfield, hv⟩, hcatAll⟩ := hI
  have : Fact I.base.field.p.Prime := ⟨hpr⟩
  obtain ⟨ρ00, hρ00⟩ := hv.rep
  have hlay : I.s + I.cat.nR + I.cat.nL = I.base.dims.length := (hcatAll ρ00 hρ00).1
  have hdsum : I.base.d i ≤ I.base.dims.sum := by
    show I.base.dims.getD i 0 ≤ I.base.dims.sum
    rw [List.getD_eq_getElem _ _ hi']
    exact List.le_sum_of_mem (List.getElem_mem hi')
  have hdtake : (I.base.dims.take I.s).sum ≤ I.base.dims.sum := by
    rw [← List.sum_take_add_sum_drop I.base.dims I.s]; omega
  by_cases hcat : i < I.s + I.cat.nR
  · -- a catalogue module
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hsi
    have ht : t < I.cat.nR := by omega
    obtain ⟨hint, hne⟩ := cat_internal' (hcatAll ρ00 hρ00) ht
    have hbl : blocksOf (rootE r kap I) (I.s + t) =
        catBs I.base.field.p (I.base.d (I.s + t)) (I.cat.summands.getD t []) := by
      rw [blocksOf_rootE hi', blocksE, ite_eq_left_of_eq_true _ _ (eq_true hk),
        ite_eq_left_of_eq_true _ _ (eq_true hcat), Nat.add_sub_cancel_left]
      rfl
    have hBi : catB I.base.field.p (I.base.d (I.s + t)) (I.cat.summands.getD t []) *
        biE I (I.s + t) = 1 := by
      rw [← bE_cat ht hi']; exact bE_mul_biE (r := r) ⟨⟨hpr, hfield, hv⟩, hcatAll⟩ _
    have hlenL : (catBs I.base.field.p (I.base.d (I.s + t)) (I.cat.summands.getD t [])).length =
        (I.cat.summands.getD t []).length := catBs_length
    refine ⟨?_, ?_, fun ρ' hρ' => ?_⟩
    · rw [hbl, catBs_sum, catBasis_length hint]; rfl
    · rw [hbl]
      intro b hb
      simp only [catBs, sumBases, List.map_map, List.mem_map] at hb
      obtain ⟨l, hl, rfl⟩ := hb
      obtain ⟨α, hα, rfl⟩ := List.getElem_of_mem hl
      simp only [Function.comp_apply]
      rw [length_spanBasis]
      refine Nat.pos_of_ne_zero fun h0 => hne ⟨α, hα⟩ ?_
      have := Submodule.finrank_eq_zero.1 h0
      show spanVecs _ _ ((I.cat.summands.getD t []).getD α []) = ⊥
      rwa [List.getD_eq_getElem _ _ hα]
    obtain ⟨ρ0, hρ0, hconj⟩ := rep_rootE
      ⟨⟨hpr, hfield, hv⟩, hcatAll⟩ hkap hr hρ'
    obtain ⟨-, -, -, ⟨σ, -, hσmap, hσcard⟩, -⟩ := hcatAll ρ0 hρ0
    refine ⟨fun h α hα => ?_, fun α hα => ?_⟩
    · rw [hbl] at hα ⊢
      rw [hlenL] at hα
      refine ⟨σ t h ⟨α, hα⟩, by rw [hlenL]; exact (σ t h ⟨α, hα⟩).2, ?_⟩
      rw [hconj (I.s + t) h, bE_cat ht hi']
      exact blockSub_map_conj_catB hint hBi (ρ0 (I.s + t) h) ⟨α, hα⟩ (σ t h ⟨α, hα⟩)
        (hσmap t ht h ⟨α, hα⟩)
    · rw [hbl] at hα ⊢
      rw [hlenL] at hα
      simp only [hconj, bE_cat ht hi']
      refine card_blockPart_le hint hne (ρ0 (I.s + t)) (σ t) (hσmap t ht) hBi ⟨α, hα⟩ ?_
      refine (hσcard t ht ⟨α, hα⟩).trans (Nat.pow_le_pow_right hpr.pos ?_)
      show β * (I.base.dims.take I.s).sum ≤ cstab * I.base.dims.sum
      exact Nat.mul_le_mul (by omega) hdtake
  · -- a semilinear line
    obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le (show I.s + I.cat.nR ≤ i by omega)
    have hℓ : ℓ < I.cat.nL := by omega
    obtain ⟨hbE, hbiE⟩ := bE_other hi' (by omega)
    have hbl : blocksOf (rootE r kap I) (I.s + I.cat.nR + ℓ) = [I.base.d (I.s + I.cat.nR + ℓ)] := by
      rw [blocksOf_rootE hi', blocksE, ite_eq_left_of_eq_true _ _ (eq_true hk),
        ite_eq_right_of_eq_false _ _ (eq_false hcat)]
      rfl
    obtain ⟨hFv0, hdeg0, -, -, -⟩ := (hcatAll ρ00 hρ00).2.2.2.2.1 ℓ hℓ
    have hn : 0 < I.base.d (I.s + I.cat.nR + ℓ) := by
      have := hFv0.deg_pos
      show 0 < dimFn I.base.dims (I.s + I.cat.nR + ℓ)
      omega
    refine ⟨by rw [hbl]; simp; rfl, by rw [hbl]; simpa using hn, fun ρ' hρ' => ?_⟩
    obtain ⟨ρ0, hρ0, hconj⟩ := rep_rootE
      ⟨⟨hpr, hfield, hv⟩, hcatAll⟩ hkap hr hρ'
    have hρ'eq : ∀ h, ρ' (I.s + I.cat.nR + ℓ) h = ρ0 (I.s + I.cat.nR + ℓ) h := by
      intro h; rw [hconj, hbE, hbiE, one_mul, mul_one]
    refine ⟨fun h α hα => ?_, fun α hα => ?_⟩
    · rw [hbl] at hα ⊢
      simp only [List.length_singleton, Nat.lt_one_iff] at hα
      subst hα
      refine ⟨0, by simp, ?_⟩
      have htop : blockSub I.base.field.p ((rootE r kap I).1.d (I.s + I.cat.nR + ℓ))
          [I.base.d (I.s + I.cat.nR + ℓ)] 0 = ⊤ := blockSub_single
      dsimp only
      rw [htop, Submodule.map_top, LinearMap.range_eq_top]
      intro v
      refine ⟨(ρ' (I.s + I.cat.nR + ℓ) h⁻¹).mulVec v, ?_⟩
      rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one,
        Matrix.one_mulVec]
    · rw [hbl] at hα ⊢
      simp only [List.length_singleton, Nat.lt_one_iff] at hα
      subst hα
      obtain ⟨hFv, hdeg, bb, -, hgen⟩ := (hcatAll ρ0 hρ0).2.2.2.2.1 ℓ hℓ
      have : Fact (Irreducible (I.cat.lineField I.base.field.p ℓ).toPoly) := ⟨hFv.irreducible⟩
      have : Module.Finite (ZMod I.base.field.p) (I.cat.lineField I.base.field.p ℓ).K :=
        Module.Finite.of_basis bb
      have : Finite (I.cat.lineField I.base.field.p ℓ).K :=
        Module.finite_of_finite (ZMod I.base.field.p)
      let _ := Fintype.ofFinite (I.cat.lineField I.base.field.p ℓ).K
      have hK : Nat.card (I.cat.lineField I.base.field.p ℓ).K =
          I.base.field.p ^ dimFn I.base.dims (I.s + I.cat.nR + ℓ) := by
        rw [Nat.card_congr bb.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
          ZMod.card, Fintype.card_fin]
      have hfrob : ∀ a : (I.cat.lineField I.base.field.p ℓ).K,
          a ^ I.base.field.p ^ dimFn I.base.dims (I.s + I.cat.nR + ℓ) = a := by
        intro a
        have := FiniteField.pow_card a
        rwa [← Nat.card_eq_fintype_card, hK] at this
      have hgen' : ∀ (g : ℕ) (hg : g < I.base.gens.length) (π : Equiv.Perm (Fin I.base.m))
          (hπ : PermRep I.base.m I.base.gens[g] π),
          IsSemi bb (ρ0 (I.s + I.cat.nR + ℓ) ⟨π, mem_genGroup_of_permRep (List.getElem_mem hg) hπ⟩) :=
        fun g hg π hπ => ⟨_, _, (hgen g hg π hπ).2⟩
      have hS : ∀ M ∈ {M | ∃ h : (rootE r kap I).1.H,
          (blockSub I.base.field.p ((rootE r kap I).1.d (I.s + I.cat.nR + ℓ))
            [I.base.d (I.s + I.cat.nR + ℓ)] 0).map (Matrix.toLin' (ρ' (I.s + I.cat.nR + ℓ) h)) =
            blockSub I.base.field.p ((rootE r kap I).1.d (I.s + I.cat.nR + ℓ))
              [I.base.d (I.s + I.cat.nR + ℓ)] 0 ∧
          M = blockPart [I.base.d (I.s + I.cat.nR + ℓ)] 0 (ρ' (I.s + I.cat.nR + ℓ) h)},
          IsSemi bb M := by
        rintro M ⟨h, -, rfl⟩
        have e1 : blockPart [I.base.d (I.s + I.cat.nR + ℓ)] 0 (ρ' (I.s + I.cat.nR + ℓ) h) =
            ρ' (I.s + I.cat.nR + ℓ) h := blockPart_single _
        rw [e1, hρ'eq]
        exact semilinear_closure bb (ρ0 (I.s + I.cat.nR + ℓ)) hgen' h
      have hle := card_semilinear_le hK hn hfrob bb _ hS
      refine hle.trans ((pow_mul_le_pow_two_mul hpr.two_le).trans (Nat.pow_le_pow_right hpr.pos ?_))
      show 2 * I.base.d (I.s + I.cat.nR + ℓ) ≤ cstab * I.base.dims.sum
      exact Nat.mul_le_mul (by omega) hdsum

/-! ### The bookkeeping -/

theorem kindE_le (f0 : CallSt) (s i : ℕ) : kindE f0 s i ≤ 1 := by
  unfold kindE; split_ifs <;> omega

theorem kindOf_rootE_le (i : ℕ) : kindOf (rootE r kap I) i ≤ 1 := by
  by_cases hi : i < I.base.dims.length
  · rw [kindOf_rootE hi]; exact kindE_le _ _ _
  · rw [kindOf_rootE_ge (by omega)]; omega

/-- A factor of a summand of the instance names a module that occurs in the tensor module. -/
theorem usedB_of_mem {c : Component} (hc : c ∈ I.base.shape) {x : Factor} (hx : x ∈ c) :
    usedB (rootCall r kap I.base) x.idx = true :=
  usedB_rootCall_iff.2 ⟨c, hc, x, hx, rfl⟩

theorem bookOK_rootE (hI : I.ValidAny r κ β C) (R : RootPar) (hRr : R.r = r) :
    BookOK (rootE r kap I) R := by
  obtain ⟨⟨hpr, hfield, hv⟩, -⟩ := hI
  have hdeg : ∀ c < I.base.shape.length, compLen (rootE r kap I) c ≤ r := by
    intro c hc
    rw [compLen_rootE, List.getD_eq_getElem _ _ hc]
    exact (TensorShape.length_le_degree (List.getElem_mem hc)).trans hv.degree
  have hL : ∀ {α : Type} (g : ℕ → α), ((List.range I.base.dims.length).map g).length =
      nmod (rootE r kap I) := fun g => by simp [nmod_rootE]
  refine ⟨hL _, fun i _ => kindOf_rootE_le i, hL _, fun i hi hk => ?_,
    by show (List.range I.base.dims.length).length = I.base.dims.length; simp,
    by simp [rootE, bookE]; rfl, fun c hc => ?_, fun i hi hk => ?_, fun i hi i' hi' _ _ hp _ _ _ => ?_⟩
  · rw [blocksOf_rootE hi, blocksE, ite_eq_right_of_eq_false _ _ (eq_false (by
      rw [← kindOf_rootE hi, hk]; omega))]
  · have hc' : c < I.base.shape.length := hc
    rw [posList_rootE hc']
    refine ⟨List.length_range, List.nodup_range, fun t ht => ?_⟩
    rw [posOf_rootE hc' ht, hRr]
    exact lt_of_lt_of_le ht (hdeg c hc')
  · have hi' : i < I.base.dims.length := hi
    rw [kindOf_rootE hi'] at hk
    unfold kindE at hk
    split_ifs at hk with hsu
    obtain ⟨c, hc, x, hx, hxi⟩ := usedB_rootCall_iff.1 hsu.2
    obtain ⟨c', hc', rfl⟩ := List.getElem_of_mem hc
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    have hct : t < compLen (rootE r kap I) c' := by
      rw [compLen_rootE, List.getD_eq_getElem _ _ hc']; exact ht
    refine ⟨t, by rw [hRr]; exact lt_of_lt_of_le hct (hdeg c' hc'), c', hc', t, hct, ?_,
      posOf_rootE hc' hct⟩
    rw [facOf_rootE, List.getD_eq_getElem _ _ hc', List.getD_eq_getElem _ _ ht]
    exact hxi
  · rw [parentOf_rootE hi, parentOf_rootE hi'] at hp
    exact hp

/-- **The dimension budget at the root**: every module is counted once. -/
theorem dimBudget_rootE (hkap : 1 ≤ kap) :
    auxDim (rootE r kap I) + kap * vOf (rootE r kap I) ≤ kap * I.base.dims.sum := by
  classical
  set f := rootE r kap I
  have hn : nmod f = I.base.dims.length := rfl
  have himg : (Finset.range (nmod f)).image (parentOf f) = Finset.range (nmod f) := by
    ext ν
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; rw [parentOf_rootE (by rw [← hn]; exact hi)]; exact hi
    · intro hν; exact ⟨ν, hν, parentOf_rootE (by rw [← hn]; exact hν)⟩
  have haux : auxDim f ≤ ∑ i ∈ Finset.range (nmod f), if kindOf f i = 1 then f.1.d i else 0 := by
    unfold auxDim
    rw [himg]
    refine Finset.sum_le_sum fun ν hν => Finset.sup_le fun i hi => ?_
    obtain ⟨hi, hk, hpar⟩ := by simpa using hi
    rw [parentOf_rootE (by rw [← hn]; exact hi)] at hpar
    subst hpar
    rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
  have hv : vOf f = ∑ i ∈ Finset.range (nmod f), if kindOf f i = 0 then f.1.d i else 0 := by
    unfold vOf
    rw [Finset.sum_filter]
  have hsum : ∑ i ∈ Finset.range (nmod f), f.1.d i = I.base.dims.sum := sum_range_getD I.base.dims
  rw [hv, ← hsum, Finset.mul_sum, Finset.mul_sum]
  refine (Nat.add_le_add_right haux _).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have : kindOf f i ≤ 1 := kindOf_rootE_le i
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h
  · simp [h]
  · simp only [h, ite_true, one_ne_zero, ite_false]
    exact Nat.le_mul_of_pos_left _ hkap

/-! ### `transport:hereditary` at the root -/

theorem ssb_mono {B : Type} [Group B] {T T' : ℕ} (h : GroupIso.Deg2.SimpleSectionBound B T)
    (hT : T ≤ T') : GroupIso.Deg2.SimpleSectionBound B T' :=
  fun S _ hS hs hc hn => (h S hS hs hc hn).trans hT

/-- **The joint auxiliary image at the root is alternating-dominant** (`transport:hereditary`,
`transport:alternating-dominance-inherited-control`): it is a quotient of the joint image of the catalogue. -/
theorem hered_rootE (hI : I.ValidAny r κ β C) (hkap : 1 ≤ kap) (hr : 1 ≤ r) (R : RootPar)
    (hRp : R.p = I.base.field.p) (hRd : R.d = I.base.dims.sum) (hC : C ≤ R.Cstar) :
    ∀ ρ, (rootE r kap I).1.RepOK (decFp R.p) ρ →
      GroupIso.Deg2.SimpleSectionBound (auxImage (rootE r kap I) R ρ).range
        (R.p ^ (R.Cstar * R.d)) := by
  obtain ⟨r', p', m', d', L', fb', kap', cstab', Cs, wk⟩ := R
  dsimp only at hRp hRd hC ⊢
  subst hRp hRd
  intro ρ' hρ'
  obtain ⟨ρ0, hρ0, hconj⟩ := rep_rootE hI hkap hr hρ'
  have hcat := hI.catalogue ρ0 hρ0
  have hlay : I.s + I.cat.nR + I.cat.nL = I.base.dims.length := hcat.1
  have hssb := hcat.2.2.2.2.2.2
  have hpr := hI.base.1
  refine ssb_mono (simpleSectionBound_of_ker_le _ _ ?_ hssb) ?_
  · intro h hh0
    have hh := MonoidHom.mem_ker.1 hh0
    refine MonoidHom.mem_ker.2 ?_
    have hh' : ∀ j : Fin (I.cat.nR + I.cat.nL), ρ0 (I.s + j) h = 1 := by
      intro j
      have h2 := congrArg Units.val hh
      simp only [Units.val_one] at h2
      exact congrFun h2 j
    funext i
    unfold auxImage
    rw [MonoidHom.pi_apply, Pi.one_apply]
    split_ifs with hk
    · have hi : (i : ℕ) < I.base.dims.length := i.2
      rw [kindOf_rootE hi] at hk
      unfold kindE at hk
      split_ifs at hk with hsu
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hsu.1
      have hj' : j < I.cat.nR + I.cat.nL := by omega
      ext1
      rw [MonoidHom.coe_toHomUnits, Units.val_one, hconj]
      have := hh' ⟨j, hj'⟩
      simp only at this
      rw [← hj] at this
      rw [this, mul_one, biE_mul_bE hI]
      rfl
    · rfl
  · refine Nat.pow_le_pow_right hpr.pos (Nat.mul_le_mul hC ?_)
    rw [← List.sum_take_add_sum_drop I.base.dims I.s]; omega

/-! ### The invariants of the root call -/

/-- **The size bounds at the root.** -/
theorem sizeOK_rootE (cstab Cstar : ℕ) :
    SizeOK (rootE r kap I) (evalPar r kap cstab Cstar I) := by
  obtain ⟨hlp, hlm, hlb, hlg, hld, hls, hlP, hlN, hlc, hltw⟩ := le_encLen I.base
  have hle := encLen_base_le I
  have hL : (evalPar r kap cstab Cstar I).L = (EvalQTMTInst.enc I).length := rfl
  refine ⟨?_, ?_, ?_, ?_, fun c hc x hx => ?_, ?_, ?_, fun i hi => ?_⟩
  · show I.base.gens.length ≤ _
    rw [hL]; exact (hlg.trans hle).trans (Nat.le_mul_self _)
  · show (I.base.c.map _).length ≤ _
    rw [List.length_map, hL]; exact (hlc.trans hle).trans (Nat.le_mul_self _)
  · show I.base.shape.length ≤ _
    rw [hL]; exact hls.trans hle
  · show I.base.dims.length ≤ _
    rw [hL]; exact (hld.trans hle).trans (Nat.le_add_right _ _)
  · rw [hL]; exact (hltw c hc x hx).trans hle
  · show (I.base.N.map _).length ≤ _
    rw [List.length_map, hL]; exact (hlN.trans hle).trans (Nat.le_add_left _ _)
  · show (I.base.P.map _).length ≤ _
    rw [List.length_map, hL]; exact (hlP.trans hle).trans (Nat.le_add_left _ _)
  · have hi' : i ∈ List.range I.base.dims.length := hi
    rw [List.mem_range] at hi'
    rw [hL]; omega

/-- **The root call satisfies the invariants** (`transport:tree-general`, `deg2:quotient-affine-data`). -/
theorem pre_rootE (hI : I.ValidAny r κ β C) (hkap : 1 ≤ kap) (hr : 1 ≤ r) (hcs : β + 2 ≤ cstab)
    (hC : C ≤ Cstar) : Pre (rootE r kap I) (evalPar r kap cstab Cstar I) := by
  have hf0 := pre_root (cstab := 0) (Cstar := 0) hI.base hkap hr
  have had := invOK_adE (kap := kap) hI (rootPar r kap 0 0 I.base) rfl
  have hval := bcI_valid hf0 had
  refine ⟨hI.base.1, hI.base.2.1, rfl, rfl, hval, bookOK_rootE hI _ rfl,
    auxOK_rootE hI hkap hr _ rfl hcs rfl, dimBudget_rootE hkap,
    fun ρ hρ => (hered_rootE hI hkap hr _ rfl rfl hC ρ hρ).heredGood _ _, sizeOK_rootE cstab Cstar,
    ?_, rfl⟩
  show bnumC r (instE r kap I, bookE r kap I) = _
  rw [bnumC_eq]
  rfl

/-- **The root call has at most two active factors per summand** (`transport:degree-two-evaluation`): the
active factors are the original modules (and catalogue modules that occur in no summand). -/
theorem activeLe2_rootE (hI : I.Valid r κ β C) : ActiveLe2 (rootE r kap I) := by
  intro c hc
  have hc' : c ∈ I.base.shape := hc
  refine le_trans ?_ (hI.active c hc')
  refine filter_length_le_of_imp' c fun x hx h => ?_
  have hx' : x.idx < I.base.dims.length := hI.base.2.2.factors c hc' x hx
  rw [kindOf_rootE hx'] at h
  unfold kindE at h
  by_cases hsu : I.s ≤ x.idx ∧ usedB (rootCall r kap I.base) x.idx = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsu)] at h; simp at h
  · have := usedB_of_mem (r := r) (kap := kap) hc' hx
    simp only [this, and_true, not_le] at hsu
    exact decide_eq_true hsu

/-- **Answers for the root call are answers for the instance.** -/
theorem spec_of_post_rootE (hI : I.ValidAny r κ β C) (hkap : 1 ≤ kap) (hr : 1 ≤ r)
    (hcs : β + 2 ≤ cstab) (hC : C ≤ Cstar) {out : TransOut}
    (h : Post (rootE r kap I) (evalPar r kap cstab Cstar I) out) : I.base.SpecFp out := by
  intro ρ hρ ch hch
  have hf0 := pre_root (cstab := 0) (Cstar := 0) hI.base hkap hr
  have had := invOK_adE (kap := kap) hI (rootPar r kap 0 0 I.base) rfl
  have hpre := pre_rootE hI hkap hr hcs hC
  have htr := tr_eq_trans hpre (bcI_rep hf0 had hρ) (bcI_cocycle hf0 had hch)
  have htr' := bcI_trans (ρ := ρ) (ch := ch) hf0 had
  have h1 := h.1
  rw [htr] at h1
  have e : I.base.Trans (decFp I.base.field.p) ρ ch =
      (bcCall (rootCall r kap I.base) (adE I)).1.Trans (decFp I.base.field.p) (conjRepI had ρ)
        (fun h => (tInvM (rootPar r kap 0 0 I.base) (rootCall r kap I.base) (adE I)).mulVec
          (ch h)) := htr'.symm
  rw [e]
  exact h1

end GroupIso.Deg2.W4Eval
