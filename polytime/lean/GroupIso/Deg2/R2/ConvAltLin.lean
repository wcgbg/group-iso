import GroupIso.Deg2.R2.ConvAltDec

/-!
# The conversion: the linear algebra of the auxiliary presentation of an alternating factor

Case (iii) of Appendix `rewrite:conversion` (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`), with
`thm:alternating-dominant-actions` item 2 (`thm:alternating-dominant-actions`). Under the hypotheses `LinHyp` (the
deleted presentations `ε_α : P_aug ⊗ M_α → B_α` of the blocks `B_α` of the layer modulo
`V_j = span(vs)`, the decomposition of the layer, and `U ∩ V_j = 0` for the block `U` of the
converted factor), the matrices of `altCore` satisfy:

* `q_ymat`: `Q · Ymat = Q`;
* `mem_ysp_iff`: `Y = span(Yb) = {y | every y_α ∈ P_aug ⊗ M_α} = range Ymat`;
* `q_surj`: `Q` is onto (`DeletedPresentation.onto`);
* `n_le`: `n ≤ 3 e`: the kernel of `Q` lies in the span of the last letters and the constant
  tensors (`DeletedPresentation.ker`), of dimension `2 Σ m_α`, and `a_α ≥ 5`;
* `presLin`: the linear fields of `PresOK` (`QS`, `S_mem`, `W_le`, `le_W`, the lengths).

Everything here is proved.
-/

namespace GroupIso.W4Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Matrix GroupIso.Deg2.Alg2
  GroupIso.Deg2.R2bStruct

variable {p : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v

/-- The map `ε_α`. -/
noncomputable abbrev epsB (p d : ℕ) (blks : List Blk) (α : ℕ) :
    Tens p (aB blks α) (mB blks α) →ₗ[ZMod p] Vec p d :=
  tensLin p d (aB blks α) (mB blks α) (EB blks α)

/-- **The linear hypotheses** of case (iii): `F = V_j = span(vs)`, `U` the coordinates
`[off, off + e)` of `F_p^d`, and the blocks `B_α` of the layer with their deleted presentations. -/
structure LinHyp (p d off e : ℕ) (vs : List FVec) (blks : List Blk)
    (Bk : ℕ → Submodule (ZMod p) (Vec p d)) : Prop where
  hoe : off + e ≤ d
  apos : ∀ α < blks.length, 5 ≤ aB blks α
  mpos : ∀ α < blks.length, 0 < mB blks α
  maps : ∀ α < blks.length, ∀ Y : Tens p (aB blks α) (mB blks α), InAug Y →
    epsB p d blks α Y ∈ Bk α
  onto : ∀ α < blks.length, ∀ w ∈ Bk α, ∃ Y : Tens p (aB blks α) (mB blks α), InAug Y ∧
    w - epsB p d blks α Y ∈ spanVecs (decFp p) d vs
  ker : ∀ α < blks.length, ∀ Y : Tens p (aB blks α) (mB blks α), InAug Y →
    (epsB p d blks α Y ∈ spanVecs (decFp p) d vs ↔ IsConstT Y)
  bk_le : ∀ α < blks.length, Bk α ≤ spanVecs (decFp p) d vs ⊔ LinearMap.range (embed (p := p) d off e)
  ub_le : LinearMap.range (embed (p := p) d off e) ≤
    spanVecs (decFp p) d vs ⊔ ⨆ α : Fin blks.length, Bk α
  indep : ∀ α < blks.length,
    Bk α ⊓ (spanVecs (decFp p) d vs ⊔ ⨆ (β : Fin blks.length) (_ : (β : ℕ) ≠ α), Bk β) ≤
      spanVecs (decFp p) d vs
  disj : LinearMap.range (embed (p := p) d off e) ⊓ spanVecs (decFp p) d vs = ⊥

variable {d off e : ℕ} {vs : List FVec} {blks : List Blk} {Bk : ℕ → Submodule (ZMod p) (Vec p d)}

variable [hp : Fact p.Prime]

local notation "Qm'" => decMat (decFp p) e (nB blks) (qB p d off e vs blks)
local notation "Ym'" => decMat (decFp p) (nB blks) (nB blks) (ymB p blks)
local notation "rs" α => restrE (aB blks) (mB blks) (nB blks) α

/-- The vectors of `Y`: every block part is in the augmentation part. -/
def InYB (blks : List Blk) (y : Fin (nB blks) → ZMod p) : Prop :=
  ∀ α : Fin blks.length, InAug (restrE (aB blks) (mB blks) (nB blks) α y)

namespace LinHyp

variable (h : LinHyp p d off e vs blks Bk)
include h

omit hp in
theorem apos' (α : ℕ) (hα : α < blks.length) : 0 < aB blks α := by have := h.apos α hα; omega

theorem hproj : ∀ α < blks.length, ∀ Y : Tens p (aB blks α) (mB blks α), InAug Y →
    epsB p d blks α Y ∈ spanVecs (decFp p) d vs ⊔ LinearMap.range (embed (p := p) d off e) :=
  fun α hα Y hY => h.bk_le α hα (h.maps α hα Y hY)

theorem qx (x : Fin (nB blks) → ZMod p) :
    embed (p := p) d off e (Qm' *ᵥ x) -
      ∑ α : Fin blks.length, epsB p d blks α (augL p (aB blks α) (mB blks α) ((rs α) x)) ∈
      spanVecs (decFp p) d vs :=
  qB_mulVec vs blks h.apos' h.hproj x

/-- `emb` is injective modulo `V_j` on the block `U`. -/
theorem emb_eq_of_mem (u v : Fin e → ZMod p)
    (huv : embed (p := p) d off e u - embed (p := p) d off e v ∈ spanVecs (decFp p) d vs) :
    u = v := by
  have hin : embed (p := p) d off e (u - v) ∈
      LinearMap.range (embed (p := p) d off e) ⊓ spanVecs (decFp p) d vs :=
    ⟨LinearMap.mem_range_self _ _, by rw [map_sub]; exact huv⟩
  rw [h.disj, Submodule.mem_bot] at hin
  exact sub_eq_zero.1 (embed_injective (p := p) h.hoe (by rw [hin, map_zero]))

omit hp h in
theorem nB_oo : oo (aB blks) (mB blks) blks.length = nB blks := (nB_eq blks).symm

/-- **`Q · Ymat = Q`.** -/
theorem q_ymat : Qm' * Ym' = Qm' := by
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  refine h.emb_eq_of_mem _ _ ?_
  have h1 := h.qx (Ym' *ᵥ x)
  have h2 := h.qx x
  have e1 : ∀ α : Fin blks.length, augL p (aB blks α) (mB blks α) ((rs α) (Ym' *ᵥ x)) =
      augL p (aB blks α) (mB blks α) ((rs α) x) := by
    intro α
    rw [ymB_mulVec blks h.apos' x, map_sum, Finset.sum_eq_single α, restrE_locE_self (nB_oo (blks := blks)) α.2,
      augL_augL (h.apos' α α.2)]
    · intro β _ hβ
      rw [restrE_locE_ne (nB_oo (blks := blks)) β.2 α.2 (fun e => hβ (Fin.ext e))]
    · simp
  simp only [e1] at h1
  have := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at this

theorem restrE_ymat (x : Fin (nB blks) → ZMod p) (α : Fin blks.length) :
    (rs α) (Ym' *ᵥ x) = augL p (aB blks α) (mB blks α) ((rs α) x) := by
  rw [ymB_mulVec blks h.apos' x, map_sum, Finset.sum_eq_single α, restrE_locE_self (nB_oo (blks := blks)) α.2]
  · intro β _ hβ
    rw [restrE_locE_ne (nB_oo (blks := blks)) β.2 α.2 (fun e => hβ (Fin.ext e))]
  · simp

omit hp h in
theorem ybB_length : (ybB p blks).length = nB blks := by
  rw [ybB, show (ybBlk p (nB blks)) = fun o b => (List.range (szB b)).map fun c =>
    diffV p (nB blks) (o + c) (o + (b.1 - 1) * b.2.1 + c % b.2.1) from rfl]
  rw [len_flatMap_szB blks blks.length le_rfl
    (fun β b c => diffV p (nB blks) (offB blks β + c) (offB blks β + (b.1 - 1) * b.2.1 +
      c % b.2.1)), nB_eq]

omit h in
theorem spanVecs_cols_eq_range {r : ℕ} (cols : List FVec) (hlen : cols.length = r) :
    spanVecs (decFp p) r cols =
      LinearMap.range (decMat (decFp p) r r (colMatR p r r cols)).mulVecLin := by
  rw [Matrix.range_mulVecLin, spanVecs_eq_span_range]
  congr 1
  ext w
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨⟨k, by omega⟩, ?_⟩
    funext i
    rw [Matrix.col_apply, decMat_colMatR, List.getD_eq_getElem _ _ (by simp)]
    rfl
  · rintro ⟨c, rfl⟩
    refine ⟨⟨c, by omega⟩, ?_⟩
    funext i
    rw [Matrix.col_apply, decMat_colMatR, List.getD_eq_getElem _ _ (by omega)]
    rfl

/-- **`Y = span(Yb) = range Ymat = {y | y_α ∈ P_aug ⊗ M_α}`.** -/
theorem mem_ysp_iff (y : Fin (nB blks) → ZMod p) :
    y ∈ spanVecs (decFp p) (nB blks) (ybB p blks) ↔ InYB blks y := by
  rw [spanVecs_cols_eq_range _ ybB_length]
  constructor
  · rintro ⟨x, rfl⟩ α
    rw [Matrix.mulVecLin_apply]
    show InAug ((rs α) (Ym' *ᵥ x))
    rw [h.restrE_ymat]
    exact inAug_augL (h.apos' α α.2) _
  · intro hy
    refine ⟨y, ?_⟩
    rw [Matrix.mulVecLin_apply]
    show Ym' *ᵥ y = y
    rw [ymB_mulVec blks h.apos' y]
    conv_rhs => rw [eq_sum_locE (nB_oo (blks := blks)) y]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [augL_of_inAug (h.apos' α α.2) (hy α)]

omit h in
theorem mem_ysp_range (y : Fin (nB blks) → ZMod p) :
    y ∈ spanVecs (decFp p) (nB blks) (ybB p blks) ↔ ∃ x, Ym' *ᵥ x = y := by
  rw [spanVecs_cols_eq_range _ ybB_length]
  rfl

theorem qx_locE (α : ℕ) (hα : α < blks.length) (Y : Tens p (aB blks α) (mB blks α)) :
    embed (p := p) d off e (Qm' *ᵥ locE (aB blks) (mB blks) (nB blks) α Y) -
      epsB p d blks α (augL p (aB blks α) (mB blks α) Y) ∈ spanVecs (decFp p) d vs := by
  have := h.qx (locE (aB blks) (mB blks) (nB blks) α Y)
  rwa [Finset.sum_eq_single ⟨α, hα⟩, restrE_locE_self (nB_oo (blks := blks)) hα] at this
  · intro β _ hβ
    rw [restrE_locE_ne (nB_oo (blks := blks)) hα β.2 (fun e => hβ (Fin.ext e.symm)), map_zero, map_zero]
  · simp

/-- **`Q` is onto** (`DeletedPresentation.onto`). -/
theorem q_surj (u : Fin e → ZMod p) : ∃ x, Qm' *ᵥ x = u := by
  have hu : embed (p := p) d off e u ∈ spanVecs (decFp p) d vs ⊔ ⨆ α : Fin blks.length, Bk α :=
    h.ub_le (LinearMap.mem_range_self _ _)
  -- every vector of the layer is `π^{-1}(Q x)` modulo `V_j`
  have key : ∀ w ∈ spanVecs (decFp p) d vs ⊔ ⨆ α : Fin blks.length, Bk α,
      ∃ x, embed (p := p) d off e (Qm' *ᵥ x) - w ∈ spanVecs (decFp p) d vs := by
    intro w hw
    obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    have hz' : ∃ x, embed (p := p) d off e (Qm' *ᵥ x) - z ∈ spanVecs (decFp p) d vs := by
      refine Submodule.iSup_induction _ (motive := fun z =>
        ∃ x, embed (p := p) d off e (Qm' *ᵥ x) - z ∈ spanVecs (decFp p) d vs) hz ?_ ?_ ?_
      · intro α w hw
        obtain ⟨Y, hY, hYw⟩ := h.onto α α.2 w hw
        refine ⟨locE (aB blks) (mB blks) (nB blks) α Y, ?_⟩
        have h1 := h.qx_locE α α.2 Y
        rw [augL_of_inAug (h.apos' α α.2) hY] at h1
        have := Submodule.sub_mem _ h1 hYw
        rwa [sub_sub_sub_cancel_right] at this
      · exact ⟨0, by simp⟩
      · rintro z₁ z₂ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩
        refine ⟨x₁ + x₂, ?_⟩
        rw [Matrix.mulVec_add, map_add, add_sub_add_comm]
        exact Submodule.add_mem _ h₁ h₂
    obtain ⟨x, hx⟩ := hz'
    refine ⟨x, ?_⟩
    rw [sub_add_eq_sub_sub_swap]
    exact Submodule.sub_mem _ hx hv
  obtain ⟨x, hx⟩ := key _ hu
  exact ⟨x, h.emb_eq_of_mem _ _ hx⟩

/-- In the kernel of `Q`, each block part projects to a constant tensor. -/
theorem ker_const {x : Fin (nB blks) → ZMod p} (hx : Qm' *ᵥ x = 0) (α : Fin blks.length) :
    IsConstT (augL p (aB blks α) (mB blks α) ((rs α) x)) := by
  set w : Fin blks.length → Vec p d := fun β =>
    epsB p d blks β (augL p (aB blks β) (mB blks β) ((rs β) x))
  have hw : ∀ β : Fin blks.length, w β ∈ Bk β := fun β =>
    h.maps β β.2 _ (inAug_augL (h.apos' β β.2) _)
  have hsum : ∑ β, w β ∈ spanVecs (decFp p) d vs := by
    have := h.qx x
    rw [hx, map_zero, zero_sub] at this
    simpa using (spanVecs (decFp p) d vs).neg_mem this
  have hα : w α ∈ spanVecs (decFp p) d vs := by
    refine h.indep α α.2 ⟨hw α, ?_⟩
    have e : w α = ∑ β, w β - ∑ β ∈ Finset.univ.erase α, w β := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α), add_sub_cancel_right]
    rw [e]
    refine Submodule.sub_mem _ (Submodule.mem_sup_left hsum) (Submodule.mem_sup_right ?_)
    refine Submodule.sum_mem _ fun β hβ => ?_
    have hne : (β : ℕ) ≠ α := fun e => (Finset.mem_erase.1 hβ).1 (Fin.ext e)
    exact Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hne (hw β))
  exact (h.ker α α.2 _ (inAug_augL (h.apos' α α.2) _)).1 hα

/-- **`n ≤ 3 e`** (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`). -/
theorem n_le : nB blks ≤ 3 * e := by
  classical
  -- the kernel of `Q` lies in a span of `2 Σ m_α` vectors
  let ι := (Σ α : Fin blks.length, Fin (mB blks α)) × Bool
  let b : ι → (Fin (nB blks) → ZMod p) := fun t =>
    if t.2 then locE (aB blks) (mB blks) (nB blks) t.1.1
      (tsingle (lastL (h.apos' t.1.1 t.1.1.2)) t.1.2)
    else locE (aB blks) (mB blks) (nB blks) t.1.1 (fun _ k => if k = t.1.2 then 1 else 0)
  have hker : LinearMap.ker (Matrix.mulVecLin Qm') ≤ Submodule.span (ZMod p) (Set.range b) := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    rw [eq_sum_locE (nB_oo (blks := blks)) x]
    refine Submodule.sum_mem _ fun α _ => ?_
    have ha := h.apos' α α.2
    set X := (rs α) x
    rw [show X = (X - augL p (aB blks α) (mB blks α) X) + augL p (aB blks α) (mB blks α) X by
      abel, map_add]
    refine Submodule.add_mem _ ?_ ?_
    · -- the last letter
      have e : X - augL p (aB blks α) (mB blks α) X =
          ∑ k, (X - augL p (aB blks α) (mB blks α) X) (lastL ha) k • tsingle (lastL ha) k := by
        conv_lhs => rw [tens_eq_sum (X - augL p (aB blks α) (mB blks α) X)]
        rw [Finset.sum_eq_single (lastL ha)]
        · intro l _ hl
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [sub_augL_first X l (by
            have : (l : ℕ) ≠ aB blks α - 1 := fun e => hl (Fin.ext e)
            omega) k, zero_smul]
        · simp
      rw [e, map_sum]
      exact Submodule.sum_mem _ fun k _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨α, k⟩, true), by simp [b]⟩)
    · -- the constant part
      have hc := h.ker_const hx α
      have e : augL p (aB blks α) (mB blks α) X =
          ∑ k, augL p (aB blks α) (mB blks α) X ⟨0, ha⟩ k •
            (fun _ k' => if k' = k then 1 else 0 : Tens p (aB blks α) (mB blks α)) := by
        funext l k'
        rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single k']
        · rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ite_eq_left rfl, mul_one]
          exact hc k' l ⟨0, ha⟩
        · intro k _ hk; simp [Ne.symm hk]
        · simp
      rw [e, map_sum]
      exact Submodule.sum_mem _ fun k _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨α, k⟩, false), by simp [b]⟩)
  have hdim : Module.finrank (ZMod p) (LinearMap.ker (Matrix.mulVecLin Qm')) ≤ 2 * ∑ α : Fin blks.length,
      mB blks α := by
    calc Module.finrank (ZMod p) (LinearMap.ker (Matrix.mulVecLin Qm'))
        ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range b)) :=
          Submodule.finrank_mono hker
      _ ≤ Fintype.card ι := finrank_range_le_card b
      _ = 2 * ∑ α : Fin blks.length, mB blks α := by
          simp [ι, Fintype.card_prod, Fintype.card_sigma, mul_comm]
  have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Qm')
  have hrange : LinearMap.range (Matrix.mulVecLin Qm') = ⊤ := by
    refine LinearMap.range_eq_top.2 fun u => ?_
    obtain ⟨x, hx⟩ := h.q_surj u
    exact ⟨x, hx⟩
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
  have hn : nB blks = ∑ α : Fin blks.length, aB blks α * mB blks α := by
    rw [nB_eq, oo, Finset.sum_range]
  have h5 : 5 * ∑ α : Fin blks.length, mB blks α ≤ nB blks := by
    rw [hn, Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => Nat.mul_le_mul_right _ (h.apos α α.2)
  omega

end LinHyp

/-! ### The section and the annihilator -/

/-- The solutions `x_t` of `Q x_t = e_t`, as columns. -/
noncomputable def solMat (p e n : ℕ) (Q : FMat) : Matrix (Fin n) (Fin e) (ZMod p) :=
  Matrix.of fun i t => decVec (decFp p) n (solCol p e n Q t) i

theorem decMat_sB (n : ℕ) (Q Ym : FMat) :
    decMat (decFp p) n e (sB p e n Q Ym) = decMat (decFp p) n n Ym * solMat p e n Q := by
  ext i t
  rw [sB, decMat_colMatR, FpA.getD_map_range _ _ t.2, FpA.decVec_matVecP, Matrix.mulVec,
    Matrix.mul_apply]
  simp only [dotProduct, solMat, Matrix.of_apply]

theorem decMat_mulVec_row {r n : ℕ} (K : FMat) (hK : K.length = r) (w : Fin n → ZMod p)
    (i : Fin r) : (decMat (decFp p) r n K *ᵥ w) i = (V[n] (K[i]'(by omega))) ⬝ᵥ w := by
  simp only [Matrix.mulVec, dotProduct, decMat, decVec]
  rw [List.getD_eq_getElem _ _ (by omega)]
  rfl

omit hp in
theorem wbB_length (n : ℕ) (K : FMat) : (wbB p n K).length = n := by
  simp [wbB]

namespace LinHyp

variable (h : LinHyp p d off e vs blks Bk)
include h

/-- **The section**: `Q S = 1`. -/
theorem qs : Qm' * decMat (decFp p) (nB blks) e (sB p e (nB blks) (qB p d off e vs blks)
    (ymB p blks)) = 1 := by
  rw [decMat_sB, ← Matrix.mul_assoc, h.q_ymat]
  ext r t
  rw [Matrix.mul_apply]
  have hsol : ∃ x, FpLA.solve p e (nB blks) (qB p d off e vs blks) (FpA.unitV e t) = some x := by
    rcases hs : FpLA.solve p e (nB blks) (qB p d off e vs blks) (FpA.unitV e t) with _ | x
    · obtain ⟨y, hy⟩ := h.q_surj (Pi.single t 1)
      exact absurd ⟨y, by rw [hy, FpA.decVec_unitV _ _ t.2]⟩
        ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
    · exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := hsol
  have hQx := (FpLA.solve_some hx).1
  rw [FpA.decVec_unitV _ _ t.2] at hQx
  have := congrFun hQx r
  simp only [Matrix.mulVec, dotProduct] at this
  simp only [solMat, Matrix.of_apply, solCol, hx, Option.getD_some]
  rw [this, Pi.single_apply, Matrix.one_apply]

omit h in
/-- **The section maps into `Y`.** -/
theorem s_mem (v : Fin e → ZMod p) :
    decMat (decFp p) (nB blks) e (sB p e (nB blks) (qB p d off e vs blks) (ymB p blks)) *ᵥ v ∈
      spanVecs (decFp p) (nB blks) (ybB p blks) := by
  rw [decMat_sB, ← Matrix.mulVec_mulVec, mem_ysp_range]
  exact ⟨_, rfl⟩

/-- The rows of `K` span `Y ∩ ker Q`. -/
theorem span_kmat :
    Submodule.span (ZMod p) {w | ∃ v ∈ kmatB p e (nB blks) (qB p d off e vs blks) (ymB p blks),
        (V[nB blks] v) = w} =
      spanVecs (decFp p) (nB blks) (ybB p blks) ⊓ LinearMap.ker (Matrix.mulVecLin Qm') := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    rw [FpA.decVec_matVecP]
    refine ⟨(mem_ysp_range (blks := blks) _).2 ⟨_, rfl⟩, ?_⟩
    have hk : (V[nB blks] x) ∈ spanVecs (decFp p) (nB blks)
        (FpLA.kernel p e (nB blks) (qB p d off e vs blks)) := Submodule.subset_span ⟨x, hx, rfl⟩
    rw [FpLA.kernel_span] at hk
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      h.q_ymat]
    exact hk
  · rintro y ⟨hy, hq⟩
    obtain ⟨x, rfl⟩ := (mem_ysp_range (blks := blks) y).1 hy
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      h.q_ymat] at hq
    have hx : x ∈ spanVecs (decFp p) (nB blks) (FpLA.kernel p e (nB blks) (qB p d off e vs blks)) := by
      rw [FpLA.kernel_span]; exact hq
    have : Submodule.map (Matrix.mulVecLin Ym') (spanVecs (decFp p) (nB blks)
        (FpLA.kernel p e (nB blks) (qB p d off e vs blks))) ≤ Submodule.span (ZMod p)
          {w | ∃ v ∈ kmatB p e (nB blks) (qB p d off e vs blks) (ymB p blks),
            (V[nB blks] v) = w} := by
      rw [spanVecs, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨_, List.mem_map.2 ⟨v, hv, rfl⟩, ?_⟩
      rw [FpA.decVec_matVecP]
      rfl
    exact this ⟨x, hx, rfl⟩

omit h in
theorem wsp_eq : spanVecs (decFp p) (nB blks) (wbB p (nB blks)
    (kmatB p e (nB blks) (qB p d off e vs blks) (ymB p blks))) =
    LinearMap.ker (decMat (decFp p) (kmatB p e (nB blks) (qB p d off e vs blks) (ymB p blks)).length
      (nB blks) (kmatB p e (nB blks) (qB p d off e vs blks) (ymB p blks))).mulVecLin := by
  set K := kmatB p e (nB blks) (qB p d off e vs blks) (ymB p blks)
  have hlen : (FpLA.kernel p K.length (nB blks) K).length ≤ nB blks := by
    have := (FpLA.kernel_linearIndependent (p := p) K.length (nB blks) K).fintype_card_le_finrank
    simpa using this
  rw [← FpLA.kernel_span, wbB, List.take_append, List.take_of_length_le hlen]
  apply le_antisymm
  · rw [spanVecs, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rcases List.mem_append.1 hv with hv | hv
    · exact Submodule.subset_span ⟨v, hv, rfl⟩
    · have := List.mem_of_mem_take hv
      rw [List.mem_replicate] at this
      rw [this.2, FpA.decVec_normVecP, FpA.decVec_nil]
      exact Submodule.zero_mem _
  · rw [spanVecs, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact Submodule.subset_span ⟨v, List.mem_append_left _ hv, rfl⟩

/-- **The listed vectors annihilate `K = Y ∩ ker q`.** -/
theorem w_le (w : Fin (nB blks) → ZMod p)
    (hw : w ∈ spanVecs (decFp p) (nB blks) (wbB p (nB blks)
      (kmatB p e (nB blks) (qB p d off e vs blks) (ymB p blks))))
    (y : Fin (nB blks) → ZMod p) (hy : y ∈ spanVecs (decFp p) (nB blks) (ybB p blks))
    (hq : Qm' *ᵥ y = 0) : w ⬝ᵥ y = 0 := by
  set K := kmatB p e (nB blks) (qB p d off e vs blks) (ymB p blks)
  rw [wsp_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
  have hyK : y ∈ Submodule.span (ZMod p) {w | ∃ v ∈ K, (V[nB blks] v) = w} := by
    rw [h.span_kmat]; exact ⟨hy, hq⟩
  clear hy hq
  induction hyK using Submodule.span_induction with
  | mem y hy' =>
    obtain ⟨v, hv, rfl⟩ := hy'
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hv
    have := congrFun hw ⟨r, hr⟩
    rw [decMat_mulVec_row K rfl] at this
    rw [dotProduct_comm]
    exact this
  | zero => simp
  | add y z _ _ ihy ihz => rw [dotProduct_add, ihy, ihz, add_zero]
  | smul c y _ ihy => rw [dotProduct_smul, ihy, smul_zero]

/-- **... and span its annihilator.** -/
theorem le_w (w : Fin (nB blks) → ZMod p)
    (hw : ∀ y ∈ spanVecs (decFp p) (nB blks) (ybB p blks), Qm' *ᵥ y = 0 → w ⬝ᵥ y = 0) :
    w ∈ spanVecs (decFp p) (nB blks) (wbB p (nB blks)
      (kmatB p e (nB blks) (qB p d off e vs blks) (ymB p blks))) := by
  set K := kmatB p e (nB blks) (qB p d off e vs blks) (ymB p blks)
  rw [wsp_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext r
  rw [decMat_mulVec_row K rfl, Pi.zero_apply, dotProduct_comm]
  have hmem : (V[nB blks] (K[r]'r.2)) ∈ spanVecs (decFp p) (nB blks) (ybB p blks) ⊓
      LinearMap.ker (Matrix.mulVecLin Qm') := by
    rw [← h.span_kmat]
    exact Submodule.subset_span ⟨_, List.getElem_mem _, rfl⟩
  exact hw _ hmem.1 hmem.2

end LinHyp

end GroupIso.W4Convert
