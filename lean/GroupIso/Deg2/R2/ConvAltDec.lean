import GroupIso.Deg2.R2.ConvAltAlg
import GroupIso.Deg2.R2.ConvAltTens

/-!
# The conversion: decoding the auxiliary presentation of an alternating factor

Case (iii) of Appendix `rewrite:conversion` (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`). The list-level data of
`altCore` (`Deg2/R2/ConvAltAlg.lean`) read in the tensor coordinates of `Deg2/R2/ConvAltTens.lean`:
for the block records `blks` (`a_α = (blks.getD α _).1`, `m_α`, `ε_α`),

* `nB_eq`, `offB_eq`: `n = Σ a_α m_α` and the offsets are `oo`;
* `colMatR_single`: the columns of a listed column matrix;
* `ymB_mulVec`: `Ymat x = Σ_α ι_α (augL x_α)`, the projection to `Y`;
* `qB_mulVec`: `π^{-1} (Q x) ≡ Σ_α ε_α (augL x_α)` modulo `V_j`.

Everything here is proved.
-/

namespace GroupIso.W4Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Matrix GroupIso.Deg2.Alg2
  GroupIso.Deg2.R2bStruct

variable {p : ℕ} [hp : Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v

/-! ### The layout of the blocks -/

/-- The letters of the block `α`. -/
abbrev aB (blks : List Blk) (α : ℕ) : ℕ := (blks.getD α (0, 0, [])).1
/-- The multiplicity of the block `α`. -/
abbrev mB (blks : List Blk) (α : ℕ) : ℕ := (blks.getD α (0, 0, [])).2.1
/-- The matrix of `ε_α`. -/
abbrev EB (blks : List Blk) (α : ℕ) : FMat := (blks.getD α (0, 0, [])).2.2

omit hp in
theorem flatMap_eq_range {β γ : Type*} (l : List β) (g : β → List γ) (x : β) :
    l.flatMap g = (List.range l.length).flatMap fun α => g (l.getD α x) := by
  conv_lhs => rw [show l = (List.range l.length).map fun α => l.getD α x from
    List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getElem?_eq_getElem h1]]
  rw [List.flatMap_map]

omit hp in
theorem offB_eq (blks : List Blk) {α : ℕ} (hα : α ≤ blks.length) :
    offB blks α = oo (aB blks) (mB blks) α := by
  unfold offB oo
  induction α with
  | zero => simp
  | succ α ih =>
    rw [List.take_add_one, List.flatMap_append, List.length_append, ih (by omega),
      Finset.sum_range_succ, List.getElem?_eq_getElem (by omega)]
    simp [szB, aB, mB, List.getElem?_eq_getElem (show α < blks.length by omega)]

omit hp in
theorem nB_eq (blks : List Blk) : nB blks = oo (aB blks) (mB blks) blks.length := by
  rw [← offB_eq blks le_rfl, offB, List.take_length, nB]

omit hp in
theorem len_flatMap_szB (blks : List Blk) (α : ℕ) (hα : α ≤ blks.length)
    (g : ℕ → Blk → ℕ → FVec) :
    ((List.range α).flatMap fun β =>
      (List.range (szB (blks.getD β (0, 0, [])))).map (g β (blks.getD β (0, 0, [])))).length =
      oo (aB blks) (mB blks) α := by
  rw [← offB_eq blks hα, offB]
  induction α with
  | zero => simp
  | succ α ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega),
      List.take_add_one, List.flatMap_append, List.length_append,
      List.getElem?_eq_getElem (by omega)]
    simp only [List.length_map, List.length_range, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Option.toList_some, List.length_replicate]
    rw [List.getD_eq_getElem _ _ (show α < blks.length by omega)]

/-- The coordinate `c` of `R` in the block `α`, letter `l`, entry `k`. -/
theorem getD_flatMap_blk (blks : List Blk) (g : ℕ → Blk → ℕ → FVec) {α : ℕ}
    (hα : α < blks.length) (l : Fin (aB blks α)) (k : Fin (mB blks α)) :
    ((List.range blks.length).flatMap fun β =>
      (List.range (szB (blks.getD β (0, 0, [])))).map (g β (blks.getD β (0, 0, [])))).getD
        (oo (aB blks) (mB blks) α + finProdFinEquiv (l, k)) [] =
      g α (blks.getD α (0, 0, [])) (finProdFinEquiv (l, k)) := by
  have hlt : (finProdFinEquiv (l, k) : ℕ) < szB (blks.getD α (0, 0, [])) :=
    (finProdFinEquiv (l, k)).2
  rw [← len_flatMap_szB blks α hα.le g,
    getD_flatMap_range (fun β => (List.range (szB (blks.getD β (0, 0, [])))).map
      (g β (blks.getD β (0, 0, [])))) [] _ α _ hα (by simpa using hlt),
    FpA.getD_map_range _ _ hlt]

/-! ### Columns -/

theorem decMat_colMatR (r c : ℕ) (cols : List FVec) (i : Fin r) (k : Fin c) :
    decMat (decFp p) r c (colMatR p r c cols) i k = (V[r] (cols.getD k [])) i := by
  simp only [decMat, colMatR]
  rw [FpA.getD_map_range _ _ i.2, FpA.getD_map_range _ _ k.2, FpA.decFp_singleton, FpA.cast_md]
  rfl

theorem colMatR_single (r c : ℕ) (cols : List FVec) (k : Fin c) :
    decMat (decFp p) r c (colMatR p r c cols) *ᵥ Pi.single k 1 = V[r] (cols.getD k []) := by
  rw [Matrix.mulVec_single_one]
  funext i
  rw [Matrix.col_apply, decMat_colMatR]

theorem colMatR_wf (r c : ℕ) (cols : List FVec) : WellFormedMat p 1 r c (colMatR p r c cols) := by
  refine ⟨by simp [colMatR], fun x hx => ?_⟩
  simp only [colMatR, List.mem_map, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  refine ⟨by simp, fun y hy => ?_⟩
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨k, -, rfl⟩ := hy
  exact ⟨rfl, fun z hz => by
    simp only [List.mem_singleton] at hz
    exact hz ▸ FpA.md_lt _⟩

theorem flattenT_tsingle {a m : ℕ} (l : Fin a) (k : Fin m) :
    flattenT (tsingle l k : Tens p a m) = Pi.single (finProdFinEquiv (l, k)) 1 := by
  funext c
  obtain ⟨⟨l', k'⟩, rfl⟩ := finProdFinEquiv.surjective c
  rw [flattenT_apply', tsingle_apply]
  by_cases h : l' = l ∧ k' = k
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [ite_eq_right h, Pi.single_eq_of_ne]
    intro h'
    exact h (by simpa [Prod.ext_iff] using finProdFinEquiv.injective h')

theorem locE_tsingle (a m : ℕ → ℕ) {n k : ℕ} (hn : oo a m k = n) {α : ℕ} (hα : α < k)
    (l : Fin (a α)) (k' : Fin (m α)) :
    locE a m n α (tsingle l k' : Tens p (a α) (m α)) =
      Pi.single ⟨oo a m α + finProdFinEquiv (l, k'), by
        have := oo_add_le a m hα; have := (finProdFinEquiv (l, k')).2; omega⟩ 1 := by
  have hle := oo_add_le a m hα
  have hlt := (finProdFinEquiv (l, k')).2
  rw [locE, LinearMap.comp_apply, flattenL_apply, flattenT_tsingle,
    GroupIso.W4Convert.embed_single (p := p) (by omega)]

/-- **Two linear maps agreeing on the unit tensors of all summands are equal.** -/
theorem ext_locE (a m : ℕ → ℕ) {n k : ℕ} (hn : oo a m k = n) {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] (A B : (Fin n → ZMod p) →ₗ[ZMod p] W)
    (h : ∀ α < k, ∀ (l : Fin (a α)) (k' : Fin (m α)),
      A (locE a m n α (tsingle l k' : Tens p (a α) (m α))) =
        B (locE a m n α (tsingle l k' : Tens p (a α) (m α)))) : A = B := by
  refine LinearMap.ext fun x => ?_
  rw [eq_sum_locE (p := p) hn x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [tens_eq_sum (restrE a m n α x)]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [h α α.2 l k']

/-- The same for membership of the difference in a submodule. -/
theorem sub_mem_of_locE (a m : ℕ → ℕ) {n k : ℕ} (hn : oo a m k = n) {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] (A B : (Fin n → ZMod p) →ₗ[ZMod p] W) (S : Submodule (ZMod p) W)
    (h : ∀ α < k, ∀ (l : Fin (a α)) (k' : Fin (m α)),
      A (locE a m n α (tsingle l k' : Tens p (a α) (m α))) -
        B (locE a m n α (tsingle l k' : Tens p (a α) (m α))) ∈ S)
    (x : Fin n → ZMod p) : A x - B x ∈ S := by
  rw [eq_sum_locE (p := p) hn x, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine S.sum_mem fun α _ => ?_
  rw [tens_eq_sum (restrE a m n α x)]
  simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  exact S.sum_mem fun l _ => S.sum_mem fun k' _ => S.smul_mem _ (h α α.2 l k')

/-! ### The projection to `Y` -/

theorem decVec_diffV {n x y : ℕ} (hx : x < n) (hy : y < n) :
    (V[n] (diffV p n x y)) = (Pi.single ⟨x, hx⟩ 1 - Pi.single ⟨y, hy⟩ 1 : Fin n → ZMod p) := by
  rw [diffV, FpA.decVec_vecAddP, FpA.decVec_vecNegP, FpA.decVec_unitV _ _ hx,
    FpA.decVec_unitV _ _ hy, sub_eq_add_neg]

theorem finProd_last {a m : ℕ} (ha : 0 < a) (l : Fin a) (k : Fin m) :
    ((a - 1) * m + (finProdFinEquiv (l, k) : ℕ) % m) = finProdFinEquiv (lastL ha, k) := by
  rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  simp only [lastL]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
  ring

theorem finProd_div {a m : ℕ} (l : Fin a) (k : Fin m) :
    (finProdFinEquiv (l, k) : ℕ) / m = l := by
  rw [finProdFinEquiv_apply_val]
  have : 0 < m := lt_of_le_of_lt (Nat.zero_le _) k.2
  rw [Nat.add_mul_div_left _ _ this, Nat.div_eq_of_lt k.2, zero_add]

/-- **`Ymat` is the projection to `Y`**: `Ymat x = Σ_α ι_α (augL x_α)`. -/
theorem ymB_mulVec (blks : List Blk) (hpos : ∀ α < blks.length, 0 < aB blks α)
    (x : Fin (nB blks) → ZMod p) :
    decMat (decFp p) (nB blks) (nB blks) (ymB p blks) *ᵥ x =
      ∑ α : Fin blks.length, locE (aB blks) (mB blks) (nB blks) α
        (augL p (aB blks α) (mB blks α) (restrE (aB blks) (mB blks) (nB blks) α x)) := by
  have hn := (nB_eq blks).symm
  have := ext_locE (p := p) (aB blks) (mB blks) hn
    (decMat (decFp p) (nB blks) (nB blks) (ymB p blks)).mulVecLin
    (∑ α : Fin blks.length, (locE (aB blks) (mB blks) (nB blks) α).comp
      ((augL p (aB blks α) (mB blks α)).comp (restrE (aB blks) (mB blks) (nB blks) α)))
    (fun α hα l k' => by
      rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨α, hα⟩]
      · simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply]
        rw [restrE_locE_self hn hα, locE_tsingle _ _ hn hα, ymB, colMatR_single, ybB,
          show (ybBlk p (nB blks)) = fun o b => (List.range (szB b)).map fun c =>
            diffV p (nB blks) (o + c) (o + (b.1 - 1) * b.2.1 + c % b.2.1) from rfl]
        have hg := getD_flatMap_blk blks (fun β b c => diffV p (nB blks)
            (offB blks β + c) (offB blks β + (b.1 - 1) * b.2.1 + c % b.2.1)) hα l k'
        simp only at hg ⊢
        rw [hg, offB_eq blks hα.le]
        have hle := oo_add_le (aB blks) (mB blks) hα
        have hlt := (finProdFinEquiv (l, k')).2
        have ha := hpos α hα
        rw [add_assoc, show ((blks.getD α (0, 0, [])).1 - 1) * (blks.getD α (0, 0, [])).2.1 +
          (finProdFinEquiv (l, k') : ℕ) % (blks.getD α (0, 0, [])).2.1 =
            finProdFinEquiv (lastL ha, k') from finProd_last ha l k']
        have hlt2 := (finProdFinEquiv (lastL ha, k')).2
        rw [decVec_diffV (by omega) (by omega), augL_tsingle l k' ha]
        split_ifs with hl
        · rw [map_sub, locE_tsingle _ _ hn hα, locE_tsingle _ _ hn hα]
        · have : l = lastL ha := Fin.ext (by simp [lastL]; omega)
          subst this
          rw [sub_self, map_zero]
      · intro β _ hβ
        simp only [LinearMap.comp_apply]
        rw [restrE_locE_ne hn hα β.2 (fun h => hβ (Fin.ext h.symm)), map_zero, map_zero]
      · simp)
  have h2 := congrArg (fun F => F x) this
  simpa using h2

/-! ### The matrix `Q` -/

theorem decVec_ecol (d am c : ℕ) (E : FMat) (hc : c < am) :
    (V[d] (ecol d c E)) = (decMat (decFp p) d am E) *ᵥ Pi.single ⟨c, hc⟩ 1 := by
  rw [Matrix.mulVec_single_one]
  funext r
  simp only [decVec, ecol, Matrix.col_apply, decMat]
  rw [FpA.getD_map_range _ _ r.2]

theorem tensLin_tsingle (d a m : ℕ) (E : FMat) (l : Fin a) (k : Fin m) :
    tensLin p d a m E (tsingle l k) = V[d] (ecol d (finProdFinEquiv (l, k)) E) := by
  rw [decVec_ecol d (a * m) _ E (finProdFinEquiv (l, k)).2]
  show decMat (decFp p) d (a * m) E *ᵥ flattenT (tsingle l k) = _
  rw [flattenT_tsingle]

/-- **The matrix `Q`**: `π^{-1}(Q x) ≡ Σ_α ε_α(augL x_α)` modulo `V_j = span(vs)`. -/
theorem qB_mulVec {d off e : ℕ} (vs : List FVec) (blks : List Blk)
    (hpos : ∀ α < blks.length, 0 < aB blks α)
    (hproj : ∀ α < blks.length, ∀ Y : Tens p (aB blks α) (mB blks α), InAug Y →
      tensLin p d (aB blks α) (mB blks α) (EB blks α) Y ∈
        spanVecs (decFp p) d vs ⊔ LinearMap.range (embed (p := p) d off e))
    (x : Fin (nB blks) → ZMod p) :
    embed (p := p) d off e (decMat (decFp p) e (nB blks) (qB p d off e vs blks) *ᵥ x) -
      ∑ α : Fin blks.length, tensLin p d (aB blks α) (mB blks α) (EB blks α)
        (augL p (aB blks α) (mB blks α) (restrE (aB blks) (mB blks) (nB blks) α x)) ∈
      spanVecs (decFp p) d vs := by
  have hn := (nB_eq blks).symm
  have := sub_mem_of_locE (p := p) (aB blks) (mB blks) hn
    ((embed (p := p) d off e).comp (decMat (decFp p) e (nB blks) (qB p d off e vs blks)).mulVecLin)
    (∑ α : Fin blks.length, (tensLin p d (aB blks α) (mB blks α) (EB blks α)).comp
      ((augL p (aB blks α) (mB blks α)).comp (restrE (aB blks) (mB blks) (nB blks) α)))
    (spanVecs (decFp p) d vs) (fun α hα l k' => by
      rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨α, hα⟩]
      · simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply]
        rw [restrE_locE_self hn hα, locE_tsingle _ _ hn hα, qB, colMatR_single, qcolsB,
          flatMap_eq_range _ _ (0, 0, [])]
        have hg := getD_flatMap_blk blks (fun _ b c => qcolB p d off e vs b c) hα l k'
        simp only at hg ⊢
        rw [hg]
        have ha := hpos α hα
        rw [augL_tsingle l k' ha]
        unfold qcolB
        rw [finProd_div l k']
        split_ifs with hl
        · rw [map_sub, tensLin_tsingle, tensLin_tsingle,
            show ((blks.getD α (0, 0, [])).1 - 1) * (blks.getD α (0, 0, [])).2.1 +
              (finProdFinEquiv (l, k') : ℕ) % (blks.getD α (0, 0, [])).2.1 =
                finProdFinEquiv (lastL ha, k') from finProd_last ha l k']
          set w := FpA.vecAddP p d (ecol d (finProdFinEquiv (l, k')) (EB blks α))
            (FpA.vecNegP p d (ecol d (finProdFinEquiv (lastL ha, k')) (EB blks α)))
          have hw : (V[d] w) = tensLin p d (aB blks α) (mB blks α) (EB blks α)
              (augL p (aB blks α) (mB blks α) (tsingle l k')) := by
            rw [augL_tsingle l k' ha, ite_eq_left hl, map_sub, tensLin_tsingle, tensLin_tsingle,
              FpA.decVec_vecAddP, FpA.decVec_vecNegP, sub_eq_add_neg]
          have h1 := projU_spec (off := off) (e := e) vs w (by
            rw [hw]; exact hproj α hα _ (inAug_augL ha _))
          rw [FpA.decVec_vecAddP, FpA.decVec_vecNegP, ← sub_eq_add_neg] at h1
          have h2 := (spanVecs (decFp p) d vs).neg_mem h1
          rwa [neg_sub] at h2
        · rw [FpA.decVec_normVecP, FpA.decVec_nil, map_zero, map_zero, sub_zero]
          exact Submodule.zero_mem _
      · intro β _ hβ
        simp only [LinearMap.comp_apply]
        rw [restrE_locE_ne hn hα β.2 (fun h => hβ (Fin.ext h.symm)), map_zero, map_zero]
      · simp) x
  simpa using this

end GroupIso.W4Convert
