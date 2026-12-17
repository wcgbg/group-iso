import GroupIso.Deg2.R1.Adapt
import GroupIso.Deg2.R1.BaseOK
import GroupIso.Deg2.R1.GradeData

/-!
# The adapted data of a call

`thm:group-1` (1): invariant composition flags) and `rewrite:step-flag` (step R1(a)).
For every active factor, the flag of `MatrixGroup.Alg.flagL` (the algorithm of `thm:group-1`) is an
invariant composition flag for the matrix group of the factor, which is the image of `H`
(`flag_inv_rep`); its adapted basis (`Deg2/R1/Adapt.lean`) is a basis, so the basis matrix is
invertible, the matrices of `H` are block upper triangular in it (`tri_of_inv`), and the diagonal
blocks are irreducible (`irr_of_flag`). Auxiliary factors keep their coordinates. Hence `adData f`
satisfies `AdOK` (`adData_ok'`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.MatrixGroup
  GroupIso.MatrixGroup.Alg GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.ModAlg Module Matrix

/-- **Invariance under the group from invariance under the generators.** -/
theorem inv_of_gens {I : QTMTInst} {p : ℕ} [Fact p.Prime] {n : ℕ}
    (φ : I.H →* Matrix (Fin n) (Fin n) (ZMod p)) (W : Submodule (ZMod p) (Fin n → ZMod p))
    (hgen : ∀ (j : ℕ) (hj : j < I.gens.length) (σ : Equiv.Perm (Fin I.m))
      (hσ : PermRep I.m I.gens[j] σ),
      W.map (Matrix.toLin' (φ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩)) ≤ W) :
    ∀ h, W.map (Matrix.toLin' (φ h)) ≤ W := by
  have hinjφ : ∀ h, Function.Injective (Matrix.toLin' (φ h)) := by
    intro h u v huv
    have := congrArg (Matrix.toLin' (φ h⁻¹)) huv
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one,
      Matrix.one_mulVec] at this
    exact this
  rintro ⟨σ, hσ⟩
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    exact hgen j hj x hxl
  | one =>
    have : φ ⟨1, I.H.one_mem⟩ = 1 := map_one φ
    rw [this, Matrix.toLin'_one, Submodule.map_id]
  | mul x y hx hy ihx ihy =>
    have : φ ⟨x * y, I.H.mul_mem hx hy⟩ = φ ⟨x, hx⟩ * φ ⟨y, hy⟩ := map_mul φ ⟨x, hx⟩ ⟨y, hy⟩
    rw [this, Matrix.toLin'_mul, Submodule.map_comp]
    exact (Submodule.map_mono ihy).trans ihx
  | inv x hx ih =>
    have heq : W.map (Matrix.toLin' (φ ⟨x, hx⟩)) = W :=
      Submodule.eq_of_le_of_finrank_eq ih (finrank_map_inj (hinjφ _) W)
    have : φ ⟨x⁻¹, I.H.inv_mem hx⟩ * φ ⟨x, hx⟩ = 1 := by
      rw [← map_mul, ← map_one φ]; congr 1; ext1; simp
    conv_lhs => rw [← heq]
    rw [← Submodule.map_comp, ← Matrix.toLin'_mul, this, Matrix.toLin'_one, Submodule.map_id]

section Module

variable {R : RootPar} {f : CallSt}

local notation "V[" n "] " v => decVec (decFp R.p) n v

theorem adData_getD {i : ℕ} (hi : i < f.1.dims.length) : (adData f).getD i ([], [], []) = adOf f i := by
  unfold adData
  rw [getD_map_lt _ _ _ (by simpa using hi), List.getElem_range]

theorem levAt_adData {i : ℕ} (hi : i < f.1.dims.length) (a : ℕ) :
    levAt (levsOf (adData f)) i a = (adOf f i).2.2.getD a 0 := by
  unfold levAt levsOf
  rw [getD_map_lt _ _ _ (by simp [adData]; exact hi), ← List.getD_eq_getElem _ ([], [], [])
    (by simp [adData]; exact hi), adData_getD hi]

/-- The generators of the module `i` are invertible matrices of the image of `H`. -/
theorem gensOf_ok (hf : Pre f R) [Fact R.p.Prime] {i : ℕ} (hi : i < f.1.dims.length)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) :
    ∀ M ∈ gensOf f i, MatOK R.p (f.1.d i) M ∧
      ∃ (j : ℕ) (hj : j < f.1.gens.length) (σ : Equiv.Perm (Fin f.1.m))
        (hσ : PermRep f.1.m f.1.gens[j] σ),
        decMat (decFp R.p) (f.1.d i) (f.1.d i) M =
          ρ i ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := by
  intro M hM
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hM
  obtain ⟨j, hjr, rfl⟩ := List.mem_iff_getElem.1 hr
  have hj : j < f.1.gens.length := by rw [← hf.valid.reps_len]; exact hjr
  obtain ⟨σ, hσ⟩ := hf.valid.perms _ (List.getElem_mem hj)
  have h1 := hρ i hi j hj σ hσ
  have h2 : (f.1.reps.map fun r => decMat (decFp R.p) (f.1.d i) (f.1.d i) (r.getD i [])).getD j 1 =
      decMat (decFp R.p) (f.1.d i) (f.1.d i) (f.1.reps[j].getD i []) := by
    rw [getD_map_lt _ _ _ hjr]
  rw [h2] at h1
  refine ⟨⟨?_, ?_⟩, j, hj, σ, hσ, h1.symm⟩
  · have := (hf.valid.reps_wf _ (List.getElem_mem hjr)).2 i hi
    have hdeg : f.1.field.deg = 1 := by rw [hf.field]; rfl
    have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
    rw [hdeg, hp] at this
    exact this
  · set x : f.1.H := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩
    have h1' : ρ i x = decMat (decFp R.p) (f.1.d i) (f.1.d i) (f.1.reps[j].getD i []) := h1
    rw [← h1']
    exact Matrix.isUnit_det_of_right_inverse (B := ρ i x⁻¹)
      (by rw [← map_mul, mul_inv_cancel, map_one])

/-- An invariant subspace of the matrix group of the module `i` is invariant under `H`, and
conversely. -/
theorem flag_inv_rep (hf : Pre f R) [Fact R.p.Prime] {i : ℕ} (hi : i < f.1.dims.length)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) (W : Submodule (ZMod R.p) (Fin (f.1.d i) → ZMod R.p)) :
    IsInvariant (matGroup R.p (f.1.d i) (gensOf f i)) W ↔
      ∀ h, W.map (Matrix.toLin' (ρ i h)) ≤ W := by
  have hok := gensOf_ok hf hi hρ
  rw [invariant_iff_ginv _ fun M hM => (hok M hM).1]
  constructor
  · intro hW
    refine inv_of_gens (ρ i) W fun j hj σ hσ => ?_
    rintro _ ⟨w, hw, rfl⟩
    have hjr : j < f.1.reps.length := by rw [hf.valid.reps_len]; exact hj
    have hM : (f.1.reps[j]).getD i [] ∈ gensOf f i :=
      List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩
    have := hW _ hM w hw
    -- the generator matrix is `ρ` of the generator
    have h1 := hρ i hi j hj σ hσ
    rw [getD_map_lt _ _ _ hjr] at h1
    rw [Matrix.toLin'_apply]
    convert this using 2
    exact h1
  · intro hW M hM w hw
    obtain ⟨-, j, hj, σ, hσ, he⟩ := hok M hM
    rw [he]
    exact hW _ ⟨w, hw, rfl⟩

end Module

/-! ### The active modules -/

section Active

variable {R : RootPar} {f : CallSt}

local notation "V[" n "] " v => decVec (decFp R.p) n v

theorem flagOf_eq (hf : Pre f R) (i : ℕ) :
    flagOf f i = flagL R.p (f.1.d i) f.1.budget (gensOf f i) := by
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  unfold flagOf
  rw [hp]
  rfl

/-- **The flag of `thm:group-1`(1)** for the module `i`. -/
theorem flagOf_spec (hf : Pre f R) [Fact R.p.Prime] {i : ℕ} (hi : i < f.1.dims.length) :
    IsCompositionFlag (matGroup R.p (f.1.d i) (gensOf f i)) (flagOf f i).length
      (FlagOut.flag R.p (f.1.d i) (flagOf f i, [])) := by
  obtain ⟨ρ, hρ⟩ := hf.valid.rep
  have hok := gensOf_ok hf hi hρ
  have hb : R.p ^ f.1.d i ≤ f.1.budget := by
    have h := hf.valid.budget
    have hdeg : f.1.field.deg = 1 := by rw [hf.field]; rfl
    have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
    rw [hdeg, hp, one_mul] at h
    refine le_trans (Nat.pow_le_pow_right (Fact.out : R.p.Prime).pos ?_) h
    unfold QTMTInst.d
    rw [List.getD_eq_getElem _ _ hi]
    exact List.le_sum_of_mem (List.getElem_mem hi)
  rw [flagOf_eq hf]
  exact (flagL_spec _ (fun M hM => (hok M hM).1) hb _).1

theorem flag_mono {i : ℕ} {S : Subgroup (GLin (ZMod R.p) (Vec R.p (f.1.d i)))} {F : List (List FVec)}
    (h : IsCompositionFlag S F.length (FlagOut.flag R.p (f.1.d i) (F, []))) :
    ∀ j < F.length, FlagOut.flag R.p (f.1.d i) (F, []) j ≤ FlagOut.flag R.p (f.1.d i) (F, []) (j + 1) :=
  fun j hj => (h.irreducible j hj).1.le

/-- The terms of a strict flag of length `ℓ` in dimension `d`: `ℓ ≤ d`. -/
theorem flag_length_le [Fact R.p.Prime] {d : ℕ} {S : Subgroup (GLin (ZMod R.p) (Vec R.p d))}
    {F : List (List FVec)} (h : IsCompositionFlag S F.length (FlagOut.flag R.p d (F, []))) :
    F.length ≤ d := by
  have key : ∀ j ≤ F.length, j ≤ finrank (ZMod R.p) (FlagOut.flag R.p d (F, []) j) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have := Submodule.finrank_lt_finrank_of_lt (h.irreducible j (by omega)).1
      have := ih (by omega)
      omega
  have := key F.length le_rfl
  rw [h.top, finrank_top, Module.finrank_fin_fun] at this
  exact this

/-- The adapted basis of an active module has `d` vectors. -/
theorem adBasis_length (hf : Pre f R) [Fact R.p.Prime] {i : ℕ} (hi : i < f.1.dims.length) :
    (adBasis R.p (f.1.d i) (flagOf f i)).1.length = f.1.d i := by
  have hc := flagOf_spec hf hi
  have hinv := adBasis_inv (p := R.p) (d := f.1.d i) (flagOf f i) (flag_mono hc)
  have h1 := hinv.span _ le_rfl
  rw [lowSpan_all hinv.lev, hc.top] at h1
  have h2 := congrArg (fun S : Submodule (ZMod R.p) (Fin (f.1.d i) → ZMod R.p) =>
    finrank (ZMod R.p) S) h1
  simp only [finrank_top, Module.finrank_fin_fun] at h2
  rw [vecSpan, spanVecs_eq_span_range, finrank_span_eq_card hinv.li, Fintype.card_fin] at h2
  exact h2

/-- The basis matrix of the module `i`. -/
noncomputable abbrev bM (R : RootPar) (f : CallSt) (i : ℕ) :
    Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p) :=
  decMat (decFp R.p) (f.1.d i) (f.1.d i)
    (colsMatR (f.1.d i) (adBasis R.p (f.1.d i) (flagOf f i)).1)

theorem bM_col (hf : Pre f R) [Fact R.p.Prime] {i : ℕ} (hi : i < f.1.dims.length)
    (t : Fin (f.1.d i)) : (bM R f i).mulVec (Pi.single t 1) =
      V[f.1.d i] ((adBasis R.p (f.1.d i) (flagOf f i)).1.getD t []) := by
  have hl := adBasis_length hf hi
  rw [Matrix.mulVec_single_one]
  funext k
  simp only [Matrix.col_apply, decMat, decVec, colsMatR]
  rw [getD_map_lt _ _ _ (by simp), List.getElem_range,
    getD_map_lt _ _ _ (by rw [hl]; exact t.2), ← List.getD_eq_getElem _ [] (by rw [hl]; exact t.2)]
  rfl

theorem bM_unit (hf : Pre f R) [Fact R.p.Prime] {i : ℕ} (hi : i < f.1.dims.length) :
    IsUnit (bM R f i) := by
  have hc := flagOf_spec hf hi
  have hinv := adBasis_inv (p := R.p) (d := f.1.d i) (flagOf f i) (flag_mono hc)
  have hl := adBasis_length hf hi
  rw [← Matrix.linearIndependent_col_iff_isUnit]
  have e : (bM R f i).col = (fun t : Fin (adBasis R.p (f.1.d i) (flagOf f i)).1.length =>
      V[f.1.d i] (adBasis R.p (f.1.d i) (flagOf f i)).1[t]) ∘ Fin.cast hl.symm := by
    funext t
    rw [← Matrix.mulVec_single_one, bM_col hf hi]
    simp only [Function.comp_apply]
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact t.2)]
    rfl
  rw [e]
  exact hinv.li.comp _ (Fin.cast_injective _)

theorem bM_mul_inv (hf : Pre f R) [Fact R.p.Prime] {i : ℕ} (hi : i < f.1.dims.length) :
    bM R f i * decMat (decFp R.p) (f.1.d i) (f.1.d i)
      (FpA.matInvP R.p (f.1.d i) (colsMatR (f.1.d i) (adBasis R.p (f.1.d i) (flagOf f i)).1)) = 1 := by
  have hu := bM_unit hf hi
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
  rw [FpA.decMat_matInvP _ _ (B := (bM R f i)⁻¹) (Matrix.mul_nonsing_inv _ hdet)]
  exact Matrix.mul_nonsing_inv _ hdet

/-- The levels of the adapted basis. -/
abbrev levA (R : RootPar) (f : CallSt) (i : ℕ) : ℕ → ℕ := fun k =>
  (adBasis R.p (f.1.d i) (flagOf f i)).2.getD k 0

/-- **The flag in the adapted basis**: `V_j = B · C_j`. -/
theorem map_cSub_eq (hf : Pre f R) [Fact R.p.Prime] {i : ℕ} (hi : i < f.1.dims.length) (j : ℕ) :
    (cSub (levA R f i) (f.1.d i) j).map (Matrix.toLin' (bM R f i)) =
      lowSpan R.p (f.1.d i) (adBasis R.p (f.1.d i) (flagOf f i)) j := by
  have hl := adBasis_length hf hi
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [Matrix.toLin'_apply, pi_eq_sum_univ' x, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [Matrix.mulVec_smul, bM_col hf hi]
    by_cases ht : levA R f i t < j
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ⟨by rw [hl]; exact t.2, ht⟩, rfl⟩)
    · rw [hx t (by omega), zero_smul]; exact Submodule.zero_mem _
  · rintro _ ⟨k, ⟨hk, hkl⟩, rfl⟩
    rw [hl] at hk
    refine ⟨Pi.single ⟨k, hk⟩ 1, fun t ht => ?_, ?_⟩
    · simp only [Pi.single_apply]
      rw [ite_eq_right]
      intro he
      rw [he] at ht
      simp only [levA] at ht hkl
      omega
    · rw [Matrix.toLin'_apply, bM_col hf hi]

/-- **`V_j` is invariant** under `H`. -/
theorem vInv (hf : Pre f R) [Fact R.p.Prime] {i : ℕ} (hi : i < f.1.dims.length)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) (h : f.1.H) (j : ℕ) :
    ((cSub (levA R f i) (f.1.d i) j).map (Matrix.toLin' (bM R f i))).map (Matrix.toLin' (ρ i h)) ≤
      (cSub (levA R f i) (f.1.d i) j).map (Matrix.toLin' (bM R f i)) := by
  have hc := flagOf_spec hf hi
  have hinv := adBasis_inv (p := R.p) (d := f.1.d i) (flagOf f i) (flag_mono hc)
  rw [map_cSub_eq hf hi]
  rcases Nat.lt_or_ge (flagOf f i).length j with hj | hj
  · have : lowSpan R.p (f.1.d i) (adBasis R.p (f.1.d i) (flagOf f i)) j = ⊤ := by
      rw [lowSpan_all (fun k hk => (hinv.lev k hk).trans hj), ← lowSpan_all hinv.lev,
        hinv.span _ le_rfl, hc.top]
    rw [this]; exact le_top
  · rw [hinv.span j hj]
    exact (flag_inv_rep hf hi hρ _).1 (hc.invariant j hj) h

theorem levAt_active (hf : Pre f R) {i : ℕ} (hi : i < f.1.dims.length) (hk : kindOf f i = 0)
    (a : ℕ) : levAt (levsOf (adData f)) i a = levA R f i a := by
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  rw [levAt_adData hi]
  unfold adOf
  split_ifs with h
  · simp only [hp]
    rfl
  · exact absurd hk h

theorem levSel_selLv (hf : Pre f R) {i : ℕ} (hi : i < f.1.dims.length) (hk : kindOf f i = 0)
    (ℓ : ℕ) : LevSel (levA R f i) (f.1.d i) ℓ (selLv f (levsOf (adData f)) (i, ℓ)).length
      fun a => (selLv f (levsOf (adData f)) (i, ℓ)).getD a 0 := by
  have hlev := levAt_active hf hi hk
  refine ⟨fun a ha => (mem_selLv.1 (selLv_getD_mem ha)).1, fun a ha b hb he => ?_,
    fun a ha => ?_, fun k hk' hkl => ?_⟩
  · rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at he
    exact (List.Nodup.getElem_inj_iff (selLv_nodup _)).1 he
  · have := (mem_selLv.1 (selLv_getD_mem ha)).2
    rw [hlev] at this
    exact this
  · have hmem : k ∈ selLv f (levsOf (adData f)) (i, ℓ) := mem_selLv.2 ⟨hk', by rw [hlev]; exact hkl⟩
    obtain ⟨a, ha, he⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨a, ha, by rw [List.getD_eq_getElem _ _ ha, he]⟩

theorem bMat_active (hf : Pre f R) {i : ℕ} (hi : i < f.1.dims.length) (hk : kindOf f i = 0) :
    bMat R f (adData f) i = bM R f i := by
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  unfold bMat
  rw [adData_getD hi]
  unfold adOf
  split_ifs with h
  · simp only [hp]
    rfl
  · exact absurd hk h

theorem biMat_active (hf : Pre f R) {i : ℕ} (hi : i < f.1.dims.length) (hk : kindOf f i = 0) :
    biMat R f (adData f) i = decMat (decFp R.p) (f.1.d i) (f.1.d i)
      (FpA.matInvP R.p (f.1.d i) (colsMatR (f.1.d i) (adBasis R.p (f.1.d i) (flagOf f i)).1)) := by
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  unfold biMat
  rw [adData_getD hi]
  unfold adOf
  split_ifs with h
  · simp only [hp]
    rfl
  · exact absurd hk h

theorem mats_aux (hf : Pre f R) [Fact R.p.Prime] {i : ℕ} (hi : i < f.1.dims.length)
    (hk : kindOf f i ≠ 0) :
    bMat R f (adData f) i = 1 ∧ biMat R f (adData f) i = 1 ∧ ∀ a, levAt (levsOf (adData f)) i a = 0 := by
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  have hk' : ¬ f.2.1.getD i 0 = 0 := hk
  refine ⟨?_, ?_, fun a => ?_⟩
  · unfold bMat
    rw [adData_getD hi]
    unfold adOf
    rw [ite_eq_right hk', hp]
    exact FpA.decMat_idMatP _
  · unfold biMat
    rw [adData_getD hi]
    unfold adOf
    rw [ite_eq_right hk', hp]
    exact FpA.decMat_idMatP _
  · rw [levAt_adData hi]
    unfold adOf
    rw [ite_eq_right hk']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl

end Active

/-! ### The adapted data -/

section Main

variable {R : RootPar} {f : CallSt}

theorem d_out {i : ℕ} (hi : ¬ i < f.1.dims.length) : f.1.d i = 0 := by
  unfold QTMTInst.d
  rw [List.getD_eq_default _ _ (by omega)]

/-- **The adapted data of a call** (`thm:group-1`(1) and adapted bases). -/
theorem adData_ok' (hf : Pre f R) : AdOK R f (adData f) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  refine ⟨by simp [adData], fun i => ?_, fun i a ha => ?_, fun i hi hk => ?_,
    fun ρ hρ i h a b hab => ?_, fun ρ hρ i hk ℓ => ?_⟩
  · -- `B B⁻¹ = 1`
    by_cases hi : i < f.1.dims.length
    · by_cases hk : kindOf f i = 0
      · rw [bMat_active hf hi hk, biMat_active hf hi hk]
        exact bM_mul_inv hf hi
      · obtain ⟨h1, h2, -⟩ := mats_aux hf hi hk
        rw [h1, h2, Matrix.one_mul]
    · ext a
      have h0 := d_out (f := f) hi
      have := a.2
      omega
  · -- levels below the dimension
    by_cases hi : i < f.1.dims.length
    · by_cases hk : kindOf f i = 0
      · rw [levAt_active hf hi hk]
        have hc := flagOf_spec hf hi
        have hinv := adBasis_inv (p := R.p) (d := f.1.d i) (flagOf f i) (flag_mono hc)
        have hl := adBasis_length hf hi
        have h1 := hinv.lev a (by rw [hl]; exact ha)
        have h2 := flag_length_le hc
        exact lt_of_lt_of_le h1 h2
      · rw [(mats_aux hf hi hk).2.2]; omega
    · have h0 := d_out (f := f) hi
      omega
  · obtain ⟨h1, -, h3⟩ := mats_aux hf hi hk
    exact ⟨h1, h3⟩
  · -- block triangularity
    by_cases hi : i < f.1.dims.length
    · by_cases hk : kindOf f i = 0
      · rw [levAt_active hf hi hk, levAt_active hf hi hk] at hab
        rw [bMat_active hf hi hk, biMat_active hf hi hk]
        have hBi : decMat (decFp R.p) (f.1.d i) (f.1.d i) (FpA.matInvP R.p (f.1.d i)
            (colsMatR (f.1.d i) (adBasis R.p (f.1.d i) (flagOf f i)).1)) * bM R f i = 1 :=
          mul_eq_one_comm.1 (bM_mul_inv hf hi)
        exact tri_of_inv hBi (fun j => vInv hf hi hρ h j) hab
      · rw [(mats_aux hf hi hk).2.2, (mats_aux hf hi hk).2.2] at hab
        omega
    · have h0 := d_out (f := f) hi
      rw [mv, dite_eq_right (by omega)]
  · -- irreducible diagonal blocks
    intro W hW
    by_cases hi : i < f.1.dims.length
    · have hc := flagOf_spec hf hi
      have hinv := adBasis_inv (p := R.p) (d := f.1.d i) (flagOf f i) (flag_mono hc)
      have hl := adBasis_length hf hi
      by_cases hℓ : ℓ < (flagOf f i).length
      · have hBBi := bM_mul_inv hf hi
        have hBi := mul_eq_one_comm.1 hBBi
        have hirr := irr_of_flag (R := R) hBi hBBi (ρ i) (fun g j => vInv hf hi hρ g j)
          (ℓ := ℓ) (fun W' hW' h1 h2 => ?_) (levSel_selLv hf hi hk ℓ)
        · have e : (fun h => blk R f (levsOf (adData f)) i ℓ
              (biMat R f (adData f) i * ρ i h * bMat R f (adData f) i)) =
              fun h => compF (decMat (decFp R.p) (f.1.d i) (f.1.d i) (FpA.matInvP R.p (f.1.d i)
                (colsMatR (f.1.d i) (adBasis R.p (f.1.d i) (flagOf f i)).1)) * ρ i h * bM R f i)
                (selLv f (levsOf (adData f)) (i, ℓ)).length
                fun a => (selLv f (levsOf (adData f)) (i, ℓ)).getD a 0 := by
            funext h
            rw [bMat_active hf hi hk, biMat_active hf hi hk]
            rfl
          rw [e] at hW
          exact hirr W hW
        · rw [map_cSub_eq hf hi, hinv.span ℓ hℓ.le] at h1
          rw [map_cSub_eq hf hi, hinv.span (ℓ + 1) hℓ] at h2
          rw [map_cSub_eq hf hi, map_cSub_eq hf hi, hinv.span ℓ hℓ.le, hinv.span (ℓ + 1) hℓ]
          have hW'inv := (flag_inv_rep hf hi hρ W').2 hW'
          exact (hc.irreducible ℓ hℓ).2 W' hW'inv h1 h2
      · -- no coordinate has this level
        have hempty : selLv f (levsOf (adData f)) (i, ℓ) = [] := by
          refine List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_
          obtain ⟨ha1, ha2⟩ := mem_selLv.1 ha
          rw [levAt_active hf hi hk] at ha2
          have := hinv.lev a (by rw [hl]; exact ha1)
          simp only [levA] at ha2
          omega
        left
        refine Submodule.eq_bot_iff _ |>.2 fun w _ => ?_
        funext a
        have h1 := a.2
        have h2 : (selLv f (levsOf (adData f)) (i, ℓ)).length = 0 := by rw [hempty]; rfl
        omega
    · left
      refine Submodule.eq_bot_iff _ |>.2 fun w _ => ?_
      funext a
      have h1 := a.2
      have h2 : (selLv f (levsOf (adData f)) (i, ℓ)).length = 0 := by
        unfold selLv
        rw [show f.1.dims.getD i 0 = 0 from d_out hi]
        rfl
      omega

end Main

end GroupIso.Deg2.R1
