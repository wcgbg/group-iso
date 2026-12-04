import GroupIso.Deg2.R1.Kap

/-!
# The induced flag of `Q`: the search

`transport:the-induced-flag` (the induced flags of `Z` and `Q`, "delete repeated terms"). On a call in
adapted coordinates, `Z_θ = span{e_s : κ(s) < θ}` is invariant (`Z_inv`), `Z_0 = 0` and
`Z_{dim Z} = Z`. The terms `W_θ = (N ∩ Z_θ) + P` of the induced flag of `Q` are computed by
`wOf`:

* `midθ_ok'`: a term strictly between `P` and `N` is an invariant intermediate subspace
  (`MidOK`, `ℓ ≥ 2`);
* `jumpθ_ok'`: a jump from `P` to `N` between `θ` and `θ + 1` puts `Q` in the single grade `θ`;
* `jumpθ_isSome'`: if no term is strictly between, there is such a jump (`ℓ = 1`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg

theorem mem_kerSub {p D : ℕ} {sl : List ℕ} {z : Fin D → ZMod p} :
    z ∈ kerSub p D sl ↔ ∀ s ∈ sl, vv z s = 0 := by
  simp only [kerSub, LinearMap.mem_ker]
  constructor
  · intro h s hs
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hs
    have := congrFun h ⟨k, hk⟩
    rw [prL_apply, List.getD_eq_getElem _ _ hk] at this
    exact this
  · intro h
    funext k
    rw [prL_apply]
    exact h _ (getD_mem_of_lt k.2 0)

theorem length_spanBasis {p : ℕ} [Fact p.Prime] (n : ℕ) (vs : List FVec) :
    (FpLA.spanBasis p n vs).length = Module.finrank (ZMod p) (spanVecs (decFp p) n vs) := by
  rw [← FpLA.spanBasis_span, GroupIso.GroupIsoSec.ModAlg.spanVecs_eq_span_range,
    finrank_span_eq_card (FpLA.spanBasis_linearIndependent n vs), Fintype.card_fin]

variable {R : RootPar} {g : CallSt} {lv : List (List ℕ)}

/-- The grade labels of a call. -/
abbrev kapG (g : CallSt) (lv : List (List ℕ)) : ℕ → ℕ := kapS g.1.d (lfOf g.1.dims lv) g.1.shape

theorem lvF_lt (ha : Adapted R g lv) (f : Factor) {a : ℕ} (hav : a < g.1.d f.idx) :
    lvF g.1.dims lv (FpA.toT f) a < g.1.d f.idx := by
  have h := ha.lt f.idx a hav
  unfold lvF FpA.toT
  dsimp only
  split_ifs
  · show g.1.d f.idx - 1 - _ < g.1.d f.idx
    omega
  · exact h

theorem lfLt_of (ha : Adapted R g lv) : LfLt g.1.d (lfOf g.1.dims lv) := fun f _ h => lvF_lt ha f h

theorem x_length (hg : Pre g R) : g.1.x.length = g.1.D :=
  (hg.valid.vecs_wf g.1.x (by simp)).1

theorem kaps_length : (kaps g lv).length = g.1.x.length := by simp [kaps]

theorem kaps_getD (hg : Pre g R) (ha : Adapted R g lv) {s : ℕ} (hs : s < g.1.D) :
    (kaps g lv).getD s 0 = kapG g lv s := by
  have hx := x_length hg
  unfold kaps
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  exact kapOf_eq lv hx (fun _ _ f _ a ha' => lvF_lt ha f ha') hs

theorem outOf_lt (hg : Pre g R) (θ : ℕ) : ∀ s ∈ outOf (kaps g lv) θ, s < g.1.D := by
  intro s hs
  simp only [outOf, List.mem_filter, List.mem_range] at hs
  rw [kaps_length, x_length hg] at hs
  exact hs.1

/-- **The term `Z_θ`** of the induced flag of `Z`: the vectors vanishing at the coordinates of
label at least `θ`. -/
theorem mem_Z (hg : Pre g R) (ha : Adapted R g lv) {θ : ℕ} {z : Fin g.1.D → ZMod R.p} :
    z ∈ kerSub R.p g.1.D (outOf (kaps g lv) θ) ↔ ∀ s : Fin g.1.D, θ ≤ kapG g lv s → z s = 0 := by
  rw [mem_kerSub]
  constructor
  · intro h s hs
    have := h s (by
      simp only [outOf, List.mem_filter, List.mem_range, kaps_length, x_length hg]
      refine ⟨s.2, ?_⟩
      rw [kaps_getD hg ha s.2]
      exact decide_eq_true hs)
    simpa using this
  · intro h s hs
    simp only [outOf, List.mem_filter, List.mem_range, kaps_length, x_length hg] at hs
    obtain ⟨hs1, hs2⟩ := hs
    rw [kaps_getD hg ha hs1] at hs2
    have := h ⟨s, hs1⟩ (of_decide_eq_true hs2)
    simp only [vv, dite_eq_left hs1]
    exact this

/-- The factor matrices of an adapted call go from a label to a larger label. -/
theorem factor_support (ha : Adapted R g lv) {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i))
    (Fin (g.1.d i)) (ZMod R.p)} (hρ : g.1.RepOK (decFp R.p) ρ) (h : g.1.H) (f : Factor)
    {a b : ℕ} [Fact R.p.Prime] (hne : mv (factorMat R.p g.1.d (fun i => ρ i h) f) a b ≠ 0) :
    lfOf g.1.dims lv f a ≤ lfOf g.1.dims lv f b := by
  obtain ⟨i, du, tw⟩ := f
  rw [FpA.factorMat_twist] at hne
  unfold lfOf lvF FpA.toT
  dsimp only
  cases du
  · rw [FpA.mv_factorMat_nondual] at hne
    simp only [Bool.false_eq_true, ite_false]
    by_contra hlt
    exact hne (ha.tri ρ hρ i h a b (by omega))
  · rw [mv_factorMat_dual, inv_of_hom] at hne
    simp only [ite_true]
    have : levAt lv i b ≤ levAt lv i a := by
      by_contra hlt
      exact hne (ha.tri ρ hρ i h⁻¹ b a (by omega))
    omega

/-- The matrices of an adapted call go from a label to a larger label. -/
theorem L_support (hg : Pre g R) (ha : Adapted R g lv) {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i))
    (Fin (g.1.d i)) (ZMod R.p)} (hρ : g.1.RepOK (decFp R.p) ρ) (h : g.1.H) {a b : ℕ}
    (hne : mv (g.1.L ρ h) a b ≠ 0) : kapG g lv a ≤ kapG g lv b := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hp : g.1.field.p = R.p := by rw [hg.field]; rfl
  unfold QTMTInst.L at hne
  rw [hp] at hne
  exact kapS_le_of_mv (fun f a b hab => factor_support ha hρ h f hab) hne

/-- **`Z_θ` is invariant** (`transport:the-induced-flag`: the induced filtration is invariant). -/
theorem Z_inv (hg : Pre g R) (ha : Adapted R g lv) (θ : ℕ) :
    ∀ ρ, g.1.RepOK (decFp R.p) ρ → ∀ h,
      (kerSub R.p g.1.D (outOf (kaps g lv) θ)).map (Matrix.toLin' (g.1.L ρ h)) ≤
        kerSub R.p g.1.D (outOf (kaps g lv) θ) := by
  intro ρ hρ h
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, mem_Z hg ha] at hz
  rw [mem_Z hg ha]
  intro s hs
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hzb : z b = 0
  · rw [hzb, mul_zero]
  · by_cases hL : g.1.L ρ h s b = 0
    · rw [hL, zero_mul]
    · exfalso
      have h1 := L_support hg ha hρ h (a := s) (b := b) (by rwa [mv_fin])
      exact hzb (hz b (le_trans hs h1))

theorem Z_zero (hg : Pre g R) (ha : Adapted R g lv) : kerSub R.p g.1.D (outOf (kaps g lv) 0) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [mem_Z hg ha] at hz
  rw [Submodule.mem_bot]
  funext s
  exact hz s (Nat.zero_le _)

theorem Z_top (hg : Pre g R) (ha : Adapted R g lv) :
    kerSub R.p g.1.D (outOf (kaps g lv) g.1.D) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  rw [mem_Z hg ha]
  intro s hs
  have h1 : kapG g lv s < g.1.D := kapS_lt (lfLt_of ha) s.2
  omega

/-! ### The terms of the induced flag of `Q` -/

theorem wOf_span (hg : Pre g R) (θ : ℕ) :
    spanVecs (decFp R.p) g.1.D (wOf g (kaps g lv) θ) =
      g.1.Nsp (decFp R.p) ⊓ kerSub R.p g.1.D (outOf (kaps g lv) θ) ⊔ g.1.Psp (decFp R.p) := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hp : g.1.field.p = R.p := by rw [hg.field]; rfl
  have hD := x_length hg
  unfold wOf
  rw [hp, hD, FpLA.spanBasis_span, cc_spanVecs_append, (kerCombos_spec (outOf_lt hg θ) _).1]
  rfl

theorem wOf_length (hg : Pre g R) (θ : ℕ) :
    (wOf g (kaps g lv) θ).length = Module.finrank (ZMod R.p)
      ↥(g.1.Nsp (decFp R.p) ⊓ kerSub R.p g.1.D (outOf (kaps g lv) θ) ⊔ g.1.Psp (decFp R.p)) := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hp : g.1.field.p = R.p := by rw [hg.field]; rfl
  have hD := x_length hg
  rw [← wOf_span hg θ]
  unfold wOf
  rw [hp, hD, length_spanBasis, FpLA.spanBasis_span]

theorem dimP_eq (hg : Pre g R) : dimP g = Module.finrank (ZMod R.p) (g.1.Psp (decFp R.p)) := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hp : g.1.field.p = R.p := by rw [hg.field]; rfl
  unfold dimP
  rw [hp, x_length hg, length_spanBasis]
  rfl

theorem dimN_eq (hg : Pre g R) : dimN g = Module.finrank (ZMod R.p) (g.1.Nsp (decFp R.p)) := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hp : g.1.field.p = R.p := by rw [hg.field]; rfl
  unfold dimN
  rw [hp, x_length hg, length_spanBasis]
  rfl

theorem mOf_eq (hg : Pre g R) :
    mOf g = Module.finrank (ZMod R.p) (g.1.Nsp (decFp R.p)) -
      Module.finrank (ZMod R.p) (g.1.Psp (decFp R.p)) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := g
  have hfield := hg.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  rfl

theorem le_W (θ : ℕ) :
    g.1.Psp (decFp R.p) ≤
      g.1.Nsp (decFp R.p) ⊓ kerSub R.p g.1.D (outOf (kaps g lv) θ) ⊔ g.1.Psp (decFp R.p) :=
  le_sup_right

theorem W_le (hg : Pre g R) (θ : ℕ) :
    g.1.Nsp (decFp R.p) ⊓ kerSub R.p g.1.D (outOf (kaps g lv) θ) ⊔ g.1.Psp (decFp R.p) ≤
      g.1.Nsp (decFp R.p) :=
  sup_le inf_le_left hg.valid.P_le_N

/-- **A term strictly between `P` and `N`** is an invariant intermediate subspace (`ℓ ≥ 2`). -/
theorem midθ_ok' (hg : Pre g R) (ha : Adapted R g lv) {θ : ℕ}
    (h : midθ g (kaps g lv) = some θ) : MidOK R g (wOf g (kaps g lv) θ) := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hp : g.1.field.p = R.p := by rw [hg.field]; rfl
  have hD := x_length hg
  have hpr := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr
  rw [dimP_eq hg, dimN_eq hg, wOf_length hg θ] at hpr
  have hspan := wOf_span (lv := lv) hg θ
  refine ⟨⟨fun v hv => ?_, ?_, ?_, ?_, fun ρ hρ h => ?_⟩, ?_, ?_⟩
  · unfold wOf at hv
    rw [hp, hD] at hv
    exact FpLA.spanBasis_wellFormed _ _ v hv
  · unfold wOf
    rw [hp, hD]
    exact lp_spanBasis_length_le _ _ _
  · show _ ≤ spanVecs _ _ _
    rw [hspan]; exact le_W θ
  · show spanVecs _ _ _ ≤ _
    rw [hspan]; exact W_le hg θ
  · show (spanVecs _ _ _).map _ ≤ spanVecs _ _ _
    rw [hspan, Submodule.map_sup]
    refine sup_le_sup ((Submodule.map_inf_le _).trans (inf_le_inf (hg.valid.invariant ρ hρ h).1
      (Z_inv hg ha θ ρ hρ h))) (hg.valid.invariant ρ hρ h).2
  · have hf : Module.finrank (ZMod R.p) ↥(spanZ R g (wOf g (kaps g lv) θ)) = _ :=
      congrArg (fun S : Submodule (ZMod R.p) (Fin g.1.D → ZMod R.p) => Module.finrank (ZMod R.p) ↥S)
        hspan
    rw [hf]; exact hpr.1
  · have hf : Module.finrank (ZMod R.p) ↥(spanZ R g (wOf g (kaps g lv) θ)) = _ :=
      congrArg (fun S : Submodule (ZMod R.p) (Fin g.1.D → ZMod R.p) => Module.finrank (ZMod R.p) ↥S)
        hspan
    rw [hf]; exact hpr.2

/-- **A jump puts `Q` in a single grade** (`ℓ = 1`). -/
theorem jumpθ_ok' (hg : Pre g R) {θ : ℕ} (h : jumpθ g (kaps g lv) = some θ) :
    GradeHyp R g lv θ := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hpr := List.find?_some h
  have hmem := List.mem_of_find?_eq_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr
  rw [dimP_eq hg, dimN_eq hg, wOf_length hg θ, wOf_length hg (θ + 1)] at hpr
  rw [List.mem_range, kaps_length, x_length hg] at hmem
  refine ⟨hmem, ?_, ?_⟩
  · have he := Submodule.eq_of_le_of_finrank_le (le_W (lv := lv) θ) hpr.1
    exact le_sup_left.trans he.ge
  · have he := Submodule.eq_of_le_of_finrank_le (W_le (lv := lv) hg (θ + 1)) hpr.2
    conv_lhs => rw [← he]
    exact sup_le_sup_right inf_le_right _

/-- **If no term is strictly between `P` and `N`, there is a jump.** -/
theorem jumpθ_isSome' (hg : Pre g R) (ha : Adapted R g lv) (hm : 1 ≤ mOf g)
    (h : midθ g (kaps g lv) = none) : ∃ θ, jumpθ g (kaps g lv) = some θ := by
  have : Fact R.p.Prime := ⟨hg.prime⟩
  have hD := x_length hg
  set W : ℕ → ℕ := fun θ => Module.finrank (ZMod R.p)
    ↥(g.1.Nsp (decFp R.p) ⊓ kerSub R.p g.1.D (outOf (kaps g lv) θ) ⊔ g.1.Psp (decFp R.p)) with hW
  set a := Module.finrank (ZMod R.p) (g.1.Psp (decFp R.p))
  set b := Module.finrank (ZMod R.p) (g.1.Nsp (decFp R.p))
  have hab : a < b := by
    have := mOf_eq hg
    omega
  have hlo : ∀ θ, a ≤ W θ := fun θ => Submodule.finrank_mono (le_W θ)
  have hhi : ∀ θ, W θ ≤ b := fun θ => Submodule.finrank_mono (W_le hg θ)
  have hmid : ∀ θ ≤ g.1.D, W θ = a ∨ W θ = b := by
    intro θ hθ
    unfold midθ at h
    rw [List.find?_eq_none] at h
    have := h θ (by rw [List.mem_reverse, List.mem_range, kaps_length, hD]; omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at this
    rw [dimP_eq hg, dimN_eq hg, wOf_length hg θ] at this
    have h1 := hlo θ
    have h2 := hhi θ
    by_cases h3 : a < W θ
    · exact Or.inr (le_antisymm h2 (this h3))
    · exact Or.inl (by omega)
  have h0 : W 0 = a := by
    have e : g.1.Nsp (decFp R.p) ⊓ kerSub R.p g.1.D (outOf (kaps g lv) 0) ⊔ g.1.Psp (decFp R.p) =
        g.1.Psp (decFp R.p) := by
      rw [Z_zero hg ha, inf_bot_eq, bot_sup_eq]
    exact congrArg (fun S : Submodule (ZMod R.p) (Fin g.1.D → ZMod R.p) =>
      Module.finrank (ZMod R.p) ↥S) e
  have htop : W g.1.D = b := by
    have e : g.1.Nsp (decFp R.p) ⊓ kerSub R.p g.1.D (outOf (kaps g lv) g.1.D) ⊔
        g.1.Psp (decFp R.p) = g.1.Nsp (decFp R.p) := by
      rw [Z_top hg ha, inf_top_eq, sup_eq_left.2 hg.valid.P_le_N]
    exact congrArg (fun S : Submodule (ZMod R.p) (Fin g.1.D → ZMod R.p) =>
      Module.finrank (ZMod R.p) ↥S) e
  by_contra hne
  push Not at hne
  have hall : ∀ θ ≤ g.1.D, W θ = a := by
    intro θ
    induction θ with
    | zero => intro _; exact h0
    | succ θ ih =>
      intro hθ
      rcases hmid (θ + 1) hθ with h1 | h1
      · exact h1
      · exfalso
        have hj : jumpθ g (kaps g lv) ≠ none := by
          intro hn
          rw [jumpθ, List.find?_eq_none] at hn
          have h3 := hn θ (by rw [List.mem_range, kaps_length, hD]; omega)
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le] at h3
          rw [dimP_eq hg, dimN_eq hg, wOf_length hg θ, wOf_length hg (θ + 1)] at h3
          have h2 : W θ = a := ih (by omega)
          have h6 : W (θ + 1) < b := h3 (le_of_eq h2)
          omega
        obtain ⟨θ', hθ'⟩ := Option.ne_none_iff_exists'.1 hj
        exact hne θ' hθ'
  have := hall g.1.D le_rfl
  omega

end GroupIso.Deg2.R1
