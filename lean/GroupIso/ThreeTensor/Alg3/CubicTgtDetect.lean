import GroupIso.ThreeTensor.Alg3.CubicTgtMath

/-!
# The cubic targets of `cubic:detection`: detection in `LowOK` form

`targets_detect`: if `v ∈ N` is killed (modulo `J`) by every `Ĥ`-map `M = N/P → C_j` into the
computed targets, then every element of the group algebra annihilating `W₂ = lowShape` maps `v`
into `P` (the hypothesis `LowOK` of `cubic:low-presentation`). This is the
argument of `cubic:head-detection` (`tensor:cubic-targets-semisimple-comparison`) on the semisimple head
(`HeadInst.Valid.semisimple`), from `cubic_targets_detect`:

* `A` is the largest `Ĥ`-submodule of `M` annihilated by every such element, `B` a complement;
* if the component `b ∈ B` of `v` is not in `P`, a maximal invariant `C ≥ A` avoiding `b` has a
  complement `W` with `W/P` simple and not annihilated, so `cubic_targets_detect` gives a nonzero
  map `f₀ : W/P → C_j`; composed with the projection of `N = W ⊕ C` onto `W`, it is an `Ĥ`-map
  `M → C_j` that does not kill `v`.
-/

namespace GroupIso.W4Cubic

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.GroupIsoSec.CohomAlg2

variable {y : HeadInst}

/-- The action of an element of the group algebra on `Z`. -/
noncomputable def gact {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p)}
    (c : y.base.H →₀ ZMod y.p) (w : Fin y.base.D → ZMod y.p) : Fin y.base.D → ZMod y.p :=
  c.sum fun g a => a • (y.base.L ρ g).mulVec w

section Lemmas

variable {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p)}

theorem gact_add (c : y.base.H →₀ ZMod y.p) (w w' : Fin y.base.D → ZMod y.p) :
    gact (ρ := ρ) c (w + w') = gact (ρ := ρ) c w + gact (ρ := ρ) c w' := by
  simp only [gact, Matrix.mulVec_add, smul_add, Finsupp.sum_add]

theorem gact_smul (c : y.base.H →₀ ZMod y.p) (r : ZMod y.p) (w : Fin y.base.D → ZMod y.p) :
    gact (ρ := ρ) c (r • w) = r • gact (ρ := ρ) c w := by
  simp only [gact, Matrix.mulVec_smul, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [smul_comm]

theorem gact_zero (c : y.base.H →₀ ZMod y.p) : gact (ρ := ρ) c 0 = 0 := by
  simp [gact]

theorem gact_mem (hy : y.Valid) (hρ : y.base.RepOK (decFp y.p) ρ) (c : y.base.H →₀ ZMod y.p)
    {w : Fin y.base.D → ZMod y.p} (hw : w ∈ y.base.Psp (decFp y.p)) :
    gact (ρ := ρ) c w ∈ y.base.Psp (decFp y.p) :=
  Submodule.sum_mem _ fun g _ =>
    Submodule.smul_mem _ _ ((hy.base.2.2.invariant ρ hρ g).2 ⟨w, hw, rfl⟩)

end Lemmas

/-- **Detection in `LowOK` form** (`tensor:completing-equation-m`, `cubic:low-presentation`, from
`cubic:head-detection`, `tensor:cubic-targets-semisimple-comparison`, and `cubic_targets_detect`). -/
theorem targets_detect (hy : y.Valid) (hnt : y.NonTrivial)
    {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p)}
    (hρ : y.base.RepOK (decFp y.p) ρ) {ρN : NatRep y} (hρN : y.NatRepOK ρN)
    (c : y.base.H →₀ ZMod y.p)
    (hc : (c.sum fun g a => a • shapeMat y.p y.nd (fun k => ρN k g) (lowShape y.natDims.length)) = 0)
    {v : Fin y.base.D → ZMod y.p} (hv : v ∈ y.base.Nsp (decFp y.p))
    (hall : ∀ τ ∈ triples y.natDims.length, ∀ ρT : (i : ℕ) → (tgtInst y τ).base.H →*
        Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod y.p),
      (tgtInst y τ).base.RepOK (decFp y.p) ρT →
      ∀ f : Matrix (Fin (tgtInst y τ).base.D) (Fin y.base.D) (ZMod y.p),
        (∀ v ∈ y.base.Psp (decFp y.p), f *ᵥ v ∈ (tgtInst y τ).base.Psp (decFp y.p)) →
        (∀ (g : y.base.H), ∀ v ∈ y.base.Nsp (decFp y.p), f *ᵥ (y.base.L ρ g *ᵥ v) -
          (tgtInst y τ).base.L ρT g *ᵥ (f *ᵥ v) ∈ (tgtInst y τ).base.Psp (decFp y.p)) →
        f *ᵥ v ∈ (tgtInst y τ).base.Psp (decFp y.p)) :
    (c.sum fun g a => a • (y.base.L ρ g).mulVec v) ∈ y.base.Psp (decFp y.p) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  set P := y.base.Psp (decFp y.p) with hPdef
  set N := y.base.Nsp (decFp y.p) with hNdef
  have hPN : P ≤ N := hy.base.2.2.P_le_N
  have hNinv : ∀ g, ∀ x ∈ N, y.base.L ρ g *ᵥ x ∈ N := fun g x hx =>
    (hy.base.2.2.invariant ρ hρ g).1 ⟨x, hx, rfl⟩
  have hPinv : ∀ g, ∀ x ∈ P, y.base.L ρ g *ᵥ x ∈ P := fun g x hx =>
    (hy.base.2.2.invariant ρ hρ g).2 ⟨x, hx, rfl⟩
  have hLmul : ∀ g h : y.base.H, y.base.L ρ (g * h) = y.base.L ρ g * y.base.L ρ h :=
    fun g h => Alg2.L_mul hy.base g h
  have hL1 : y.base.L ρ 1 = 1 := Alg2.L_one hy.base
  have hss : ∀ U : Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p), P ≤ U → U ≤ N →
      (∀ h, U.map (Matrix.toLin' (y.base.L ρ h)) ≤ U) →
      ∃ U' : Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p), P ≤ U' ∧ U' ≤ N ∧
        (∀ h, U'.map (Matrix.toLin' (y.base.L ρ h)) ≤ U') ∧ U ⊓ U' = P ∧ U ⊔ U' = N :=
    hy.semisimple ρ hρ
  let Ann : (y.base.H →₀ ZMod y.p) → Prop := fun c' =>
    (c'.sum fun g a => a • shapeMat y.p y.nd (fun k => ρN k g) (lowShape y.natDims.length)) = 0
  -- the largest submodule annihilated by `Ann`
  let A : Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p) :=
    { carrier := {w | w ∈ N ∧ ∀ c', Ann c' → ∀ g, gact (ρ := ρ) c' (y.base.L ρ g *ᵥ w) ∈ P}
      add_mem' := fun {w w'} hw hw' => ⟨N.add_mem hw.1 hw'.1, fun c' hc' g => by
        rw [Matrix.mulVec_add, gact_add]; exact P.add_mem (hw.2 c' hc' g) (hw'.2 c' hc' g)⟩
      zero_mem' := ⟨N.zero_mem, fun c' _ g => by
        rw [Matrix.mulVec_zero, gact_zero]; exact P.zero_mem⟩
      smul_mem' := fun r w hw => ⟨N.smul_mem r hw.1, fun c' hc' g => by
        rw [Matrix.mulVec_smul, gact_smul]; exact P.smul_mem r (hw.2 c' hc' g)⟩ }
  have hmemA : ∀ w, w ∈ A ↔ w ∈ N ∧ ∀ c', Ann c' → ∀ g, gact (ρ := ρ) c' (y.base.L ρ g *ᵥ w) ∈ P :=
    fun w => Iff.rfl
  have hPA : P ≤ A := fun w hw => (hmemA w).2 ⟨hPN hw, fun c' _ g => gact_mem hy hρ c' (hPinv g w hw)⟩
  have hAN : A ≤ N := fun w hw => ((hmemA w).1 hw).1
  have hAinv : ∀ h, A.map (Matrix.toLin' (y.base.L ρ h)) ≤ A := by
    rintro h _ ⟨w, hw, rfl⟩
    replace hw := (hmemA w).1 hw
    refine (hmemA _).2 ⟨hNinv h w hw.1, fun c' hc' g => ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← hLmul]
    exact hw.2 c' hc' (g * h)
  obtain ⟨B, hPB, hBN, hBinv, hAB, hAB'⟩ := hss A hPA hAN hAinv
  have hvAB : v ∈ A ⊔ B := hAB' ▸ hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hvAB
  show gact (ρ := ρ) c (a + b) ∈ P
  rw [gact_add]
  refine P.add_mem (by have := ((hmemA a).1 ha).2 c hc 1; rwa [hL1, Matrix.one_mulVec] at this) ?_
  refine gact_mem hy hρ c ?_
  by_contra hbP
  have hbA : b ∉ A := fun h => hbP (show b ∈ P from hAB ▸ ⟨h, hb⟩)
  have hbN : b ∈ N := hBN hb
  -- invariance of sups
  have hsupinv : ∀ U U' : Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p),
      (∀ h, U.map (Matrix.toLin' (y.base.L ρ h)) ≤ U) →
      (∀ h, U'.map (Matrix.toLin' (y.base.L ρ h)) ≤ U') →
      ∀ h, (U ⊔ U').map (Matrix.toLin' (y.base.L ρ h)) ≤ U ⊔ U' := fun U U' hU hU' h => by
    rw [Submodule.map_sup]; exact sup_le_sup (hU h) (hU' h)
  -- a maximal invariant `C ≥ A` avoiding `b`
  let S : Set (Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p)) :=
    {C | A ≤ C ∧ C ≤ N ∧ (∀ h, C.map (Matrix.toLin' (y.base.L ρ h)) ≤ C) ∧ b ∉ C}
  obtain ⟨C, ⟨hAC, hCN, hCinv, hbC⟩, hmax⟩ :=
    (wellFounded_gt (α := Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p))).has_min S
      ⟨A, le_rfl, hAN, hAinv, hbA⟩
  have hPC : P ≤ C := hPA.trans hAC
  have hCmax : ∀ C', C ≤ C' → C' ≤ N → (∀ h, C'.map (Matrix.toLin' (y.base.L ρ h)) ≤ C') →
      C' = C ∨ C' = N := by
    intro C' h1 h2 h3
    by_cases hC'C : C' = C
    · exact Or.inl hC'C
    right
    have hbC' : b ∈ C' := by
      by_contra hb'
      exact hmax C' ⟨hAC.trans h1, h2, h3, hb'⟩ (lt_of_le_of_ne h1 (Ne.symm hC'C))
    obtain ⟨E, hPE, hEN, hEinv, hC'E, hC'E'⟩ := hss C' (hPC.trans h1) h2 h3
    by_contra hC'N
    have hbCE : b ∈ C ⊔ E := by
      by_contra hb'
      have hn := hmax (C ⊔ E) ⟨hAC.trans le_sup_left, sup_le hCN hEN, hsupinv C E hCinv hEinv, hb'⟩
      have hEC : E ≤ C := by
        by_contra hn'
        exact hn (lt_of_le_of_ne le_sup_left (fun h => hn' (h ▸ le_sup_right)))
      apply hC'N
      have hEP : E ≤ P := hC'E ▸ le_inf (hEC.trans h1) le_rfl
      rw [← hC'E', sup_eq_left.2 (hEP.trans (hPC.trans h1))]
    have hb2 : b ∈ (C ⊔ E) ⊓ C' := ⟨hbCE, hbC'⟩
    rw [sup_inf_assoc_of_le E h1, inf_comm, hC'E, sup_eq_left.2 hPC] at hb2
    exact hbC hb2
  -- a complement `W` of `C`: `W/P` is simple
  obtain ⟨W, hPW, hWN, hWinv, hCW, hCW'⟩ := hss C hPC hCN hCinv
  have hWne : W ≠ P := by
    intro h
    rw [h, sup_eq_left.2 hPC] at hCW'
    exact hbC (hCW' ▸ hbN)
  have hWsimple : ∀ W' : Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p), P ≤ W' → W' ≤ W →
      (∀ h, W'.map (Matrix.toLin' (y.base.L ρ h)) ≤ W') → W' = P ∨ W' = W := by
    intro W' h1 h2 h3
    rcases hCmax (C ⊔ W') le_sup_left (sup_le hCN (h2.trans hWN)) (hsupinv C W' hCinv h3) with
      h | h
    · left
      refine le_antisymm ?_ h1
      have : W' ≤ C := h ▸ le_sup_right
      exact hCW ▸ le_inf this h2
    · right
      have hmod : (W' ⊔ C) ⊓ W = W' ⊔ C ⊓ W := sup_inf_assoc_of_le C h2
      rw [sup_comm, h, hCW, sup_eq_left.2 h1, inf_eq_right.2 hWN] at hmod
      exact hmod.symm
  -- `W/P` is not annihilated
  have hWann : ∃ c', Ann c' ∧ ∃ w ∈ W, gact (ρ := ρ) c' w ∉ P := by
    by_contra hcon
    push Not at hcon
    have hWA : W ≤ A := fun w hw => (hmemA w).2 ⟨hWN hw, fun c' hc' g =>
      hcon c' hc' _ (hWinv g ⟨w, hw, rfl⟩)⟩
    exact hWne (le_antisymm (hCW ▸ le_inf (hWA.trans hAC) le_rfl) hPW)
  obtain ⟨c', hc', w₀, hw₀, hcw₀⟩ := hWann
  obtain ⟨τ, hτ, hS3⟩ := cubic_targets_detect hy hnt hρ hρN W hPW hWN hWinv hWne hWsimple c' hc'
    ⟨w₀, hw₀, hcw₀⟩
  have hτ' := tripOK_of_mem hτ
  have : Fact (tgtInst y τ).p.Prime := ⟨hy.base.1⟩
  obtain ⟨ρT, hρTdef⟩ : ∃ ρT : (i : ℕ) → (tgtInst y τ).base.H →*
      Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod y.p),
      ρT = tgtRep y τ ρN := ⟨_, rfl⟩
  have hρT : (tgtInst y τ).base.RepOK (decFp y.p) ρT := by
    rw [hρTdef]; exact tgtRep_repOK τ hy hρN hτ'
  obtain ⟨f₀, hf0P, hf0eq, w₁, hw₁, hf0w₁⟩ := hS3 ρT hρT
  have hJinv : ∀ g : y.base.H, ∀ x ∈ (tgtInst y τ).base.Psp (decFp y.p),
      (tgtInst y τ).base.L ρT g *ᵥ x ∈ (tgtInst y τ).base.Psp (decFp y.p) := by
    intro g x hx
    have hJ : (tgtInst y τ).base.Psp (decFp y.p) = (tgtInst y τ).pairingImage := tgt_Psp_eq hy
    rw [hJ] at hx ⊢
    exact tgt_image_invariant g hy hρT x hx
  -- the kernel of `f₀` on `W` is `P`
  have hKf : ∀ x ∈ W, f₀ *ᵥ x ∈ (tgtInst y τ).base.Psp (decFp y.p) → x ∈ P := by
    let Kf : Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p) :=
      W ⊓ ((tgtInst y τ).base.Psp (decFp y.p)).comap (Matrix.toLin' f₀)
    have hPK : P ≤ Kf := fun x hx => ⟨hPW hx, hf0P x hx⟩
    have hKinv : ∀ h, Kf.map (Matrix.toLin' (y.base.L ρ h)) ≤ Kf := by
      rintro h _ ⟨x, ⟨hxW, hxJ⟩, rfl⟩
      refine ⟨hWinv h ⟨x, hxW, rfl⟩, ?_⟩
      show f₀ *ᵥ (y.base.L ρ h *ᵥ x) ∈ (tgtInst y τ).base.Psp (decFp y.p)
      have e : f₀ *ᵥ (y.base.L ρ h *ᵥ x) = (f₀ *ᵥ (y.base.L ρ h *ᵥ x) -
          (tgtInst y τ).base.L ρT h *ᵥ (f₀ *ᵥ x)) + (tgtInst y τ).base.L ρT h *ᵥ (f₀ *ᵥ x) := by
        abel
      rw [e]
      exact Submodule.add_mem _ (hf0eq h x hxW) (hJinv h _ hxJ)
    rcases hWsimple Kf hPK inf_le_left hKinv with h | h
    · intro x hx hxJ
      have : x ∈ Kf := ⟨hx, hxJ⟩
      rwa [h] at this
    · exact absurd (show w₁ ∈ Kf from h ▸ hw₁).2 hf0w₁
  -- the projection of `N = W ⊕ C` onto `W`
  obtain ⟨Q₁, hQ1d, hQ1s⟩ := IsModularLattice.exists_disjoint_and_sup_eq hPW
  obtain ⟨Q₂, hQ2⟩ := Submodule.exists_isCompl N
  have hQ1W : Q₁ ≤ W := hQ1s ▸ le_sup_right
  have hRC : IsCompl (Q₁ ⊔ Q₂) C := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxC
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Submodule.mem_sup.1 hx
      have hq₂N : q₂ ∈ N := by
        have e : q₂ = (q₁ + q₂) - q₁ := by abel
        rw [e]; exact N.sub_mem (hCN hxC) (hWN (hQ1W hq₁))
      have hq₂0 : q₂ = 0 := (Submodule.disjoint_def.1 hQ2.disjoint) q₂ hq₂N hq₂
      subst hq₂0
      rw [add_zero] at hxC ⊢
      have hq₁P : q₁ ∈ P := hCW ▸ ⟨hxC, hQ1W hq₁⟩
      exact (Submodule.disjoint_def.1 hQ1d) q₁ hq₁P hq₁
    · rw [codisjoint_iff, eq_top_iff]
      have hNle : N ≤ (Q₁ ⊔ Q₂) ⊔ C := by
        rw [← hCW', ← hQ1s]
        exact sup_le le_sup_right (sup_le (hPC.trans le_sup_right) (le_sup_left.trans le_sup_left))
      rw [← hQ2.sup_eq_top]
      exact sup_le hNle (le_sup_right.trans le_sup_left)
  let π₀ := (Q₁ ⊔ Q₂).projection C hRC
  have hπC : ∀ x ∈ C, π₀ x = 0 := fun x hx => Submodule.projection_apply_of_mem_right hRC hx
  have hπsub : ∀ x, x - π₀ x ∈ C := Submodule.sub_projection_mem hRC
  have hπW : ∀ x ∈ N, π₀ x ∈ W := by
    intro x hx
    have h1 : π₀ x ∈ Q₁ ⊔ Q₂ := Submodule.projection_apply_mem hRC x
    have h2 : π₀ x ∈ N := by
      have e : π₀ x = x - (x - π₀ x) := by abel
      rw [e]; exact N.sub_mem hx (hCN (hπsub x))
    have h3 : π₀ x ∈ (Q₁ ⊔ Q₂) ⊓ N := ⟨h1, h2⟩
    rw [sup_inf_assoc_of_le Q₂ (hQ1W.trans hWN), inf_comm, hQ2.disjoint.eq_bot, sup_bot_eq] at h3
    exact hQ1W h3
  let f : Matrix (Fin (tgtInst y τ).base.D) (Fin y.base.D) (ZMod y.p) :=
    f₀ * LinearMap.toMatrix' π₀
  have hf : ∀ x, f *ᵥ x = f₀ *ᵥ π₀ x := fun x => by
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  have hfP : ∀ v ∈ y.base.Psp (decFp y.p), f *ᵥ v ∈ (tgtInst y τ).base.Psp (decFp y.p) := by
    intro v hv
    rw [hf, hπC v (hPC hv), Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  have hfeq : ∀ (g : y.base.H), ∀ x ∈ y.base.Nsp (decFp y.p), f *ᵥ (y.base.L ρ g *ᵥ x) -
      (tgtInst y τ).base.L ρT g *ᵥ (f *ᵥ x) ∈ (tgtInst y τ).base.Psp (decFp y.p) := by
    intro g x hx
    rw [hf, hf]
    have hwx : π₀ x ∈ W := hπW x hx
    have hLw : y.base.L ρ g *ᵥ π₀ x ∈ W := hWinv g ⟨π₀ x, hwx, rfl⟩
    have e1 : π₀ (y.base.L ρ g *ᵥ x) = π₀ (y.base.L ρ g *ᵥ π₀ x) := by
      have e : y.base.L ρ g *ᵥ x = y.base.L ρ g *ᵥ π₀ x + y.base.L ρ g *ᵥ (x - π₀ x) := by
        rw [← Matrix.mulVec_add, add_sub_cancel]
      rw [e, map_add, hπC (y.base.L ρ g *ᵥ (x - π₀ x)) (hCinv g ⟨_, hπsub x, rfl⟩), add_zero]
    set δ := y.base.L ρ g *ᵥ π₀ x - π₀ (y.base.L ρ g *ᵥ π₀ x) with hδ
    have hδP : δ ∈ P := hCW ▸ ⟨hπsub _, W.sub_mem hLw (hπW _ (hWN hLw))⟩
    have e2 : π₀ (y.base.L ρ g *ᵥ π₀ x) = y.base.L ρ g *ᵥ π₀ x - δ := by rw [hδ]; abel
    rw [e1, e2, Matrix.mulVec_sub]
    have e3 : f₀ *ᵥ (y.base.L ρ g *ᵥ π₀ x) - f₀ *ᵥ δ - (tgtInst y τ).base.L ρT g *ᵥ (f₀ *ᵥ π₀ x) =
        (f₀ *ᵥ (y.base.L ρ g *ᵥ π₀ x) - (tgtInst y τ).base.L ρT g *ᵥ (f₀ *ᵥ π₀ x)) - f₀ *ᵥ δ := by
      abel
    rw [e3]
    exact Submodule.sub_mem _ (hf0eq g _ hwx) (hf0P δ hδP)
  have hfv := hall τ hτ ρT hρT f hfP hfeq
  rw [hf, map_add, hπC a (hAC ha), zero_add] at hfv
  have hπb : π₀ b ∈ P := hKf _ (hπW b hbN) hfv
  apply hbC
  have e : b = (b - π₀ b) + π₀ b := by abel
  rw [e]
  exact C.add_mem (hπsub b) (hPC hπb)

end GroupIso.W4Cubic
