import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadInst

/-!
# The bad-tuple family: validity and transporter of the observation comparison

For the instance `W18Bal.instB` of `TTI2/Deep/W18Bal/BadInst.lean` on the comparison of Step G7 in
the balanced one-pair pattern (`tensor:affine-reduction`):

* `MapB`, `FixB`: `h` maps the marks `ξₖ` to `ξ'ₖ` and the contractions `Cₖ` to `C'ₖ` modulo the
  invariant pairings `𝕂 N₀`; `h` fixes them modulo `𝕂 N₀`; `coset_iffB`: if `u` maps the source
  to the target, `u h` does exactly when `h` fixes the source;
* `ch_mem_Psp`: with zero listed translations and an invariant `P`, every cocycle takes values in
  `P`;
* `validB`: the instance is valid (`quadratic:evaluation-problem`) for every catalogue constant and
  threshold;
* `transB_iff`: its transporter is the set of `h` with `MapB`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Bal

open Matrix
open GroupIso.W17Bal
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1)
open GroupIso.W10DeepG2 (unitRows spanVecs_unitRows)
open GroupIso.W11DeepT (vec2 zeroV cat0)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (pairSp commSub)
open GroupIso.GroupIsoSec.ModAlg (getD_map_range)

/-! ### Maps of observations -/

section Map

variable {K : Type*} [Field K] {G : Type*} [Group G] {d : ℕ → ℕ} (D : Subgroup G)
  (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) K) (i : ℕ)

/-- **`h` maps the observations `(ξₖ, Cₖ)` to `(ξ'ₖ, C'ₖ)`** modulo the invariant pairings:
`ρ_i(h)^{-ᵀ} ξₖ = ξ'ₖ` and `ρ_j(h) Cₖ ρ_l(h)ᵀ - C'ₖ ∈ 𝕂 N₀`. -/
def MapB (h : G) (v w : Fin 3 → Fin (d i) → K)
    (Cs Ds : Fin 3 → Matrix (Fin (d (othJ i))) (Fin (d (othL i))) K) : Prop :=
  ∀ k, (ρ i h)⁻¹ᵀ *ᵥ v k = w k ∧
    ρ (othJ i) h * Cs k * (ρ (othL i) h)ᵀ - Ds k ∈ pairSp D (ρ (othJ i)) (ρ (othL i))

/-- **`h` fixes the observations** modulo the invariant pairings. -/
def FixB (h : G) (v : Fin 3 → Fin (d i) → K)
    (Cs : Fin 3 → Matrix (Fin (d (othJ i))) (Fin (d (othL i))) K) : Prop :=
  MapB D ρ i h v v Cs Cs

variable {D ρ i}

theorem inv_mulVec_mul (u h : G) (v : Fin (d i) → K) :
    (ρ i (u * h))⁻¹ᵀ *ᵥ v = (ρ i u)⁻¹ᵀ *ᵥ ((ρ i h)⁻¹ᵀ *ᵥ v) := by
  rw [map_mul, Matrix.mul_inv_rev, Matrix.transpose_mul, Matrix.mulVec_mulVec]

theorem inv_mulVec_inj (u : G) {v v' : Fin (d i) → K}
    (h : (ρ i u)⁻¹ᵀ *ᵥ v = (ρ i u)⁻¹ᵀ *ᵥ v') : v = v' := by
  have hu : IsUnit (ρ i u).det := by
    have := (ρ i).map_mul u u⁻¹
    rw [mul_inv_cancel, map_one] at this
    exact Matrix.isUnit_det_of_right_inverse this.symm
  have e : (ρ i u)ᵀ * (ρ i u)⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
  have := congrArg (fun z => (ρ i u)ᵀ *ᵥ z) h
  simp only [Matrix.mulVec_mulVec, e, Matrix.one_mulVec] at this
  exact this

/-- **The candidates of a coset have the stabilizer of the source as group** (modulo the
invariant pairings). -/
theorem coset_iffB {N₀ : Matrix (Fin (d (othJ i))) (Fin (d (othL i))) K}
    (hS : Setting D (ρ (othJ i)) (ρ (othL i)) N₀) {u : G} {v w : Fin 3 → Fin (d i) → K}
    {Cs Ds : Fin 3 → Matrix (Fin (d (othJ i))) (Fin (d (othL i))) K}
    (hu : MapB D ρ i u v w Cs Ds) (h : G) :
    MapB D ρ i (u * h) v w Cs Ds ↔ FixB D ρ i h v Cs := by
  refine forall_congr' fun k => ?_
  obtain ⟨h1, h2⟩ := hu k
  have e : ρ (othJ i) (u * h) * Cs k * (ρ (othL i) (u * h))ᵀ - Ds k =
      ρ (othJ i) u * (ρ (othJ i) h * Cs k * (ρ (othL i) h)ᵀ - Cs k) * (ρ (othL i) u)ᵀ +
        (ρ (othJ i) u * Cs k * (ρ (othL i) u)ᵀ - Ds k) := by
    rw [map_mul, map_mul, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [inv_mulVec_mul, e, ← h1]
  constructor
  · rintro ⟨e1, e2⟩
    refine ⟨inv_mulVec_inj u e1, ?_⟩
    have := Submodule.sub_mem _ e2 h2
    rw [add_sub_cancel_right] at this
    exact (pair_act_iff hS u _).1 this
  · rintro ⟨e1, e2⟩
    exact ⟨by rw [e1], Submodule.add_mem _ (pair_act hS u e2) h2⟩

theorem fixB_one (v : Fin 3 → Fin (d i) → K)
    (Cs : Fin 3 → Matrix (Fin (d (othJ i))) (Fin (d (othL i))) K) : FixB D ρ i 1 v Cs := by
  intro k
  simp

end Map

/-! ### Cocycles with zero translations -/

section Coc

variable {I : QTMTInst} {p : ℕ} [Fact p.Prime]

/-- **A cocycle takes values in `P`** when the listed translations are zero and `P` is
invariant. -/
theorem ch_mem_Psp (hp : I.field.p = p)
    (hc : ∀ j < I.gens.length, decVec (decFp p) I.D (I.c.getD j []) = 0)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (hinv : ∀ h, (I.Psp (decFp p)).map (Matrix.toLin' (I.L ρ h)) ≤ I.Psp (decFp p))
    {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch) (h : I.H) :
    ch h ∈ I.Psp (decFp p) := by
  have hL : ∀ g (v : Fin I.D → ZMod p), v ∈ I.Psp (decFp p) → I.L ρ g *ᵥ v ∈ I.Psp (decFp p) :=
    fun g v hv => hinv g ⟨v, hv, rfl⟩
  have hco : ∀ g h : I.H, ch g + I.L ρ g *ᵥ ch h - ch (g * h) ∈ I.Psp (decFp p) := fun g h => by
    have := Submodule.neg_mem _ (hch.2.1 g h)
    rwa [neg_sub] at this
  have h1 : ch 1 ∈ I.Psp (decFp p) := by
    have e := hco 1 1
    rw [mul_one, GroupIso.Deg2.Alg.L_one I ρ hp, one_mulVec, add_sub_cancel_right] at e
    exact e
  let T : Subgroup (Equiv.Perm (Fin I.m)) :=
    { carrier := {σ | ∃ hσ : σ ∈ I.H, ch ⟨σ, hσ⟩ ∈ I.Psp (decFp p)}
      one_mem' := ⟨I.H.one_mem, h1⟩
      mul_mem' := by
        rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
        refine ⟨I.H.mul_mem ha hb, ?_⟩
        have := Submodule.sub_mem _ (Submodule.add_mem _ ea (hL ⟨a, ha⟩ _ eb)) (hco ⟨a, ha⟩ ⟨b, hb⟩)
        rwa [sub_sub_cancel] at this
      inv_mem' := by
        rintro a ⟨ha, ea⟩
        refine ⟨I.H.inv_mem ha, ?_⟩
        have e := hco ⟨a⁻¹, I.H.inv_mem ha⟩ ⟨a, ha⟩
        have e1 : (⟨a⁻¹, I.H.inv_mem ha⟩ : I.H) * ⟨a, ha⟩ = 1 := Subtype.ext (inv_mul_cancel a)
        rw [e1] at e
        have := Submodule.sub_mem _ (Submodule.add_mem _ e h1) (hL ⟨a⁻¹, I.H.inv_mem ha⟩ _ ea)
        rwa [sub_add_cancel, add_sub_cancel_right] at this }
  have hle : I.H ≤ T := by
    show Subgroup.closure _ ≤ T
    rw [Subgroup.closure_le]
    rintro σ ⟨l, hl, hσ⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    refine ⟨mem_genGroup_of_permRep (List.getElem_mem hj) hσ, ?_⟩
    have e := hch.2.2 j hj σ hσ
    rwa [hc j hj, sub_zero] at e
  obtain ⟨_, e⟩ := hle h.2
  exact e

end Coc

/-! ### Well-formed listed vectors -/

theorem wf_vec2B {p : ℕ} (hp : 0 < p) (n : ℕ) (w C : FVec)
    (hC : ∀ e ∈ C, e.length = 1 ∧ ∀ x ∈ e, x < p) :
    ∀ e ∈ vec2 p n w C, e.length = 1 ∧ ∀ x ∈ e, x < p := by
  intro e he
  simp only [vec2, FpLA.toFVec, FpLA.vecN, List.mem_append, List.mem_map, List.mem_range] at he
  rcases he with ⟨a, ⟨k, -, rfl⟩, rfl⟩ | he
  · exact ⟨rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact Nat.mod_lt _ hp⟩
  · exact hC e he

theorem wf_vB3 {I : QTMTInst} {i : ℕ} {p : ℕ} (hp : 0 < p) (w C : Fin 3 → FVec)
    (hC : ∀ k, (C k).length = I.d (othJ i) * I.d (othL i))
    (hCw : ∀ k, ∀ e ∈ C k, e.length = 1 ∧ ∀ x ∈ e, x < p) :
    WellFormedVec p 1 (dB I i) (vB3 p (I.d i) w C) := by
  refine ⟨?_, fun e he => ?_⟩
  · simp only [vB3, List.length_append, length_vec2, hC, List.length_nil, add_zero, dB]
    ring
  · simp only [vB3, List.append_nil, List.mem_append] at he
    rcases he with he | he | he
    · exact wf_vec2B hp _ _ _ (hCw 0) e he
    · exact wf_vec2B hp _ _ _ (hCw 1) e he
    · exact wf_vec2B hp _ _ _ (hCw 2) e he

theorem wf_zeroV {p : ℕ} (hp : 0 < p) (n : ℕ) : ∀ e ∈ zeroV n, e.length = 1 ∧ ∀ x ∈ e, x < p := by
  intro e he
  simp only [zeroV, List.mem_map, List.mem_range] at he
  obtain ⟨k, -, rfl⟩ := he
  exact ⟨rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact hp⟩

/-! ### Validity and the transporter -/

section Spec

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {i : ℕ} (hi : i < 3) (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
include hg hC hρ hi hirr hS

/-- **The relations are invariant.** -/
theorem psp_invB (S S' : FVec × FVec × FVec) (h : g.1.H) :
    ((instB C g.1 i S S').Psp (decFp g.1.field.p)).map
        (Matrix.toLin' ((instB C g.1 i S S').L ρ h)) ≤
      (instB C g.1 i S S').Psp (decFp g.1.field.p) := by
  rintro _ ⟨v, hv, rfl⟩
  have hv' := (mem_PspB_iff hg hC hρ hi hirr hS v).1 hv
  refine (mem_PspB_iff hg hC hρ hi hirr hS _).2 fun k => ?_
  have e : Matrix.toLin' ((instB C g.1 i S S').L ρ h) v =
      shapeMat g.1.field.p g.1.d (fun i => ρ i h) (shB3 i) *ᵥ v := rfl
  rw [e]
  refine ⟨(mkB_mulVec (d := g.1.d) (i := i) g.1.field.p (fun i => ρ i h) v k).trans ?_,
    ?_⟩
  · rw [(hv' k).1, Matrix.mulVec_zero]
  · rw [show mtB g.1.d i (shapeMat g.1.field.p g.1.d (fun i => ρ i h) (shB3 i) *ᵥ v) k = _ from
      mtB_mulVec (d := g.1.d) (i := i) g.1.field.p (fun i => ρ i h) v k]
    exact pair_act hS h (hv' k).2

/-- **The degree-2 instance of a triple of marks is valid** for every catalogue constant and
threshold. -/
theorem validB (S S' : FVec × FVec × FVec) (κ β C' : ℕ) : (evalB C g.1 i S S').Valid 2 κ β C' := by
  obtain ⟨hpr, hfield, hv⟩ := hg.ok.1
  have hp0 : 0 < g.1.field.p := hpr.pos
  have hdeg : g.1.field.deg = 1 := by rw [hfield]; rfl
  have hs3 : 3 ≤ g.1.dims.length := by rcases hg.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  set J := instB C g.1 i S S' with hJ
  have hD : J.D = dB g.1 i := instB_D C g.1 i S S'
  have hN : J.Nsp (decFp g.1.field.p) = ⊤ := spanVecs_unitRows hD
  have hc0 : ∀ j, decVec (decFp g.1.field.p) J.D (J.c.getD j []) = 0 := by
    intro j
    by_cases hj : j < g.1.gens.length
    · show decVec _ _ ((g.1.gens.map fun _ => zeroV (dB g.1 i)).getD j []) = 0
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hD]
      exact GroupIso.W11DeepT.decVec_zeroV _
    · show decVec _ _ ((g.1.gens.map fun _ => zeroV (dB g.1 i)).getD j []) = 0
      rw [List.getD_eq_default _ _ (by simpa using hj)]
      funext k; simp [decVec, decFp]
  have hlenO : ∀ (t : FVec) (S₀ : FVec × FVec × FVec) (k : Fin 3),
      ((![obsL C g.1 i t S₀.1, obsL C g.1 i t S₀.2.1, obsL C g.1 i t S₀.2.2] : Fin 3 → FVec) k).length =
        g.1.d (othJ i) * g.1.d (othL i) := by
    intro t S₀ k; fin_cases k <;> exact length_obsL _ _ _ _ _
  have hwfO : ∀ (t : FVec) (S₀ : FVec × FVec × FVec) (k : Fin 3), ∀ e ∈
      ((![obsL C g.1 i t S₀.1, obsL C g.1 i t S₀.2.1, obsL C g.1 i t S₀.2.2] : Fin 3 → FVec) k),
        e.length = 1 ∧ ∀ x ∈ e, x < g.1.field.p := by
    intro t S₀ k; fin_cases k <;> exact wf_flatM hp0 _ _ _
  have hval : J.ValidOver (decFp g.1.field.p) 2 := by
    refine
      { perms := hv.perms
        reps_len := hv.reps_len
        reps_wf := hv.reps_wf
        rep := hv.rep
        factors := fun c hc f hf => ?_
        degree := by simp [TensorShape.degree, J, instB, shB3, sh1, shB]
        vecs_wf := fun u hu => ?_
        P_le_N := by rw [hN]; exact le_top
        invariant := fun ρ' hρ' h => ?_
        cocycle := fun ρ' _ => ⟨fun _ => 0, fun h => by rw [hN]; trivial,
          fun g h => by simp, fun j hj σ _ => by rw [hc0 j]; simp⟩
        x_mem := by rw [hN]; trivial
        y_mem := by rw [hN]; trivial
        budget := hv.budget }
    · show f.idx < g.1.dims.length
      have h1 := GroupIso.W16Jz.othJ_lt' i
      have h2 : othL i < 3 := GroupIso.W16Jz.othL_lt' i
      simp only [J, instB, shB3, sh1, shB, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hf <;>
        (rcases hf with rfl | rfl) <;> simp <;> omega
    · show WellFormedVec g.1.field.p g.1.field.deg J.D u
      rw [hD, hdeg]
      simp only [J, instB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with ((hu | hu) | hu) | rfl | rfl
      · obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hu
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
        refine wf_vB3 hp0 _ _ (fun k' => ?_) (fun k' => ?_)
        · split_ifs
          · exact length_pzL _ _ _ _
          · exact length_zeroV _
        · split_ifs
          · exact wf_flatM hp0 _ _ _
          · exact wf_zeroV hp0 _
      · simp only [unitRows, List.mem_map, List.mem_range] at hu
        obtain ⟨k, -, rfl⟩ := hu
        refine ⟨by simp [GroupIso.Deg2.Alg2.FpA.unitV], fun e he => ?_⟩
        simp only [GroupIso.Deg2.Alg2.FpA.unitV, List.mem_map, List.mem_range] at he
        obtain ⟨k', -, rfl⟩ := he
        refine ⟨rfl, fun x hx => ?_⟩
        rw [List.mem_singleton.1 hx]
        split_ifs <;> [exact hpr.one_lt; exact hp0]
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hu
        exact ⟨length_zeroV _, wf_zeroV hp0 _⟩
      · exact wf_vB3 hp0 _ _ (hlenO _ _) (hwfO _ _)
      · exact wf_vB3 hp0 _ _ (hlenO _ _) (hwfO _ _)
    · obtain rfl := GroupIso.Deg2.Alg.rep_unique (I := g.1) hρ hρ'
      exact ⟨by rw [hN]; exact le_top, psp_invB hg hC hρ hi hirr hS S S' h⟩
  refine ⟨⟨hpr, hfield, hval⟩, ?_, fun ρ' _ => ?_⟩
  · intro c hc
    simp only [evalB, instB, shB3, sh1, shB, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (List.length_filter_le _ _).trans (by simp)
  · exact GroupIso.W11DeepT.catalogueOK_cat0 hp0 _ _ _ ρ' κ β C'

/-- **The transporter of the degree-2 instance of a triple of marks** (`tensor:affine-reduction`): the
`h ∈ H` mapping the marks `ξₖ` to `ξ'ₖ` and the contractions `T_x(ξₖ)` to `T_y(ξ'ₖ)` modulo the
invariant pairings. -/
theorem transB_iff (S S' : FVec × FVec × FVec) {ch : g.1.H → Fin (instB C g.1 i S S').D →
      ZMod g.1.field.p}
    (hch : (instB C g.1 i S S').CocycleOK (decFp g.1.field.p) ρ ch) (σ : Equiv.Perm (Fin g.1.m)) :
    σ ∈ (instB C g.1 i S S').Trans (decFp g.1.field.p) ρ ch ↔ ∃ h : g.1.H, h.1 = σ ∧
      MapB (Dh C g ρ) ρ i h (GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S)
        (GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S')
        (fun k => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x))
          (GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S k))
        (fun k => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.y))
          (GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S' k)) := by
  have hD : (instB C g.1 i S S').D = dB g.1 i := instB_D C g.1 i S S'
  have hc0 : ∀ j < (instB C g.1 i S S').gens.length,
      decVec (decFp g.1.field.p) (instB C g.1 i S S').D ((instB C g.1 i S S').c.getD j []) = 0 := by
    intro j hj
    show decVec _ _ ((g.1.gens.map fun _ => zeroV (dB g.1 i)).getD j []) = 0
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map, hD]
    exact GroupIso.W11DeepT.decVec_zeroV _
  have hchP : ∀ h, ch h ∈ (instB C g.1 i S S').Psp (decFp g.1.field.p) :=
    ch_mem_Psp (I := instB C g.1 i S S') (p := g.1.field.p) rfl hc0 (psp_invB hg hC hρ hi hirr hS S S') hch
  have hlenO : ∀ (t : FVec) (S₀ : FVec × FVec × FVec) (k : Fin 3),
      ((![obsL C g.1 i t S₀.1, obsL C g.1 i t S₀.2.1, obsL C g.1 i t S₀.2.2] : Fin 3 → FVec) k).length =
        g.1.d (othJ i) * g.1.d (othL i) := by
    intro t S₀ k; fin_cases k <;> exact length_obsL _ _ _ _ _
  have hmk : ∀ (t : FVec) (S₀ : FVec × FVec × FVec) (k : Fin 3),
      mkB g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (xB3 C g.1 i t S₀)) k =
        GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S₀ k := by
    intro t S₀ k
    rw [xB3, mkB_vB3 _ _ (hlenO t S₀)]
    fin_cases k <;> rfl
  have hmt : ∀ (t : FVec) (S₀ : FVec × FVec × FVec) (k : Fin 3),
      mtB g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (xB3 C g.1 i t S₀)) k =
        con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
          (GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S₀ k) := by
    intro t S₀ k
    rw [xB3, mtB_vB3 _ _ (hlenO t S₀)]
    fin_cases k
    · exact obsL_dec hg hi t S₀.1
    · exact obsL_dec hg hi t S₀.2.1
    · exact obsL_dec hg hi t S₀.2.2
  have key : ∀ h : g.1.H,
      (instB C g.1 i S S').L ρ h *ᵥ decVec (decFp g.1.field.p) (instB C g.1 i S S').D
          (instB C g.1 i S S').x + ch h -
        decVec (decFp g.1.field.p) (instB C g.1 i S S').D (instB C g.1 i S S').y ∈
          (instB C g.1 i S S').Psp (decFp g.1.field.p) ↔
      MapB (Dh C g ρ) ρ i h (GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S)
        (GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S')
        (fun k => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x))
          (GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S k))
        (fun k => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.y))
          (GroupIso.W14T23.decTr g.1.field.p (g.1.d i) S' k)) := by
    intro h
    set X := decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (xB3 C g.1 i g.1.x S)
    set Y := decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i)) (xB3 C g.1 i g.1.y S')
    have hP : ∀ v w : Fin (instB C g.1 i S S').D → ZMod g.1.field.p,
        v + ch h - w ∈ (instB C g.1 i S S').Psp (decFp g.1.field.p) ↔
          v - w ∈ (instB C g.1 i S S').Psp (decFp g.1.field.p) := fun v w => by
      rw [show v + ch h - w = (v - w) + ch h by abel]
      exact ⟨fun hv => by simpa using Submodule.sub_mem _ hv (hchP h),
        fun hv => Submodule.add_mem _ hv (hchP h)⟩
    rw [hP]
    refine (mem_PspB_iff hg hC hρ hi hirr hS _).trans (forall_congr' fun k => ?_)
    have e1 : mkB g.1.d i (shapeMat g.1.field.p g.1.d (fun i => ρ i h) (shB3 i) *ᵥ X - Y) k =
        mkB g.1.d i (shapeMat g.1.field.p g.1.d (fun i => ρ i h) (shB3 i) *ᵥ X) k - mkB g.1.d i Y k :=
      rfl
    have e2 : mtB g.1.d i (shapeMat g.1.field.p g.1.d (fun i => ρ i h) (shB3 i) *ᵥ X - Y) k =
        mtB g.1.d i (shapeMat g.1.field.p g.1.d (fun i => ρ i h) (shB3 i) *ᵥ X) k - mtB g.1.d i Y k := by
      ext; rfl
    show mkB g.1.d i (shapeMat g.1.field.p g.1.d (fun i => ρ i h) (shB3 i) *ᵥ X - Y) k = 0 ∧
      mtB g.1.d i (shapeMat g.1.field.p g.1.d (fun i => ρ i h) (shB3 i) *ᵥ X - Y) k ∈ _ ↔ _
    rw [e1, e2, mkB_mulVec, mtB_mulVec, hmk, hmk, hmt, hmt, sub_eq_zero]
  constructor
  · rintro ⟨h, rfl, e⟩
    exact ⟨h, rfl, (key h).1 e⟩
  · rintro ⟨h, rfl, e⟩
    exact ⟨h, rfl, (key h).2 e⟩

end Spec

end GroupIso.W18Bal
