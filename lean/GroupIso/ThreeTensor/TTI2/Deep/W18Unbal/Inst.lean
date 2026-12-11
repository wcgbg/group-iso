import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Alg

/-!
# The high-rank marked family: the degree-2 instance

The degree-2 comparison `instU k I x y` in `A_j ⊕ (V_k ⊗ V_l)` (`j = othJ k`, `l = othL k`) of the
high-rank marked family (`tensor:g7-unbalanced-pairing`), handled as the module `A₁ ⊕ (V₂ ⊗ V₃)` of Step T1
(`W11DeepT.shape2`) for the dimensions `dU d k = (d_j, d_k, d_l)`:

* `validU`: it is a valid instance of `quadratic:evaluation-problem` (`r = 2`) for all constants,
  when the listed vectors are well formed;
* `transU_iff`: its transporter is `{h : (ρ_j(h)^{-1})^T a = a' ∧ ρ_k(h) M ρ_l(h)^T = M'}` for the
  decoded summands `(a, M)` and `(a', M')` of the two vectors.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open Matrix
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.W9Deep (othJ othL)
open GroupIso.W11DeepT (shape2 e2 e2E vec2 zeroV cat0 decVec_zeroV catalogueOK_cat0 mulVec2_inl
  mulVec2_inr vec2_ext ch_eq_zero)
open GroupIso.W10DeepG2 (unitRows spanVecs_unitRows)

/-- The dimensions `(d_j, d_k, d_l)` of the summands. -/
def dU (d : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := fun t => if t = 0 then d (othJ k) else if t = 1 then d k else
  d (othL k)

/-- The matrices of the summands. -/
def mU {K : Type*} {d : ℕ → ℕ} (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (k : ℕ) :
    (t : ℕ) → Matrix (Fin (dU d k t)) (Fin (dU d k t)) K :=
  fun t => if h0 : t = 0 then h0 ▸ M (othJ k) else if h1 : t = 1 then h1 ▸ M k else
    (show d (othL k) = dU d k t by simp [dU, h0, h1]) ▸ M (othL k)

theorem shapeDimU (d : ℕ → ℕ) (k : ℕ) : shapeDim d (shapeU k) = shapeDim (dU d k) shape2 := rfl

theorem shapeDimU' (d : ℕ → ℕ) (k : ℕ) : shapeDim d (shapeU k) = d (othJ k) + d k * d (othL k) := by
  rw [shapeDimU, GroupIso.W11DeepT.shapeDim2']; rfl

theorem shapeMatU {K : Type*} [CommRing K] (p : ℕ) (d : ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (k : ℕ) :
    shapeMat p d M (shapeU k) = shapeMat p (dU d k) (mU M k) shape2 := rfl

variable {p : ℕ} [Fact p.Prime]

theorem instU_D (k : ℕ) (I : QTMTInst) (x y : FVec) :
    (instU k I x y).D = I.d (othJ k) + I.d k * I.d (othL k) := shapeDimU' I.d k

/-- **The degree-2 instance is valid** for every catalogue constant and threshold. -/
theorem validU {I : QTMTInst} (hI : I.ValidFp 3) (hs : 3 ≤ I.dims.length) {k : ℕ} (hk : k < 3)
    {x y : FVec} (hx : WellFormedVec I.field.p 1 (I.d (othJ k) + I.d k * I.d (othL k)) x)
    (hy : WellFormedVec I.field.p 1 (I.d (othJ k) + I.d k * I.d (othL k)) y)
    (κ β C : ℕ) : (evalU k I x y).Valid 2 κ β C := by
  obtain ⟨hpr, hfield, hv⟩ := hI
  have : Fact I.field.p.Prime := ⟨hpr⟩
  have hp0 : 0 < I.field.p := hpr.pos
  have hdeg : I.field.deg = 1 := by rw [hfield]; rfl
  set J := instU k I x y with hJ
  have hD : J.D = I.d (othJ k) + I.d k * I.d (othL k) := instU_D k I x y
  have hN : J.Nsp (decFp I.field.p) = ⊤ := spanVecs_unitRows hD
  have hP : J.Psp (decFp I.field.p) = ⊥ := by
    show spanVecs (decFp I.field.p) J.D ([] : List FVec) = ⊥
    simp [spanVecs]
  have hc0 : ∀ j, decVec (decFp I.field.p) J.D (J.c.getD j []) = 0 := by
    intro j
    by_cases hj : j < I.gens.length
    · show decVec _ _ ((I.gens.map fun _ => zeroV (I.d (othJ k) + I.d k * I.d (othL k))).getD j []) = 0
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hD]
      exact decVec_zeroV _
    · show decVec _ _ ((I.gens.map fun _ => zeroV (I.d (othJ k) + I.d k * I.d (othL k))).getD j []) = 0
      rw [List.getD_eq_default _ _ (by simpa using hj)]
      funext i; simp [decVec, decFp]
  have hj3 := GroupIso.W17Unbal.othJ_lt k
  have hl3 := GroupIso.W17Unbal.othL_lt k
  have hval : J.ValidOver (decFp I.field.p) 2 := by
    refine
      { perms := hv.perms
        reps_len := hv.reps_len
        reps_wf := hv.reps_wf
        rep := hv.rep
        factors := fun c hc f hf => ?_
        degree := show (shapeU k).degree ≤ 2 by simp [shapeU, TensorShape.degree]
        vecs_wf := fun u hu => ?_
        P_le_N := by rw [hP]; exact bot_le
        invariant := fun ρ _ h => by rw [hN, hP]; exact ⟨le_top, by simp⟩
        cocycle := fun ρ _ => ⟨fun _ => 0, fun h => by rw [hN]; trivial,
          fun g h => by rw [hP]; simp, fun j _ σ _ => by rw [hP, hc0 j]; simp⟩
        x_mem := by rw [hN]; trivial
        y_mem := by rw [hN]; trivial
        budget := hv.budget }
    · show f.idx < I.dims.length
      simp only [J, instU, shapeU, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp at hf
      · rw [hf]; simp; omega
      · rcases hf with rfl | rfl <;> simp <;> omega
    · show WellFormedVec I.field.p I.field.deg J.D u
      rw [hD, hdeg]
      simp only [J, instU, List.nil_append, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      rcases hu with (hu | hu) | rfl | rfl
      · simp only [unitRows, List.mem_map, List.mem_range] at hu
        obtain ⟨i, -, rfl⟩ := hu
        refine ⟨by simp [GroupIso.Deg2.Alg2.FpA.unitV], fun e he => ?_⟩
        simp only [GroupIso.Deg2.Alg2.FpA.unitV, List.mem_map, List.mem_range] at he
        obtain ⟨k', -, rfl⟩ := he
        refine ⟨rfl, fun x hx => ?_⟩
        rw [List.mem_singleton.1 hx]
        split_ifs <;> [exact hpr.one_lt; exact hp0]
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hu
        refine ⟨by simp [zeroV], fun e he => ?_⟩
        simp only [zeroV, List.mem_map, List.mem_range] at he
        obtain ⟨k', -, rfl⟩ := he
        exact ⟨rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact hp0⟩
      · exact hx
      · exact hy
  refine ⟨⟨hpr, hfield, hval⟩, ?_, fun ρ _ => ?_⟩
  · intro c hc
    simp only [evalU, instU, shapeU, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact (List.length_filter_le _ _).trans (by simp)
  · exact catalogueOK_cat0 hp0 _ _ _ ρ κ β C

/-- The decoded summand `A_j` of a listed vector of `A_j ⊕ (V_k ⊗ V_l)`. -/
noncomputable def partA (k : ℕ) (I : QTMTInst) (z : FVec) : Fin (I.d (othJ k)) → ZMod p :=
  fun a => decVec (decFp p) (shapeDim I.d (shapeU k)) z (e2 (dU I.d k) (.inl a))

/-- The decoded summand `V_k ⊗ V_l` of a listed vector of `A_j ⊕ (V_k ⊗ V_l)`. -/
noncomputable def partM (k : ℕ) (I : QTMTInst) (z : FVec) :
    Matrix (Fin (I.d k)) (Fin (I.d (othL k))) (ZMod p) :=
  Matrix.of fun b c => decVec (decFp p) (shapeDim I.d (shapeU k)) z (e2 (dU I.d k) (.inr (b, c)))

/-- **The transporter of the degree-2 instance** (`tensor:g7-unbalanced-pairing`): the `h ∈ H` with
`(ρ_j(h)^{-1})^T a = a'` and `ρ_k(h) M ρ_l(h)^T = M'`. -/
theorem transU_iff {I : QTMTInst} (hp : I.field.p = p) (k : ℕ) (x y : FVec)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    {ch : I.H → Fin (instU k I x y).D → ZMod p}
    (hch : (instU k I x y).CocycleOK (decFp p) ρ ch) (σ : Equiv.Perm (Fin I.m)) :
    σ ∈ (instU k I x y).Trans (decFp p) ρ ch ↔ ∃ h : I.H, h.1 = σ ∧
      (ρ (othJ k) h)⁻¹ᵀ *ᵥ partA k I x = partA k I y ∧
      ρ k h * partM k I x * (ρ (othL k) h)ᵀ = partM k I y := by
  subst hp
  have hP : (instU k I x y).Psp (decFp I.field.p) = ⊥ := by
    show spanVecs (decFp I.field.p) (instU k I x y).D ([] : List FVec) = ⊥
    simp [spanVecs]
  have hc : ∀ j < (instU k I x y).gens.length,
      decVec (decFp I.field.p) (instU k I x y).D ((instU k I x y).c.getD j []) = 0 := by
    intro j hj
    show decVec _ _ ((I.gens.map fun _ => zeroV (I.d (othJ k) + I.d k * I.d (othL k))).getD j []) = 0
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map, instU_D]
    exact decVec_zeroV _
  have h0 := fun h => ch_eq_zero (I := instU k I x y) (p := I.field.p) rfl hP hc hch h
  have hL : ∀ h : I.H, (instU k I x y).L ρ h =
      shapeMat I.field.p (dU I.d k) (mU (fun i => ρ i h) k) shape2 := fun _ => rfl
  constructor
  · rintro ⟨h, rfl, e⟩
    rw [hP, Submodule.mem_bot, h0, add_zero, sub_eq_zero] at e
    refine ⟨h, rfl, ?_, ?_⟩
    · funext a
      have := congrFun e (e2 (dU I.d k) (.inl a))
      erw [hL h, mulVec2_inl] at this
      exact this
    · ext b c
      have := congrFun e (e2 (dU I.d k) (.inr (b, c)))
      erw [hL h, mulVec2_inr] at this
      exact this
  · rintro ⟨h, rfl, e1, e2'⟩
    refine ⟨h, rfl, ?_⟩
    rw [hP, Submodule.mem_bot, show ch h = 0 from h0 h, add_zero, sub_eq_zero]
    refine vec2_ext (dU I.d k) (fun a => ?_) (fun b c => ?_)
    · erw [hL h, mulVec2_inl]
      exact congrFun e1 a
    · erw [hL h, mulVec2_inr]
      exact congrFun (congrFun e2' b) c

end GroupIso.W18Unbal
