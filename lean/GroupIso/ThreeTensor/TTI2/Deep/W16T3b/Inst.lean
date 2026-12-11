import GroupIso.ThreeTensor.TTI2.Deep.T.T23Inst

/-!
# Step T3(b): the degree-2 comparison of a list of contractions

Step T3(b) of Algorithm `tensor:algorithm` (`tensor:T3`) and the injective case of
`tensor:g7-field-value-exits`: once the action of a candidate `h ∈ H` on
`A₁` is fixed, "the remaining tensor comparison there is bilinear". For listed vectors
`u₁, …, u_k` of `A₁` (a basis) and candidate images `w₁, …, w_k`, the candidates `h ∈ H` with
`h uᵢ = wᵢ` and `h·C_{uᵢ}(T) = C_{wᵢ}(T')` for all `i` are the transporter of the list of pairs
`(uᵢ, C_{uᵢ}(T))` to `(wᵢ, C_{wᵢ}(T'))` in the degree-2 module `(A₁ ⊕ (V₂ ⊗ V₃))^k` (`k` copies of
`W11DeepT.shape2`). This generalizes the triple instance `W14T23.inst6` of Step T2 to `k` pairs.

* `shapeK k`, `vecK`, `normL`: the module, the listed source and target vectors.
* `instK I us ws`, `evalInstK I us ws`: the degree-2 instance.
* `validK`: it is a valid instance of `quadratic:evaluation-problem` for every `κ`, `β`, `C`.
* `transK_iff`: its transporter is the set of `h` matching the listed pairs.

Not a numbered environment; all proved.
-/

namespace GroupIso.W16T3b

open Matrix
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.W10DeepG2 (unitRows spanVecs_unitRows)
open GroupIso.W11DeepT (shape2 vec2 zeroV cat0 contr cV)
open GroupIso.W14T23 (vecZ_eq_iff of_cV length_cV PairEq)

/-! ### The module and the listed vectors -/

/-- **The degree-2 module of `k` pairs**, `(A₁ ⊕ (V₂ ⊗ V₃))^k`. -/
def shapeK : ℕ → TensorShape
  | 0 => []
  | k + 1 => shape2 ++ shapeK k

theorem shapeDimK (d : ℕ → ℕ) : ∀ k, shapeDim d (shapeK k) = k * (d 0 + d 1 * d 2)
  | 0 => by simp [shapeK, shapeDim]
  | k + 1 => by
    show d 0 * 1 + (d 1 * (d 2 * 1) + shapeDim d (shapeK k)) = _
    rw [shapeDimK d k]; ring

theorem mem_shapeK {c : Component} : ∀ {k}, c ∈ shapeK k → c ∈ shape2
  | 0, h => by simp [shapeK] at h
  | k + 1, h => by
    rcases List.mem_append.1 h with h | h
    · exact h
    · exact mem_shapeK h

theorem degree_le_of_forall {Z : TensorShape} {n : ℕ} (h : ∀ c ∈ Z, c.length ≤ n) :
    Z.degree ≤ n := by
  induction Z with
  | nil => simp [TensorShape.degree]
  | cons a Z ih =>
    simp only [TensorShape.degree, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h a List.mem_cons_self) (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem degree_shapeK (k : ℕ) : (shapeK k).degree ≤ 2 := by
  refine degree_le_of_forall fun c hc => ?_
  have := mem_shapeK hc
  simp only [shape2, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl <;> simp

/-- The listed vector `((u₁, C_{u₁}(T)), …, (u_k, C_{u_k}(T)))` of `(A₁ ⊕ (V₂ ⊗ V₃))^k`. -/
def vecK (p d0 d1 d2 : ℕ) (T : FVec) : List FVec → FVec
  | [] => []
  | u :: us => vec2 p d0 u (cV p d0 d1 d2 u T) ++ vecK p d0 d1 d2 T us

/-- The first `k` entries of a list, padded with empty vectors. -/
def normL (k : ℕ) (ws : List FVec) : List FVec := (List.range k).map fun i => ws.getD i []

theorem length_normL (k : ℕ) (ws : List FVec) : (normL k ws).length = k := by simp [normL]

theorem getD_normL {k i : ℕ} (hi : i < k) (ws : List FVec) : (normL k ws).getD i [] = ws.getD i [] := by
  simp [normL, hi]

/-! ### The instance -/

/-- **The degree-2 instance of a list of pairs** (`tensor:T3`, `tensor:g7-field-value-exits`): the group,
the modules and the matrices of the call `I`, the module `(A₁ ⊕ (V₂ ⊗ V₃))^k` (`k = |us|`) with
`N` the whole module, no translations, source `((u, C_u(T)))_{u ∈ us}` and target
`((w, C_w(T')))_{w ∈ ws}` (the first `k` entries of `ws`). -/
def instK (I : QTMTInst) (us ws : List FVec) : QTMTInst where
  field := I.field
  m := I.m
  gens := I.gens
  dims := I.dims
  reps := I.reps
  shape := shapeK us.length
  P := []
  N := unitRows (us.length * (I.d 0 + I.d 1 * I.d 2))
  c := I.gens.map fun _ => zeroV (us.length * (I.d 0 + I.d 1 * I.d 2))
  x := vecK I.field.p (I.d 0) (I.d 1) (I.d 2) I.x us
  y := vecK I.field.p (I.d 0) (I.d 1) (I.d 2) I.y (normL us.length ws)
  budget := I.budget

/-- **The degree-2 instance of a list of pairs with the empty catalogue.** -/
def evalInstK (I : QTMTInst) (us ws : List FVec) : EvalQTMTInst :=
  ⟨instK I us ws, I.dims.length, cat0⟩

theorem instK_D (I : QTMTInst) (us ws : List FVec) :
    (instK I us ws).D = us.length * (I.d 0 + I.d 1 * I.d 2) :=
  shapeDimK I.d us.length

section Valid

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem wf_vecK (hp : 0 < p) (d0 d1 d2 : ℕ) (T : FVec) :
    ∀ us : List FVec, WellFormedVec p 1 (us.length * (d0 + d1 * d2)) (vecK p d0 d1 d2 T us)
  | [] => ⟨by simp [vecK], fun e he => by simp [vecK] at he⟩
  | u :: us => by
    have h1 := GroupIso.W11DeepT.wf_vec2 hp d0 d1 d2 u u T
    have h2 := wf_vecK hp d0 d1 d2 T us
    refine ⟨?_, fun e he => ?_⟩
    · simp only [vecK, List.length_append, List.length_cons]
      rw [h1.1, h2.1]; ring
    · simp only [vecK, List.mem_append] at he
      rcases he with he | he
      · exact h1.2 e he
      · exact h2.2 e he

/-- **The degree-2 instance of a list of pairs is valid** for every catalogue constant and
threshold, when the call is a valid degree-3 instance over `F_p` with at least three modules. -/
theorem validK {I : QTMTInst} (hI : I.ValidFp 3) (hs : 3 ≤ I.dims.length) (us ws : List FVec)
    (κ β C : ℕ) : (evalInstK I us ws).Valid 2 κ β C := by
  obtain ⟨hpr, hfield, hv⟩ := hI
  have : Fact I.field.p.Prime := ⟨hpr⟩
  have hp0 : 0 < I.field.p := hpr.pos
  have hdeg : I.field.deg = 1 := by rw [hfield]; rfl
  set J := instK I us ws with hJ
  have hD : J.D = us.length * (I.d 0 + I.d 1 * I.d 2) := instK_D I us ws
  have hN : J.Nsp (decFp I.field.p) = ⊤ := spanVecs_unitRows hD
  have hP : J.Psp (decFp I.field.p) = ⊥ := by
    show spanVecs (decFp I.field.p) J.D ([] : List FVec) = ⊥
    simp [spanVecs]
  have hc0 : ∀ j, decVec (decFp I.field.p) J.D (J.c.getD j []) = 0 := by
    intro j
    by_cases hj : j < I.gens.length
    · show decVec _ _ ((I.gens.map fun _ => zeroV (us.length * (I.d 0 + I.d 1 * I.d 2))).getD j []) = 0
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hD]
      exact GroupIso.W11DeepT.decVec_zeroV _
    · show decVec _ _ ((I.gens.map fun _ => zeroV (us.length * (I.d 0 + I.d 1 * I.d 2))).getD j []) = 0
      rw [List.getD_eq_default _ _ (by simpa using hj)]
      funext i; simp [decVec, decFp]
  have hval : J.ValidOver (decFp I.field.p) 2 := by
    refine
      { perms := hv.perms
        reps_len := hv.reps_len
        reps_wf := hv.reps_wf
        rep := hv.rep
        factors := fun c hc f hf => ?_
        degree := degree_shapeK _
        vecs_wf := fun u hu => ?_
        P_le_N := by rw [hP]; exact bot_le
        invariant := fun ρ _ h => by rw [hN, hP]; exact ⟨le_top, by simp⟩
        cocycle := fun ρ _ => ⟨fun _ => 0, fun h => by rw [hN]; trivial,
          fun g h => by rw [hP]; simp, fun j _ σ _ => by rw [hP, hc0 j]; simp⟩
        x_mem := by rw [hN]; trivial
        y_mem := by rw [hN]; trivial
        budget := hv.budget }
    · show f.idx < I.dims.length
      have hc' := mem_shapeK hc
      simp only [shape2, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl <;> simp at hf <;> rcases hf with rfl | rfl <;> simp <;> omega
    · show WellFormedVec I.field.p I.field.deg J.D u
      rw [hD, hdeg]
      simp only [J, instK, List.nil_append, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      rcases hu with (hu | hu) | rfl | rfl
      · simp only [unitRows, List.mem_map, List.mem_range] at hu
        obtain ⟨i, -, rfl⟩ := hu
        refine ⟨by simp [GroupIso.Deg2.Alg2.FpA.unitV], fun e he => ?_⟩
        simp only [GroupIso.Deg2.Alg2.FpA.unitV, List.mem_map, List.mem_range] at he
        obtain ⟨k, -, rfl⟩ := he
        refine ⟨rfl, fun x hx => ?_⟩
        rw [List.mem_singleton.1 hx]
        split_ifs <;> [exact hpr.one_lt; exact hp0]
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hu
        refine ⟨by simp [zeroV], fun e he => ?_⟩
        simp only [zeroV, List.mem_map, List.mem_range] at he
        obtain ⟨k, -, rfl⟩ := he
        exact ⟨rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact hp0⟩
      · exact wf_vecK hp0 _ _ _ _ _
      · have := wf_vecK hp0 (I.d 0) (I.d 1) (I.d 2) I.y (normL us.length ws)
        rwa [length_normL] at this
  refine ⟨⟨hpr, hfield, hval⟩, ?_, fun ρ _ => ?_⟩
  · intro c hc
    have hc' := mem_shapeK hc
    simp only [shape2, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl <;> exact (List.length_filter_le _ _).trans (by simp)
  · exact GroupIso.W11DeepT.catalogueOK_cat0 hp0 _ _ _ ρ κ β C

end Valid

/-! ### The transporter -/

section Trans

variable {p : ℕ} [Fact p.Prime]

/-- **Peeling off the copies**: on `(A₁ ⊕ (V₂ ⊗ V₃))^k`, the listed source vector of `us` is mapped
to the listed target vector of `ws` (of the same length) exactly when each pair is mapped. -/
theorem vecK_eq_iff (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p))
    (T T' : FVec) : ∀ (us ws : List FVec), us.length = ws.length →
    (shapeMat p d M (shapeK us.length) *ᵥ
        decVec (decFp p) (shapeDim d (shapeK us.length)) (vecK p (d 0) (d 1) (d 2) T us) =
      decVec (decFp p) (shapeDim d (shapeK us.length)) (vecK p (d 0) (d 1) (d 2) T' ws) ↔
    List.Forall₂ (fun u w => (M 0)⁻¹ᵀ *ᵥ decVec (decFp p) (d 0) u = decVec (decFp p) (d 0) w ∧
      M 1 * contr d (decVec (decFp p) (d 0) u) (decVec (decFp p) (shapeDim d rootShape) T) *
        (M 2)ᵀ = contr d (decVec (decFp p) (d 0) w) (decVec (decFp p) (shapeDim d rootShape) T'))
      us ws)
  | [], [], _ => by
    simp only [List.length_nil, List.forall₂_nil_left_iff, iff_true]
    funext i; exact i.elim0
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | u :: us, w :: ws, h => by
    have hl : us.length = ws.length := by simpa using h
    have ih := vecK_eq_iff d M T T' us ws hl
    show shapeMat p d M (shape2 ++ shapeK us.length) *ᵥ
        decVec (decFp p) (shapeDim d (shape2 ++ shapeK us.length))
          (vec2 p (d 0) u (cV p (d 0) (d 1) (d 2) u T) ++ vecK p (d 0) (d 1) (d 2) T us) =
      decVec (decFp p) (shapeDim d (shape2 ++ shapeK us.length))
          (vec2 p (d 0) w (cV p (d 0) (d 1) (d 2) w T') ++ vecK p (d 0) (d 1) (d 2) T' ws) ↔ _
    rw [vecZ_eq_iff _ _ _ _ _ _ _ _ _ (length_cV _ _ _ _ _ _) (length_cV _ _ _ _ _ _), ih,
      List.forall₂_cons, of_cV, of_cV]

/-- **The transporter of the degree-2 instance of a list of pairs** (`tensor:T3`): the
`h ∈ H` matching each pair `(u, C_u(T))`, `u ∈ us`, with the corresponding `(w, C_w(T'))`. -/
theorem transK_iff {I : QTMTInst} (hp : I.field.p = p) (us ws : List FVec)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    {ch : I.H → Fin (instK I us ws).D → ZMod p}
    (hch : (instK I us ws).CocycleOK (decFp p) ρ ch) (σ : Equiv.Perm (Fin I.m)) :
    σ ∈ (instK I us ws).Trans (decFp p) ρ ch ↔ ∃ h : I.H, h.1 = σ ∧
      List.Forall₂ (PairEq ρ h) us (normL us.length ws) := by
  subst hp
  have hP : (instK I us ws).Psp (decFp I.field.p) = ⊥ := by
    show spanVecs (decFp I.field.p) (instK I us ws).D ([] : List FVec) = ⊥
    simp [spanVecs]
  have hc : ∀ j < (instK I us ws).gens.length,
      decVec (decFp I.field.p) (instK I us ws).D ((instK I us ws).c.getD j []) = 0 := by
    intro j hj
    show decVec _ _ ((I.gens.map fun _ => zeroV (us.length * (I.d 0 + I.d 1 * I.d 2))).getD j []) = 0
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
      instK_D]
    exact GroupIso.W11DeepT.decVec_zeroV _
  have h0 := fun h => GroupIso.W11DeepT.ch_eq_zero (I := instK I us ws) (p := I.field.p) rfl hP hc
    hch h
  have key : ∀ h : I.H, (shapeMat I.field.p I.d (fun i => ρ i h) (shapeK us.length) *ᵥ
      decVec (decFp I.field.p) (shapeDim I.d (shapeK us.length))
        (vecK I.field.p (I.d 0) (I.d 1) (I.d 2) I.x us) =
      decVec (decFp I.field.p) (shapeDim I.d (shapeK us.length))
        (vecK I.field.p (I.d 0) (I.d 1) (I.d 2) I.y (normL us.length ws))) ↔
      List.Forall₂ (PairEq ρ h) us (normL us.length ws) := fun h =>
    vecK_eq_iff I.d (fun i => ρ i h) I.x I.y us (normL us.length ws) (length_normL _ _).symm
  constructor
  · rintro ⟨h, rfl, e⟩
    rw [hP, Submodule.mem_bot, h0, add_zero, sub_eq_zero] at e
    exact ⟨h, rfl, (key h).1 e⟩
  · rintro ⟨h, rfl, e⟩
    refine ⟨h, rfl, ?_⟩
    rw [hP, Submodule.mem_bot, show ch h = 0 from h0 h, add_zero, sub_eq_zero]
    exact (key h).2 e

end Trans

end GroupIso.W16T3b
