import GroupIso.ThreeTensor.TTI2.Deep.G7.Mark1
import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.Inst

/-!
# The balanced one-pair pattern: the transporter of a frame of marks

The injective case of `tensor:g7-field-value-exits` fixes the action of a
solution on the irreducible argument `A_i`: once a candidate action on `A_i` is chosen, the
elements of `H` with this action form one coset `u K` of the subgroup `K` fixing `A_i`
pointwise ("its source stabilizer `K_{θ,κ}` fixes `A_i` pointwise", `tensor:g7-field-value-exits`). For the
marks `v₁, …, v_n ∈ V_k` and candidate images `w₁, …, w_n` this coset is the transporter of a
comparison of degree one in the module `V_k^n` (marks transforming by `ξ ↦ ρ_k(h)^{-T} ξ`), computed
by `transport:degree-two-evaluation`, as for one mark in `W13G7.inst1`.

* `shapeF k n`, `vecF`, `instF I k vs ws`, `evalInstF I k vs ws`: the instance, with the group, the
  modules and the matrices of the call `I`, the module `(V_k^*)^n` (`n = |vs|`), `N` the whole
  module, no translations, source `(v₁, …, v_n)` and target `(w₁, …, w_n)`, and the empty catalogue.
* `validF`: it is a valid instance of `quadratic:evaluation-problem` for every `κ`, `β`, `C`.
* `transF_iff`: its transporter is `{h : ρ_k(h)^{-T} v_t = w_t for all t}`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Bal

open Matrix
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.ThreeTensor.TTI (kron_apply blockSum_castAdd)
open GroupIso.W10DeepG2 (unitRows spanVecs_unitRows)
open GroupIso.W11DeepT (zeroV cat0 catalogueOK_cat0 decVec_zeroV ch_eq_zero)
open GroupIso.W14T23 (blockSum_mulVec_castAdd blockSum_mulVec_natAdd kron1_mulVec)
open GroupIso.GroupIsoSec.ModAlg (getD_map_range)

/-! ### The module `(V_k^*)^n` -/

/-- **The module of `n` marks of `V_k`**, `(V_k^*)^n` (marks transform by `ρ_k(h)^{-T}`). -/
def shapeF (k : ℕ) : ℕ → TensorShape
  | 0 => []
  | n + 1 => [⟨k, true, 0⟩] :: shapeF k n

theorem shapeDimF_succ (d : ℕ → ℕ) (k n : ℕ) :
    shapeDim d (shapeF k (n + 1)) = d k * 1 + shapeDim d (shapeF k n) := rfl

theorem shapeDimF (d : ℕ → ℕ) (k : ℕ) : ∀ n, shapeDim d (shapeF k n) = n * d k
  | 0 => by simp [shapeF, shapeDim]
  | n + 1 => by rw [shapeDimF_succ, shapeDimF d k n]; ring

theorem mem_shapeF {k : ℕ} {c : Component} : ∀ {n}, c ∈ shapeF k n → c = [⟨k, true, 0⟩]
  | 0, h => by simp [shapeF] at h
  | n + 1, h => by
    rcases List.mem_cons.1 h with h | h
    · exact h
    · exact mem_shapeF h

theorem degree_shapeF (k n : ℕ) : (shapeF k n).degree ≤ 1 :=
  GroupIso.W16T3b.degree_le_of_forall fun c hc => by rw [mem_shapeF hc]; simp

/-- The listed vector `(v₁, …, v_n)` of `(V_k^*)^n`, `n = |vs|`. -/
def vecF (p n : ℕ) : List FVec → FVec
  | [] => []
  | v :: vs => FpLA.toFVec (FpLA.vecN p n v) ++ vecF p n vs

theorem length_vecN (p n : ℕ) (v : FVec) : (FpLA.toFVec (FpLA.vecN p n v)).length = n := by
  simp [FpLA.toFVec, FpLA.vecN]

/-! ### Decoding -/

section Dec

variable {p : ℕ}

theorem decVec_append_castAdd {n m : ℕ} (A B : FVec) (hA : A.length = n) (i : Fin n) :
    decVec (decFp p) (n + m) (A ++ B) (Fin.castAdd m i) = decVec (decFp p) n A i := by
  simp only [decVec, Fin.val_castAdd]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [hA]; exact i.2)]

theorem decVec_append_natAdd {n m : ℕ} (A B : FVec) (hA : A.length = n) (j : Fin m) :
    decVec (decFp p) (n + m) (A ++ B) (Fin.natAdd n j) = decVec (decFp p) m B j := by
  simp only [decVec, Fin.val_natAdd]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [hA]; omega)]
  congr 3
  rw [hA]; omega

theorem decVec_vecN (n : ℕ) (v : FVec) (a : Fin n) :
    decVec (decFp p) n (FpLA.toFVec (FpLA.vecN p n v)) a = decVec (decFp p) n v a := by
  simp only [decVec, FpLA.toFVec, FpLA.vecN, List.map_map]
  rw [getD_map_range _ _ _ a.2]
  simp [decFp, ZMod.natCast_mod]

end Dec

/-! ### The action -/

section Act

variable {K : Type*}

/-- Two vectors of `(V_k^*)^{n+1}` agree when they agree on the first copy and on the rest. -/
theorem vecF_ext {dk D : ℕ} {z z' : Fin (dk * 1 + D) → K}
    (h0 : ∀ a : Fin dk, z (Fin.castAdd D (finProdFinEquiv (a, 0))) =
      z' (Fin.castAdd D (finProdFinEquiv (a, 0))))
    (h1 : ∀ j : Fin D, z (Fin.natAdd (dk * 1) j) = z' (Fin.natAdd (dk * 1) j)) : z = z' := by
  funext t
  refine Fin.addCases (fun t0 => ?_) (fun t1 => h1 t1) t
  obtain ⟨⟨a, j⟩, rfl⟩ := (finProdFinEquiv (m := dk) (n := 1)).surjective t0
  rw [Fin.fin_one_eq_zero j]
  exact h0 a

end Act

variable {p : ℕ} [Fact p.Prime]

/-- **The action on `(V_k^*)^n`**: a vector of listed marks is mapped to another iff each mark is
mapped to the corresponding one by `ρ_k(h)^{-T}`. -/
theorem mulF_iff (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) (k : ℕ) :
    ∀ (vs ws : List FVec), ws.length = vs.length →
      (shapeMat p d M (shapeF k vs.length) *ᵥ
          decVec (decFp p) (shapeDim d (shapeF k vs.length)) (vecF p (d k) vs) =
        decVec (decFp p) (shapeDim d (shapeF k vs.length)) (vecF p (d k) ws) ↔
      ∀ t < vs.length, (M k)⁻¹ᵀ *ᵥ decVec (decFp p) (d k) (vs.getD t []) =
        decVec (decFp p) (d k) (ws.getD t []))
  | [], ws, h => by
    rw [List.length_nil, List.length_eq_zero_iff] at h
    subst h
    simp only [List.length_nil, not_lt_zero, false_imp_iff, implies_true, iff_true]
    funext t; exact absurd t.2 (by simp [shapeF, shapeDim])
  | v :: vs, [], h => by simp at h
  | v :: vs, w :: ws, h => by
    have hl : ws.length = vs.length := by simpa using h
    have ih := mulF_iff d M k vs ws hl
    have hA : ∀ u : FVec, (FpLA.toFVec (FpLA.vecN p (d k) u)).length = d k * 1 :=
      fun u => by rw [length_vecN, mul_one]
    have hfp : ∀ (X : FVec) (a : Fin (d k)),
        decVec (decFp p) (d k * 1) X (finProdFinEquiv (a, 0)) = decVec (decFp p) (d k) X a :=
      fun X a => by simp [decVec, finProdFinEquiv_apply_val]
    have hfac : factorMat p d M ⟨k, true, 0⟩ = (M k)⁻¹ᵀ := by simp [factorMat]
    change blockSum (kron (factorMat p d M ⟨k, true, 0⟩) (1 : Matrix (Fin 1) (Fin 1) (ZMod p)))
          (shapeMat p d M (shapeF k vs.length)) *ᵥ
          decVec (decFp p) (d k * 1 + shapeDim d (shapeF k vs.length))
            (FpLA.toFVec (FpLA.vecN p (d k) v) ++ vecF p (d k) vs) =
        decVec (decFp p) (d k * 1 + shapeDim d (shapeF k vs.length))
            (FpLA.toFVec (FpLA.vecN p (d k) w) ++ vecF p (d k) ws) ↔
      ∀ t < vs.length + 1, (M k)⁻¹ᵀ *ᵥ decVec (decFp p) (d k) ((v :: vs).getD t []) =
        decVec (decFp p) (d k) ((w :: ws).getD t [])
    have hv : (fun a' : Fin (d k) => decVec (decFp p) (d k * 1 + shapeDim d (shapeF k vs.length))
        (FpLA.toFVec (FpLA.vecN p (d k) v) ++ vecF p (d k) vs)
          (Fin.castAdd _ (finProdFinEquiv (a', 0)))) = decVec (decFp p) (d k) v := by
      funext a'
      rw [decVec_append_castAdd _ _ (hA v), hfp, decVec_vecN]
    have hw : ∀ a : Fin (d k), decVec (decFp p) (d k * 1 + shapeDim d (shapeF k vs.length))
        (FpLA.toFVec (FpLA.vecN p (d k) w) ++ vecF p (d k) ws)
          (Fin.castAdd _ (finProdFinEquiv (a, 0))) = decVec (decFp p) (d k) w a := fun a => by
      rw [decVec_append_castAdd _ _ (hA w), hfp, decVec_vecN]
    constructor
    · intro hT t ht
      rcases t with _ | t
      · funext a
        have := congrFun hT (Fin.castAdd _ (finProdFinEquiv (a, 0)))
        rw [blockSum_mulVec_castAdd, kron1_mulVec, hv, hw, hfac] at this
        simpa using this
      · have hT' : shapeMat p d M (shapeF k vs.length) *ᵥ
            decVec (decFp p) (shapeDim d (shapeF k vs.length)) (vecF p (d k) vs) =
            decVec (decFp p) (shapeDim d (shapeF k vs.length)) (vecF p (d k) ws) := by
          funext j
          have := congrFun hT (Fin.natAdd _ j)
          rw [blockSum_mulVec_natAdd, decVec_append_natAdd _ _ (hA w)] at this
          simp only [decVec_append_natAdd _ _ (hA v)] at this
          exact this
        simpa using (ih.1 hT') t (by simpa using ht)
    · intro hall
      have h0 := hall 0 (by simp)
      have hr := ih.2 fun t ht => by simpa using hall (t + 1) (by simpa using ht)
      refine vecF_ext (fun a => ?_) (fun j => ?_)
      · rw [blockSum_mulVec_castAdd, kron1_mulVec, hv, hw, hfac]
        simpa using congrFun h0 a
      · rw [blockSum_mulVec_natAdd, decVec_append_natAdd _ _ (hA w)]
        simp only [decVec_append_natAdd _ _ (hA v)]
        exact congrFun hr j

/-! ### The instance -/

/-- The first `k` entries of a list, padded with empty vectors. -/
abbrev normF (k : ℕ) (ws : List FVec) : List FVec := GroupIso.W16T3b.normL k ws

/-- **The degree-one instance of a frame of marks**: the group, the modules and the matrices of
the call `I`, the module `(V_k^*)^n` (`n = |vs|`) with `N` the whole module, no translations,
source `(v_t)_t` and target `(w_t)_t` (the first `n` entries of `ws`). -/
def instF (I : QTMTInst) (k : ℕ) (vs ws : List FVec) : QTMTInst where
  field := I.field
  m := I.m
  gens := I.gens
  dims := I.dims
  reps := I.reps
  shape := shapeF k vs.length
  P := []
  N := unitRows (vs.length * I.d k)
  c := I.gens.map fun _ => zeroV (vs.length * I.d k)
  x := vecF I.field.p (I.d k) vs
  y := vecF I.field.p (I.d k) (normF vs.length ws)
  budget := I.budget

/-- **The degree-one instance of a frame of marks with the empty catalogue.** -/
def evalInstF (I : QTMTInst) (k : ℕ) (vs ws : List FVec) : EvalQTMTInst :=
  ⟨instF I k vs ws, I.dims.length, cat0⟩

theorem instF_D (I : QTMTInst) (k : ℕ) (vs ws : List FVec) :
    (instF I k vs ws).D = vs.length * I.d k :=
  shapeDimF I.d k vs.length

omit [Fact p.Prime] in
theorem wf_vecF (hp : 0 < p) (n : ℕ) :
    ∀ vs : List FVec, WellFormedVec p 1 (vs.length * n) (vecF p n vs)
  | [] => ⟨by simp [vecF], fun e he => by simp [vecF] at he⟩
  | v :: vs => by
    have h1 := GroupIso.W13G7.wf_vecN hp n v
    have h2 := wf_vecF hp n vs
    refine ⟨?_, fun e he => ?_⟩
    · simp only [vecF, List.length_append, List.length_cons]
      rw [h1.1, h2.1]; ring
    · simp only [vecF, List.mem_append] at he
      rcases he with he | he
      · exact h1.2 e he
      · exact h2.2 e he

/-- **The degree-one instance of a frame of marks is valid** for every catalogue constant and
threshold, when the call is a valid instance over `F_p` and `k` indexes one of its modules. -/
theorem validF {I : QTMTInst} {r : ℕ} (hI : I.ValidFp r) {k : ℕ} (hk : k < I.dims.length)
    (vs ws : List FVec) (κ β C : ℕ) : (evalInstF I k vs ws).Valid 2 κ β C := by
  obtain ⟨hpr, hfield, hv⟩ := hI
  have : Fact I.field.p.Prime := ⟨hpr⟩
  have hp0 : 0 < I.field.p := hpr.pos
  have hdeg : I.field.deg = 1 := by rw [hfield]; rfl
  set J := instF I k vs ws with hJ
  have hD : J.D = vs.length * I.d k := instF_D I k vs ws
  have hN : J.Nsp (decFp I.field.p) = ⊤ := spanVecs_unitRows hD
  have hP : J.Psp (decFp I.field.p) = ⊥ := by
    show spanVecs (decFp I.field.p) J.D ([] : List FVec) = ⊥
    simp [spanVecs]
  have hc0 : ∀ j, decVec (decFp I.field.p) J.D (J.c.getD j []) = 0 := by
    intro j
    by_cases hj : j < I.gens.length
    · show decVec _ _ ((I.gens.map fun _ => zeroV (vs.length * I.d k)).getD j []) = 0
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hD]
      exact decVec_zeroV _
    · show decVec _ _ ((I.gens.map fun _ => zeroV (vs.length * I.d k)).getD j []) = 0
      rw [List.getD_eq_default _ _ (by simpa using hj)]
      funext i; simp [decVec, decFp]
  have hval : J.ValidOver (decFp I.field.p) 2 := by
    refine
      { perms := hv.perms
        reps_len := hv.reps_len
        reps_wf := hv.reps_wf
        rep := hv.rep
        factors := fun c hc f hf => ?_
        degree := (degree_shapeF k vs.length).trans (by norm_num)
        vecs_wf := fun u hu => ?_
        P_le_N := by rw [hP]; exact bot_le
        invariant := fun ρ _ h => by rw [hN, hP]; exact ⟨le_top, by simp⟩
        cocycle := fun ρ _ => ⟨fun _ => 0, fun h => by rw [hN]; trivial,
          fun g h => by rw [hP]; simp, fun j _ σ _ => by rw [hP, hc0 j]; simp⟩
        x_mem := by rw [hN]; trivial
        y_mem := by rw [hN]; trivial
        budget := hv.budget }
    · show f.idx < I.dims.length
      have hc' := mem_shapeF hc
      subst hc'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      exact hk
    · show WellFormedVec I.field.p I.field.deg J.D u
      rw [hD, hdeg]
      simp only [J, instF, List.nil_append, List.mem_append, List.mem_cons,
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
      · exact wf_vecF hp0 _ vs
      · have := wf_vecF hp0 (I.d k) (normF vs.length ws)
        rwa [GroupIso.W16T3b.length_normL] at this
  refine ⟨⟨hpr, hfield, hval⟩, ?_, fun ρ _ => catalogueOK_cat0 hp0 _ _ _ ρ κ β C⟩
  intro c hc
  have hc' := mem_shapeF hc
  subst hc'
  exact (List.length_filter_le _ _).trans (by simp)

/-! ### The transporter -/

/-- **The transporter of the degree-one instance of a frame of marks**: the `h ∈ H` with
`ρ_k(h)^{-T} v_t = w_t` for every `t < |vs|`. -/
theorem transF_iff {I : QTMTInst} (hp : I.field.p = p) (k : ℕ) (vs ws : List FVec)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    {ch : I.H → Fin (instF I k vs ws).D → ZMod p}
    (hch : (instF I k vs ws).CocycleOK (decFp p) ρ ch) (σ : Equiv.Perm (Fin I.m)) :
    σ ∈ (instF I k vs ws).Trans (decFp p) ρ ch ↔ ∃ h : I.H, h.1 = σ ∧
      ∀ t < vs.length, (ρ k h)⁻¹ᵀ *ᵥ decVec (decFp p) (I.d k) (vs.getD t []) =
        decVec (decFp p) (I.d k) (ws.getD t []) := by
  subst hp
  have hP : (instF I k vs ws).Psp (decFp I.field.p) = ⊥ := by
    show spanVecs (decFp I.field.p) (instF I k vs ws).D ([] : List FVec) = ⊥
    simp [spanVecs]
  have hc : ∀ j < (instF I k vs ws).gens.length,
      decVec (decFp I.field.p) (instF I k vs ws).D ((instF I k vs ws).c.getD j []) = 0 := by
    intro j hj
    show decVec _ _ ((I.gens.map fun _ => zeroV (vs.length * I.d k)).getD j []) = 0
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
      instF_D]
    exact decVec_zeroV _
  have h0 := fun h => ch_eq_zero (I := instF I k vs ws) (p := I.field.p) rfl hP hc hch h
  have key := fun h : I.H => mulF_iff (p := I.field.p) I.d (fun i => ρ i h) k vs
    (normF vs.length ws) (GroupIso.W16T3b.length_normL _ _)
  constructor
  · rintro ⟨h, rfl, e⟩
    rw [hP, Submodule.mem_bot, h0, add_zero, sub_eq_zero] at e
    refine ⟨h, rfl, fun t ht => ?_⟩
    have := (key h).1 e t ht
    rwa [GroupIso.W16T3b.getD_normL ht] at this
  · rintro ⟨h, rfl, e⟩
    refine ⟨h, rfl, ?_⟩
    rw [hP, Submodule.mem_bot, show ch h = 0 from h0 h, add_zero, sub_eq_zero]
    exact (key h).2 fun t ht => by rw [GroupIso.W16T3b.getD_normL ht]; exact e t ht

end GroupIso.W18Bal
