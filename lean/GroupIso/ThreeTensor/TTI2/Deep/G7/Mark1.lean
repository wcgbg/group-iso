import GroupIso.ThreeTensor.TTI2.Deep.T.Inst2

/-!
# Step G7: the degree-one comparison of a marked vector

A marked contraction alternative of Step G7 (`tensor:affine-reduction`)
first enumerates the possible images of the source marks: "Fix this source tuple and enumerate its
possible images in `H`. First compute the mark transporter `rH_0` in the original group." For one
mark `v ∈ V_k` and a candidate image `w ∈ V_k` the mark transporter `{h ∈ H : ρ_k(h) v = w}` is the
transporter of a comparison of degree one, computed by `transport:degree-two-evaluation`
(`transport:degree-two-evaluation`), as in Step T1 (`W11DeepT.inst2`).

* `shape1 k`, `inst1 I k v w`, `evalInst1 I k v w`: the instance, with the group, the modules and
  the matrices of the call `I`, the tensor module `V_k` with `N` the whole module, no
  translations, source `v`, target `w`, and the empty catalogue.
* `valid1`: it is a valid instance of `quadratic:evaluation-problem` for every `κ`, `β`, `C`.
* `trans1_iff`: its transporter is `{h : ρ_k(h) v = w}`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W13G7

open Matrix
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.ThreeTensor.TTI (kron_apply blockSum_castAdd)
open GroupIso.W10DeepG2 (unitRows spanVecs_unitRows)
open GroupIso.W11DeepT (zeroV cat0 catalogueOK_cat0 decVec_zeroV ch_eq_zero)
open GroupIso.GroupIsoSec.ModAlg (getD_map_range)

/-! ### The module `V_k` -/

/-- **The tensor module `V_k`** of degree one. -/
def shape1 (k : ℕ) : TensorShape := [[⟨k, false, 0⟩]]

theorem shapeDim1 (d : ℕ → ℕ) (k : ℕ) : shapeDim d (shape1 k) = d k * 1 + 0 := rfl

theorem shapeDim1' (d : ℕ → ℕ) (k : ℕ) : shapeDim d (shape1 k) = d k := by
  rw [shapeDim1]; ring

/-- The coordinates of `V_k`. -/
def e1 (d : ℕ → ℕ) (k : ℕ) (a : Fin (d k)) : Fin (shapeDim d (shape1 k)) :=
  Fin.castAdd 0 (finProdFinEquiv (a, (0 : Fin 1)))

theorem e1_val (d : ℕ → ℕ) (k : ℕ) (a : Fin (d k)) : (e1 d k a : ℕ) = a := by
  show ((finProdFinEquiv (a, (0 : Fin 1)) : Fin (d k * 1)) : ℕ) = a
  rw [finProdFinEquiv_apply_val]; simp

theorem e1_injective (d : ℕ → ℕ) (k : ℕ) : Function.Injective (e1 d k) := fun a a' h => by
  have h' := congrArg Fin.val h
  rw [e1_val, e1_val] at h'
  exact Fin.ext h'

/-- The coordinates of `V_k`, as an equivalence. -/
noncomputable def e1E (d : ℕ → ℕ) (k : ℕ) : Fin (d k) ≃ Fin (shapeDim d (shape1 k)) :=
  Equiv.ofBijective (e1 d k) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨e1_injective d k, by simp [shapeDim1']⟩)

section Mat

variable {K : Type*} [CommRing K] (p : ℕ) (d : ℕ → ℕ)
  (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
  (k : ℕ)

theorem shapeMat1_apply (a a' : Fin (d k)) :
    shapeMat p d M (shape1 k) (e1 d k a) (e1 d k a') = M k a a' := by
  have e := blockSum_castAdd (kron (factorMat p d M ⟨k, false, 0⟩) (1 : Matrix (Fin 1) (Fin 1) K))
    (1 : Matrix (Fin 0) (Fin 0) K) (finProdFinEquiv (a, (0 : Fin 1)))
    (finProdFinEquiv (a', (0 : Fin 1)))
  rw [kron_apply] at e
  refine e.trans ?_
  simp [factorMat]

/-- **The action on `V_k`** in the coordinates `e1`. -/
theorem mulVec1 (z : Fin (shapeDim d (shape1 k)) → K) (a : Fin (d k)) :
    (shapeMat p d M (shape1 k) *ᵥ z) (e1 d k a) = (M k *ᵥ fun a' => z (e1 d k a')) a := by
  simp only [mulVec, dotProduct]
  rw [← (e1E d k).sum_comp]
  simp only [e1E, Equiv.ofBijective_apply, shapeMat1_apply]

end Mat

/-! ### The instance -/

/-- **The degree-one instance of a marked vector**: the group, the modules and the matrices of the
call `I`, the module `V_k` with `N` the whole module, no translations, source `v` and target
`w`. -/
def inst1 (I : QTMTInst) (k : ℕ) (v w : FVec) : QTMTInst where
  field := I.field
  m := I.m
  gens := I.gens
  dims := I.dims
  reps := I.reps
  shape := shape1 k
  P := []
  N := unitRows (I.d k)
  c := I.gens.map fun _ => zeroV (I.d k)
  x := FpLA.toFVec (FpLA.vecN I.field.p (I.d k) v)
  y := FpLA.toFVec (FpLA.vecN I.field.p (I.d k) w)
  budget := I.budget

/-- **The degree-one instance with the empty catalogue** (`quadratic:evaluation-problem`; all the modules of the call are original modules). -/
def evalInst1 (I : QTMTInst) (k : ℕ) (v w : FVec) : EvalQTMTInst :=
  ⟨inst1 I k v w, I.dims.length, cat0⟩

section Valid

variable {p : ℕ} [Fact p.Prime]

theorem inst1_d (I : QTMTInst) (k : ℕ) (v w : FVec) : (inst1 I k v w).d = I.d := rfl

theorem inst1_D (I : QTMTInst) (k : ℕ) (v w : FVec) : (inst1 I k v w).D = I.d k :=
  shapeDim1' I.d k

omit [Fact p.Prime] in
theorem wf_vecN (hp : 0 < p) (n : ℕ) (v : FVec) :
    WellFormedVec p 1 n (FpLA.toFVec (FpLA.vecN p n v)) := by
  refine ⟨by simp [FpLA.toFVec, FpLA.vecN], fun e he => ?_⟩
  simp only [FpLA.toFVec, FpLA.vecN, List.mem_map, List.mem_range] at he
  obtain ⟨a, ⟨i, -, rfl⟩, rfl⟩ := he
  exact ⟨rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact Nat.mod_lt _ hp⟩

/-- **The degree-one instance is valid** for every catalogue constant and threshold, when the call
is a valid instance over `F_p` and `k` indexes one of its modules. -/
theorem valid1 {I : QTMTInst} {r : ℕ} (hI : I.ValidFp r) {k : ℕ} (hk : k < I.dims.length)
    (v w : FVec) (κ β C : ℕ) : (evalInst1 I k v w).Valid 2 κ β C := by
  obtain ⟨hpr, hfield, hv⟩ := hI
  have : Fact I.field.p.Prime := ⟨hpr⟩
  have hp0 : 0 < I.field.p := hpr.pos
  have hdeg : I.field.deg = 1 := by rw [hfield]; rfl
  set J := inst1 I k v w with hJ
  have hD : J.D = I.d k := inst1_D I k v w
  have hN : J.Nsp (decFp I.field.p) = ⊤ := spanVecs_unitRows hD
  have hP : J.Psp (decFp I.field.p) = ⊥ := by
    show spanVecs (decFp I.field.p) J.D ([] : List FVec) = ⊥
    simp [spanVecs]
  have hc0 : ∀ j, decVec (decFp I.field.p) J.D (J.c.getD j []) = 0 := by
    intro j
    by_cases hj : j < I.gens.length
    · show decVec _ _ ((I.gens.map fun _ => zeroV (I.d k)).getD j []) = 0
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hD]
      exact decVec_zeroV _
    · show decVec _ _ ((I.gens.map fun _ => zeroV (I.d k)).getD j []) = 0
      rw [List.getD_eq_default _ _ (by simpa using hj)]
      funext i; simp [decVec, decFp]
  have hval : J.ValidOver (decFp I.field.p) 2 := by
    refine
      { perms := hv.perms
        reps_len := hv.reps_len
        reps_wf := hv.reps_wf
        rep := hv.rep
        factors := fun c hc f hf => ?_
        degree := ?_
        vecs_wf := fun u hu => ?_
        P_le_N := by rw [hP]; exact bot_le
        invariant := fun ρ _ h => by rw [hN, hP]; exact ⟨le_top, by simp⟩
        cocycle := fun ρ _ => ⟨fun _ => 0, fun h => by rw [hN]; trivial,
          fun g h => by rw [hP]; simp, fun j _ σ _ => by rw [hP, hc0 j]; simp⟩
        x_mem := by rw [hN]; trivial
        y_mem := by rw [hN]; trivial
        budget := hv.budget }
    · show f.idx < I.dims.length
      simp only [J, inst1, shape1, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf
      exact hk
    · show (shape1 k).degree ≤ 2
      simp [shape1, TensorShape.degree]
    · show WellFormedVec I.field.p I.field.deg J.D u
      rw [hD, hdeg]
      simp only [J, inst1, List.nil_append, List.mem_append, List.mem_cons,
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
      · exact wf_vecN hp0 _ _
      · exact wf_vecN hp0 _ _
  refine ⟨⟨hpr, hfield, hval⟩, ?_, fun ρ _ => ?_⟩
  · intro c hc
    simp only [evalInst1, inst1, shape1, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact (List.length_filter_le _ _).trans (by simp)
  · exact catalogueOK_cat0 hp0 _ _ _ ρ κ β C

end Valid

/-! ### The transporter -/

section Trans

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem vecN_e1 (d : ℕ → ℕ) (k : ℕ) (w : FVec) (a : Fin (d k)) :
    decVec (decFp p) (shapeDim d (shape1 k)) (FpLA.toFVec (FpLA.vecN p (d k) w)) (e1 d k a) =
      decVec (decFp p) (d k) w a := by
  simp only [decVec, e1_val]
  simp only [FpLA.toFVec, FpLA.vecN, List.map_map]
  rw [getD_map_range _ _ _ a.2]
  simp [decFp, ZMod.natCast_mod]

omit [Fact p.Prime] in
/-- Two vectors of `V_k` agree when they agree in the coordinates `e1`. -/
theorem vec1_ext (d : ℕ → ℕ) (k : ℕ) {z z' : Fin (shapeDim d (shape1 k)) → ZMod p}
    (h : ∀ a, z (e1 d k a) = z' (e1 d k a)) : z = z' := by
  funext t
  obtain ⟨a, rfl⟩ := (e1E d k).surjective t
  exact h a

/-- **The transporter of the degree-one instance of a marked vector**: the `h ∈ H` with
`ρ_k(h) v = w`. -/
theorem trans1_iff {I : QTMTInst} (hp : I.field.p = p) (k : ℕ) (v w : FVec)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    {ch : I.H → Fin (inst1 I k v w).D → ZMod p}
    (hch : (inst1 I k v w).CocycleOK (decFp p) ρ ch) (σ : Equiv.Perm (Fin I.m)) :
    σ ∈ (inst1 I k v w).Trans (decFp p) ρ ch ↔ ∃ h : I.H, h.1 = σ ∧
      ρ k h *ᵥ decVec (decFp p) (I.d k) v = decVec (decFp p) (I.d k) w := by
  subst hp
  have hP : (inst1 I k v w).Psp (decFp I.field.p) = ⊥ := by
    show spanVecs (decFp I.field.p) (inst1 I k v w).D ([] : List FVec) = ⊥
    simp [spanVecs]
  have hc : ∀ j < (inst1 I k v w).gens.length,
      decVec (decFp I.field.p) (inst1 I k v w).D ((inst1 I k v w).c.getD j []) = 0 := by
    intro j hj
    show decVec _ _ ((I.gens.map fun _ => zeroV (I.d k)).getD j []) = 0
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
      inst1_D]
    exact decVec_zeroV _
  have h0 := fun h => ch_eq_zero (I := inst1 I k v w) (p := I.field.p) rfl hP hc hch h
  have hL : ∀ h : I.H, (inst1 I k v w).L ρ h = shapeMat I.field.p I.d (fun i => ρ i h) (shape1 k) :=
    fun _ => rfl
  have x0 : ∀ a, decVec (decFp I.field.p) (inst1 I k v w).D (inst1 I k v w).x (e1 I.d k a) =
      decVec (decFp I.field.p) (I.d k) v a := fun a => vecN_e1 I.d k _ a
  have y0 : ∀ a, decVec (decFp I.field.p) (inst1 I k v w).D (inst1 I k v w).y (e1 I.d k a) =
      decVec (decFp I.field.p) (I.d k) w a := fun a => vecN_e1 I.d k _ a
  constructor
  · rintro ⟨h, rfl, e⟩
    rw [hP, Submodule.mem_bot, h0, add_zero, sub_eq_zero] at e
    refine ⟨h, rfl, ?_⟩
    funext a
    have := congrFun e (e1 I.d k a)
    erw [hL h, mulVec1] at this
    simp only [x0, y0] at this
    exact this
  · rintro ⟨h, rfl, e1'⟩
    refine ⟨h, rfl, ?_⟩
    rw [hP, Submodule.mem_bot, show ch h = 0 from h0 h, add_zero, sub_eq_zero]
    refine vec1_ext I.d k (fun a => ?_)
    erw [hL h, mulVec1]
    simp only [x0, y0]
    exact congrFun e1' a

end Trans

end GroupIso.W13G7
