import GroupIso.ThreeTensor.TTI2.Deep.T.Contr
import GroupIso.ThreeTensor.TTI2.Deep.G2.Cat
import GroupIso.ThreeTensor.TTI2.Deep.T.Zero

/-!
# Step T1: the degree-2 comparison of a marked contraction

Step T1 of Algorithm `tensor:algorithm` (`tensor:T1`, `tensor:ordinary-contraction`,
`tensor:T1-proof`): for a source mark `v ∈ A₁` and a candidate image `w ∈ A₁`, the candidates `h ∈ H` with
`h v = w` that match the contractions, `C_w(ρ_h(T)) = C_w(T')`, are found by
`transport:degree-two-evaluation`. By covariance (`contr_cov`) these are the `h` with
`h·v = w` and `h·C_v(T) = C_w(T')`: the transporter of the pair `(v, C_v(T))` to `(w, C_w(T'))` in
the degree-2 module `A₁ ⊕ (V₂ ⊗ V₃)` (`shape2`, with `A₁ = V₁^*`). The paper finds the
representative `r` with `r v = w` by an orbit enumeration and compares the contractions under
`H_v`; one degree-2 comparison of the pair gives the same coset `r u K` directly.

* `shape2`, `inst2 I v w`, `evalInst2 I v w`: the degree-2 instance, with the group, the modules
  and the matrices of the call, `N` the whole module, no translations, and an empty catalogue.
* `valid2`: it is a valid instance of `quadratic:evaluation-problem` for every `κ`, `β`, `C`.
* `trans2_iff`: its transporter is `{h : (ρ₀(h)^{-1})^T v = w ∧ ρ₁(h) C_v(T) ρ₂(h)^T = C_w(T')}`.
-/

namespace GroupIso.W11DeepT

open Matrix
open GroupIso.Deg2 (EvalQTMTInst CataloguePres CatalogueOK dimFn SimpleSectionBound)
open GroupIso.ThreeTensor.TTI (rootShape kron_apply blockSum_castAdd)
open GroupIso.W4Deep (Tri eG)
open GroupIso.W10DeepG2 (unitRows spanVecs_unitRows simpleSectionBound_of_card decVec_unitV)
open GroupIso.GroupIsoSec.ModAlg (velt getD_map_range)

/-! ### The module `A₁ ⊕ (V₂ ⊗ V₃)` -/

/-- **The degree-2 module** `A₁ ⊕ (V₂ ⊗ V₃)`, `A₁ = V₁^*`. -/
def shape2 : TensorShape := [[⟨0, true, 0⟩], [⟨1, false, 0⟩, ⟨2, false, 0⟩]]

theorem shapeDim2 (d : ℕ → ℕ) : shapeDim d shape2 = d 0 * 1 + (d 1 * (d 2 * 1) + 0) := rfl

theorem shapeDim2' (d : ℕ → ℕ) : shapeDim d shape2 = d 0 + d 1 * d 2 := by
  rw [shapeDim2]; ring

/-- The coordinates of `A₁ ⊕ (V₂ ⊗ V₃)`. -/
def e2 (d : ℕ → ℕ) : Fin (d 0) ⊕ (Fin (d 1) × Fin (d 2)) → Fin (shapeDim d shape2)
  | .inl a => Fin.castAdd (d 1 * (d 2 * 1) + 0) (finProdFinEquiv (a, (0 : Fin 1)))
  | .inr x => Fin.natAdd (d 0 * 1)
      (Fin.castAdd 0 (finProdFinEquiv (x.1, finProdFinEquiv (x.2, (0 : Fin 1)))))

theorem e2_inl_val (d : ℕ → ℕ) (a : Fin (d 0)) : (e2 d (.inl a) : ℕ) = a := by
  show ((finProdFinEquiv (a, (0 : Fin 1)) : Fin (d 0 * 1)) : ℕ) = a
  rw [finProdFinEquiv_apply_val]; simp

theorem e2_inr_val (d : ℕ → ℕ) (b : Fin (d 1)) (c : Fin (d 2)) :
    (e2 d (.inr (b, c)) : ℕ) = d 0 + (c + d 2 * b) := by
  show d 0 * 1 + ((finProdFinEquiv (b, finProdFinEquiv (c, (0 : Fin 1))) : Fin (d 1 * (d 2 * 1))) :
    ℕ) = _
  rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]; simp

theorem e2_injective (d : ℕ → ℕ) : Function.Injective (e2 d) := by
  rintro (a | ⟨b, c⟩) (a' | ⟨b', c'⟩) h <;> have h' := congrArg Fin.val h
  · rw [e2_inl_val, e2_inl_val] at h'; rw [Fin.ext h']
  · rw [e2_inl_val, e2_inr_val] at h'; have := a.2; omega
  · rw [e2_inl_val, e2_inr_val] at h'; have := a'.2; omega
  · rw [e2_inr_val, e2_inr_val] at h'
    have hc : (c : ℕ) + d 2 * b = c' + d 2 * b' := by omega
    have h1 : (b : ℕ) = b' := by
      have := c.2; have := c'.2
      rcases Nat.lt_trichotomy (b : ℕ) b' with hl | hl | hl
      · have : d 2 * b + d 2 ≤ d 2 * b' := by nlinarith
        omega
      · exact hl
      · have : d 2 * b' + d 2 ≤ d 2 * b := by nlinarith
        omega
    have h2 : (c : ℕ) = c' := by rw [h1] at hc; omega
    rw [Fin.ext h1, Fin.ext h2]

/-- The coordinates of `A₁ ⊕ (V₂ ⊗ V₃)`, as an equivalence. -/
noncomputable def e2E (d : ℕ → ℕ) : (Fin (d 0) ⊕ (Fin (d 1) × Fin (d 2))) ≃ Fin (shapeDim d shape2) :=
  Equiv.ofBijective (e2 d) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨e2_injective d, by simp [Fintype.card_sum, Fintype.card_prod, shapeDim2']⟩)

section Mat

variable {K : Type*} [CommRing K]

theorem blockSum_cast_nat {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (i : Fin a) (j : Fin b) : blockSum A B (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by
  simp [blockSum, Matrix.reindex_apply]

theorem blockSum_nat_cast {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (i : Fin b) (j : Fin a) : blockSum A B (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  simp [blockSum, Matrix.reindex_apply]

theorem blockSum_natAdd {a b : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin b) (Fin b) K)
    (i j : Fin b) : blockSum A B (Fin.natAdd a i) (Fin.natAdd a j) = B i j := by
  simp [blockSum, Matrix.reindex_apply]

variable (p : ℕ) (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)

theorem shapeMat2_inl_inl (a a' : Fin (d 0)) :
    shapeMat p d M shape2 (e2 d (.inl a)) (e2 d (.inl a')) = (M 0)⁻¹ᵀ a a' := by
  have e := blockSum_castAdd (kron (factorMat p d M ⟨0, true, 0⟩) (1 : Matrix (Fin 1) (Fin 1) K))
    (blockSum (kron (factorMat p d M ⟨1, false, 0⟩) (kron (factorMat p d M ⟨2, false, 0⟩)
      (1 : Matrix (Fin 1) (Fin 1) K))) (1 : Matrix (Fin 0) (Fin 0) K))
    (finProdFinEquiv (a, (0 : Fin 1))) (finProdFinEquiv (a', (0 : Fin 1)))
  rw [kron_apply] at e
  refine e.trans ?_
  simp [factorMat]

theorem shapeMat2_inl_inr (a : Fin (d 0)) (x : Fin (d 1) × Fin (d 2)) :
    shapeMat p d M shape2 (e2 d (.inl a)) (e2 d (.inr x)) = 0 :=
  blockSum_cast_nat _ _ _ _

theorem shapeMat2_inr_inl (a : Fin (d 0)) (x : Fin (d 1) × Fin (d 2)) :
    shapeMat p d M shape2 (e2 d (.inr x)) (e2 d (.inl a)) = 0 :=
  blockSum_nat_cast _ _ _ _

theorem shapeMat2_inr_inr (x y : Fin (d 1) × Fin (d 2)) :
    shapeMat p d M shape2 (e2 d (.inr x)) (e2 d (.inr y)) = M 1 x.1 y.1 * M 2 x.2 y.2 := by
  have e := blockSum_natAdd (kron (factorMat p d M ⟨0, true, 0⟩) (1 : Matrix (Fin 1) (Fin 1) K))
    (blockSum (kron (factorMat p d M ⟨1, false, 0⟩) (kron (factorMat p d M ⟨2, false, 0⟩)
      (1 : Matrix (Fin 1) (Fin 1) K))) (1 : Matrix (Fin 0) (Fin 0) K))
    (Fin.castAdd 0 (finProdFinEquiv (x.1, finProdFinEquiv (x.2, (0 : Fin 1)))))
    (Fin.castAdd 0 (finProdFinEquiv (y.1, finProdFinEquiv (y.2, (0 : Fin 1)))))
  rw [blockSum_castAdd, kron_apply, kron_apply] at e
  refine e.trans ?_
  simp [factorMat]

/-- **The action on `A₁ ⊕ (V₂ ⊗ V₃)`, on the first summand.** -/
theorem mulVec2_inl (z : Fin (shapeDim d shape2) → K) (a : Fin (d 0)) :
    (shapeMat p d M shape2 *ᵥ z) (e2 d (.inl a)) = ((M 0)⁻¹ᵀ *ᵥ fun a' => z (e2 d (.inl a'))) a := by
  simp only [mulVec, dotProduct]
  rw [← (e2E d).sum_comp, Fintype.sum_sum_type]
  simp only [e2E, Equiv.ofBijective_apply, shapeMat2_inl_inl, shapeMat2_inl_inr, zero_mul,
    Finset.sum_const_zero, add_zero]

/-- **The action on `A₁ ⊕ (V₂ ⊗ V₃)`, on the second summand.** -/
theorem mulVec2_inr (z : Fin (shapeDim d shape2) → K) (b : Fin (d 1)) (c : Fin (d 2)) :
    (shapeMat p d M shape2 *ᵥ z) (e2 d (.inr (b, c))) =
      (M 1 * Matrix.of (fun b' c' => z (e2 d (.inr (b', c')))) * (M 2)ᵀ) b c := by
  simp only [mulVec, dotProduct]
  rw [← (e2E d).sum_comp, Fintype.sum_sum_type]
  simp only [e2E, Equiv.ofBijective_apply, shapeMat2_inr_inl, shapeMat2_inr_inr, zero_mul,
    Finset.sum_const_zero, zero_add, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun b' _ => by ring

end Mat

/-! ### The instance -/

/-- The listed vector `(w, C)` of `A₁ ⊕ (V₂ ⊗ V₃)`. -/
def vec2 (p d0 : ℕ) (w C : FVec) : FVec := FpLA.toFVec (FpLA.vecN p d0 w) ++ C

/-- The zero vector of length `n`. -/
def zeroV (n : ℕ) : FVec := (List.range n).map fun _ => [0]

/-- **The degree-2 instance of a marked contraction** (`tensor:T1`): the group, the modules
and the matrices of the call `I`, the module `A₁ ⊕ (V₂ ⊗ V₃)` with `N` the whole module, no
translations, source `(v, C_v(T))` and target `(w, C_w(T'))`. -/
def inst2 (I : QTMTInst) (v w : FVec) : QTMTInst where
  field := I.field
  m := I.m
  gens := I.gens
  dims := I.dims
  reps := I.reps
  shape := shape2
  P := []
  N := unitRows (I.d 0 + I.d 1 * I.d 2)
  c := I.gens.map fun _ => zeroV (I.d 0 + I.d 1 * I.d 2)
  x := vec2 I.field.p (I.d 0) v (cV I.field.p (I.d 0) (I.d 1) (I.d 2) v I.x)
  y := vec2 I.field.p (I.d 0) w (cV I.field.p (I.d 0) (I.d 1) (I.d 2) w I.y)
  budget := I.budget

/-- The empty catalogue. -/
def cat0 : CataloguePres := ⟨0, [], [], []⟩

/-- **The degree-2 instance with the empty catalogue** (`quadratic:evaluation-problem`; all the modules of the call are original modules). -/
def evalInst2 (I : QTMTInst) (v w : FVec) : EvalQTMTInst := ⟨inst2 I v w, I.dims.length, cat0⟩

section Valid

variable {p : ℕ} [Fact p.Prime]

theorem inst2_d (I : QTMTInst) (v w : FVec) : (inst2 I v w).d = I.d := rfl

theorem inst2_D (I : QTMTInst) (v w : FVec) : (inst2 I v w).D = I.d 0 + I.d 1 * I.d 2 :=
  shapeDim2' I.d

omit [Fact p.Prime] in
theorem length_cEnt_lt (hp : 0 < p) (d0 n : ℕ) (v T : FVec) (j : ℕ) : cEnt p d0 n v T j < p := by
  unfold cEnt
  have hm : max p 1 = p := max_eq_left hp
  have key : ∀ (l : List ℕ) (a : ℕ), a < p →
      l.foldl (fun acc a => (acc + velt v a * velt T (j + n * a)) % max p 1) a < p := by
    intro l
    induction l with
    | nil => exact fun a h => h
    | cons x l ih =>
      intro a _
      refine ih _ ?_
      show (a + velt v x * velt T (j + n * x)) % max p 1 < p
      rw [hm]; exact Nat.mod_lt _ hp
  exact key _ _ hp

omit [Fact p.Prime] in
theorem wf_vec2 (hp : 0 < p) (d0 d1 d2 : ℕ) (v w T : FVec) :
    WellFormedVec p 1 (d0 + d1 * d2) (vec2 p d0 w (cV p d0 d1 d2 v T)) := by
  refine ⟨by simp [vec2, FpLA.toFVec, FpLA.vecN, cV], fun e he => ?_⟩
  simp only [vec2, FpLA.toFVec, FpLA.vecN, cV, List.mem_append, List.mem_map, List.mem_range] at he
  rcases he with ⟨a, ⟨i, -, rfl⟩, rfl⟩ | ⟨j, -, rfl⟩
  · exact ⟨rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact Nat.mod_lt _ hp⟩
  · exact ⟨rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact length_cEnt_lt hp _ _ _ _ _⟩

theorem decVec_zeroV (n : ℕ) : decVec (decFp p) n (zeroV n) = 0 := by
  funext i
  simp only [decVec, zeroV, Pi.zero_apply]
  by_cases hi : (i : ℕ) < n
  · rw [getD_map_range _ _ _ hi]; simp [decFp]
  · exact absurd i.2 hi

/-- **The empty catalogue is controlled** (`evaluation:controlled-catalogue`):
no catalogue module and no semilinear line, so the joint image is trivial. -/
theorem catalogueOK_cat0 {q : ℕ} (hq : 0 < q) (m : ℕ) (gens : List (List ℕ)) (dims : List ℕ)
    (ρ : (i : ℕ) → genGroup m gens →* Matrix (Fin (dimFn dims i)) (Fin (dimFn dims i)) (ZMod q))
    (κ β C : ℕ) : CatalogueOK q m gens dims dims.length cat0 ρ κ β C := by
  have he : IsEmpty (Fin (cat0.nR + cat0.nL)) := by
    simp only [cat0, CataloguePres.nL, List.length_nil, add_zero]; infer_instance
  refine ⟨by simp [cat0, CataloguePres.nL], rfl, fun t ht => absurd ht (by simp [cat0]),
    ⟨fun _ => 1, fun t ht => absurd ht (by simp [cat0]), fun t ht => absurd ht (by simp [cat0]),
      fun t ht => absurd ht (by simp [cat0])⟩,
    fun ℓ hℓ => absurd hℓ (by simp [cat0, CataloguePres.nL]), by simp, ?_⟩
  have hs : Subsingleton ((i : Fin (cat0.nR + cat0.nL)) →
      Matrix (Fin (dimFn dims (dims.length + i))) (Fin (dimFn dims (dims.length + i))) (ZMod q))ˣ :=
    inferInstance
  refine simpleSectionBound_of_card (le_trans ?_ (Nat.one_le_pow _ _ hq))
  exact Finite.card_le_one_iff_subsingleton.2 inferInstance

/-- **The degree-2 instance is valid** for every catalogue constant and threshold, when the call
is a valid degree-3 instance over `F_p` with at least three modules. -/
theorem valid2 {I : QTMTInst} (hI : I.ValidFp 3) (hs : 3 ≤ I.dims.length) (v w : FVec)
    (κ β C : ℕ) : (evalInst2 I v w).Valid 2 κ β C := by
  obtain ⟨hpr, hfield, hv⟩ := hI
  have : Fact I.field.p.Prime := ⟨hpr⟩
  have hp0 : 0 < I.field.p := hpr.pos
  have hdeg : I.field.deg = 1 := by rw [hfield]; rfl
  set J := inst2 I v w with hJ
  have hD : J.D = I.d 0 + I.d 1 * I.d 2 := inst2_D I v w
  have hN : J.Nsp (decFp I.field.p) = ⊤ := spanVecs_unitRows hD
  have hP : J.Psp (decFp I.field.p) = ⊥ := by
    show spanVecs (decFp I.field.p) J.D ([] : List FVec) = ⊥
    simp [spanVecs]
  have hc0 : ∀ j, decVec (decFp I.field.p) J.D (J.c.getD j []) = 0 := by
    intro j
    by_cases hj : j < I.gens.length
    · show decVec _ _ ((I.gens.map fun _ => zeroV (I.d 0 + I.d 1 * I.d 2)).getD j []) = 0
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hD]
      exact decVec_zeroV _
    · show decVec _ _ ((I.gens.map fun _ => zeroV (I.d 0 + I.d 1 * I.d 2)).getD j []) = 0
      rw [List.getD_eq_default _ _ (by simpa using hj)]
      funext i; simp [decVec, decFp]
  have hval : J.ValidOver (decFp I.field.p) 2 := by
    refine
      { perms := hv.perms
        reps_len := hv.reps_len
        reps_wf := hv.reps_wf
        rep := hv.rep
        factors := fun c hc f hf => ?_
        degree := show shape2.degree ≤ 2 by decide
        vecs_wf := fun u hu => ?_
        P_le_N := by rw [hP]; exact bot_le
        invariant := fun ρ _ h => by rw [hN, hP]; exact ⟨le_top, by simp⟩
        cocycle := fun ρ _ => ⟨fun _ => 0, fun h => by rw [hN]; trivial,
          fun g h => by rw [hP]; simp, fun j _ σ _ => by rw [hP, hc0 j]; simp⟩
        x_mem := by rw [hN]; trivial
        y_mem := by rw [hN]; trivial
        budget := hv.budget }
    · show f.idx < I.dims.length
      simp only [J, inst2, shape2, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp at hf <;> rcases hf with rfl | rfl <;> simp <;> omega
    · show WellFormedVec I.field.p I.field.deg J.D u
      rw [hD, hdeg]
      simp only [J, inst2, List.nil_append, List.mem_append, List.mem_cons,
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
      · exact wf_vec2 hp0 _ _ _ _ _ _
      · exact wf_vec2 hp0 _ _ _ _ _ _
  refine ⟨⟨hpr, hfield, hval⟩, ?_, fun ρ _ => ?_⟩
  · intro c hc
    simp only [evalInst2, inst2, shape2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact (List.length_filter_le _ _).trans (by simp)
  · exact catalogueOK_cat0 hp0 _ _ _ ρ κ β C

end Valid

/-! ### The transporter -/

section Trans

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem vec2_inl (d : ℕ → ℕ) (w C : FVec) (a : Fin (d 0)) :
    decVec (decFp p) (shapeDim d shape2) (vec2 p (d 0) w C) (e2 d (.inl a)) =
      decVec (decFp p) (d 0) w a := by
  simp only [decVec, e2_inl_val, vec2]
  rw [List.getD_append _ _ _ _ (by simp [FpLA.toFVec, FpLA.vecN])]
  simp only [FpLA.toFVec, FpLA.vecN, List.map_map]
  rw [getD_map_range _ _ _ a.2]
  simp [decFp, ZMod.natCast_mod]

omit [Fact p.Prime] in
theorem vec2_inr (d : ℕ → ℕ) (w C : FVec) (b : Fin (d 1)) (c : Fin (d 2)) :
    decVec (decFp p) (shapeDim d shape2) (vec2 p (d 0) w C) (e2 d (.inr (b, c))) =
      decFp p (C.getD (c + d 2 * b) []) := by
  simp only [decVec, e2_inr_val, vec2]
  rw [List.getD_append_right _ _ _ _ (by simp [FpLA.toFVec, FpLA.vecN])]
  simp [FpLA.toFVec, FpLA.vecN]

theorem vec2_cV_inr (d : ℕ → ℕ) (v w T : FVec) (b : Fin (d 1)) (c : Fin (d 2)) :
    decVec (decFp p) (shapeDim d shape2) (vec2 p (d 0) w (cV p (d 0) (d 1) (d 2) v T))
        (e2 d (.inr (b, c))) =
      contr d (decVec (decFp p) (d 0) v) (decVec (decFp p) (shapeDim d rootShape) T) b c := by
  rw [vec2_inr]
  have hj : c + d 2 * b < d 1 * d 2 := by
    have := c.2; have := b.2; nlinarith
  exact decVec_cV d v T b c ⟨_, hj⟩ rfl

omit [Fact p.Prime] in
/-- Two vectors of `A₁ ⊕ (V₂ ⊗ V₃)` agree when they agree on both summands. -/
theorem vec2_ext (d : ℕ → ℕ) {z z' : Fin (shapeDim d shape2) → ZMod p}
    (h0 : ∀ a, z (e2 d (.inl a)) = z' (e2 d (.inl a)))
    (h1 : ∀ b c, z (e2 d (.inr (b, c))) = z' (e2 d (.inr (b, c)))) : z = z' := by
  funext t
  obtain ⟨x, rfl⟩ := (e2E d).surjective t
  rcases x with a | ⟨b, c⟩
  · exact h0 a
  · exact h1 b c

/-- **The transporter of the degree-2 instance of a marked contraction** (`tensor:T1`): the
`h ∈ H` with `(ρ₀(h)^{-1})^T v = w` and `ρ₁(h) C_v(T) ρ₂(h)^T = C_w(T')`. -/
theorem trans2_iff {I : QTMTInst} (hp : I.field.p = p) (v w : FVec)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    {ch : I.H → Fin (inst2 I v w).D → ZMod p}
    (hch : (inst2 I v w).CocycleOK (decFp p) ρ ch) (σ : Equiv.Perm (Fin I.m)) :
    σ ∈ (inst2 I v w).Trans (decFp p) ρ ch ↔ ∃ h : I.H, h.1 = σ ∧
      (ρ 0 h)⁻¹ᵀ *ᵥ decVec (decFp p) (I.d 0) v = decVec (decFp p) (I.d 0) w ∧
      ρ 1 h * contr I.d (decVec (decFp p) (I.d 0) v)
          (decVec (decFp p) (shapeDim I.d rootShape) I.x) * (ρ 2 h)ᵀ =
        contr I.d (decVec (decFp p) (I.d 0) w) (decVec (decFp p) (shapeDim I.d rootShape) I.y) := by
  subst hp
  have hP : (inst2 I v w).Psp (decFp I.field.p) = ⊥ := by
    show spanVecs (decFp I.field.p) (inst2 I v w).D ([] : List FVec) = ⊥
    simp [spanVecs]
  have hc : ∀ j < (inst2 I v w).gens.length,
      decVec (decFp I.field.p) (inst2 I v w).D ((inst2 I v w).c.getD j []) = 0 := by
    intro j hj
    show decVec _ _ ((I.gens.map fun _ => zeroV (I.d 0 + I.d 1 * I.d 2)).getD j []) = 0
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
      inst2_D]
    exact decVec_zeroV _
  have h0 := fun h => ch_eq_zero (I := inst2 I v w) (p := I.field.p) rfl hP hc hch h
  have hL : ∀ h : I.H, (inst2 I v w).L ρ h = shapeMat I.field.p I.d (fun i => ρ i h) shape2 :=
    fun _ => rfl
  have x0 : ∀ a, decVec (decFp I.field.p) (inst2 I v w).D (inst2 I v w).x (e2 I.d (.inl a)) =
      decVec (decFp I.field.p) (I.d 0) v a := fun a => vec2_inl I.d _ _ a
  have y0 : ∀ a, decVec (decFp I.field.p) (inst2 I v w).D (inst2 I v w).y (e2 I.d (.inl a)) =
      decVec (decFp I.field.p) (I.d 0) w a := fun a => vec2_inl I.d _ _ a
  have x1 : ∀ b c, decVec (decFp I.field.p) (inst2 I v w).D (inst2 I v w).x (e2 I.d (.inr (b, c))) =
      contr I.d (decVec (decFp I.field.p) (I.d 0) v)
        (decVec (decFp I.field.p) (shapeDim I.d rootShape) I.x) b c :=
    fun b c => vec2_cV_inr I.d _ _ _ b c
  have y1 : ∀ b c, decVec (decFp I.field.p) (inst2 I v w).D (inst2 I v w).y (e2 I.d (.inr (b, c))) =
      contr I.d (decVec (decFp I.field.p) (I.d 0) w)
        (decVec (decFp I.field.p) (shapeDim I.d rootShape) I.y) b c :=
    fun b c => vec2_cV_inr I.d _ _ _ b c
  constructor
  · rintro ⟨h, rfl, e⟩
    rw [hP, Submodule.mem_bot, h0, add_zero, sub_eq_zero] at e
    refine ⟨h, rfl, ?_, ?_⟩
    · funext a
      have := congrFun e (e2 I.d (.inl a))
      erw [hL h, mulVec2_inl] at this
      simp only [x0, y0] at this
      exact this
    · ext b c
      have := congrFun e (e2 I.d (.inr (b, c)))
      erw [hL h, mulVec2_inr] at this
      simp only [x1, y1] at this
      exact this
  · rintro ⟨h, rfl, e1, e2'⟩
    refine ⟨h, rfl, ?_⟩
    rw [hP, Submodule.mem_bot, show ch h = 0 from h0 h, add_zero, sub_eq_zero]
    refine vec2_ext I.d (fun a => ?_) (fun b c => ?_)
    · erw [hL h, mulVec2_inl]
      simp only [x0, y0]
      exact congrFun e1 a
    · erw [hL h, mulVec2_inr]
      simp only [x1, y1]
      exact congrFun (congrFun e2' b) c

end Trans

end GroupIso.W11DeepT
