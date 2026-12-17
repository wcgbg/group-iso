import GroupIso.ThreeTensor.TTI2.Deep.T.Inst2

/-!
# Step T2: the degree-2 comparison of a tuple of contractions

Step T2 of Algorithm `tensor:algorithm` (`tensor:T2`): "choose one failing source tuple.
Enumerate its possible images and match its contractions simultaneously by the degree-2
algorithm, as in Step T1." For a source triple `S = (v₁, v₂, v₃)` of `A₁` and a candidate image
`S' = (w₁, w₂, w₃)`, the candidates `h ∈ H` with `h vᵢ = wᵢ` and `h·C_{vᵢ}(T) = C_{wᵢ}(T')` for
`i = 1, 2, 3` are the transporter of the triple of pairs `(vᵢ, C_{vᵢ}(T))` to `(wᵢ, C_{wᵢ}(T'))` in
the degree-2 module `(A₁ ⊕ (V₂ ⊗ V₃))^3` (three copies of `W11DeepT.shape2`).

* `blockSum_mulVec_castAdd`, `blockSum_mulVec_natAdd`: the action of a block sum on its blocks.
* `e2Z Z`, `sh2 Z`: the coordinates of `A₁ ⊕ (V₂ ⊗ V₃)` and of `Z` in `shape2 ++ Z`;
  `mulVecZ_inl`, `mulVecZ_inr`, `mulVecZ_sh`: the action on them.
* `shape6`, `inst6 I v w`, `evalInst6 I v w`: the degree-2 instance of a triple.
* `valid6`: it is a valid instance of `quadratic:evaluation-problem` for every `κ`, `β`, `C`.
* `trans6_iff`: its transporter is the set of `h` matching the three pairs.

Not a numbered environment; all proved.
-/

namespace GroupIso.W14T23

open Matrix
open GroupIso.Deg2 (EvalQTMTInst CataloguePres CatalogueOK dimFn SimpleSectionBound)
open GroupIso.ThreeTensor.TTI (rootShape kron_apply blockSum_castAdd)
open GroupIso.W10DeepG2 (unitRows spanVecs_unitRows)
open GroupIso.GroupIsoSec.ModAlg (velt getD_map_range)
open GroupIso.W11DeepT (shape2 e2 e2_inl_val e2_inr_val vec2 zeroV cat0 contr cV
  blockSum_cast_nat blockSum_nat_cast blockSum_natAdd)

/-! ### Block sums and Kronecker products -/

section Mat

variable {K : Type*} [CommRing K]

theorem blockSum_mulVec_castAdd {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (z : Fin (a + b) → K) (i : Fin a) :
    (blockSum A B *ᵥ z) (Fin.castAdd b i) = (A *ᵥ fun j => z (Fin.castAdd b j)) i := by
  simp only [mulVec, dotProduct]
  rw [Fin.sum_univ_add]
  simp only [blockSum_castAdd, blockSum_cast_nat, zero_mul, Finset.sum_const_zero, add_zero]

theorem blockSum_mulVec_natAdd {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (z : Fin (a + b) → K) (i : Fin b) :
    (blockSum A B *ᵥ z) (Fin.natAdd a i) = (B *ᵥ fun j => z (Fin.natAdd a j)) i := by
  simp only [mulVec, dotProduct]
  rw [Fin.sum_univ_add]
  simp only [blockSum_nat_cast, blockSum_natAdd, zero_mul, Finset.sum_const_zero, zero_add]

theorem kron1_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (w : Fin (n * 1) → K) (a : Fin n) :
    (kron A (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ w) (finProdFinEquiv (a, 0)) =
      (A *ᵥ fun a' => w (finProdFinEquiv (a', 0))) a := by
  simp only [mulVec, dotProduct]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [kron_apply]

theorem kron2_mulVec {n1 n2 : ℕ} (A : Matrix (Fin n1) (Fin n1) K) (B : Matrix (Fin n2) (Fin n2) K)
    (w : Fin (n1 * (n2 * 1)) → K) (b : Fin n1) (c : Fin n2) :
    (kron A (kron B (1 : Matrix (Fin 1) (Fin 1) K)) *ᵥ w)
        (finProdFinEquiv (b, finProdFinEquiv (c, 0))) =
      (A * Matrix.of (fun b' c' => w (finProdFinEquiv (b', finProdFinEquiv (c', 0)))) * Bᵀ) b c := by
  simp only [mulVec, dotProduct]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have inner : ∀ b' : Fin n1, ∑ u : Fin (n2 * 1),
      kron A (kron B (1 : Matrix (Fin 1) (Fin 1) K)) (finProdFinEquiv (b, finProdFinEquiv (c, 0)))
        (finProdFinEquiv (b', u)) * w (finProdFinEquiv (b', u)) =
      ∑ c' : Fin n2, A b b' * B c c' * w (finProdFinEquiv (b', finProdFinEquiv (c', 0))) := by
    intro b'
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp [kron_apply, mul_assoc]
  simp only [inner, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

end Mat

/-! ### The coordinates of `shape2 ++ Z` -/

section Coord

variable (d : ℕ → ℕ)

/-- The coordinates of the first copy of `A₁ ⊕ (V₂ ⊗ V₃)` in `shape2 ++ Z`. -/
def e2Z (Z : TensorShape) : Fin (d 0) ⊕ (Fin (d 1) × Fin (d 2)) → Fin (shapeDim d (shape2 ++ Z))
  | .inl a => Fin.castAdd (d 1 * (d 2 * 1) + shapeDim d Z) (finProdFinEquiv (a, (0 : Fin 1)))
  | .inr x => Fin.natAdd (d 0 * 1)
      (Fin.castAdd (shapeDim d Z) (finProdFinEquiv (x.1, finProdFinEquiv (x.2, (0 : Fin 1)))))

/-- The coordinates of `Z` in `shape2 ++ Z`. -/
def sh2 (Z : TensorShape) (i : Fin (shapeDim d Z)) : Fin (shapeDim d (shape2 ++ Z)) :=
  Fin.natAdd (d 0 * 1) (Fin.natAdd (d 1 * (d 2 * 1)) i)

theorem e2Z_inl_val (Z : TensorShape) (a : Fin (d 0)) : (e2Z d Z (.inl a) : ℕ) = a := by
  show ((finProdFinEquiv (a, (0 : Fin 1)) : Fin (d 0 * 1)) : ℕ) = a
  rw [finProdFinEquiv_apply_val]; simp

theorem e2Z_inr_val (Z : TensorShape) (b : Fin (d 1)) (c : Fin (d 2)) :
    (e2Z d Z (.inr (b, c)) : ℕ) = d 0 + (c + d 2 * b) := by
  show d 0 * 1 + ((finProdFinEquiv (b, finProdFinEquiv (c, (0 : Fin 1))) :
    Fin (d 1 * (d 2 * 1))) : ℕ) = _
  rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]; simp

theorem sh2_val (Z : TensorShape) (i : Fin (shapeDim d Z)) :
    (sh2 d Z i : ℕ) = d 0 + d 1 * d 2 + i := by
  simp only [sh2]
  have : d 0 * 1 + (d 1 * (d 2 * 1) + (i : ℕ)) = d 0 + d 1 * d 2 + i := by ring
  exact this

variable {d}

/-- Two vectors of `shape2 ++ Z` agree when they agree on both parts. -/
theorem vecZ_ext {K : Type*} (Z : TensorShape) {z z' : Fin (shapeDim d (shape2 ++ Z)) → K}
    (h0 : ∀ x, z (e2Z d Z x) = z' (e2Z d Z x)) (h1 : ∀ i, z (sh2 d Z i) = z' (sh2 d Z i)) :
    z = z' := by
  funext t
  refine Fin.addCases (fun t0 => ?_) (fun t1 => ?_) t
  · obtain ⟨⟨a, j⟩, rfl⟩ := (finProdFinEquiv (m := d 0) (n := 1)).surjective t0
    rw [Fin.fin_one_eq_zero j]
    exact h0 (.inl a)
  · refine Fin.addCases (fun t2 => ?_) (fun t3 => h1 t3) t1
    obtain ⟨⟨b, u⟩, rfl⟩ := (finProdFinEquiv (m := d 1) (n := d 2 * 1)).surjective t2
    obtain ⟨⟨c, j⟩, rfl⟩ := (finProdFinEquiv (m := d 2) (n := 1)).surjective u
    rw [Fin.fin_one_eq_zero j]
    exact h0 (.inr (b, c))

variable {K : Type*} [CommRing K] (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)

theorem factorMat_dual0 : factorMat p d M ⟨0, true, 0⟩ = (M 0)⁻¹ᵀ := by
  simp [factorMat]

theorem factorMat_nat (i : ℕ) : factorMat p d M ⟨i, false, 0⟩ = M i := by
  simp [factorMat]

/-- **The action on `shape2 ++ Z`, on the summand `A₁`.** -/
theorem mulVecZ_inl (Z : TensorShape) (z : Fin (shapeDim d (shape2 ++ Z)) → K) (a : Fin (d 0)) :
    (shapeMat p d M (shape2 ++ Z) *ᵥ z) (e2Z d Z (.inl a)) =
      ((M 0)⁻¹ᵀ *ᵥ fun a' => z (e2Z d Z (.inl a'))) a := by
  have h := blockSum_mulVec_castAdd (kron (factorMat p d M ⟨0, true, 0⟩)
    (1 : Matrix (Fin 1) (Fin 1) K)) (shapeMat p d M ([⟨1, false, 0⟩, ⟨2, false, 0⟩] :: Z)) z
    (finProdFinEquiv (a, 0))
  rw [kron1_mulVec] at h
  refine h.trans ?_
  rw [factorMat_dual0]
  rfl

/-- **The action on `shape2 ++ Z`, on the summand `V₂ ⊗ V₃`.** -/
theorem mulVecZ_inr (Z : TensorShape) (z : Fin (shapeDim d (shape2 ++ Z)) → K) (b : Fin (d 1))
    (c : Fin (d 2)) :
    (shapeMat p d M (shape2 ++ Z) *ᵥ z) (e2Z d Z (.inr (b, c))) =
      (M 1 * Matrix.of (fun b' c' => z (e2Z d Z (.inr (b', c')))) * (M 2)ᵀ) b c := by
  have h := blockSum_mulVec_natAdd (kron (factorMat p d M ⟨0, true, 0⟩)
    (1 : Matrix (Fin 1) (Fin 1) K)) (blockSum (kron (factorMat p d M ⟨1, false, 0⟩)
      (kron (factorMat p d M ⟨2, false, 0⟩) (1 : Matrix (Fin 1) (Fin 1) K))) (shapeMat p d M Z)) z
    (Fin.castAdd (shapeDim d Z) (finProdFinEquiv (b, finProdFinEquiv (c, 0))))
  rw [blockSum_mulVec_castAdd, kron2_mulVec] at h
  refine h.trans ?_
  rw [factorMat_nat, factorMat_nat]
  rfl

/-- **The action on `shape2 ++ Z`, on `Z`.** -/
theorem mulVecZ_sh (Z : TensorShape) (z : Fin (shapeDim d (shape2 ++ Z)) → K)
    (i : Fin (shapeDim d Z)) :
    (shapeMat p d M (shape2 ++ Z) *ᵥ z) (sh2 d Z i) = (shapeMat p d M Z *ᵥ (z ∘ sh2 d Z)) i := by
  have h := blockSum_mulVec_natAdd (kron (factorMat p d M ⟨0, true, 0⟩)
    (1 : Matrix (Fin 1) (Fin 1) K)) (blockSum (kron (factorMat p d M ⟨1, false, 0⟩)
      (kron (factorMat p d M ⟨2, false, 0⟩) (1 : Matrix (Fin 1) (Fin 1) K))) (shapeMat p d M Z)) z
    (Fin.natAdd (d 1 * (d 2 * 1)) i)
  rw [blockSum_mulVec_natAdd] at h
  exact h

end Coord

/-! ### The listed vectors -/

section Dec

variable {p : ℕ}

theorem length_vec2 (p d0 : ℕ) (w C : FVec) : (vec2 p d0 w C).length = d0 + C.length := by
  simp [vec2, FpLA.toFVec, FpLA.vecN]

theorem decVec_append_e2Z (d : ℕ → ℕ) (Z : TensorShape) (w C rest : FVec)
    (hC : C.length = d 1 * d 2) (x) :
    decVec (decFp p) (shapeDim d (shape2 ++ Z)) (vec2 p (d 0) w C ++ rest) (e2Z d Z x) =
      decVec (decFp p) (shapeDim d shape2) (vec2 p (d 0) w C) (e2 d x) := by
  simp only [decVec]
  congr 1
  rcases x with a | ⟨b, c⟩
  · rw [e2Z_inl_val, e2_inl_val, List.getD_append _ _ _ _ (by rw [length_vec2]; omega)]
  · rw [e2Z_inr_val, e2_inr_val]
    have hj : (c : ℕ) + d 2 * b < d 1 * d 2 := by
      have := c.2; have := b.2; nlinarith
    rw [List.getD_append _ _ _ _ (by rw [length_vec2, hC]; omega)]

theorem decVec_append_sh2 (d : ℕ → ℕ) (Z : TensorShape) (w C rest : FVec)
    (hC : C.length = d 1 * d 2) (i : Fin (shapeDim d Z)) :
    decVec (decFp p) (shapeDim d (shape2 ++ Z)) (vec2 p (d 0) w C ++ rest) (sh2 d Z i) =
      decVec (decFp p) (shapeDim d Z) rest i := by
  simp only [decVec]
  rw [sh2_val, List.getD_append_right _ _ _ _ (by rw [length_vec2, hC]; omega), length_vec2, hC]
  congr 2
  omega

theorem length_cV (p d0 d1 d2 : ℕ) (v T : FVec) : (cV p d0 d1 d2 v T).length = d1 * d2 := by
  simp [cV]

end Dec

/-! ### The instance -/

/-- **The degree-2 module of a triple** `(A₁ ⊕ (V₂ ⊗ V₃))^3`. -/
def shape6 : TensorShape := shape2 ++ (shape2 ++ (shape2 ++ []))

theorem shapeDim6 (d : ℕ → ℕ) : shapeDim d shape6 = 3 * (d 0 + d 1 * d 2) := by
  show d 0 * 1 + (d 1 * (d 2 * 1) + (d 0 * 1 + (d 1 * (d 2 * 1) + (d 0 * 1 + (d 1 * (d 2 * 1) +
    0))))) = _
  ring

/-- The listed vector `((v₁, C₁), (v₂, C₂), (v₃, C₃))` of the triple module, with `Cᵢ` the
contraction of the listed tensor `T` at `uᵢ`. -/
def vec6 (p d0 d1 d2 : ℕ) (T : FVec) (u v : FVec × FVec × FVec) : FVec :=
  vec2 p d0 v.1 (cV p d0 d1 d2 u.1 T) ++ (vec2 p d0 v.2.1 (cV p d0 d1 d2 u.2.1 T) ++
    (vec2 p d0 v.2.2 (cV p d0 d1 d2 u.2.2 T) ++ []))

/-- **The degree-2 instance of a marked triple** (`tensor:T2`): the group, the modules and
the matrices of the call `I`, the module `(A₁ ⊕ (V₂ ⊗ V₃))^3` with `N` the whole module, no
translations, source `((vᵢ, C_{vᵢ}(T)))ᵢ` and target `((wᵢ, C_{wᵢ}(T')))ᵢ`. -/
def inst6 (I : QTMTInst) (v w : FVec × FVec × FVec) : QTMTInst where
  field := I.field
  m := I.m
  gens := I.gens
  dims := I.dims
  reps := I.reps
  shape := shape6
  P := []
  N := unitRows (3 * (I.d 0 + I.d 1 * I.d 2))
  c := I.gens.map fun _ => zeroV (3 * (I.d 0 + I.d 1 * I.d 2))
  x := vec6 I.field.p (I.d 0) (I.d 1) (I.d 2) I.x v v
  y := vec6 I.field.p (I.d 0) (I.d 1) (I.d 2) I.y w w
  budget := I.budget

/-- **The degree-2 instance of a marked triple with the empty catalogue.** -/
def evalInst6 (I : QTMTInst) (v w : FVec × FVec × FVec) : EvalQTMTInst :=
  ⟨inst6 I v w, I.dims.length, cat0⟩

theorem inst6_D (I : QTMTInst) (v w : FVec × FVec × FVec) :
    (inst6 I v w).D = 3 * (I.d 0 + I.d 1 * I.d 2) :=
  shapeDim6 I.d

section Valid

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem wf_vec6 (hp : 0 < p) (d0 d1 d2 : ℕ) (T : FVec) (u v : FVec × FVec × FVec) :
    WellFormedVec p 1 (3 * (d0 + d1 * d2)) (vec6 p d0 d1 d2 T u v) := by
  have h1 := GroupIso.W11DeepT.wf_vec2 hp d0 d1 d2 u.1 v.1 T
  have h2 := GroupIso.W11DeepT.wf_vec2 hp d0 d1 d2 u.2.1 v.2.1 T
  have h3 := GroupIso.W11DeepT.wf_vec2 hp d0 d1 d2 u.2.2 v.2.2 T
  refine ⟨?_, fun e he => ?_⟩
  · simp only [vec6, List.length_append, List.length_nil, add_zero]
    rw [h1.1, h2.1, h3.1]; ring
  · simp only [vec6, List.append_nil, List.mem_append] at he
    rcases he with he | he | he
    · exact h1.2 e he
    · exact h2.2 e he
    · exact h3.2 e he

/-- **The degree-2 instance of a triple is valid** for every catalogue constant and threshold,
when the call is a valid degree-3 instance over `F_p` with at least three modules. -/
theorem valid6 {I : QTMTInst} (hI : I.ValidFp 3) (hs : 3 ≤ I.dims.length)
    (v w : FVec × FVec × FVec) (κ β C : ℕ) : (evalInst6 I v w).Valid 2 κ β C := by
  obtain ⟨hpr, hfield, hv⟩ := hI
  have : Fact I.field.p.Prime := ⟨hpr⟩
  have hp0 : 0 < I.field.p := hpr.pos
  have hdeg : I.field.deg = 1 := by rw [hfield]; rfl
  set J := inst6 I v w with hJ
  have hD : J.D = 3 * (I.d 0 + I.d 1 * I.d 2) := inst6_D I v w
  have hN : J.Nsp (decFp I.field.p) = ⊤ := spanVecs_unitRows hD
  have hP : J.Psp (decFp I.field.p) = ⊥ := by
    show spanVecs (decFp I.field.p) J.D ([] : List FVec) = ⊥
    simp [spanVecs]
  have hc0 : ∀ j, decVec (decFp I.field.p) J.D (J.c.getD j []) = 0 := by
    intro j
    by_cases hj : j < I.gens.length
    · show decVec _ _ ((I.gens.map fun _ => zeroV (3 * (I.d 0 + I.d 1 * I.d 2))).getD j []) = 0
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hD]
      exact GroupIso.W11DeepT.decVec_zeroV _
    · show decVec _ _ ((I.gens.map fun _ => zeroV (3 * (I.d 0 + I.d 1 * I.d 2))).getD j []) = 0
      rw [List.getD_eq_default _ _ (by simpa using hj)]
      funext i; simp [decVec, decFp]
  have hval : J.ValidOver (decFp I.field.p) 2 := by
    refine
      { perms := hv.perms
        reps_len := hv.reps_len
        reps_wf := hv.reps_wf
        rep := hv.rep
        factors := fun c hc f hf => ?_
        degree := show shape6.degree ≤ 2 by decide
        vecs_wf := fun u hu => ?_
        P_le_N := by rw [hP]; exact bot_le
        invariant := fun ρ _ h => by rw [hN, hP]; exact ⟨le_top, by simp⟩
        cocycle := fun ρ _ => ⟨fun _ => 0, fun h => by rw [hN]; trivial,
          fun g h => by rw [hP]; simp, fun j _ σ _ => by rw [hP, hc0 j]; simp⟩
        x_mem := by rw [hN]; trivial
        y_mem := by rw [hN]; trivial
        budget := hv.budget }
    · show f.idx < I.dims.length
      simp only [J, inst6, shape6, shape2, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hf <;>
        rcases hf with rfl | rfl <;> simp <;> omega
    · show WellFormedVec I.field.p I.field.deg J.D u
      rw [hD, hdeg]
      simp only [J, inst6, List.nil_append, List.mem_append, List.mem_cons,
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
      · exact wf_vec6 hp0 _ _ _ _ _ _
      · exact wf_vec6 hp0 _ _ _ _ _ _
  refine ⟨⟨hpr, hfield, hval⟩, ?_, fun ρ _ => ?_⟩
  · intro c hc
    simp only [evalInst6, inst6, shape6, shape2, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (List.length_filter_le _ _).trans (by simp)
  · exact GroupIso.W11DeepT.catalogueOK_cat0 hp0 _ _ _ ρ κ β C

end Valid

/-! ### The transporter -/

section Trans

variable {p : ℕ} [Fact p.Prime]

/-- The pair condition `h·(v, C_v(T)) = (w, C_w(T'))` for one entry of a triple. -/
def PairEq {I : QTMTInst} (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p))
    (h : I.H) (v w : FVec) : Prop :=
  (ρ 0 h)⁻¹ᵀ *ᵥ decVec (decFp p) (I.d 0) v = decVec (decFp p) (I.d 0) w ∧
    ρ 1 h * contr I.d (decVec (decFp p) (I.d 0) v)
        (decVec (decFp p) (shapeDim I.d rootShape) I.x) * (ρ 2 h)ᵀ =
      contr I.d (decVec (decFp p) (I.d 0) w) (decVec (decFp p) (shapeDim I.d rootShape) I.y)

/-- The action on one copy of `A₁ ⊕ (V₂ ⊗ V₃)` in `shape2 ++ Z`, for the listed vectors of a
pair: `h` maps the source pair to the target pair exactly when it does so on this copy. -/
theorem copy_iff (d : ℕ → ℕ) (Z : TensorShape)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) (w w' C C' r r' : FVec)
    (hC : C.length = d 1 * d 2) (hC' : C'.length = d 1 * d 2) :
    (∀ x, (shapeMat p d M (shape2 ++ Z) *ᵥ
        decVec (decFp p) (shapeDim d (shape2 ++ Z)) (vec2 p (d 0) w C ++ r)) (e2Z d Z x) =
      decVec (decFp p) (shapeDim d (shape2 ++ Z)) (vec2 p (d 0) w' C' ++ r') (e2Z d Z x)) ↔
    ((M 0)⁻¹ᵀ *ᵥ decVec (decFp p) (d 0) w = decVec (decFp p) (d 0) w' ∧
      M 1 * Matrix.of (fun (b : Fin (d 1)) (c : Fin (d 2)) => decFp p (C.getD (c + d 2 * b) [])) *
        (M 2)ᵀ = Matrix.of (fun (b : Fin (d 1)) (c : Fin (d 2)) => decFp p (C'.getD (c + d 2 * b) []))) := by
  have e0 : ∀ (u D r₀ : FVec), D.length = d 1 * d 2 → ∀ a : Fin (d 0),
      decVec (decFp p) (shapeDim d (shape2 ++ Z)) (vec2 p (d 0) u D ++ r₀) (e2Z d Z (.inl a)) =
        decVec (decFp p) (d 0) u a := by
    intro u D r₀ hD a
    rw [decVec_append_e2Z d Z u D r₀ hD]; exact GroupIso.W11DeepT.vec2_inl d u D a
  have e1 : ∀ (u D r₀ : FVec), D.length = d 1 * d 2 → ∀ (b : Fin (d 1)) (c : Fin (d 2)),
      decVec (decFp p) (shapeDim d (shape2 ++ Z)) (vec2 p (d 0) u D ++ r₀) (e2Z d Z (.inr (b, c))) =
        decFp p (D.getD (c + d 2 * b) []) := by
    intro u D r₀ hD b c
    rw [decVec_append_e2Z d Z u D r₀ hD]; exact GroupIso.W11DeepT.vec2_inr d u D b c
  constructor
  · intro h
    refine ⟨funext fun a => ?_, Matrix.ext fun b c => ?_⟩
    · have := h (.inl a)
      rw [mulVecZ_inl, e0 w' C' r' hC'] at this
      simp only [e0 w C r hC] at this
      exact this
    · have := h (.inr (b, c))
      rw [mulVecZ_inr, e1 w' C' r' hC'] at this
      simp only [e1 w C r hC] at this
      exact this
  · rintro ⟨h0, h1⟩ x
    rcases x with a | ⟨b, c⟩
    · rw [mulVecZ_inl, e0 w' C' r' hC']
      simp only [e0 w C r hC]
      exact congrFun h0 a
    · rw [mulVecZ_inr, e1 w' C' r' hC']
      simp only [e1 w C r hC]
      exact congrFun (congrFun h1 b) c

/-- The contraction listed by `cV`, as a matrix. -/
theorem of_cV (d : ℕ → ℕ) (u T : FVec) :
    Matrix.of (fun (b : Fin (d 1)) (c : Fin (d 2)) =>
        decFp p ((cV p (d 0) (d 1) (d 2) u T).getD (c + d 2 * b) [])) =
      contr d (decVec (decFp p) (d 0) u) (decVec (decFp p) (shapeDim d rootShape) T) := by
  ext b c
  have hj : c + d 2 * b < d 1 * d 2 := by
    have := c.2; have := b.2; nlinarith
  exact GroupIso.W11DeepT.decVec_cV d u T b c ⟨_, hj⟩ rfl

/-- **Peeling off one copy**: on `shape2 ++ Z`, the listed vector `(w, C) ++ r` is mapped to
`(w', C') ++ r'` exactly when the pair is mapped on the first copy and `r` to `r'` on `Z`. -/
theorem vecZ_eq_iff (d : ℕ → ℕ) (Z : TensorShape)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p)) (w w' C C' r r' : FVec)
    (hC : C.length = d 1 * d 2) (hC' : C'.length = d 1 * d 2) :
    shapeMat p d M (shape2 ++ Z) *ᵥ
        decVec (decFp p) (shapeDim d (shape2 ++ Z)) (vec2 p (d 0) w C ++ r) =
      decVec (decFp p) (shapeDim d (shape2 ++ Z)) (vec2 p (d 0) w' C' ++ r') ↔
    ((M 0)⁻¹ᵀ *ᵥ decVec (decFp p) (d 0) w = decVec (decFp p) (d 0) w' ∧
      M 1 * Matrix.of (fun (b : Fin (d 1)) (c : Fin (d 2)) => decFp p (C.getD (c + d 2 * b) [])) *
        (M 2)ᵀ = Matrix.of (fun (b : Fin (d 1)) (c : Fin (d 2)) => decFp p (C'.getD (c + d 2 * b) []))) ∧
      shapeMat p d M Z *ᵥ decVec (decFp p) (shapeDim d Z) r =
        decVec (decFp p) (shapeDim d Z) r' := by
  have hs : ∀ (u D r₀ : FVec), D.length = d 1 * d 2 →
      decVec (decFp p) (shapeDim d (shape2 ++ Z)) (vec2 p (d 0) u D ++ r₀) ∘ sh2 d Z =
        decVec (decFp p) (shapeDim d Z) r₀ := fun u D r₀ hD =>
    funext fun i => decVec_append_sh2 d Z u D r₀ hD i
  constructor
  · intro e
    refine ⟨(copy_iff d Z M w w' C C' r r' hC hC').1 fun x => by rw [e], ?_⟩
    funext i
    have := congrFun e (sh2 d Z i)
    rw [mulVecZ_sh, hs w C r hC, decVec_append_sh2 d Z w' C' r' hC'] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine vecZ_ext Z ((copy_iff d Z M w w' C C' r r' hC hC').2 h1) fun i => ?_
    rw [mulVecZ_sh, hs w C r hC, decVec_append_sh2 d Z w' C' r' hC', h2]

/-- **The transporter of the degree-2 instance of a marked triple** (`tensor:T2`): the
`h ∈ H` matching the three pairs `(vᵢ, C_{vᵢ}(T))` and `(wᵢ, C_{wᵢ}(T'))`. -/
theorem trans6_iff {I : QTMTInst} (hp : I.field.p = p) (v w : FVec × FVec × FVec)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    {ch : I.H → Fin (inst6 I v w).D → ZMod p}
    (hch : (inst6 I v w).CocycleOK (decFp p) ρ ch) (σ : Equiv.Perm (Fin I.m)) :
    σ ∈ (inst6 I v w).Trans (decFp p) ρ ch ↔ ∃ h : I.H, h.1 = σ ∧
      PairEq ρ h v.1 w.1 ∧ PairEq ρ h v.2.1 w.2.1 ∧ PairEq ρ h v.2.2 w.2.2 := by
  subst hp
  have hP : (inst6 I v w).Psp (decFp I.field.p) = ⊥ := by
    show spanVecs (decFp I.field.p) (inst6 I v w).D ([] : List FVec) = ⊥
    simp [spanVecs]
  have hc : ∀ j < (inst6 I v w).gens.length,
      decVec (decFp I.field.p) (inst6 I v w).D ((inst6 I v w).c.getD j []) = 0 := by
    intro j hj
    show decVec _ _ ((I.gens.map fun _ => zeroV (3 * (I.d 0 + I.d 1 * I.d 2))).getD j []) = 0
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
      inst6_D]
    exact GroupIso.W11DeepT.decVec_zeroV _
  have h0 := fun h => GroupIso.W11DeepT.ch_eq_zero (I := inst6 I v w) (p := I.field.p) rfl hP hc
    hch h
  have hl : ∀ u T, (cV I.field.p (I.d 0) (I.d 1) (I.d 2) u T).length = I.d 1 * I.d 2 :=
    fun u T => length_cV _ _ _ _ _ _
  have key : ∀ h : I.H, (shapeMat I.field.p I.d (fun i => ρ i h) shape6 *ᵥ
      decVec (decFp I.field.p) (shapeDim I.d shape6)
        (vec6 I.field.p (I.d 0) (I.d 1) (I.d 2) I.x v v) =
      decVec (decFp I.field.p) (shapeDim I.d shape6)
        (vec6 I.field.p (I.d 0) (I.d 1) (I.d 2) I.y w w)) ↔
      PairEq ρ h v.1 w.1 ∧ PairEq ρ h v.2.1 w.2.1 ∧ PairEq ρ h v.2.2 w.2.2 := by
    intro h
    unfold shape6 vec6
    rw [vecZ_eq_iff _ _ _ _ _ _ _ _ _ (hl _ _) (hl _ _),
      vecZ_eq_iff _ _ _ _ _ _ _ _ _ (hl _ _) (hl _ _),
      vecZ_eq_iff _ _ _ _ _ _ _ _ _ (hl _ _) (hl _ _)]
    simp only [of_cV, PairEq]
    have hz : shapeMat I.field.p I.d (fun i => ρ i h) [] *ᵥ
        decVec (decFp I.field.p) (shapeDim I.d []) [] = decVec (decFp I.field.p) (shapeDim I.d []) [] :=
      funext fun i => i.elim0
    simp only [hz, and_true]
  constructor
  · rintro ⟨h, rfl, e⟩
    rw [hP, Submodule.mem_bot, h0, add_zero, sub_eq_zero] at e
    exact ⟨h, rfl, (key h).1 e⟩
  · rintro ⟨h, rfl, e⟩
    refine ⟨h, rfl, ?_⟩
    rw [hP, Submodule.mem_bot, show ch h = 0 from h0 h, add_zero, sub_eq_zero]
    exact (key h).2 e

end Trans

end GroupIso.W14T23
