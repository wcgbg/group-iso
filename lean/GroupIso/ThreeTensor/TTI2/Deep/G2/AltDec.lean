import GroupIso.ThreeTensor.TTI2.Deep.G2.AltCoord

/-!
# Step G2 for an alternating component: decoding the presentation

`tensor:degree-two-exit`. For the lists of the presentation
`J = altBase I k o` (`TTI2/Deep/G2/AltDefs.lean`):

* `Km_spec`, `Km_inj`, `Km_span`: the computed kernel basis `K` (`kerCols`) satisfies `E K = 0`,
  `Σ K = 0`, has independent columns and spans `ker E ∩ ker Σ` (`FpLA.kernel_span`,
  `FpLA.kernel_linearIndependent`);
* `decVec_liftZ`: the listed lifts decode to `S ⊗ 1 ⊗ 1` of the decoded vectors;
* `Psp_alt`: `P' = ker(Σ ⊗ 1 ⊗ 1) ∩ ker q` (`P'` is spanned by the images of the unit vectors
  under `K ⊗ 1 ⊗ 1`, and `1 = S E + K G + X Σ`);
* `Nsp_alt`: `N' = S(N) + P'`.
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.W4Deep (Tri eG eG_apply eG_val)
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.MatrixGroup (AltRealOut)
open GroupIso.Deg2.Alg2.FpA (unitV)

/-! ### The kernel basis -/

section Ker

variable {p : ℕ} [Fact p.Prime] {dk : ℕ} {o : AltRealOut}

omit [Fact p.Prime] in
theorem Km_col (c : Fin (kerCols p dk o).length) :
    (fun b => Km p dk o b c) = decVec (decFp p) (o.1 * o.2.1) (kerCols p dk o)[c] := by
  funext b
  simp [Km, decVec]

theorem kerCols_mem_ker (c : Fin (kerCols p dk o).length) :
    decMat (decFp p) (dk + o.2.1) (o.1 * o.2.1) (augA dk o) *ᵥ
      decVec (decFp p) (o.1 * o.2.1) (kerCols p dk o)[c] = 0 := by
  have h := GroupIso.FpLA.kernel_span (p := p) (dk + o.2.1) (o.1 * o.2.1) (augA dk o)
  have hmem : decVec (decFp p) (o.1 * o.2.1) (kerCols p dk o)[c] ∈
      spanVecs (decFp p) (o.1 * o.2.1) (kerCols p dk o) :=
    Submodule.subset_span ⟨_, List.getElem_mem c.2, rfl⟩
  unfold kerCols at hmem
  rw [h] at hmem
  exact hmem

/-- **`E K = 0` and `Σ K = 0`.** -/
theorem Km_spec : Em p dk o * Km p dk o = 0 ∧
    (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod p)) * Km p dk o = 0 := by
  have hc : ∀ c, Em p dk o *ᵥ (fun b => Km p dk o b c) = 0 ∧
      (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod p)) *ᵥ
        (fun b => Km p dk o b c) = 0 := by
    intro c
    have h := kerCols_mem_ker (p := p) (dk := dk) (o := o) c
    rw [← Km_col, mulVec_augA] at h
    exact ⟨funext fun j => by simpa using congrFun h (Fin.castAdd _ j),
      funext fun j => by simpa using congrFun h (Fin.natAdd _ j)⟩
  constructor
  · ext a c
    have := congrFun (hc c).1 a
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct] using this
  · ext a c
    have := congrFun (hc c).2 a
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct] using this

theorem Km_mulVec (w : Fin (kerCols p dk o).length → ZMod p) :
    Km p dk o *ᵥ w = ∑ c, w c • decVec (decFp p) (o.1 * o.2.1) (kerCols p dk o)[c] := by
  funext b
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Km_col, mul_comm]

/-- **The columns of `K` are independent.** -/
theorem Km_inj (w : Fin (kerCols p dk o).length → ZMod p) (h : Km p dk o *ᵥ w = 0) : w = 0 := by
  have hli := GroupIso.FpLA.kernel_linearIndependent (p := p) (dk + o.2.1) (o.1 * o.2.1)
    (augA dk o)
  rw [Km_mulVec] at h
  funext c
  exact Fintype.linearIndependent_iff.1 hli w h c

/-- **The columns of `K` span `ker E ∩ ker Σ`.** -/
theorem Km_span (v : Fin (o.1 * o.2.1) → ZMod p) (h1 : Em p dk o *ᵥ v = 0)
    (h2 : (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod p)) *ᵥ v = 0) :
    ∃ w, Km p dk o *ᵥ w = v := by
  have hker : v ∈ LinearMap.ker (decMat (decFp p) (dk + o.2.1) (o.1 * o.2.1)
      (augA dk o)).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_augA, h1, h2]
    funext t
    refine Fin.addCases (fun j => ?_) (fun j => ?_) t <;> simp
  rw [← GroupIso.FpLA.kernel_span] at hker
  have hset : {w | ∃ u ∈ kerCols p dk o, decVec (decFp p) (o.1 * o.2.1) u = w} =
      Set.range fun c : Fin (kerCols p dk o).length =>
        decVec (decFp p) (o.1 * o.2.1) (kerCols p dk o)[c] := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hu
      exact ⟨⟨c, hc⟩, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, List.getElem_mem c.2, rfl⟩
  change v ∈ spanVecs (decFp p) _ (kerCols p dk o) at hker
  unfold spanVecs at hker
  rw [hset, Submodule.mem_span_range_iff_exists_fun] at hker
  obtain ⟨w, hw⟩ := hker
  exact ⟨w, by rw [Km_mulVec, hw]⟩

end Ker

/-! ### Decoding the lists -/

section Dec

variable {I : QTMTInst} (hsh : I.shape = rootShape) {k : ℕ} {o : AltRealOut}
  [Fact I.field.p.Prime] (hs : 3 ≤ I.dims.length) (hk : k < 3)

include hs hk

/-- **The listed lifts decode to `S ⊗ 1 ⊗ 1`.** -/
theorem decVec_liftZ (v : FVec) :
    decVec (decFp I.field.p) (altBase I k o).D (liftZ I k o v) =
      Sl hsh k o (decVec (decFp I.field.p) I.D v) := by
  apply (cJ (ZMod I.field.p) I k o).injective
  funext a
  simp only [Sl, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [cJ_apply]
  change decFp I.field.p ((liftAt I.field.p k (o.1 * o.2.1) (I.d 0, I.d 1, I.d 2)
    (secCols I.field.p (I.d k) o) v).getD (eG (nJ I k o) a) []) = _
  rw [decFp_liftAt hk (fun i hi => nJ_eq hs hi)]
  refine congrFun (congrFun (congrArg _ (tmapN_congr fun i hi a' ha' c' hc' => ?_)) _) a
  simp only [posN]
  by_cases h : i = k
  · subst h
    rw [nJ_k hs hk] at ha'
    simp only [↓reduceIte, rv, ha', hc', and_self, dite_true, Sm, Matrix.of_apply, secCols,
      getD_map_range _ hc']
  · simp only [h, ↓reduceIte]

omit [Fact I.field.p.Prime] hs in
theorem dimR_dims3 : dimR k (kerCols I.field.p (I.d k) o).length (dims3 I) =
    (nK I k o 0, nK I k o 1, nK I k o 2) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp [dimR, nK, dims3]

/-- The listed spanning vectors of `P'` decode to `K ⊗ 1 ⊗ 1` of unit vectors. -/
theorem decVec_kerVec (t : Fin (shapeDim (nK I k o) rootShape)) :
    decVec (decFp I.field.p) (altBase I k o).D (liftAt I.field.p k (o.1 * o.2.1)
      (nK I k o 0, nK I k o 1, nK I k o 2) (kerCols I.field.p (I.d k) o)
        (unitV (shapeDim (nK I k o) rootShape) t)) =
      Kl k o (Pi.single ((eG (nK I k o)).symm t) 1) := by
  apply (cJ (ZMod I.field.p) I k o).injective
  funext a
  simp only [Kl, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [cJ_apply]
  change decFp I.field.p ((liftAt I.field.p k (o.1 * o.2.1)
      (nK I k o 0, nK I k o 1, nK I k o 2) (kerCols I.field.p (I.d k) o)
        (unitV (shapeDim (nK I k o) rootShape) t)).getD
      (eG (nJ I k o) a) []) = _
  rw [decFp_liftAt hk (fun i hi => by rw [nJ_eq hs hi]; by_cases h : i = k <;> simp [nK, h])]
  have hu : (fun c : Tri (nK I k o) => decFp I.field.p
      ((unitV (shapeDim (nK I k o) rootShape) t).getD (eG (nK I k o) c) [])) =
      Pi.single ((eG (nK I k o)).symm t) 1 := by
    funext c
    have e := congrFun (GroupIso.W10DeepG2.decVec_unitV (p := I.field.p) _ t) (eG (nK I k o) c)
    simp only [decVec] at e
    rw [e, Pi.single_apply, Pi.single_apply]
    congr 1
    exact propext ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by
      rw [h, Equiv.apply_symm_apply]⟩
  rw [hu]
  refine congrFun (congrFun (congrArg _ (tmapN_congr fun i hi a' ha' c' hc' => ?_)) _) a
  simp only [posN]
  by_cases h : i = k
  · subst h
    rw [nJ_k hs hk] at ha'
    rw [nK_k] at hc'
    simp only [↓reduceIte, rv, ha', hc', and_self, dite_true, Km, Matrix.of_apply]
  · simp only [h, ↓reduceIte]

/-- **`P'` is the image of `K ⊗ 1 ⊗ 1`.** -/
theorem Psp_alt_range :
    (altBase I k o).Psp (decFp I.field.p) = LinearMap.range (Kl k o) := by
  have hset : {w | ∃ v ∈ (altBase I k o).P, decVec (decFp I.field.p) (altBase I k o).D v = w} =
      Kl k o '' Set.range fun c : Tri (nK I k o) => (Pi.single c 1 : Tri (nK I k o) → _) := by
    ext w
    change (∃ v ∈ kerZ I k o, _) ↔ _
    unfold kerZ
    simp only [dimR_dims3 hk]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
      have ht' : t < shapeDim (nK I k o) rootShape := List.mem_range.1 ht
      refine ⟨_, ⟨(eG (nK I k o)).symm ⟨t, ht'⟩, rfl⟩, ?_⟩
      exact (decVec_kerVec hs hk ⟨t, ht'⟩).symm
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨(eG (nK I k o) c : ℕ),
        List.mem_range.2 (eG (nK I k o) c).2, rfl⟩, rfl⟩, ?_⟩
      have e := decVec_kerVec hs hk (o := o) (eG (nK I k o) c)
      rw [Equiv.symm_apply_apply] at e
      exact e
  unfold QTMTInst.Psp spanVecs
  rw [hset, Submodule.span_image, LinearMap.range_eq_map]
  congr 1
  have := (Pi.basisFun (ZMod I.field.p) (Tri (nK I k o))).span_eq
  rw [← this]
  congr 1
  ext x
  simp

/-- **`P' = ker(Σ ⊗ 1 ⊗ 1) ∩ ker q`.** -/
theorem Psp_alt {G : Matrix (Fin (kerCols I.field.p (I.d k) o).length) (Fin (o.1 * o.2.1))
      (ZMod I.field.p)} {X : Matrix (Fin (o.1 * o.2.1)) (Fin o.2.1) (ZMod I.field.p)}
    (hdec : Sm I.field.p (I.d k) o * Em I.field.p (I.d k) o + Km I.field.p (I.d k) o * G +
      X * sumMat = 1) :
    (altBase I k o).Psp (decFp I.field.p) =
      LinearMap.ker (Sgl k o) ⊓ LinearMap.ker (ql hsh k o) := by
  rw [Psp_alt_range hs hk]
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    exact ⟨Sgl_Kl hs hk Km_spec.2 w, ql_Kl hsh hs hk Km_spec.1 w⟩
  · rintro u ⟨h1, h2⟩
    exact exists_Kl hsh hs hk hdec h1 h2

/-- **`N' = S(N) + P'`.** -/
theorem Nsp_alt :
    (altBase I k o).Nsp (decFp I.field.p) =
      (I.Nsp (decFp I.field.p)).map (Sl hsh k o) ⊔ (altBase I k o).Psp (decFp I.field.p) := by
  have hset : {w | ∃ v ∈ (altBase I k o).N, decVec (decFp I.field.p) (altBase I k o).D v = w} =
      Sl hsh k o '' {w | ∃ v ∈ I.N, decVec (decFp I.field.p) I.D v = w} ∪
        {w | ∃ v ∈ (altBase I k o).P, decVec (decFp I.field.p) (altBase I k o).D v = w} := by
    ext w
    change (∃ v ∈ I.N.map (liftZ I k o) ++ kerZ I k o, _) ↔ _
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        exact Or.inl ⟨_, ⟨u, hu, rfl⟩, (decVec_liftZ hsh hs hk u).symm⟩
      · exact Or.inr ⟨v, hv, rfl⟩
    · rintro (⟨_, ⟨u, hu, rfl⟩, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hu), decVec_liftZ hsh hs hk u⟩
      · exact ⟨v, List.mem_append_right _ hv, rfl⟩
  unfold QTMTInst.Nsp QTMTInst.Psp spanVecs
  rw [hset, Submodule.span_union, Submodule.span_image]

end Dec

end GroupIso.W11DeepG2
