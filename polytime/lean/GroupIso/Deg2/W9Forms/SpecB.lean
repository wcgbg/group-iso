import GroupIso.Deg2.W9Forms.SpecA

/-!
# The form equations of one characteristic-two branch: the data of the summands

* `forall_exactL`, `forall_quadL`: the exactly matched and the quadratic data, summand by summand;
* `invQuad_pres`: the listed quadratic forms are preserved by `D`; `presQ_of_invQuad`: a matrix
  `ε • Γw h` preserving them makes `h` preserve every `D`-invariant quadratic form;
* `formInst_validFq`: the instance is valid for `cor:form-tuples-char2`.
-/

namespace GroupIso.W9Forms

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA Deg2.Cl Deg2.W3Cl

noncomputable section

variable {J : QTMTInst} [hR : Fact (toRR J).p.Prime]

local notation "R" => toRR J
local notation "M[" n ", " m "] " A => decMat (decFp J.field.p) n m A
local notation "V[" n "] " v => decVec (decFp J.field.p) n v

/-! ### The data, summand by summand -/

omit hR in
theorem forall_exactL (o : ReprRedOut) (x z : FVec) (P : FMat → FMat → Prop) :
    (∀ q ∈ exactL J o x z, P q.1 q.2) ↔ ∀ j : Fin o.model.s,
      (isQ (o.model.S j) = false → ∀ φ ∈ homKerS R (o.model.S j),
        P (dataPair J.field.p (wN J.dims) ((o.model.S j).a * (o.model.S j).b *
            (o.model.S j).field.deg) (o.model.off j) x z φ).1
          (dataPair J.field.p (wN J.dims) ((o.model.S j).a * (o.model.S j).b *
            (o.model.S j).field.deg) (o.model.off j) x z φ).2) ∧
      ∀ φ ∈ homKerS R (o.model.S j),
        P (dataPair J.field.p (wN J.dims) ((o.model.S j).a * (o.model.S j).b *
            (o.model.S j).field.deg) (o.model.off j + (o.model.S j).a * (o.model.S j).b *
              (o.model.S j).field.deg) x z φ).1
          (dataPair J.field.p (wN J.dims) ((o.model.S j).a * (o.model.S j).b *
            (o.model.S j).field.deg) (o.model.off j + (o.model.S j).a * (o.model.S j).b *
              (o.model.S j).field.deg) x z φ).2 := by
  simp only [exactL, List.forall_mem_flatMap, List.mem_range]
  constructor
  · intro h j
    have hj := h j j.2
    have e : o.model.summands.getD j defS = o.model.S j := List.getD_eq_getElem _ _ j.2
    rw [exactS, e, offM_eq] at hj
    simp only [List.forall_mem_append, List.forall_mem_map] at hj
    refine ⟨fun hq φ hφ => ?_, hj.2⟩
    rw [hq] at hj
    simp only [Bool.false_eq_true, ↓reduceIte, List.forall_mem_map] at hj
    exact hj.1 φ hφ
  · intro h j hj
    have e : o.model.summands.getD j defS = o.model.S ⟨j, hj⟩ := List.getD_eq_getElem _ _ hj
    rw [exactS, e, offM_eq]
    simp only [List.forall_mem_append, List.forall_mem_map]
    refine ⟨?_, (h ⟨j, hj⟩).2⟩
    rcases hq : isQ (o.model.S ⟨j, hj⟩)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.forall_mem_map]
      exact (h ⟨j, hj⟩).1 hq
    · simp

omit hR in
theorem forall_quadL (o : ReprRedOut) (x z : FVec) (P : FMat → FMat → Prop) :
    (∀ q ∈ quadL J o x z, P q.1 q.2) ↔ ∀ j : Fin o.model.s,
      isQ (o.model.S j) = true → ∀ φ ∈ homKerT (toRR J).p (wN (toRR J).dims)
        ((o.model.S j).a * (o.model.S j).b * (o.model.S j).field.deg) (o.model.S j).b
        (o.model.S j).field.deg (gamsL R) ((toRR J).gens.map (ractL (toRR J).p (o.model.S j))),
        P (dataPair J.field.p (wN J.dims) ((o.model.S j).a * (o.model.S j).b *
            (o.model.S j).field.deg) (o.model.off j) x z φ).1
          (dataPair J.field.p (wN J.dims) ((o.model.S j).a * (o.model.S j).b *
            (o.model.S j).field.deg) (o.model.off j) x z φ).2 := by
  simp only [quadL, List.forall_mem_flatMap, List.mem_range]
  constructor
  · intro h j hq φ hφ
    have hj := h j j.2
    have e : o.model.summands.getD j defS = o.model.S j := List.getD_eq_getElem _ _ j.2
    rw [quadS, e, offM_eq, hq] at hj
    simp only [↓reduceIte, List.forall_mem_map] at hj
    exact hj φ hφ
  · intro h j hj
    have e : o.model.summands.getD j defS = o.model.S ⟨j, hj⟩ := List.getD_eq_getElem _ _ hj
    rw [quadS, e, offM_eq]
    rcases hq : isQ (o.model.S ⟨j, hj⟩)
    · simp
    · simp only [↓reduceIte, List.forall_mem_map]
      exact h ⟨j, hj⟩ hq

/-! ### The listed quadratic forms -/

theorem quadsL_kernel (h2 : J.field.p = 2) {v : FVec}
    (hv : v ∈ FpLA.kernel (toRR J).p ((gamsL R).length * (wN (toRR J).dims * wN (toRR J).dims))
      (wN (toRR J).dims * wN (toRR J).dims) (sysQ (toRR J).p (wN (toRR J).dims) (gamsL R))) (k : ℕ)
    (hk : k < (gamsL R).length) :
    qPoly ((M[wN (toRR J).dims, wN (toRR J).dims] ((gamsL R).getD k [])) *
      reshapeM (V[wN (toRR J).dims * wN (toRR J).dims] v) * (M[wN (toRR J).dims, wN (toRR J).dims]
          ((gamsL R).getD k []))ᵀ) =
      qPoly (reshapeM (V[wN (toRR J).dims * wN (toRR J).dims] v)) := by
  have : CharP (ZMod J.field.p) 2 := CharP.congr J.field.p h2
  have hm : (V[wN (toRR J).dims * wN (toRR J).dims] v) ∈ spanVecs (decFp (toRR J).p) (wN (toRR
      J).dims * wN (toRR J).dims)
      (FpLA.kernel (toRR J).p ((gamsL R).length * (wN (toRR J).dims * wN (toRR J).dims)) (wN (toRR
          J).dims * wN (toRR J).dims)
        (sysQ (toRR J).p (wN (toRR J).dims) (gamsL R))) := Submodule.subset_span ⟨v, hv, rfl⟩
  rw [FpLA.kernel_span, LinearMap.mem_ker, mulVecLin_apply, sysQ_ker] at hm
  obtain ⟨hd, hs⟩ := hm k hk
  rw [← sub_eq_zero, ← qPoly_sub]
  exact qPoly_eq_zero_of_alt hd hs

/-- **The listed quadratic forms are preserved by `D`.** -/
theorem invQuad_pres (h2 : J.field.p = 2) {F : FMat} (hF : F ∈ quadsL J) {g : (toRR J).Amb}
    (hg : g ∈ (toRR J).grp) :
    qPoly (Γw R g * (M[wN J.dims, wN J.dims] F) * (Γw R g)ᵀ) = qPoly (M[wN J.dims, wN J.dims]
        F) := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hF
  rw [reshapeL_decode]
  set N := reshapeM (V[wN (toRR J).dims * wN (toRR J).dims] v)
  refine grp_induction R (P := fun g => qPoly (Γw R g * N * (Γw R g)ᵀ) = qPoly N) ?_ ?_ ?_ ?_ hg
  · intro g hgen
    obtain ⟨k, hk, hgk⟩ := genSet_iff R hgen
    rw [← hgk]
    exact quadsL_kernel h2 hv k (by simpa using hk)
  · simp [Γw_one]
  · intro g h hg' hh'
    rw [Γw_mul, transpose_mul]
    calc qPoly (Γw R g * Γw R h * N * ((Γw R h)ᵀ * (Γw R g)ᵀ))
        = MTC.polyComp (qPoly (Γw R h * N * (Γw R h)ᵀ)) (Γw R g)ᵀ := by
          rw [polyComp_qPoly_transpose]; simp only [Matrix.mul_assoc]
      _ = qPoly N := by rw [hh', polyComp_qPoly_transpose, hg']
  · intro g hg'
    have hu : Γw R g⁻¹ * Γw R g = 1 := by rw [← Γw_mul, inv_mul_cancel, Γw_one]
    calc qPoly (Γw R g⁻¹ * N * (Γw R g⁻¹)ᵀ)
        = MTC.polyComp (qPoly N) (Γw R g⁻¹)ᵀ := (polyComp_qPoly_transpose _ _).symm
      _ = MTC.polyComp (qPoly (Γw R g * N * (Γw R g)ᵀ)) (Γw R g⁻¹)ᵀ := by rw [hg']
      _ = qPoly (Γw R g⁻¹ * (Γw R g * N * (Γw R g)ᵀ) * (Γw R g⁻¹)ᵀ) :=
          polyComp_qPoly_transpose _ _
      _ = qPoly N := by
          congr 1
          calc Γw R g⁻¹ * (Γw R g * N * (Γw R g)ᵀ) * (Γw R g⁻¹)ᵀ
              = (Γw R g⁻¹ * Γw R g) * N * (Γw R g⁻¹ * Γw R g)ᵀ := by
                simp only [transpose_mul, Matrix.mul_assoc]
            _ = N := by rw [hu]; simp

/-- **A matrix preserving the listed quadratic forms preserves every quadratic form preserved by
`D`** (`family:projected-equation-construction`): if `Γw h` preserves the listed quadratic forms, then `h`
preserves every `D`-invariant quadratic form on `W⁺`. -/
theorem presQ_of_invQuad (hRV : (toRR J).Valid) {h : (toRR J).Amb}
    (hh : ∀ f ∈ quadsL J, qPoly (Γw R h * (M[wN J.dims, wN J.dims] f) * (Γw R h)ᵀ) =
      qPoly (M[wN J.dims, wN J.dims] f))
    {M : Matrix (WIdx R) (WIdx R) (ZMod (toRR J).p)} (hM : W7ClTwo.DInvQ R M) :
    W7ClTwo.PresQ R h M := by
  set N := toW R M
  set v₀ := (reshapeE (p := (toRR J).p) (wN (toRR J).dims)).symm N
  have hv₀ : reshapeM v₀ = N := (reshapeE (p := (toRR J).p) (wN (toRR J).dims)).apply_symm_apply N
  have hqf : ∀ (G : Matrix (WIdx R) (WIdx R) (ZMod (toRR J).p)) w,
      W7ClTwo.qf (toW R G) w = W7ClTwo.qf G (fun y => w (eWEquiv R y)) := fun G w => qf_toW G w
  have hker : v₀ ∈ spanVecs (decFp (toRR J).p) (wN (toRR J).dims * wN (toRR J).dims)
      (FpLA.kernel (toRR J).p ((gamsL R).length * (wN (toRR J).dims * wN (toRR J).dims))
        (wN (toRR J).dims * wN (toRR J).dims) (sysQ (toRR J).p (wN (toRR J).dims) (gamsL R))) := by
    rw [FpLA.kernel_span, LinearMap.mem_ker, mulVecLin_apply, sysQ_ker]
    intro k hk
    have hk' : k < (toRR J).gens.length := by simpa using hk
    rw [gamsL_decode R hk' (genElt_apply R hRV hk'), hv₀]
    have hg := hM _ (genElt_mem R hRV hk')
    refine alt_of_qf_eq_zero fun w => ?_
    rw [W7ClTwo.qf, sub_mulVec, dotProduct_sub, ← W7ClTwo.qf, ← W7ClTwo.qf, Γw_toW, hqf, hqf,
      W7ClTwo.qf_mul_transpose, hg, sub_self]
  have hspan : qPoly (Γw R h * reshapeM v₀ * (Γw R h)ᵀ) = qPoly (reshapeM v₀) := by
    refine Submodule.span_induction (p := fun ψ _ => qPoly (Γw R h * reshapeM ψ * (Γw R h)ᵀ) =
      qPoly (reshapeM ψ)) ?_ ?_ ?_ ?_ hker
    · rintro _ ⟨v, hv, rfl⟩
      have := hh (reshapeL (toRR J).p (wN (toRR J).dims) v) (List.mem_map_of_mem hv)
      rwa [reshapeL_decode] at this
    · have : reshapeM (0 : Fin (wN (toRR J).dims * wN (toRR J).dims) → ZMod (toRR J).p) = 0 := by
        ext; simp [reshapeM]
      rw [this, Matrix.mul_zero, Matrix.zero_mul]
    · intro a b _ _ ha hb
      rw [reshapeM_add, Matrix.mul_add, Matrix.add_mul, qPoly_add, qPoly_add, ha, hb]
    · intro c a _ ha
      rw [reshapeM_smul, Matrix.mul_smul, Matrix.smul_mul, qPoly_smul, qPoly_smul, ha]
  rw [hv₀, Γw_toW] at hspan
  intro w
  have := congrArg (MvPolynomial.eval (fun r => w ((eWEquiv R).symm r))) hspan
  rw [eval_qPoly, eval_qPoly, hqf, hqf] at this
  simp only [Equiv.symm_apply_apply] at this
  rw [← W7ClTwo.qf_mul_transpose]
  exact this

end

end GroupIso.W9Forms
