import GroupIso.MTC.Alg.W6.FramePolyTime
import GroupIso.MTC.Alg.W6.Lift
import GroupIso.Prelim.Corner

/-!
# Matrix tuple congruence as a coset, from the norm equation

`linear:framework-reduction` (§4.2) and `thm:matrix-tuple-now` (the end of the proof of `thm:matrix-tuple-now`). For
`q = 2^f` and tuples `A, B ∈ M(n, q)^m`:

1. find `c = (L, R)` solving the augmented equivalence, or determine that the tuples are not
   congruent (`frame_step`, proved: `Frame.lean`, `FramePolyTime.lean`);
2. compute a basis of `F` (`fBasisL`) and `h = c^* c = (Rᵗ L, Lᵗ R)` (`starMulL`), and solve the
   norm equation `x^* x = h` in `F` with all its solutions (`norm_coset`, `Lift.lean`: from
   `lem:semisimple-quotient` and the one-layer step `layer_step` of `Layer.lean`, proved);
3. return `L₀ = L U₀⁻¹` for the solution `x₀ = (U₀, V₀)`, and the first components of the
   generators of `U(F)` (`linear:framework-reduction`, `thm:matrix-tuple-now`).

* `congruent_of_norm`, `norm_of_congruent`: the congruences `A_i = G B_i Gᵗ` correspond to the
  solutions of `x^* x = h` in `F^×` (`linear:framework-reduction`), in the explicit form
  `G = L U⁻¹` and `x = (G⁻¹ L, Gᵗ R)`.
* `aut_iff_unitary`: `U B_i Uᵗ = B_i` exactly when `(U, U^{-t}) ∈ U(F)`, and every element of
  `U(F)` has this form, so the first projection maps `U(F)` onto the automorphism group.
* `mtcAlg_spec`, `mtcAlg_polyTime`: correctness and polynomial time of the composite.
-/

namespace GroupIso.W6MTC

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves ComputableInPolyTime
  Matrix

/-! ### The augmented equivalence step -/

/-- **The augmented equivalence step** (`linear:framework-reduction`), from `struct:algebra`
(`GroupIso.Cited.ron90_quotient`) and `struct:corner-isomorphism`
(`GroupIso.struct_corner_isomorphism_alg`). -/
theorem frame_step : ∃ alg : FormInst → Option (FMat × FMat),
    ComputableInPolyTime alg FormInst.enc (encOption (encPair encFMat encFMat)) ∧
      ∀ x : FormInst, x.ValidFq → FrameSpec x (alg x) := by
  obtain ⟨quotA, hqPT, hqS⟩ := GroupIso.Cited.ron90_quotient
  obtain ⟨cornerA, hcPT, hcS⟩ := GroupIso.struct_corner_isomorphism_alg
  exact ⟨frameAlg quotA cornerA, frameAlg_polyTime hqPT hcPT,
    fun x hx => frameAlg_spec hqS hcS hx⟩

/-! ### The composite algorithm -/

variable (F : FieldPres)

/-- `c^* c = (Rᵗ L, Lᵗ R)` for `c = (L, R)` (`linear:framework-reduction`). -/
def starMulL (n : ℕ) (LR : FMat × FMat) : FPair :=
  (matMul F n (transF n LR.2) LR.1, matMul F n (transF n LR.1) LR.2)

/-- The norm equation instance for the solution `c = (L, R)` of the augmented equivalence. -/
def normInstOf (x : FormInst) (LR : FMat × FMat) : NormInst :=
  ⟨x.field, x.n, x.B, fBasisL x.field x.n x.B, starMulL x.field x.n LR, x.budget⟩

/-- The answer: `L₀ = L U₀⁻¹` and the first components of the generators of `U(F)`. -/
def mtcOut (x : FormInst) (LR : FMat × FMat) (w : FPair) (gs : List FPair) : FMat × List FMat :=
  (matMul x.field x.n LR.1 (invMat x.field x.n w.1), gs.map Prod.fst)

/-- **The matrix tuple congruence coset** (`linear:framework-reduction`, `thm:matrix-tuple-now`), from the augmented
equivalence step `frameA` and the norm equation solver `normA`. -/
def mtcAlg (frameA : FormInst → Option (FMat × FMat))
    (normA : NormInst → Option FPair × List FPair) (x : FormInst) : MatCosetOut :=
  (frameA x).elim none fun LR => (normA (normInstOf x LR)).1.elim none fun w =>
    some (mtcOut x LR w (normA (normInstOf x LR)).2)

/-! ### The mathematics of the reduction -/

section Math

variable {K : Type*} [CommRing K] {n : ℕ} {ι : Type*} {A B : ι → Matrix (Fin n) (Fin n) K}
  {L R : Matrix (Fin n) (Fin n) K}

local notation "M" => Matrix (Fin n) (Fin n) K

/-- A congruence gives a solution `x = (G⁻¹ L, Gᵗ R)` of `x^* x = c^* c` in `F^×`
(`linear:framework-reduction`). -/
theorem norm_of_congruent (hL : IsUnit L) (hR : IsUnit R)
    (hc : ∀ i, L * B i = A i * R ∧ L * (B i)ᵀ = (A i)ᵀ * R) {G : GL (Fin n) K}
    (hG : ∀ i, A i = (G : M) * B i * (G : M)ᵀ) :
    ∃ y : (E n K)ˣ, (y : E n K) ∈ FAlg B ∧ estar n K y * y = estar n K (L, R) * (L, R) := by
  set g : M := (G : M) with hg
  set gi : M := ((G⁻¹ : GL (Fin n) K) : M)
  have hggi : g * gi = 1 := GL_mul_inv G
  have hgig : gi * g = 1 := GL_inv_mul G
  have hT1 : gᵀ * giᵀ = 1 := by rw [← transpose_mul, hgig, transpose_one]
  have hT2 : giᵀ * gᵀ = 1 := by rw [← transpose_mul, hggi, transpose_one]
  have hu1 : IsUnit (gi * L) := (Units.isUnit (G⁻¹)).mul hL
  have hgT : IsUnit gᵀ := ⟨⟨gᵀ, giᵀ, hT1, hT2⟩, rfl⟩
  have hu2 : IsUnit (gᵀ * R) := IsUnit.mul hgT hR
  obtain ⟨y1, hy1⟩ := hu1
  obtain ⟨y2, hy2⟩ := hu2
  refine ⟨⟨(y1, y2), (y1⁻¹, y2⁻¹), by simp, by simp⟩, fun i => ?_, ?_⟩
  · change y1.val * B i = B i * y2.val ∧ y1.val * (B i)ᵀ = (B i)ᵀ * y2.val
    rw [hy1, hy2]
    obtain ⟨h1, h2⟩ := hc i
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, h1, hG i]
      calc gi * (g * B i * gᵀ * R) = (gi * g) * B i * (gᵀ * R) := by simp only [mul_assoc]
        _ = B i * (gᵀ * R) := by rw [hgig, one_mul]
    · rw [mul_assoc, h2, hG i]
      calc gi * ((g * B i * gᵀ)ᵀ * R) = (gi * g) * (B i)ᵀ * (gᵀ * R) := by
            simp only [transpose_mul, transpose_transpose, mul_assoc]
        _ = (B i)ᵀ * (gᵀ * R) := by rw [hgig, one_mul]
  · change estar n K (y1.val, y2.val) * (y1.val, y2.val) = _
    rw [hy1, hy2]
    simp only [estar_apply, Prod.mk_mul_mk, transpose_mul, transpose_transpose]
    refine Prod.ext ?_ ?_
    · change Rᵀ * g * (gi * L) = Rᵀ * L
      calc Rᵀ * g * (gi * L) = Rᵀ * (g * gi) * L := by simp only [mul_assoc]
        _ = Rᵀ * L := by rw [hggi, mul_one]
    · change Lᵀ * giᵀ * (gᵀ * R) = Lᵀ * R
      calc Lᵀ * giᵀ * (gᵀ * R) = Lᵀ * (giᵀ * gᵀ) * R := by simp only [mul_assoc]
        _ = Lᵀ * R := by rw [hT2, mul_one]

/-- A solution of `x^* x = c^* c` in `F^×` gives the congruence `G = L U⁻¹`
(`linear:framework-reduction`). -/
theorem congruent_of_norm (hc : ∀ i, L * B i = A i * R ∧ L * (B i)ᵀ = (A i)ᵀ * R)
    {y : (E n K)ˣ} (hy : (y : E n K) ∈ FAlg B)
    (hyh : estar n K y * y = estar n K (L, R) * (L, R)) (hR : IsUnit R) (i : ι) :
    A i = L * ((Units.map (MonoidHom.fst _ _) y⁻¹ : GL (Fin n) K) : M) * B i *
      (L * ((Units.map (MonoidHom.fst _ _) y⁻¹ : GL (Fin n) K) : M))ᵀ := by
  set U : M := (y : E n K).1
  set V : M := (y : E n K).2
  set Ui : M := ((y⁻¹ : (E n K)ˣ) : E n K).1
  set Vi : M := ((y⁻¹ : (E n K)ˣ) : E n K).2
  have hUUi : U * Ui = 1 := congrArg Prod.fst y.mul_inv
  have hUiU : Ui * U = 1 := congrArg Prod.fst y.inv_mul
  have hVVi : V * Vi = 1 := congrArg Prod.snd y.mul_inv
  have hViV : Vi * V = 1 := congrArg Prod.snd y.inv_mul
  have hval : ((Units.map (MonoidHom.fst _ _) y⁻¹ : GL (Fin n) K) : M) = Ui := rfl
  rw [hval]
  have hyh2 : Uᵀ * V = Lᵀ * R := congrArg Prod.snd hyh
  obtain ⟨h1, -⟩ := hy i
  obtain ⟨hc1, -⟩ := hc i
  -- `Ui B_i = B_i Vi`
  have hB : Ui * B i = B i * Vi := by
    calc Ui * B i = Ui * B i * (V * Vi) := by rw [hVVi, mul_one]
      _ = Ui * (B i * V) * Vi := by simp only [mul_assoc]
      _ = Ui * (U * B i) * Vi := by rw [← h1]
      _ = B i * Vi := by rw [← mul_assoc Ui, hUiU, one_mul]
  -- `Vi Uiᵀ = (Uᵀ V)⁻¹ = (Lᵀ R)⁻¹`, so `Lᵀ * ... `
  obtain ⟨r, hr⟩ := hR
  set Ri : M := (r⁻¹).val
  have hRRi : R * Ri = 1 := by rw [← hr]; exact r.mul_inv
  have hRiR : Ri * R = 1 := by rw [← hr]; exact r.inv_mul
  have hUiT : Uᵀ * Uiᵀ = 1 := by rw [← transpose_mul, hUiU, transpose_one]
  have key : Vi * Uiᵀ * Lᵀ = Ri := by
    calc Vi * Uiᵀ * Lᵀ = Vi * Uiᵀ * Lᵀ * (R * Ri) := by rw [hRRi, mul_one]
      _ = Vi * Uiᵀ * (Lᵀ * R) * Ri := by simp only [mul_assoc]
      _ = Vi * Uiᵀ * (Uᵀ * V) * Ri := by rw [hyh2]
      _ = Vi * (Uiᵀ * Uᵀ) * V * Ri := by simp only [mul_assoc]
      _ = Ri := by
        rw [← transpose_mul, hUUi, transpose_one, mul_one, hViV, one_mul]
  calc A i = A i * (R * Ri) := by rw [hRRi, mul_one]
    _ = L * B i * Ri := by rw [← mul_assoc, ← hc1]
    _ = L * B i * (Vi * Uiᵀ * Lᵀ) := by rw [key]
    _ = L * (B i * Vi) * Uiᵀ * Lᵀ := by simp only [mul_assoc]
    _ = L * (Ui * B i) * Uiᵀ * Lᵀ := by rw [hB]
    _ = L * Ui * B i * (L * Ui)ᵀ := by simp only [transpose_mul, mul_assoc]

/-- The unitary elements of `F`: `u ∈ F^×` with `u^* u = 1` are the pairs `(U, U^{-t})` with
`U B_i Uᵗ = B_i` (`linear:framework-reduction`, with `A = B`, `c = 1`). -/
theorem aut_iff_unitary (U : GL (Fin n) K) :
    (∀ i, (U : M) * B i * (U : M)ᵀ = B i) ↔
      ∃ u : (E n K)ˣ, Units.map (MonoidHom.fst _ _) u = U ∧ (u : E n K) ∈ FAlg B ∧
        estar n K u * u = 1 := by
  set g : M := (U : M) with hg
  set gi : M := ((U⁻¹ : GL (Fin n) K) : M)
  have hggi : g * gi = 1 := GL_mul_inv U
  have hgig : gi * g = 1 := GL_inv_mul U
  have hT1 : gᵀ * giᵀ = 1 := by rw [← transpose_mul, hgig, transpose_one]
  have hT2 : giᵀ * gᵀ = 1 := by rw [← transpose_mul, hggi, transpose_one]
  constructor
  · intro hU
    refine ⟨⟨(g, giᵀ), (gi, gᵀ), Prod.ext hggi hT2, Prod.ext hgig hT1⟩, Units.ext rfl,
      fun i => ⟨?_, ?_⟩, ?_⟩
    · change g * B i = B i * giᵀ
      calc g * B i = g * B i * (gᵀ * giᵀ) := by rw [hT1, mul_one]
        _ = (g * B i * gᵀ) * giᵀ := by simp only [mul_assoc]
        _ = B i * giᵀ := by rw [hU i]
    · change g * (B i)ᵀ = (B i)ᵀ * giᵀ
      have hU' : g * (B i)ᵀ * gᵀ = (B i)ᵀ := by
        have := congrArg transpose (hU i)
        simpa only [transpose_mul, transpose_transpose, mul_assoc] using this
      calc g * (B i)ᵀ = g * (B i)ᵀ * (gᵀ * giᵀ) := by rw [hT1, mul_one]
        _ = (g * (B i)ᵀ * gᵀ) * giᵀ := by simp only [mul_assoc]
        _ = (B i)ᵀ * giᵀ := by rw [hU']
    · change estar n K (g, giᵀ) * (g, giᵀ) = 1
      simp only [estar_apply, Prod.mk_mul_mk, transpose_transpose]
      exact Prod.ext hgig hT1
  · rintro ⟨u, hu1, hu, huh⟩ i
    have hgU : g = (u : E n K).1 := by rw [hg, ← hu1]; rfl
    have h2 : ((u : E n K).1)ᵀ * (u : E n K).2 = 1 := congrArg Prod.snd huh
    have h3 : (u : E n K).2 * ((u : E n K).1)ᵀ = 1 := mul_eq_one_comm.1 h2
    obtain ⟨h1, -⟩ := hu i
    rw [hgU, h1, mul_assoc, h3, mul_one]

end Math

/-! ### Correctness -/

section Spec

variable {F}

theorem wf_rd_of_foldl {β : Type*} (hF : F.Valid) (f : FElt → β → FElt)
    (hf : ∀ acc b, ∃ e, f acc b = rd F e) (l : List β) (init : FElt) (hi : ∃ e, init = rd F e) :
    (l.foldl f init).length = F.deg ∧ ∀ a ∈ l.foldl f init, a < F.p := by
  have : ∃ e, l.foldl f init = rd F e := by
    induction l generalizing init with
    | nil => exact hi
    | cons b l ih => exact ih _ (hf init b)
  obtain ⟨e, he⟩ := this
  rw [he]
  exact wf_rd' hF e

theorem wf_matMul (hF : F.Valid) (n : ℕ) (A B : FMat) :
    WellFormedMat F.p F.deg n n (matMul F n A B) := by
  refine ⟨by simp [matMul], fun row hrow => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hrow
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
  exact wf_rd_of_foldl hF _ (fun _ _ => ⟨_, rfl⟩) _ _ ⟨_, rfl⟩

theorem FAlg_decTuple_congr {K : Type*} [CommRing K] (dec : FElt → K) (n : ℕ) (Bs : List FMat)
    {m m' : ℕ} (h : m = m') : FAlg (decTuple dec n Bs m) = FAlg (decTuple dec n Bs m') := by
  subst h; rfl

variable {x : FormInst} (hx : x.field.Valid ∧ x.WF x.field.p x.field.deg)

omit hx in
theorem solSet_iff (hf : x.f = []) (L : GL (Fin x.n) x.field.K) :
    L ∈ x.SolSet x.field.dec ↔ ∀ i, decTuple x.field.dec x.n x.A x.A.length i =
      (L : Matrix (Fin x.n) (Fin x.n) x.field.K) * decTuple x.field.dec x.n x.B x.A.length i *
        (L : Matrix (Fin x.n) (Fin x.n) x.field.K)ᵀ := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun j => ?_⟩⟩
  have := j.2
  simp [hf] at this

omit hx in
theorem autSet_iff (hf : x.f = []) (U : GL (Fin x.n) x.field.K) :
    U ∈ x.AutSet x.field.dec ↔ ∀ i, (U : Matrix (Fin x.n) (Fin x.n) x.field.K) *
      decTuple x.field.dec x.n x.B x.A.length i * (U : Matrix (Fin x.n) (Fin x.n) x.field.K)ᵀ =
        decTuple x.field.dec x.n x.B x.A.length i := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun j => ?_⟩⟩
  have := j.2
  simp [hf] at this

include hx in
theorem decPair_starMulL (LR : FMat × FMat) :
    decPair x.field.dec x.n (starMulL x.field x.n LR) =
      estar x.n x.field.K (decMat x.field.dec x.n x.n LR.1, decMat x.field.dec x.n x.n LR.2) *
        (decMat x.field.dec x.n x.n LR.1, decMat x.field.dec x.n x.n LR.2) := by
  simp only [starMulL, decPair, decMat_matMul hx.1, decMat_transF, estar_apply,
    Prod.mk_mul_mk]

include hx in
theorem normInstOf_F (LR : FMat × FMat) :
    (normInstOf x LR).toSSQ.F x.field.dec =
      FAlg (decTuple x.field.dec x.n x.B x.A.length) :=
  FAlg_decTuple_congr _ _ _ hx.2.1.symm

include hx in
/-- The data of the norm equation instance are valid (in every characteristic). -/
theorem normInstOf_validOver {LR : FMat × FMat} (h : FrameSpec x (some LR)) :
    (normInstOf x LR).toSSQ.ValidOver x.field.dec x.field.p x.field.deg := by
  have hF := hx.1
  obtain ⟨hL, hR, heq⟩ := h
  have hsm := starMul_mem_FAlg heq
  refine ⟨fun M hM => ?_, fBasisL_li hF _ _, fBasisL_span hF _ _, ?_, ?_, ?_⟩
  · simp only [normInstOf, NormInst.toSSQ, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hM
    rcases hM with ((hM | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩) | hM | hM
    · exact wf_B hx hM
    · exact (fBasisL_wf hF _ _ b hb).1
    · exact (fBasisL_wf hF _ _ b hb).2
    · rw [hM]; exact wf_matMul hF _ _ _
    · rw [hM]; exact wf_matMul hF _ _ _
  · change decPair x.field.dec x.n (starMulL x.field x.n LR) ∈ (normInstOf x LR).toSSQ.F x.field.dec
    rw [normInstOf_F hx, decPair_starMulL hx]
    exact hsm.1
  · change IsUnit (decPair x.field.dec x.n (starMulL x.field x.n LR))
    rw [decPair_starMulL hx]
    refine IsUnit.mul ?_ (Prod.isUnit_iff.2 ⟨hL, hR⟩)
    simp only [estar_apply]
    exact Prod.isUnit_iff.2 ⟨(Matrix.isUnit_transpose _).2 hR, (Matrix.isUnit_transpose _).2 hL⟩
  · change estar x.n x.field.K (decPair x.field.dec x.n (starMulL x.field x.n LR)) =
      decPair x.field.dec x.n (starMulL x.field x.n LR)
    rw [decPair_starMulL hx]
    exact hsm.2

include hx in
/-- **Correctness of the composite** (`linear:framework-reduction`, `thm:matrix-tuple-now`), in every characteristic:
for a correct answer of the augmented equivalence step on `x` and correct answers of the norm
equation solver on the instances `normInstOf x LR` it produces, the output is the complete
congruence coset. -/
theorem mtcAlg_spec_of {frameA : FormInst → Option (FMat × FMat)}
    {normA : NormInst → Option FPair × List FPair}
    (hfr : FrameSpec x (frameA x))
    (hnS : ∀ LR : FMat × FMat, FrameSpec x (some LR) →
      (normInstOf x LR).Spec (normA (normInstOf x LR))) (hf : x.f = []) :
    x.SpecFq (mtcAlg frameA normA x) := by
  have hF := hx.1
  unfold mtcAlg
  rcases hout : frameA x with _ | LR
  · rw [hout] at hfr
    intro L hL
    exact hfr ⟨L, (solSet_iff hf L).1 hL⟩
  · rw [hout] at hfr
    have hv := hnS LR hfr
    obtain ⟨hL, hR, heq⟩ := hfr
    have hFB : FAlg (decTuple x.field.dec x.n x.B x.B.length) =
        FAlg (decTuple x.field.dec x.n x.B x.A.length) :=
      FAlg_decTuple_congr _ _ _ hx.2.1.symm
    have hE := decPair_starMulL hx LR
    obtain ⟨hsol, gs, hgs, hgen⟩ : (match (normA (normInstOf x LR)).1 with
        | none => ¬∃ y : (E x.n x.field.K)ˣ,
            (y : E x.n x.field.K) ∈ FAlg (decTuple x.field.dec x.n x.B x.B.length) ∧
            estar x.n x.field.K y * y = decPair x.field.dec x.n (starMulL x.field x.n LR)
        | some w => ∃ y : (E x.n x.field.K)ˣ, (y : E x.n x.field.K) = decPair x.field.dec x.n w ∧
            (y : E x.n x.field.K) ∈ FAlg (decTuple x.field.dec x.n x.B x.B.length) ∧
            estar x.n x.field.K y * y = decPair x.field.dec x.n (starMulL x.field x.n LR)) ∧
        ∃ gs : List (E x.n x.field.K)ˣ,
          List.Forall₂ (fun (l : FPair) (u : (E x.n x.field.K)ˣ) => decPair x.field.dec x.n l = u)
            (normA (normInstOf x LR)).2 gs ∧
          ∀ u : (E x.n x.field.K)ˣ, u ∈ Subgroup.closure {v | v ∈ gs} ↔
            ((u : E x.n x.field.K) ∈ FAlg (decTuple x.field.dec x.n x.B x.B.length) ∧
              estar x.n x.field.K u * u = 1) := hv
    rw [hFB, hE] at hsol
    simp only [hFB] at hgen
    simp only [Option.elim]
    rcases hw : (normA (normInstOf x LR)).1 with _ | w
    · rw [hw] at hsol
      intro L hL'
      exact hsol (norm_of_congruent hL hR heq ((solSet_iff hf L).1 hL'))
    · rw [hw] at hsol
      obtain ⟨y', hy'w, hy'F, hy'h⟩ := hsol
      obtain ⟨Lu, hLu⟩ := hL
      set φ : (E x.n x.field.K)ˣ →* GL (Fin x.n) x.field.K := Units.map (MonoidHom.fst _ _)
      refine ⟨Lu * φ y'⁻¹, ?_, ?_, gs.map φ, ?_, fun U => ?_⟩
      · rw [decMat_matMul hF, Units.val_mul, hLu]
        congr 1
        refine decMat_invMat hF _ _ ?_
        have h1 : decMat x.field.dec x.n x.n w.1 = (y' : E x.n x.field.K).1 := by
          rw [hy'w]; rfl
        rw [h1]
        exact congrArg Prod.fst y'.mul_inv
      · rw [solSet_iff hf]
        intro i
        rw [Units.val_mul, hLu]
        exact congruent_of_norm heq hy'F hy'h hR i
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine hgs.imp fun l u h => ?_
        change decMat x.field.dec x.n x.n l.1 = (u : E x.n x.field.K).1
        rw [← h]; rfl
      · rw [autSet_iff hf, aut_iff_unitary]
        have hset : {U | U ∈ gs.map φ} = φ '' {v | v ∈ gs} := by
          ext U; simp
        rw [hset, ← MonoidHom.map_closure, Subgroup.mem_map]
        constructor
        · rintro ⟨u, hu, rfl⟩
          obtain ⟨huF, huh⟩ := (hgen u).1 hu
          exact ⟨u, rfl, huF, huh⟩
        · rintro ⟨u, rfl, huF, huh⟩
          exact ⟨u, (hgen u).2 ⟨huF, huh⟩, rfl⟩

omit hx in
/-- The norm equation instance is valid over `F_q`, `q = 2^f`. -/
theorem normInstOf_valid (hx : x.ValidFq) {LR : FMat × FMat} (h : FrameSpec x (some LR)) :
    (normInstOf x LR).Valid :=
  ⟨hx.1, hx.2.1, normInstOf_validOver ⟨hx.1, hx.2.2.1⟩ h, hx.2.2.2⟩

omit hx in
/-- **Correctness of the composite** over `F_q`, `q = 2^f` (`mtcAlg_spec_of`). -/
theorem mtcAlg_spec (hx : x.ValidFq) {frameA : FormInst → Option (FMat × FMat)}
    {normA : NormInst → Option FPair × List FPair}
    (hfS : ∀ x : FormInst, x.ValidFq → FrameSpec x (frameA x))
    (hnS : ∀ x : NormInst, x.Valid → x.Spec (normA x)) (hf : x.f = []) :
    x.SpecFq (mtcAlg frameA normA x) :=
  mtcAlg_spec_of ⟨hx.1, hx.2.2.1⟩ (hfS x hx) (fun _ h => hnS _ (normInstOf_valid hx h)) hf

end Spec

/-! ### Polynomial time -/

theorem starMulL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FMat × FMat => starMulL ⟨z.1.1, z.1.2⟩ z.2.1 (z.2.2.1, z.2.2.2))
    (encPair MTC.encField (encPair encUnary (encPair encFMat encFMat))) encFPair := by
  unfold starMulL
  fun_prop

theorem NormInst.equivTuple_symm_polyTime :
    ComputableInPolyTime NormInst.equivTuple.symm NormInst.encTuple NormInst.enc :=
  ComputableInPolyTime.of_eq fun _ => by
    rw [NormInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem normInstOf_polyTime : ComputableInPolyTime (fun z : FormInst × (FMat × FMat) =>
    normInstOf z.1 z.2) (encPair FormInst.enc (encPair encFMat encFMat)) NormInst.enc := by
  have hT := FormInst.equivTuple_polyTime
  have hz1 : ComputableInPolyTime (fun z : FormInst × (FMat × FMat) => FormInst.equivTuple z.1)
      (encPair FormInst.enc (encPair encFMat encFMat)) FormInst.encTuple := hT.comp (fst _ _)
  have hp : ComputableInPolyTime (fun z : FormInst × (FMat × FMat) => z.1.field.p)
      (encPair FormInst.enc (encPair encFMat encFMat)) encUnary := (fst _ _).fst'.comp hz1
  have hpoly : ComputableInPolyTime (fun z : FormInst × (FMat × FMat) => z.1.field.poly)
      (encPair FormInst.enc (encPair encFMat encFMat)) (encList encUnary) :=
    (fst _ _).snd'.comp hz1
  have hn : ComputableInPolyTime (fun z : FormInst × (FMat × FMat) => z.1.n)
      (encPair FormInst.enc (encPair encFMat encFMat)) encUnary := (snd _ _).fst'.comp hz1
  have hB : ComputableInPolyTime (fun z : FormInst × (FMat × FMat) => z.1.B)
      (encPair FormInst.enc (encPair encFMat encFMat)) (encList encFMat) :=
    (snd _ _).snd'.snd'.fst'.comp hz1
  have hbud : ComputableInPolyTime (fun z : FormInst × (FMat × FMat) => z.1.budget)
      (encPair FormInst.enc (encPair encFMat encFMat)) encUnary :=
    (snd _ _).snd'.snd'.snd'.snd'.snd'.comp hz1
  have hLR1 : ComputableInPolyTime (fun z : FormInst × (FMat × FMat) => z.2.1)
      (encPair FormInst.enc (encPair encFMat encFMat)) encFMat := (snd _ _).fst'
  have hLR2 : ComputableInPolyTime (fun z : FormInst × (FMat × FMat) => z.2.2)
      (encPair FormInst.enc (encPair encFMat encFMat)) encFMat := (snd _ _).snd'
  have hFB := fBasisL_polyTime' hp hpoly hn hB
  have hS := starMulL_polyTime.comp (g := fun z : FormInst × (FMat × FMat) =>
    ((z.1.field.p, z.1.field.poly), z.1.n, z.2.1, z.2.2))
    ((hp.prod hpoly).prod (hn.prod (hLR1.prod hLR2)))
  have htup : ComputableInPolyTime (fun z : FormInst × (FMat × FMat) =>
      (((z.1.field.p, z.1.field.poly), z.1.n, z.1.B, fBasisL ⟨z.1.field.p, z.1.field.poly⟩ z.1.n z.1.B,
        starMulL ⟨z.1.field.p, z.1.field.poly⟩ z.1.n (z.2.1, z.2.2), z.1.budget) : NormInst.Tuple))
      (encPair FormInst.enc (encPair encFMat encFMat)) NormInst.encTuple :=
    (hp.prod hpoly).prod (hn.prod (hB.prod (hFB.prod (hS.prod hbud))))
  have e : (fun z : FormInst × (FMat × FMat) => normInstOf z.1 z.2) = fun z =>
      NormInst.equivTuple.symm (((z.1.field.p, z.1.field.poly), z.1.n, z.1.B,
        fBasisL ⟨z.1.field.p, z.1.field.poly⟩ z.1.n z.1.B,
        starMulL ⟨z.1.field.p, z.1.field.poly⟩ z.1.n (z.2.1, z.2.2), z.1.budget) : NormInst.Tuple) :=
    funext fun _ => rfl
  rw [e]
  exact NormInst.equivTuple_symm_polyTime.comp htup

theorem mtcOut_polyTime : ComputableInPolyTime
    (fun q : (FormInst × (FMat × FMat)) × FPair × List FPair => mtcOut q.1.1 q.1.2 q.2.1 q.2.2)
    (encPair (encPair FormInst.enc (encPair encFMat encFMat)) (encPair encFPair (encList encFPair)))
    (encPair encFMat (encList encFMat)) := by
  have hT := FormInst.equivTuple_polyTime
  have hz1 : ComputableInPolyTime (fun q : (FormInst × (FMat × FMat)) × FPair × List FPair =>
      FormInst.equivTuple q.1.1)
      (encPair (encPair FormInst.enc (encPair encFMat encFMat)) (encPair encFPair (encList encFPair)))
      FormInst.encTuple := hT.comp (fst _ _).fst'
  have hp := (fst _ _).fst'.comp hz1
  have hpoly := (fst _ _).snd'.comp hz1
  have hn := (snd _ _).fst'.comp hz1
  have hL : ComputableInPolyTime (fun q : (FormInst × (FMat × FMat)) × FPair × List FPair =>
      q.1.2.1)
      (encPair (encPair FormInst.enc (encPair encFMat encFMat)) (encPair encFPair (encList encFPair)))
      encFMat := (fst _ _).snd'.fst'
  have hw : ComputableInPolyTime (fun q : (FormInst × (FMat × FMat)) × FPair × List FPair =>
      q.2.1.1)
      (encPair (encPair FormInst.enc (encPair encFMat encFMat)) (encPair encFPair (encList encFPair)))
      encFMat := (snd _ _).fst'.fst'
  have hgs : ComputableInPolyTime (fun q : (FormInst × (FMat × FMat)) × FPair × List FPair =>
      q.2.2)
      (encPair (encPair FormInst.enc (encPair encFMat encFMat)) (encPair encFPair (encList encFPair)))
      (encList encFPair) := (snd _ _).snd'
  have hinv := invMat_polyTime' (p := fun q : (FormInst × (FMat × FMat)) × FPair × List FPair =>
    (FormInst.equivTuple q.1.1).1.1) (poly := fun q => (FormInst.equivTuple q.1.1).1.2) hp hpoly hn hw
  have hmul := matMul_polyTime' (p := fun q : (FormInst × (FMat × FMat)) × FPair × List FPair =>
    (FormInst.equivTuple q.1.1).1.1) (poly := fun q => (FormInst.equivTuple q.1.1).1.2) hp hpoly hn
    hL hinv
  have hmap : ComputableInPolyTime (fun q : (FormInst × (FMat × FMat)) × FPair × List FPair =>
      q.2.2.map Prod.fst)
      (encPair (encPair FormInst.enc (encPair encFMat encFMat)) (encPair encFPair (encList encFPair)))
      (encList encFMat) :=
    mapWithInput (f := fun (_ : (FormInst × (FMat × FMat)) × FPair × List FPair) (b : FPair) => b.1)
      hgs ((fst _ _).comp (snd _ _))
  exact hmul.prod hmap

/-- **The composite is polynomial-time**, for polynomial-time `frameA` and `normA`. -/
theorem mtcAlg_polyTime {frameA : FormInst → Option (FMat × FMat)}
    {normA : NormInst → Option FPair × List FPair}
    (hf : ComputableInPolyTime frameA FormInst.enc (encOption (encPair encFMat encFMat)))
    (hn : ComputableInPolyTime normA NormInst.enc SSQInst.encOut) :
    ComputableInPolyTime (mtcAlg frameA normA) FormInst.enc encMatCosetOut := by
  have hN := hn.comp normInstOf_polyTime
  have hbody : ComputableInPolyTime
      (fun q : (FormInst × (FMat × FMat)) × FPair =>
        some (mtcOut q.1.1 q.1.2 q.2 (normA (normInstOf q.1.1 q.1.2)).2))
      (encPair (encPair FormInst.enc (encPair encFMat encFMat)) encFPair) encMatCosetOut :=
    (optionSome _).comp (mtcOut_polyTime.comp (g := fun q : (FormInst × (FMat × FMat)) × FPair =>
      (q.1, q.2, (normA (normInstOf q.1.1 q.1.2)).2))
      ((fst _ _).prod ((snd _ _).prod ((snd _ _).comp (hN.comp (fst _ _))))))
  have hinner : ComputableInPolyTime
      (fun z : FormInst × (FMat × FMat) => (normA (normInstOf z.1 z.2)).1.elim none fun w =>
        some (mtcOut z.1 z.2 w (normA (normInstOf z.1 z.2)).2))
      (encPair FormInst.enc (encPair encFMat encFMat)) encMatCosetOut :=
    optionElimWithInput ((fst _ _).comp hN) (const none) hbody
  unfold mtcAlg
  exact optionElimWithInput hf (const none) hinner

end GroupIso.W6MTC
