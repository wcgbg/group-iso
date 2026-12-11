import GroupIso.MTC.Instances
import GroupIso.MTC.Alg.FormReduce

/-!
# Matrix tuple congruence and quadratic form isometry in characteristic 2

`thm:matrix-tuple-congruence`, `thm:matrix-tuple-now`, `cor:q-form-tuples-char2-basic`
(`cor:q-form-tuples-char2-basic`) and `cor:form-tuples-char2`.

* `cor_form_tuples_char2` (**`cor:form-tuples-char2`**): the complete set of simultaneous
  isometries of matrix tuples and quadratic form tuples over `F_{2^f}`, as a coset, in time
  `2^{O(fn)} poly(n, m, r)`. The proof in `MTC/Alg/FormReduce.lean` combines
  `Alg.matrix_tuple_coset` on the augmented tuples with polar matrices (`thm:matrix-tuple-now`)
  and `Alg.form_tuples_quadratic_step` for the remaining quadratic equations (`cor:form-tuples-char2`).
* `thm_matrix_tuple_now` (**`thm:matrix-tuple-now`**) and `cor_q_form_tuples_char2_basic`
  (**`cor:q-form-tuples-char2-basic`**) are the decision versions for `r = 0` and `m = 0`. They
  are proved from `cor:form-tuples-char2`, as the paper notes (`linear:represented-algebra-outputs`): the decision
  algorithm tests whether the coset is nonempty.
* `thm_matrix_tuple_congruence` (**`thm:matrix-tuple-congruence`**) is the case `f = 1`, proved
  from the previous two by transporting along `F_2[X]/(X) ≅ F_2`.

The first step of that algorithm finds `L, R` with `L B_i = A_i R` and `L B_iᵗ = A_iᵗ R`
(`linear:framework-reduction`). It applies `struct:corner-isomorphism` (`GroupIso.struct_corner_isomorphism`,
`Prelim/Corner.lean`) to the algebra of pairs `(U, V)` with `U C = C V` for `C = diag(A, B)`, and to the
projection onto the `A` coordinates; no external result is cited there.

Internal steps: the proof of `thm:matrix-tuple-now` combines this step with
`lem:semisimple-quotient`, `lem:lifting-to-affine-transport`, `lem:obstruction-space-structure`
and `prop:affine-transporter-flag`, and with the reduction of §4.2 (`Basic.lean`). The single
transporter `Trans_{H_i}(0, δ(x_i))` on `W_i` per layer, with `H_{i+1}` as its source stabilizer,
and its lift from `Q_i` through the translations by `R_i = 1 + J^i` (`thm:matrix-tuple-now`) are
part of that algorithm.
-/

namespace GroupIso.MTC

open Turing.MultiTapeTM Matrix

/-- **`cor:form-tuples-char2`**. Let `q = 2^f`, `A, B ∈ M(n, q)^m`, and let
`f, g` be `r`-tuples of quadratic forms over `F_q`. There is a deterministic
`2^{O(fn)} poly(n, m, r)`-time algorithm computing the complete set
`{L ∈ GL(n, q) : A_i = L B_i Lᵗ, f_j = g_j ∘ Lᵗ}`, as empty or as a coset `L₀ K` given by one
solution `L₀` and generators of
`K = {U ∈ GL(n, q) : U B_i Uᵗ = B_i, g_j ∘ Uᵗ = g_j}`. -/
theorem cor_form_tuples_char2 : ∃ alg : FormInst → MatCosetOut,
    ComputableInPolyTime alg FormInst.enc encMatCosetOut ∧
      ∀ x : FormInst, x.ValidFq → x.SpecFq (alg x) := by
  obtain ⟨algA, hA, sA⟩ := Alg.matrix_tuple_coset
  obtain ⟨algB, hB, sB⟩ := Alg.form_tuples_quadratic_step
  refine ⟨fun x => algB (x, algA (Alg.augL x)),
    hB.comp (g := fun x => (x, algA (Alg.augL x)))
      (ComputableInPolyTime.id'.prod (hA.comp Alg.augL_polyTime)), fun x hx => ?_⟩
  exact sB x hx _ (sA _ (Alg.augL_validFq hx) rfl rfl)

section Reductions

variable {K : Type*} [CommRing K]

/-- The transpose of an invertible matrix. -/
def GLtr {n : ℕ} (L : GL (Fin n) K) : GL (Fin n) K :=
  ⟨(L : Matrix (Fin n) (Fin n) K)ᵀ, ((L⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ,
    by rw [← transpose_mul, GL_inv_mul, transpose_one],
    by rw [← transpose_mul, GL_mul_inv, transpose_one]⟩

@[simp] theorem coe_GLtr {n : ℕ} (L : GL (Fin n) K) :
    (GLtr L : Matrix (Fin n) (Fin n) K) = (L : Matrix (Fin n) (Fin n) K)ᵀ := rfl

theorem MTCInst.toForm_validFq {x : MTCInst} (hx : x.ValidFq) : x.toForm.ValidFq := by
  obtain ⟨hF, hp, ⟨hl, hwf⟩, hb⟩ := hx
  refine ⟨hF, hp, ⟨hl, rfl, fun M hM => hwf M ?_⟩, hb⟩
  simpa [MTCInst.toForm] using hM

theorem QFInst.toForm_validFq {x : QFInst} (hx : x.ValidFq) : x.toForm.ValidFq := by
  obtain ⟨hF, hp, ⟨hl, hwf⟩, hb⟩ := hx
  refine ⟨hF, hp, ⟨rfl, hl, fun M hM => hwf M ?_⟩, hb⟩
  simpa [QFInst.toForm] using hM

theorem MTCInst.exists_solSet_iff (x : MTCInst) (dec : FElt → K) :
    (∃ L, L ∈ x.toForm.SolSet dec) ↔ x.Congruent dec := by
  constructor
  · rintro ⟨L, hL, -⟩
    exact ⟨L, hL⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, hL, fun j => j.elim0⟩

theorem QFInst.exists_solSet_iff (x : QFInst) (dec : FElt → K) :
    (∃ L, L ∈ x.toForm.SolSet dec) ↔ x.Isometric dec := by
  constructor
  · rintro ⟨L, -, hL⟩
    exact ⟨GLtr L, fun j => hL j⟩
  · rintro ⟨A, hA⟩
    refine ⟨GLtr A, fun i => i.elim0, fun j => ?_⟩
    have e : ((GLtr A : GL (Fin x.n) K) : Matrix (Fin x.n) (Fin x.n) K)ᵀ = A := by
      rw [coe_GLtr, transpose_transpose]
    exact (hA j).trans (congrArg _ e.symm)

end Reductions

/-- **`thm:matrix-tuple-now`**. For `q = 2^f` and `A, B ∈ M(n, q)^m`, there is a
`2^{O(fn)} poly(n, m)`-time algorithm deciding whether `A` and `B` are congruent. -/
theorem thm_matrix_tuple_now : ∃ alg : MTCInst → Bool,
    ComputableInPolyTime alg MTCInst.enc encBool ∧
      ∀ x, x.ValidFq → (alg x = true ↔ x.Congruent x.field.dec) := by
  obtain ⟨alg, halg, hspec⟩ := cor_form_tuples_char2
  refine ⟨fun x => (alg x.toForm).isSome,
    ((ComputableInDegree.isSome _).computableInPolyTime.comp (halg.comp MTCInst.toForm_polyTime)),
    fun x hx => ?_⟩
  rw [(hspec _ (MTCInst.toForm_validFq hx)).isSome_iff]
  exact x.exists_solSet_iff _

/-- **`cor:q-form-tuples-char2-basic`**. For `q = 2^f` and two `m`-tuples of
quadratic forms in `F_q[x_1, …, x_n]`, there is a `2^{O(fn)} poly(n, m)`-time algorithm
deciding whether the tuples are isometric. -/
theorem cor_q_form_tuples_char2_basic : ∃ alg : QFInst → Bool,
    ComputableInPolyTime alg QFInst.enc encBool ∧
      ∀ x, x.ValidFq → (alg x = true ↔ x.Isometric x.field.dec) := by
  obtain ⟨alg, halg, hspec⟩ := cor_form_tuples_char2
  refine ⟨fun x => (alg x.toForm).isSome,
    ((ComputableInDegree.isSome _).computableInPolyTime.comp (halg.comp QFInst.toForm_polyTime)),
    fun x hx => ?_⟩
  rw [(hspec _ (QFInst.toForm_validFq hx)).isSome_iff]
  exact x.exists_solSet_iff _

section F2

variable {K K' : Type*} [CommRing K] [CommRing K']

theorem MTCInst.Congruent.map {x : MTCInst} {dec : FElt → K} {dec' : FElt → K'} (φ : K →+* K')
    (hφ : ∀ e, φ (dec e) = dec' e) (h : x.Congruent dec) : x.Congruent dec' := by
  have := MatTupleCongruent.map φ h
  unfold MTCInst.Congruent decTuple at *
  simpa only [decMat_map φ hφ] using this

theorem QFInst.Isometric.map {x : QFInst} {dec : FElt → K} {dec' : FElt → K'} (φ : K →+* K')
    (hφ : ∀ e, φ (dec e) = dec' e) (h : x.Isometric dec) : x.Isometric dec' := by
  have := QFTupleIsometric.map φ h
  unfold QFInst.Isometric decQFTuple at *
  simpa only [decQF_map _ φ hφ] using this

theorem MTCInst.validFq_of_validF2 {x : MTCInst} (hx : x.ValidF2) : x.ValidFq := by
  obtain ⟨hf, hwf, hb⟩ := hx
  rcases x with ⟨field, n, A, B, budget⟩
  simp only at hf hwf hb
  subst hf
  exact ⟨primePres_valid Nat.prime_two, rfl, hwf, show 2 ^ ((2 - 1) * n) ≤ budget by simpa using hb⟩

theorem QFInst.validFq_of_validF2 {x : QFInst} (hx : x.ValidF2) : x.ValidFq := by
  obtain ⟨hf, hwf, hb⟩ := hx
  rcases x with ⟨field, n, f, g, budget⟩
  simp only at hf hwf hb
  subst hf
  exact ⟨primePres_valid Nat.prime_two, rfl, hwf, show 2 ^ ((2 - 1) * n) ≤ budget by simpa using hb⟩

theorem MTCInst.congruent_iff_of_validF2 {x : MTCInst} (hx : x.ValidF2) :
    x.Congruent x.field.dec ↔ x.Congruent (decFp 2) := by
  rcases x with ⟨field, n, A, B, budget⟩
  obtain ⟨hf, -, -⟩ := hx
  simp only at hf
  subst hf
  exact ⟨fun h => h.map (toFp 2) (toFp_dec 2),
    fun h => h.map (AdjoinRoot.of _) fun e => (primePres_dec 2 e).symm⟩

theorem QFInst.isometric_iff_of_validF2 {x : QFInst} (hx : x.ValidF2) :
    x.Isometric x.field.dec ↔ x.Isometric (decFp 2) := by
  rcases x with ⟨field, n, f, g, budget⟩
  obtain ⟨hf, -, -⟩ := hx
  simp only at hf
  subst hf
  exact ⟨fun h => h.map (toFp 2) (toFp_dec 2),
    fun h => h.map (AdjoinRoot.of _) fun e => (primePres_dec 2 e).symm⟩

end F2

/-- **`thm:matrix-tuple-congruence`**. Matrix tuple congruence for inputs in
`M(n, 2)^m`, and quadratic form tuple isometry for `m`-tuples of `n`-variate quadratic forms over
`F_2`, can both be solved in time `2^{O(n)} poly(n, m)`. -/
theorem thm_matrix_tuple_congruence :
    (∃ alg : MTCInst → Bool, ComputableInPolyTime alg MTCInst.enc encBool ∧
      ∀ x, x.ValidF2 → (alg x = true ↔ x.Congruent (decFp 2))) ∧
    (∃ alg : QFInst → Bool, ComputableInPolyTime alg QFInst.enc encBool ∧
      ∀ x, x.ValidF2 → (alg x = true ↔ x.Isometric (decFp 2))) := by
  obtain ⟨alg₁, h₁, s₁⟩ := thm_matrix_tuple_now
  obtain ⟨alg₂, h₂, s₂⟩ := cor_q_form_tuples_char2_basic
  refine ⟨⟨alg₁, h₁, fun x hx => ?_⟩, ⟨alg₂, h₂, fun x hx => ?_⟩⟩
  · rw [s₁ x (MTCInst.validFq_of_validF2 hx), MTCInst.congruent_iff_of_validF2 hx]
  · rw [s₂ x (QFInst.validFq_of_validF2 hx), QFInst.isometric_iff_of_validF2 hx]

end GroupIso.MTC
