import GroupIso.MTC.Instances
import GroupIso.MTC.Alg.ArithPolyTime
import GroupIso.MTC.Alg.W5.QuadSpec
import GroupIso.MTC.Alg.W5.QuadPolyTime
import GroupIso.MTC.Alg.W6.Glue

/-!
# Simultaneous isometry of bilinear and quadratic forms: the reduction

The proof of `cor:form-tuples-char2` has two steps.

1. Replace each quadratic form `φ` by its polar matrix `P_φ` (`φ(v + w) - φ(v) - φ(w) = vᵗ P_φ w`),
   and run the algorithm of the proof of `thm:matrix-tuple-now` on the
   augmented matrix tuples `(A, P_f)` and `(B, P_g)` (`cor:form-tuples-char2`). It returns the complete
   matrix transporter `a H`.
2. Apply `transport:fiber` to the polarization map, whose kernel on the quadratic coordinates is
   the space of diagonal forms, and solve the remaining point affine transporter along the flag of
   partial sums with `prop:affine-transporter-flag` (`cor:form-tuples-char2`).

* `polarL`: the polar matrix `M + Mᵗ` of the form `xᵗ M x` (`decQF`), in normal form.
* `augL`: the augmented instance of step 1, with no quadratic forms.
* `matrix_tuple_coset` (`linear:framework-reduction`, `thm:matrix-tuple-now`): step 1, as an existence statement of a
  polynomial-time algorithm. **Reduced**: the augmented equivalence and the reduction to the norm
  equation `x^* x = h` in `F` (§4.2) are proved (`W6MTC.frame_step`, `W6MTC.mtcAlg`,
  `MTC/Alg/W6/`); the norm equation solver with all its solutions (`W6MTC.norm_coset`, `thm:matrix-tuple-now`) is proved from `lem:semisimple-quotient` and the one-layer step `W6MTC.layer_step`
  (`thm:matrix-tuple-now`, proved).
* `form_tuples_quadratic_step` (`cor:form-tuples-char2`): step 2, **proved** from
  `prop:affine-transporter-flag`; the algorithm and its proof are in `MTC/Alg/W5/`
  (`W5MTC.quadAlg`, `W5MTC.quadAlg_spec`, `W5MTC.quadAlg_polyTime`).
* `augL_validFq`, `augL_polyTime`: the augmented instance of a valid instance is valid, and is
  computed in polynomial time.
* `augL_SolSet`, `augL_AutSet`, `augSpec_of_specFq`: the solution set and automorphism group of the
  augmented instance in matrix form (`W5MTC.SolAug`, `W5MTC.AutAug`), with
  `decMat_polarL`: `polarL` decodes to `M + Mᵗ`.
-/

namespace GroupIso.MTC.Alg

open Turing.MultiTapeTM GroupIso.FqLA ComputableInPolyTime

variable (F : FieldPres)

/-- The polar matrix `M + Mᵗ` of the quadratic form `xᵗ M x`, in normal form. -/
def polarL (n : ℕ) (Mt : FMat) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j => rd F (addE (entry Mt i j) (entry Mt j i))

/-- The augmented instance of `cor:form-tuples-char2`: the matrix tuples
`(A, P_f)` and `(B, P_g)`, with no quadratic forms. -/
def augL (x : FormInst) : FormInst :=
  ⟨x.field, x.n, x.A ++ x.f.map (polarL x.field x.n), x.B ++ x.g.map (polarL x.field x.n), [], [],
    x.budget⟩

/-- **The matrix tuple congruence coset** (`linear:framework-reduction`, `thm:matrix-tuple-now`, the algorithm of the
proof of `thm:matrix-tuple-now`, used with coset output at `cor:form-tuples-char2`). For `q = 2^f` and
matrix tuples `A, B ∈ M(n, q)^m` (an instance of `cor:form-tuples-char2` with no quadratic forms),
the complete set `{L ∈ GL(n, q) : A_i = L B_i Lᵗ}` is computable as empty or as a coset `L₀ K`
with generators of `K = {U : U B_i Uᵗ = B_i}`, in time `2^{O(fn)} poly(n, m)`.

The algorithm (`W6MTC.mtcAlg`): find `c = (L, R)` with `L B_i = A_i R`, `L B_iᵗ = A_iᵗ R` by
`struct:corner-isomorphism` in the algebra of pairs commuting with `diag(A_i, B_i)` and
`diag(A_iᵗ, B_iᵗ)`, or reject (`W6MTC.frame_step`, `linear:framework-reduction`); compute a basis of the
`*`-algebra `F` (eq. (4.2)) and `h = c^* c`; solve `x^* x = h` in `F^×` with generators of
`U(F)` (`W6MTC.norm_coset`: modulo `J = rad F` by `lem:semisimple-quotient`, then layer by layer
by `lem:lifting-to-affine-transport`, `lem:obstruction-space-structure` and
`prop:affine-transporter-flag`); return `L₀ = L U₀⁻¹` for `x₀ = (U₀, V₀)` and the first
components of the generators (`linear:framework-reduction`, `thm:matrix-tuple-now`; `W6MTC.mtcAlg_spec`).

Proved (wave 8), through `lem:semisimple-quotient`, `MTC.Leaves.starq_semisimple`,
`W7MTC.starq_fixed`, `W8MTC.form_isom` and `W8MTC.normal_gens` (generators of the isometry groups
of the normal forms of the forms on the fixed factors of the semisimple step, `lem:semisimple-quotient`), and including one radical layer (`W6MTC.layer_step`,
`thm:matrix-tuple-now`) and its invariant flag (`W7MTC.layer_flag`, `thm:matrix-tuple-now`, `lem:obstruction-space-structure`). -/
theorem matrix_tuple_coset : ∃ alg : FormInst → MatCosetOut,
    ComputableInPolyTime alg FormInst.enc encMatCosetOut ∧
      ∀ x : FormInst, x.ValidFq → x.f = [] → x.g = [] → x.SpecFq (alg x) := by
  obtain ⟨frameA, hfPT, hfS⟩ := W6MTC.frame_step
  obtain ⟨normA, hnPT, hnS⟩ := W6MTC.norm_coset
  exact ⟨W6MTC.mtcAlg frameA normA, W6MTC.mtcAlg_polyTime hfPT hnPT,
    fun x hx hf _ => W6MTC.mtcAlg_spec hx hfS hnS hf⟩

/-! ### The augmented instance -/

variable {F}

theorem wellFormedMat_polarL (hF : F.Valid) (n : ℕ) (Mt : FMat) :
    WellFormedMat F.p F.deg n n (polarL F n Mt) := by
  refine ⟨by simp [polarL], fun r hr => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  rw [rd_eq_red hF]
  exact ⟨length_red _, fun a ha => lt_of_mem_red hF ha⟩

theorem augL_validFq {x : FormInst} (hx : x.ValidFq) : (augL x).ValidFq := by
  obtain ⟨hF, hp, ⟨hAB, hfg, hwf⟩, hb⟩ := hx
  refine ⟨hF, hp, ⟨by simp [augL, hAB, hfg], rfl, fun M hM => ?_⟩, hb⟩
  simp only [augL, List.append_nil, List.mem_append, List.mem_map] at hM
  rcases hM with (hM | ⟨Mt, -, rfl⟩) | hM | ⟨Mt, -, rfl⟩
  · exact hwf M (by simp [hM])
  · exact wellFormedMat_polarL hF _ _
  · exact hwf M (by simp [hM])
  · exact wellFormedMat_polarL hF _ _

theorem polarL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × FMat => polarL ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary encFMat)) encFMat := by
  unfold polarL
  polytime

theorem augL_tuple_polyTime : ComputableInPolyTime
    (fun t : FormInst.Tuple => ((t.1, t.2.1, t.2.2.1 ++ t.2.2.2.2.1.map (polarL ⟨t.1.1, t.1.2⟩ t.2.1),
      t.2.2.2.1 ++ t.2.2.2.2.2.1.map (polarL ⟨t.1.1, t.1.2⟩ t.2.1), [], [], t.2.2.2.2.2.2) :
        FormInst.Tuple))
    FormInst.encTuple FormInst.encTuple := by
  have hpol : ComputableInPolyTime (fun z : FormInst.Tuple × FMat =>
      polarL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2) (encPair FormInst.encTuple encFMat) encFMat :=
    polarL_polyTime.comp (g := fun z : FormInst.Tuple × FMat => (z.1.1, z.1.2.1, z.2))
      ((fst _ _).fst'.prod ((fst _ _).snd'.fst'.prod (snd _ _)))
  have h := fst FormInst.encTuple encFMat
  have hf : ComputableInPolyTime (fun t : FormInst.Tuple =>
      t.2.2.2.2.1.map (polarL ⟨t.1.1, t.1.2⟩ t.2.1)) FormInst.encTuple (encList encFMat) :=
    mapWithInput (f := fun (t : FormInst.Tuple) (Mt : FMat) => polarL ⟨t.1.1, t.1.2⟩ t.2.1 Mt)
      (snd _ _).snd'.snd'.snd'.fst' hpol
  have hg : ComputableInPolyTime (fun t : FormInst.Tuple =>
      t.2.2.2.2.2.1.map (polarL ⟨t.1.1, t.1.2⟩ t.2.1)) FormInst.encTuple (encList encFMat) :=
    mapWithInput (f := fun (t : FormInst.Tuple) (Mt : FMat) => polarL ⟨t.1.1, t.1.2⟩ t.2.1 Mt)
      (snd _ _).snd'.snd'.snd'.snd'.fst' hpol
  exact (fst _ _).prod ((snd _ _).fst'.prod ((listAppend' (snd _ _).snd'.fst' hf).prod
    ((listAppend' (snd _ _).snd'.snd'.fst' hg).prod ((const []).prod ((const []).prod
      (snd _ _).snd'.snd'.snd'.snd'.snd')))))

theorem augL_polyTime : ComputableInPolyTime augL FormInst.enc FormInst.enc := by
  have hfwd : ComputableInPolyTime FormInst.equivTuple FormInst.enc FormInst.encTuple :=
    ComputableInPolyTime.of_eq fun _ => by rw [FormInst.enc, encOfEquiv_apply]
  have h := FormInst.equivTuple_symm_polyTime.comp (augL_tuple_polyTime.comp hfwd)
  convert h using 1
  funext x
  rfl


/-! ### The solution sets of the augmented instance -/

open Matrix in

theorem decMat_polarL (hF : F.Valid) (n : ℕ) (Mt : FMat) :
    decMat F.dec n n (polarL F n Mt) = decMat F.dec n n Mt + (decMat F.dec n n Mt)ᵀ := by
  ext i j
  rw [decMat, polarL, getD_getD_map_range _ _ _ _ i.2 j.2, dec_rd hF, dec_addE]
  rfl

theorem getD_augA {x : FormInst} (i : ℕ) (hi : i < x.A.length) :
    (augL x).A.getD i [] = x.A.getD i [] := by
  simp only [augL]
  rw [List.getD_append _ _ _ _ hi]

theorem getD_augB {x : FormInst} (hAB : x.A.length = x.B.length) (i : ℕ) (hi : i < x.A.length) :
    (augL x).B.getD i [] = x.B.getD i [] := by
  simp only [augL]
  rw [List.getD_append _ _ _ _ (hAB ▸ hi)]

open Matrix in
theorem decMat_augA {x : FormInst} (hF : x.field.Valid) (j : ℕ) (hj : j < x.f.length) :
    decMat x.field.dec (augL x).n (augL x).n ((augL x).A.getD (x.A.length + j) []) =
      W5MTC.dF x j + (W5MTC.dF x j)ᵀ := by
  simp only [augL]
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, decMat_polarL hF,
    ← List.getD_eq_getElem _ [] hj]

open Matrix in
theorem decMat_augB {x : FormInst} (hF : x.field.Valid) (hAB : x.A.length = x.B.length) (j : ℕ)
    (hj : j < x.g.length) :
    decMat x.field.dec (augL x).n (augL x).n ((augL x).B.getD (x.A.length + j) []) =
      W5MTC.dG x j + (W5MTC.dG x j)ᵀ := by
  simp only [augL]
  rw [hAB, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, decMat_polarL hF,
    ← List.getD_eq_getElem _ [] hj]

theorem forall_lt_add_iff {a b : ℕ} {P : ℕ → Prop} :
    (∀ i < a + b, P i) ↔ (∀ i < a, P i) ∧ ∀ j < b, P (a + j) := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), fun j hj => h (a + j) (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    by_cases hia : i < a
    · exact h1 i hia
    · obtain ⟨j, rfl⟩ : ∃ j, i = a + j := ⟨i - a, by omega⟩
      exact h2 j (by omega)

theorem augL_SolSet {x : FormInst} (hx : x.ValidFq) :
    (augL x).SolSet x.field.dec = W5MTC.SolAug x := by
  obtain ⟨hF, -, ⟨hAB, hfg, -⟩, -⟩ := hx
  ext L
  have hlen : (augL x).A.length = x.A.length + x.g.length := by simp [augL, hfg]
  simp only [FormInst.SolSet, Set.mem_ofPred_eq, W5MTC.SolAug, decTuple, Fin.forall_iff,
    show (augL x).f = [] from rfl, List.length_nil, Nat.not_lt_zero, IsEmpty.forall_iff,
    implies_true, and_true]
  show (∀ i < (augL x).A.length, _) ↔ _
  rw [hlen, forall_lt_add_iff]
  refine and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun j hj => ?_)
  · rw [getD_augA i hi, getD_augB hAB i hi]; exact Iff.rfl
  · rw [decMat_augA hF j (hfg ▸ hj), decMat_augB hF hAB j hj]; exact Iff.rfl

theorem augL_AutSet {x : FormInst} (hx : x.ValidFq) :
    (augL x).AutSet x.field.dec = W5MTC.AutAug x := by
  obtain ⟨hF, -, ⟨hAB, hfg, -⟩, -⟩ := hx
  ext U
  have hlen : (augL x).A.length = x.A.length + x.g.length := by simp [augL, hfg]
  simp only [FormInst.AutSet, Set.mem_ofPred_eq, W5MTC.AutAug, decTuple, Fin.forall_iff,
    show (augL x).f = [] from rfl, List.length_nil, Nat.not_lt_zero, IsEmpty.forall_iff,
    implies_true, and_true]
  show (∀ i < (augL x).A.length, _) ↔ _
  rw [hlen, forall_lt_add_iff]
  refine and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun j hj => ?_)
  · rw [getD_augB hAB i hi]; exact Iff.rfl
  · rw [decMat_augB hF hAB j hj]; exact Iff.rfl

/-- The specification of the augmented instance, with its solution sets in matrix form. -/
theorem augSpec_of_specFq {x : FormInst} (hx : x.ValidFq) {c : MatCosetOut}
    (hc : (augL x).SpecFq c) : W5MTC.AugSpec x c := by
  rcases c with _ | ⟨w, gs⟩
  · intro L hL
    exact hc L ((Set.ext_iff.1 (augL_SolSet hx) L).2 hL)
  · obtain ⟨L₀, h1, h2, gs', h3, h4⟩ := hc
    exact ⟨L₀, h1, (Set.ext_iff.1 (augL_SolSet hx) L₀).1 h2, gs', h3,
      fun U => (h4 U).trans (Set.ext_iff.1 (augL_AutSet hx) U)⟩

/-- **The quadratic step of `cor:form-tuples-char2`**. For `q = 2^f`, given
an instance `x` and the complete solution coset `a H` of its augmented matrix tuples (`augL x`),
the complete solution set of `x` is computable in time `2^{O(fn)} poly(n, m, r)`.

The paper applies `transport:fiber` to the polarization map, whose kernel on homogeneous quadratic
forms is the space `𝒟` of diagonal forms (`dim 𝒟 = n`): the target is `t = (f_j ∘ (a⁻¹)ᵗ - g_j)_j`
and `U ∈ H` acts on `𝒟^{⊕r}` by `β_U(v) = ((g_j + v_j) ∘ Uᵗ - g_j)_j`, with linear part `U^{(2)}`
on coefficient vectors. The partial sums of the `r` copies of `𝒟` are an invariant flag with
quotients of dimension `n`, and `prop:affine-transporter-flag` gives `Trans_{H,β}(0, t) = b K`;
the answer is `a b K`.

Proof: `W5MTC.quadAlg` builds this instance (`W5MTC.mkAT`, with `H` acting on the `q^n` numbered
vectors of `F_q^n`) and runs the algorithm of `prop_affine_transporter_flag` on it; correctness is
`W5MTC.quadAlg_spec`, polynomial time `W5MTC.quadAlg_polyTime`. -/
theorem form_tuples_quadratic_step : ∃ alg : FormInst × MatCosetOut → MatCosetOut,
    ComputableInPolyTime alg (encPair FormInst.enc encMatCosetOut) encMatCosetOut ∧
      ∀ x : FormInst, x.ValidFq → ∀ c : MatCosetOut, (augL x).SpecFq c →
        x.SpecFq (alg (x, c)) := by
  obtain ⟨atA, hatPT, hatS⟩ := prop_affine_transporter_flag
  exact ⟨W5MTC.quadAlg atA, W5MTC.quadAlg_polyTime hatPT,
    fun x hx c hc => W5MTC.quadAlg_spec hatS hx (augSpec_of_specFq hx hc)⟩

end GroupIso.MTC.Alg
