import GroupIso.Classical.Alg.Cogen.W11.SemiPoly
import GroupIso.Classical.Alg.Cogen.W13.BlkRest
import GroupIso.Classical.Alg.Cogen.W13.BlkPoly
import GroupIso.Classical.Alg.Cogen.W13.BlkStep

/-!
# The characteristic-two target model: shapes with a same-factor component

`twoEnvCover_alg_same` (`family:representation-reduction`), namespace `GroupIso.W11Cogen`: the sub-step of
`W9Cogen.twoEnvCover_alg_sq` for a degree-two shape with a component `V_a^{(∗)} ⊗ V_a^{(∗)}` of two
factors of one index (a same-factor square or adjoint, possibly with Frobenius twists). It is
proved (wave 13, `Classical/Alg/Cogen/W13/`) by splitting the shape into the single-factor
components (`W13Cogen.blkB`) and the rest (the trivial line and the products of distinct factors):
the rest is semisimple and uses the products of distinct factors with their identity maps (`family:representation-reduction`), the two parts are separated by the augmentation ideal (`family:binary-images`), and
the maps glue because both kill the fixed vectors (`family:representation-reduction`,
`W13Cogen.twoEnvCover_of_block`). It rests on `W13Cogen.blockEnvCover_alg`, the single-factor
components, which is proved (wave 14, `Classical/Alg/Cogen/W14/`) from the remaining algorithmic
sub-step `W14Cogen.factorEnvCover_alg`, the components of one factor. The semisimple shapes, without such a
component, are proved (`SemiMain.lean`: products of modules of distinct factors with their identity
maps, degree-one modules mapped to zero).

* `degree_le_of`, `exists_length_two`, `two_le_t_of_semi`, `exists_same_of_not_semi`: the
  case distinction on the shape.
-/

namespace GroupIso.W11Cogen

open GroupIso.Classical GroupIso.W9Cogen Turing.MultiTapeTM

/-- **The characteristic-two target model for a shape with a same-factor component** (`family:representation-reduction`): `W9Cogen.twoEnvCover_alg_sq` for inputs whose shape has a component with two factors
of the same index. For `p = 2`, given the field data of the factors (`W4Cogen.FieldDataOK`),
compute an answer `E₀` that is a characteristic-two target model in explicit coordinates with
vanishing first cohomology (`W8Cogen.TwoTargetFacts`), together with finitely many maps
`π_k : D(A_ρ) → E₀` from the dual of the enveloping algebra of `M`, compatible with `D`, whose
common kernel lies in the span of the images of the trivial line, the natural modules of the
factors and their duals (`EnvCover`).

Proof (the paper's construction, `family:combined-characteristic-two-action`, `family:representation-reduction`): split the shape into the
single-factor components (`W13Cogen.blkB`: nonempty, all factors of one index), which include the
given same-factor component, and the rest, the trivial line and the products `V_a ⊗ V_b` of
distinct factors. The answer is the direct sum (`sumOut`, `family:representation-reduction`) of the answer of
the algorithmic sub-step `W13Cogen.blockEnvCover_alg` for the single-factor components (the explicit
models of `family:binary-images`) and of the products of distinct factors in explicit coordinates
(`shapeOut (crossInst I)`, `family:representation-reduction`). The maps from `D(A_ρ)` glue
(`W12Cogen.envCover0_glue`) since the two parts are separated by the augmentation ideal
(`W13Cogen.matSep_blocks`, `family:binary-images`) and both families of maps kill the fixed vectors
(`family:representation-reduction`; for the products of distinct factors, which have no nonzero fixed vector,
`W13Cogen.envCover0_rest`): `W13Cogen.twoEnvCover_of_block`. -/
theorem twoEnvCover_alg_same :
    ∃ tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 →
            (∃ c ∈ I.shape, c.length = 2 ∧ crossB c = false) →
            W8Cogen.TwoTargetFacts I (tgt (I, fd)) ∧ EnvCover I (tgt (I, fd)) := by
  obtain ⟨tgt, ht, hS⟩ := W13Cogen.blockEnvCover_alg
  refine ⟨W13Cogen.blkAlg tgt, W13Cogen.blkAlg_polyTime ht, fun I fd hI => ?_⟩
  have := Fact.mk hI.prime
  rintro hfd hp ⟨c, hc, hlen, hcross⟩
  have hIb := W13Cogen.subInst_valid hI (I.shape.filter W13Cogen.blkB)
    fun c hc => List.mem_of_mem_filter hc
  have hblk : ∀ c ∈ (W13Cogen.blkInst I).shape, W13Cogen.blkB c = true :=
    fun c hc => List.of_mem_filter hc
  have hc₂ : c ∈ (W13Cogen.blkInst I).shape := List.mem_filter.2 ⟨hc,
    (W13Cogen.blkB_iff c).2 ⟨fun h => by simp [h] at hlen, hcross⟩⟩
  obtain ⟨h₁, h₁'⟩ := hS (W13Cogen.blkInst I) fd hIb hfd hp hblk ⟨c, hc₂, hlen⟩
  exact W13Cogen.twoEnvCover_of_block hI hp _ h₁ h₁'

/-! ### The case distinction -/

theorem degree_le_of {Z : TensorShape} {n : ℕ} (h : ∀ c ∈ Z, c.length ≤ n) : Z.degree ≤ n := by
  unfold TensorShape.degree
  have : ∀ l : List ℕ, (∀ a ∈ l, a ≤ n) → l.foldr max 0 ≤ n := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons]
      exact max_le (hl a (by simp)) (ih fun b hb => hl b (by simp [hb]))
  refine this _ fun a ha => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
  exact h c hc

/-- A valid shape of degree two has a component with two factors. -/
theorem exists_length_two (I : ReprRedInst) (hdeg : I.shape.degree = 2) :
    ∃ c ∈ I.shape, c.length = 2 := by
  by_contra h
  push Not at h
  have : I.shape.degree ≤ 1 := degree_le_of fun c hc => by
    have := TensorShape.length_le_degree hc
    have := h c hc
    omega
  omega

/-- A semisimple shape of degree two has at least two factors. -/
theorem two_le_t_of_semi (I : ReprRedInst) (hI : I.Valid) (hdeg : I.shape.degree = 2)
    (hZ : SemiShape I.shape) : 2 ≤ I.t := by
  obtain ⟨c, hc, hlen⟩ := exists_length_two I hdeg
  have hcross : crossB c = true := (hZ c hc).resolve_left (by omega)
  obtain ⟨f₁, f₂, rfl, hne⟩ := (crossB_iff c).1 hcross
  have h₁ := hI.factors _ hc f₁ (by simp)
  have h₂ := hI.factors _ hc f₂ (by simp)
  omega

/-- A valid shape that is not semisimple has a component with two factors of one index. -/
theorem exists_same_of_not_semi (I : ReprRedInst) (hI : I.Valid) (hs : semiB I = false) :
    ∃ c ∈ I.shape, c.length = 2 ∧ crossB c = false := by
  have h : ¬ SemiShape I.shape := by
    rw [← semiB_iff, hs]
    exact Bool.false_ne_true
  simp only [SemiShape, not_forall, not_or] at h
  obtain ⟨c, hc, hlen, hcross⟩ := h
  have := TensorShape.length_le_degree hc
  have := hI.degree
  exact ⟨c, hc, by omega, by simpa using hcross⟩

end GroupIso.W11Cogen
