import GroupIso.ThreeTensor.Alg3.W5Cubic.H1
import GroupIso.ThreeTensor.Alg3.W7Cubic.Target
import GroupIso.ThreeTensor.Alg3.W8Cubic.Head

/-!
# The cubic targets of `cubic:detection`: the two assertions on the targets

The mathematical assertions of `cubic:detection` for the computed
targets `tgtInst y τ` of a valid head instance `y` with `D ≠ 1`:

* `cubic_targets_h1` (proved, through the Appendix C.5 inputs of `tensor:cubic-cohomology`):
  `H^1(D, C_j) = 0` (`cubic:detection`), in inflated
  form: a cocycle of `Ĥ` with values in `C_j = T_j / J(T_j)` that vanishes on the elements acting
  trivially on the natural modules is a coboundary. Proved (`GroupIso.W5Cubic.tgt_h1`,
  `Alg3/W5Cubic/H1.lean`) from the prime-field form `GroupIso.W5Cubic.fp_cubic_h1` of
  `tensor:cubic-cohomology` for the cover of the central product; its
  one-factor case `GroupIso.W5Cubic.fp_cubic_h1_one` is the field descent (`tensor:cubic-cohomology`)
  of the defining-field statement `GroupIso.Classical.tensor_cubic_one_factor`.
* `cubic_targets_detect` (proved, from cited axioms): every simple type of `M`
  outside `𝓛₂` embeds in some `C_j` (`cubic:detection`), where "outside `𝓛₂`" is witnessed by an
  element of the group algebra annihilating the degree-≤2 tensor module `W₂ = lowShape` (all tensor
  products of at most two natural or dual modules, and the trivial module) but not the simple
  subquotient. Proved from the statement `target_simple_detect` for the simple subquotients of a
  single target: the simple subquotient `W/P` of the tensor module of `y` is isomorphic to a simple
  subquotient of one component of its fixed-copies decomposition (`W7Cubic.shape_component`,
  `ThreeTensor/Alg3/W7Cubic/*.lean`); the components of degree at most two are annihilated by the
  element (`low_comp_ann`), so the component is cubic, hence a computed target
  (`W7Cubic.comp_target_equiv`).
* `target_simple_detect` (from `W8Cubic.tgt_detect`, `ThreeTensor/Alg3/W8Cubic/*.lean`): the
  highest-weight argument of `cubic:detection`. For three positions on one classical factor
  it is proved from `W10Ax.cubic_witness` (actual submodules with one composition type outside
  degree two: in one twist class `W11Ax.cubic_witness_eqTwist`, proved for `SL_n(K)`,
  `SU(σ, H)`, `Sp(J)` and `Ω(Q)` in characteristic `p > 3` and, in characteristic `2` and `3`, by root elements, with the
  restriction of one simple layer to `SU_n(3)` cited, `GroupIso.Cited.steinberg_su_mixed_restrict`,
  derived form of [SteinbergLectures, Thm 43]; with two or
  three twist classes proved from `W10Ax.square_witness` and
  `Cited.steinberg_squareLayer_simple`, `cubic:different-twists`), `tensor:insertion-support` (ii)
  and the socle argument (`cubic:socle-witness`), and the prime-field descent (`cubic:field-descent`). For positions on three distinct factors it is proved by the semisimplicity of the
  simple external tensor product (`W8Cubic.fp_detect_distinct`, `cubic:independent-factors`, partition
  `1+1+1`); two positions on one factor and the third on another (partition `2+1`) is
  `W8Cubic.fp_detect_two_one`, proved from `W10Ax.square_witness`
  (`W9Cubic.two_one_detect`, `W10Ax.cubic_witness_two_one`).
-/

namespace GroupIso.W4Cubic

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.GroupIsoSec.CohomAlg2

variable {y : HeadInst} {τ : Trip}

/-- The degree-≤2 tensor module `W₂` on the natural modules (`tensor:cubic-targets-semisimple-comparison`, `tensor:completing-equation-m`): the
trivial module, every natural or dual module, and every tensor product of two of them. -/
def lowShape (L : ℕ) : TensorShape :=
  ([] :: (catalog L).map fun s => [⟨s.1, s.2, 0⟩]) ++
    (catalog L).flatMap fun s => (catalog L).map fun s' => [⟨s.1, s.2, 0⟩, ⟨s'.1, s'.2, 0⟩]

theorem lowShape_degree (L : ℕ) : (lowShape L).degree ≤ 2 := by
  unfold TensorShape.degree
  suffices h : ∀ c ∈ lowShape L, c.length ≤ 2 by
    generalize lowShape L = Z at h
    induction Z with
    | nil => simp
    | cons a Z ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (h a (List.mem_cons_self ..)) (ih fun c hc => h c (List.mem_cons_of_mem _ hc))
  intro c hc
  simp only [lowShape, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap] at hc
  rcases hc with (rfl | ⟨s, -, rfl⟩) | ⟨s, -, s', -, rfl⟩ <;> simp

theorem lowShape_factors (L : ℕ) : ∀ c ∈ lowShape L, ∀ f ∈ c, f.idx < L := by
  intro c hc f hf
  simp only [lowShape, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap] at hc
  rcases hc with (rfl | ⟨s, hs, rfl⟩) | ⟨s, hs, s', hs', rfl⟩
  · simp at hf
  · simp only [List.mem_singleton] at hf
    subst hf; exact mem_catalog hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact mem_catalog hs
    · exact mem_catalog hs'

/-- **`H^1(D, C_j) = 0` for the computed targets** (elementary: the paper's own argument;
`cubic:detection`, from `tensor:cubic-cohomology`, applied after prime-field
descent, `tensor:cubic-cohomology`, and for the central-product image, `cubic:detection`). Let `y` be
a valid head instance with `D ≠ 1` and `τ` a triple of slots. A map `c : Ĥ → T_j` that is a
cocycle modulo `J(T_j)` for the action on the target and lies in `J(T_j)` on every element acting
trivially on all natural modules (so that it is inflated from the image `D` of `Ĥ`, a central
product of classical derived groups of the stable range) is a coboundary modulo `J(T_j)`.

Proved (`GroupIso.W5Cubic.tgt_h1`; in characteristic two through the parabolic steps of
Appendix C.5 used by `GroupIso.Classical.tensor_cubic_one_factor`): the coordinate target and its denominator are the Mathlib
cubic module of the contragredient representations and its pairing submodule; its factors are
natural or dual modules of the cover `∏ G_i` of the central product of `HeadInst.Valid.classical`
(the prime-field dual through the trace pairing); `Ĥ` and `∏ G_i` induce the same
transformations, so the cocycle is inflated from `D` and pulled back to `∏ G_i` (`cubic:detection`), where `H^1` vanishes by `GroupIso.W5Cubic.fp_cubic_h1` (prime-field
descent of `tensor:cubic-cohomology`, `app:classical-cohomology-proof`: positions on distinct
factors split off; the one-factor case `GroupIso.W5Cubic.fp_cubic_h1_one` descends from
`GroupIso.Classical.tensor_cubic_one_factor`). The
hypothesis `D ≠ 1` is not used. -/
theorem cubic_targets_h1 (hy : y.Valid) (hnt : y.NonTrivial) (hτ : TripOK y.natDims.length τ)
    {ρN : NatRep y} (hρN : y.NatRepOK ρN)
    {ρT : (i : ℕ) → (tgtInst y τ).base.H →*
      Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod y.p)}
    (hρT : (tgtInst y τ).base.RepOK (decFp y.p) ρT)
    (c : y.base.H → Fin (tgtInst y τ).base.D → ZMod y.p)
    (hc : ∀ g h, c (g * h) - (c g + (tgtInst y τ).base.L ρT g *ᵥ c h) ∈
      (tgtInst y τ).base.Psp (decFp y.p))
    (hk : ∀ g : y.base.H, (∀ k < y.natDims.length, ρN k g = 1) →
      c g ∈ (tgtInst y τ).base.Psp (decFp y.p)) :
    ∃ b, ∀ g : y.base.H, c g - ((tgtInst y τ).base.L ρT g *ᵥ b - b) ∈
      (tgtInst y τ).base.Psp (decFp y.p) := by
  -- `D ≠ 1` is not needed
  exact (fun _ => W5Cubic.tgt_h1 hy hτ hρN hρT c hc hk) hnt

theorem mem_catalog_of_lt {L k : ℕ} (b : Bool) (h : k < L) : (k, b) ∈ catalog L :=
  List.mem_flatMap.2 ⟨k, List.mem_range.2 h, by cases b <;> simp⟩

/-- **The components of degree at most two are annihilated** by every element of the group
algebra annihilating `W₂ = lowShape` (`tensor:cubic-targets-semisimple-comparison`): over `F_p` the Frobenius twists of
the factors act trivially (`W7Cubic.factorMat_zmod`), so such a component acts as a component of
`W₂`. -/
theorem low_comp_ann (hp : y.p.Prime) (ρN : NatRep y) (c : y.base.H →₀ ZMod y.p)
    (hc : (c.sum fun g a => a • shapeMat y.p y.nd (fun k => ρN k g)
      (lowShape y.natDims.length)) = 0)
    (comp : Component) (hlen : comp.length ≤ 2) (hidx : ∀ f ∈ comp, f.idx < y.natDims.length) :
    (c.sum fun g a => a • compMat y.p y.nd (fun k => ρN k g) comp) = 0 := by
  have : Fact y.p.Prime := ⟨hp⟩
  have hann := W7Cubic.comp_ann y.p y.nd (fun g k => ρN k g) c _ hc
  match comp, hlen, hidx with
  | [], _, _ => exact hann [] (by simp [lowShape])
  | [f], _, hidx =>
    have hmem : [⟨f.idx, f.dual, 0⟩] ∈ lowShape y.natDims.length := by
      refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2
        ⟨(f.idx, f.dual), mem_catalog_of_lt _ (hidx f (by simp)), rfl⟩))
    have e : ∀ g, compMat y.p y.nd (fun k => ρN k g) [f] =
        compMat y.p y.nd (fun k => ρN k g) [⟨f.idx, f.dual, 0⟩] := fun g => by
      show kron _ 1 = kron _ 1
      rw [W7Cubic.factorMat_zmod, W7Cubic.factorMat_zmod]
    simp only [e]
    exact hann _ hmem
  | [f, f'], _, hidx =>
    have hmem : [⟨f.idx, f.dual, 0⟩, ⟨f'.idx, f'.dual, 0⟩] ∈ lowShape y.natDims.length := by
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨(f.idx, f.dual),
        mem_catalog_of_lt _ (hidx f (by simp)), List.mem_map.2
          ⟨(f'.idx, f'.dual), mem_catalog_of_lt _ (hidx f' (by simp)), rfl⟩⟩)
    have e : ∀ g, compMat y.p y.nd (fun k => ρN k g) [f, f'] =
        compMat y.p y.nd (fun k => ρN k g) [⟨f.idx, f.dual, 0⟩, ⟨f'.idx, f'.dual, 0⟩] :=
      fun g => by
        show kron _ (kron _ 1) = kron _ (kron _ 1)
        rw [W7Cubic.factorMat_zmod, W7Cubic.factorMat_zmod, W7Cubic.factorMat_zmod,
          W7Cubic.factorMat_zmod]
    simp only [e]
    exact hann _ hmem

/-- **Detection inside one target** (the paper's own argument, `cubic:detection` for the
simple types occurring in one target `T_τ`; proof `cubic:detection`). Let `y` be a valid
head instance, `τ` a triple of slots and `U' ≤ U` subspaces of the target
`T_τ = X_{s₁}^* ⊗ X_{s₂}^* ⊗ X_{s₃}^*` (over `F_p`, with the action of `Ĥ` through the
representations `ρT` with the listed matrices) such that `U/U'` is a simple
`Ĥ`-module. Suppose an element `c` of the group algebra annihilates `W₂ = lowShape` (all tensor
products of at most two natural or dual modules, and the trivial module) but not `U/U'`, so that
`U/U'` has a type outside `𝓛₂` (every type of `𝓛₂` is a composition factor of `W₂`). Then there is
a nonzero `Ĥ`-map `U/U' → C_τ = T_τ/J(T_τ)`, given by a matrix `f` with `f(U') ≤ J`, equivariant on
`U` modulo `J`, and `f(U) ⊄ J`.

Proved (`W8Cubic.tgt_detect`, `ThreeTensor/Alg3/W8Cubic/*.lean`):
the target is a cubic module of natural or dual modules of the cover `∏ G_i` of the central
product of `HeadInst.Valid.classical`, with the same transformations, the same pairing submodule
and the same simple subquotients as for `Ĥ` (`cubic:detection`); `c` annihilates the trivial
component and the components with one or two factors of `W₂` (`W7Cubic.comp_ann`), hence the
corresponding modules of the cover. When the three positions lie on one factor
(`W8Cubic.fp_detect_one`), the prime-field target decomposes into the twisted components over the
defining field (`W6Cubic.triMap`); a simple `F_p`-subquotient is a constituent of a `K`-simple
subquotient of a component (`W8Cubic.sq_restrict`), which does not occur in degree at most two;
`W10Ax.cubic_witness` (the highest-weight construction of `cubic:detection`: derived form in
one twist class, proved for two or three twist classes) gives an actual submodule with one
composition type outside degree two, and the socle
argument of `cubic:socle-witness` with `tensor_insertion_support` (ii) embeds it in
`T/J(T)` (`W8Cubic.comp_detect_K`); the map stays nonzero on the constituent (`cubic:field-descent`). Positions on three distinct factors are `W8Cubic.fp_detect_distinct` (`cubic:independent-factors`, partition `1+1+1`: `J(T) = 0` and `T` is semisimple); two positions on one factor
and the third on another (partition `2+1`) are `W8Cubic.fp_detect_two_one`.
The hypothesis `D ≠ 1` is not needed. -/
theorem target_simple_detect (hy : y.Valid) {ρN : NatRep y} (hρN : y.NatRepOK ρN)
    (c : y.base.H →₀ ZMod y.p)
    (hc : (c.sum fun g a => a • shapeMat y.p y.nd (fun k => ρN k g)
      (lowShape y.natDims.length)) = 0)
    (hτ : τ ∈ triples y.natDims.length)
    {ρT : (i : ℕ) → (tgtInst y τ).base.H →*
      Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod y.p)}
    (hρT : (tgtInst y τ).base.RepOK (decFp y.p) ρT)
    (U U' : Submodule (ZMod y.p) (Fin (tgtInst y τ).base.D → ZMod y.p)) (hU'U : U' ≤ U)
    (hU : ∀ g : y.base.H, ∀ u ∈ U, (tgtInst y τ).base.L (ρT) g *ᵥ u ∈ U)
    (hU' : ∀ g : y.base.H, ∀ u ∈ U', (tgtInst y τ).base.L (ρT) g *ᵥ u ∈ U')
    (hsimple : ∀ X : Submodule (ZMod y.p) (Fin (tgtInst y τ).base.D → ZMod y.p), U' ≤ X → X ≤ U →
      (∀ g : y.base.H, ∀ x ∈ X, (tgtInst y τ).base.L (ρT) g *ᵥ x ∈ X) →
        X = U' ∨ X = U)
    (hcU : ∃ u ∈ U, (c.sum fun g a => a • ((tgtInst y τ).base.L (ρT) g *ᵥ u)) ∉ U') :
    ∃ f : Matrix (Fin (tgtInst y τ).base.D) (Fin (tgtInst y τ).base.D) (ZMod y.p),
      (∀ u ∈ U', f *ᵥ u ∈ (tgtInst y τ).base.Psp (decFp y.p)) ∧
      (∀ (g : y.base.H), ∀ u ∈ U, f *ᵥ ((tgtInst y τ).base.L (ρT) g *ᵥ u) -
        (tgtInst y τ).base.L (ρT) g *ᵥ (f *ᵥ u) ∈
          (tgtInst y τ).base.Psp (decFp y.p)) ∧
      ∃ u ∈ U, f *ᵥ u ∉ (tgtInst y τ).base.Psp (decFp y.p) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  have hann := W7Cubic.comp_ann y.p y.nd (fun g k => ρN k g) c _ hc
  exact W8Cubic.tgt_detect hy hρN c (hann [] (by simp [lowShape]))
    (fun k hk d => hann _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2
      ⟨(k, d), mem_catalog_of_lt _ hk, rfl⟩))))
    (fun k hk k' hk' d d' => hann _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨(k, d), mem_catalog_of_lt _ hk, List.mem_map.2 ⟨(k', d'), mem_catalog_of_lt _ hk', rfl⟩⟩)))
    (tripOK_of_mem hτ) hρT U U' hU'U hU hU' hsimple hcU

/-- **Every simple type outside `𝓛₂` embeds in a computed target** (elementary: the paper's own
argument; `cubic:detection`, proof of `cubic:detection`). Let `y` be a valid head instance with
`D ≠ 1`, and `W` an `Ĥ`-invariant subspace with `P ≤ W ≤ N` such that `W/P` is a simple
`Ĥ`-module (a simple summand of the semisimple head `M = N/P`, a subquotient of the degree-≤3
tensor module of `y`). Suppose `W/P` is not of a type in `𝓛₂`, as witnessed by an element `c` of
the group algebra that annihilates `W₂ = lowShape` (every simple type of `𝓛₂` is a composition
factor of `W₂`, so is annihilated by `c`) but not `W/P`. Then for some triple `τ` there is a
nonzero `Ĥ`-map `W/P → C_τ = T_τ/J(T_τ)`, given as a matrix `f : Z → T_τ` with `f(P) ≤ J`,
equivariant on `W` modulo `J`, and `f(W) ⊄ J`.

Proved from `target_simple_detect` (the same assertion for a simple subquotient of one target):
by `HeadInst.Valid.fixedCopies` the tensor module `Z` of `y` is, equivariantly, a direct sum of
components, tensor products of at most three natural or dual modules (`thm:deg3`); the
simple subquotient `W/P` is isomorphic to a simple subquotient `U/U'` of one component, still not
annihilated by `c` (`W7Cubic.shape_component`); a component of degree at most two acts as a
component of `W₂` (Frobenius twists are trivial over `F_p`), so `c` annihilates it
(`low_comp_ann`); hence the component `[f₁, f₂, f₃]` is cubic and is the target of the triple
`W7Cubic.tripOf f₁ f₂ f₃` (`W7Cubic.comp_target_equiv`); a nonzero map `U/U' → C_τ` composed with
the isomorphism `W/P ≅ U/U'` is the required map. The hypotheses `D ≠ 1`, `W ≤ N` and `W ≠ P` are
not needed. -/
theorem cubic_targets_detect (hy : y.Valid) (hnt : y.NonTrivial)
    {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p)}
    (hρ : y.base.RepOK (decFp y.p) ρ) {ρN : NatRep y} (hρN : y.NatRepOK ρN)
    (W : Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p)) (hPW : y.base.Psp (decFp y.p) ≤ W)
    (hWN : W ≤ y.base.Nsp (decFp y.p)) (hWinv : ∀ h, W.map (Matrix.toLin' (y.base.L ρ h)) ≤ W)
    (hWne : W ≠ y.base.Psp (decFp y.p))
    (hWsimple : ∀ W' : Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p),
      y.base.Psp (decFp y.p) ≤ W' → W' ≤ W → (∀ h, W'.map (Matrix.toLin' (y.base.L ρ h)) ≤ W') →
        W' = y.base.Psp (decFp y.p) ∨ W' = W)
    (c : y.base.H →₀ ZMod y.p)
    (hc : (c.sum fun g a => a • shapeMat y.p y.nd (fun k => ρN k g) (lowShape y.natDims.length)) = 0)
    (hcW : ∃ w ∈ W, (c.sum fun g a => a • (y.base.L ρ g).mulVec w) ∉ y.base.Psp (decFp y.p)) :
    ∃ τ ∈ triples y.natDims.length, ∀ ρT : (i : ℕ) → (tgtInst y τ).base.H →*
        Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod y.p),
      (tgtInst y τ).base.RepOK (decFp y.p) ρT →
      ∃ f : Matrix (Fin (tgtInst y τ).base.D) (Fin y.base.D) (ZMod y.p),
        (∀ v ∈ y.base.Psp (decFp y.p), f *ᵥ v ∈ (tgtInst y τ).base.Psp (decFp y.p)) ∧
        (∀ (g : y.base.H), ∀ w ∈ W, f *ᵥ (y.base.L ρ g *ᵥ w) -
          (tgtInst y τ).base.L ρT g *ᵥ (f *ᵥ w) ∈ (tgtInst y τ).base.Psp (decFp y.p)) ∧
        ∃ w ∈ W, f *ᵥ w ∉ (tgtInst y τ).base.Psp (decFp y.p) := by
  -- `D ≠ 1`, `W ≤ N` and `W ≠ P` are not needed
  have _unused := And.intro hnt (And.intro hWN hWne)
  have hp : y.p.Prime := hy.base.1
  have : Fact y.p.Prime := ⟨hp⟩
  obtain ⟨natShape, hdeg, hidx, hfix⟩ := hy.fixedCopies
  obtain ⟨Φ, hΦ⟩ := hfix ρ hρ ρN hρN
  let M : y.base.H → (k : ℕ) → Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p) :=
    fun g k => ρN k g
  -- the action on `Z`
  let A : y.base.H → (Fin y.base.D → ZMod y.p) →ₗ[ZMod y.p] (Fin y.base.D → ZMod y.p) :=
    fun g => Matrix.toLin' (y.base.L ρ g)
  have hPinv : W7Cubic.Inv A (y.base.Psp (decFp y.p)) := fun g x hx =>
    (hy.base.2.2.invariant ρ hρ g).2 ⟨x, hx, rfl⟩
  have hs : W7Cubic.SQ A W (y.base.Psp (decFp y.p)) := by
    refine ⟨hPW, fun g x hx => hWinv g ⟨x, hx, rfl⟩, hPinv, fun X h1 h2 h3 => ?_⟩
    refine hWsimple X h1 h2 fun h => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h3 h x hx
  have hcW' : ∃ w ∈ W, W7Cubic.gact A c w ∉ y.base.Psp (decFp y.p) := by
    obtain ⟨w, hw, hcw⟩ := hcW
    exact ⟨w, hw, hcw⟩
  -- transport to the tensor module over the natural modules
  have hΦ' : ∀ g x, Φ (A g x) = W7Cubic.shapeAct y.p y.nd M natShape g (Φ x) := by
    intro g x
    simp only [A, Matrix.toLin'_apply]
    exact hΦ g x
  have hiso1 := W7Cubic.sqIso_of_equiv Φ hΦ' W (y.base.Psp (decFp y.p))
  have hs1 := hs.of_sqIso hiso1 (Submodule.map_mono hPW)
    (W7Cubic.inv_map_equiv Φ hΦ' hs.invN) (W7Cubic.inv_map_equiv Φ hΦ' hs.invP)
  have hc1 := W7Cubic.gact_sqIso hs.invN hiso1 c hcW'
  -- a component
  obtain ⟨comp, hcomp, U, U', hU, hiso2, hcU⟩ :=
    W7Cubic.shape_component y.p y.nd M c natShape _ _ hs1 hc1
  have hlen3 : comp.length ≤ 3 := (TensorShape.length_le_degree hcomp).trans hdeg
  have hlen : ¬ comp.length ≤ 2 := by
    intro hle
    have hann := low_comp_ann hp ρN c hc comp hle (hidx comp hcomp)
    obtain ⟨u, -, hu⟩ := hcU
    apply hu
    rw [W7Cubic.gact_toLin']
    have e : (c.sum fun g a => a • compMat y.p y.nd (M g) comp) = 0 := hann
    rw [e, Matrix.zero_mulVec]
    exact U'.zero_mem
  rcases comp with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, _ | ⟨f₄, rest⟩⟩⟩⟩
  · exact absurd (by simp) hlen
  · exact absurd (by simp) hlen
  · exact absurd (by simp) hlen
  swap
  · exact absurd hlen3 (by simp)
  have hτ : W7Cubic.tripOf f₁ f₂ f₃ ∈ triples y.natDims.length :=
    W7Cubic.tripOf_mem (hidx _ hcomp f₁ (by simp)) (hidx _ hcomp f₂ (by simp))
      (hidx _ hcomp f₃ (by simp))
  refine ⟨W7Cubic.tripOf f₁ f₂ f₃, hτ, fun ρT hρT => ?_⟩
  have hρe : ρT = tgtRep y (W7Cubic.tripOf f₁ f₂ f₃) ρN :=
    tgt_rep_eq (W7Cubic.tripOf f₁ f₂ f₃) hy hρN (tripOK_of_mem hτ) hρT
  -- the component is the target
  obtain ⟨Ψ, hΨ⟩ := W7Cubic.comp_target_equiv hp ρN f₁ f₂ f₃
  let CT : y.base.H → (Fin (tgtInst y (W7Cubic.tripOf f₁ f₂ f₃)).base.D → ZMod y.p) →ₗ[ZMod y.p]
      (Fin (tgtInst y (W7Cubic.tripOf f₁ f₂ f₃)).base.D → ZMod y.p) :=
    fun g => Matrix.toLin' ((tgtInst y (W7Cubic.tripOf f₁ f₂ f₃)).base.L ρT g)
  have hΨ' : ∀ g x, Ψ (W7Cubic.compAct y.p y.nd M [f₁, f₂, f₃] g x) = CT g (Ψ x) := by
    intro g x
    simp only [CT, Matrix.toLin'_apply]
    rw [hρe]
    exact hΨ g x
  have hiso3 := W7Cubic.sqIso_of_equiv Ψ hΨ' U U'
  have hs3 := hU.of_sqIso hiso3 (Submodule.map_mono hU.le)
    (W7Cubic.inv_map_equiv Ψ hΨ' hU.invN) (W7Cubic.inv_map_equiv Ψ hΨ' hU.invP)
  have hc3 := W7Cubic.gact_sqIso hU.invN hiso3 c hcU
  have hiso := W7Cubic.sqIso_trans hs1.le hiso1 (W7Cubic.sqIso_trans hU.le hiso2 hiso3)
  -- detection inside the target
  obtain ⟨f₀, hf₀P, hf₀e, hf₀ne⟩ := target_simple_detect hy hρN c hc hτ hρT
    (U.map Ψ.toLinearMap) (U'.map Ψ.toLinearMap) hs3.le
    (fun g u hu => hs3.invN g u hu) (fun g u hu => hs3.invP g u hu)
    (fun X h1 h2 h3 => hs3.simple X h1 h2 fun g x hx => h3 g x hx) hc3
  -- compose
  obtain ⟨θ, hθN, hθP, hθs, hθe⟩ := hiso
  have hF : ∀ v, LinearMap.toMatrix' (Matrix.toLin' f₀ ∘ₗ θ) *ᵥ v = f₀ *ᵥ θ v := by
    intro v
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, Matrix.toLin'_apply]
  refine ⟨LinearMap.toMatrix' (Matrix.toLin' f₀ ∘ₗ θ), fun v hv => ?_, fun g w hw => ?_, ?_⟩
  · rw [hF]
    exact hf₀P _ ((hθP v (hPW hv)).2 hv)
  · rw [hF, hF]
    have h1 : θ (y.base.L ρ g *ᵥ w) - (tgtInst y (W7Cubic.tripOf f₁ f₂ f₃)).base.L ρT g *ᵥ θ w ∈
        U'.map Ψ.toLinearMap := hθe g w hw
    have e : f₀ *ᵥ θ (y.base.L ρ g *ᵥ w) -
        (tgtInst y (W7Cubic.tripOf f₁ f₂ f₃)).base.L ρT g *ᵥ (f₀ *ᵥ θ w) =
        f₀ *ᵥ (θ (y.base.L ρ g *ᵥ w) - (tgtInst y (W7Cubic.tripOf f₁ f₂ f₃)).base.L ρT g *ᵥ θ w) +
          (f₀ *ᵥ ((tgtInst y (W7Cubic.tripOf f₁ f₂ f₃)).base.L ρT g *ᵥ θ w) -
            (tgtInst y (W7Cubic.tripOf f₁ f₂ f₃)).base.L ρT g *ᵥ (f₀ *ᵥ θ w)) := by
      rw [Matrix.mulVec_sub]; abel
    rw [e]
    exact Submodule.add_mem _ (hf₀P _ h1) (hf₀e g _ (hθN w hw))
  · obtain ⟨u, hu, hfu⟩ := hf₀ne
    obtain ⟨w, hw, hwu⟩ := hθs u hu
    refine ⟨w, hw, fun hw' => hfu ?_⟩
    rw [hF] at hw'
    have e : f₀ *ᵥ u = f₀ *ᵥ θ w - f₀ *ᵥ (θ w - u) := by rw [Matrix.mulVec_sub]; abel
    rw [e]
    exact Submodule.sub_mem _ hw' (hf₀P _ hwu)

end GroupIso.W4Cubic
