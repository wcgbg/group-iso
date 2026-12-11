import GroupIso.Classical.Alg.Cogen.W19.Types
import GroupIso.Classical.Alg.Cogen.W12.SepBlock
import GroupIso.Classical.Alg.Cogen.W16.TypeCore
import GroupIso.Classical.Alg.Cogen.W17.FixOut
import GroupIso.Classical.Alg.Cogen.W18.DegOne
import GroupIso.Classical.Alg.Cogen.W20.Sep
import GroupIso.Classical.Alg.Cogen.W20.SqBlock
import GroupIso.Classical.Alg.Cogen.W20.AdjBlock

/-!
# The characteristic-two target model for one factor: the sub-steps by type

The two sub-steps of `W16Cogen.factorEnvCover_typed` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace `GroupIso.W17Cogen`, after the split by the classical type of the factor
(the table of `family:binary-target-models`):

* `envCover0_fqOut_linear`: for a special linear factor, the dual `D(A_ρ)` of the enveloping
  algebra maps to the degree-two part modulo its fixed vectors (`fqOut`, whose target facts are
  proved in `FixSpec.lean`) with a common kernel of natural, dual and trivial modules. Proved
  (wave 18) from `envCoverK_fqOut_linear`, the same for the components of degree two with maps
  that kill every type image, by removing the degree-one components
  (`W18Cogen.envCover0_of_deg2`, `Classical/Alg/Cogen/W18/DegOne.lean`);
* `envCoverK_fqOut_linear`: the same for the components of degree two. Proved (wave 20) by
  splitting the block into its square, dual-square and adjoint components, which are separated by
  central idempotents of `A_ρ` (the two-sided Chinese remainder argument over the defining field and
  its trace descent to `F_2`, `W20CogenSL.sq_idem`, `Classical/Alg/Cogen/W20/`), gluing
  (`W20CogenSL.envCovM_glue`), from `envCoverK_fqOut_square` (a block of squares of the natural
  module, or of its dual; proved in wave 20, `W20CogenSL.square_block`) and
  `envCoverK_fqOut_adjoint` (a block of adjoint products; proved in wave 20,
  `W20CogenSL.adjoint_block`);
* `factorEnvCover_type`: the whole computation for the other three types (unitary, symplectic,
  orthogonal). Proved (wave 19) by a split on the type (`Classical/Alg/Cogen/W19/`, namespace
  `GroupIso.W19CogenTy`): for a special unitary factor the answer is again `fqOut`
  (`W19CogenTy.factorEnvCover_unitary`, with the target facts proved from `family:binary-acyclic`
  for `SU_n` and the maps of `W19CogenTy.envCoverK_fqOut_unitary`). The symplectic and
  orthogonal cases are assembled by `W19CogenTy.factorEnvCover_spOmega`.
-/

namespace GroupIso.W17Cogen

open GroupIso.Classical GroupIso.W9Cogen GroupIso.Deg2 GroupIso.W16Cogen Turing.MultiTapeTM

/-- **The square block of a special linear factor** (`family:combined-characteristic-two-action`, `family:representation-reduction`). As
`envCoverK_fqOut_linear`, when moreover every component is a square of the natural module
(`δ = false`) or every component is a square of its dual (`δ = true`): `M` is a sum of copies of
`V_a ⊗_{F_2} V_a`, or of `V_a^* ⊗_{F_2} V_a^*`.

Why it holds (`family:binary-images`, `family:combined-characteristic-two-action`, and `family:representation-reduction`): over
`F_2`, `V ⊗_{F_2} V = res(T) ⊕ ⊕_{0 < j < f} res(V ⊗_K V^{[j]})` (`W15Cogen.fieldData_twistSplit`),
with `T = V ⊗_K V`. The twisted products are simple ([SteinbergLectures, Thms 41, 43],
`family:binary-images`) and composition-disjoint from `T` (`Cited.steinberg_eqTwist_disjoint`), so the
two-sided Chinese remainder argument splits `A_ρ` into `A_{F_2}(res T)` and a semisimple factor.
"For a primitive idempotent `e` associated with a nontrivial simple module, the right ideal `e𝒜` is
unchanged by prime-field restriction. Its `F_2`-dual is identified with the same defining-field
injective by the field-trace pairing" (`family:binary-images`): `A_{F_2}(res T) = End_{K[x]}(T)`
(`W15Cogen.sl_square_envAlg`), whose dual embeds in `T^{n²} ⊕ (T/A)^n` (`W15Cogen.sqDual_jointKer`).
The maps to `M/M^D = M` (there are no fixed vectors) are the identity of `T`, the map
`x = 1 + τ : T/A → T` (kernel `Γ/A ≅ V^{[1]}`, a twisted natural module, which over `F_2` is
isomorphic to the natural module), and the identity maps of the twisted products (as in
`W11Cogen` for semisimple modules); the type images of `D(A_ρ)` are exactly the images of the
socles `Γ/A` of the copies of `T/A`. For the dual square the same holds with `V^*`, whose image
is again `SL_n(K)`.

Proof (wave 20, `W20CogenSL.square_block`, `Classical/Alg/Cogen/W20/Sq*.lean`): the components
are all the same `F_2`-module (twists act trivially on `F_2`-coordinates), so it suffices to treat
one (`W20CogenSL.envCovM_of_head`). The defining-field scalars and `End_{K[x]}(T)` lie in `A_ρ`
(the separating element of `T` against the twisted products, `W20CogenSL.sep_untwisted`, and its
trace descent); `f ↦ fK f`, `Tr(λ fK f(b)) = f(lift(λ b))` (the field-trace pairing), turns the
maps `piT`, `piS` of `W15Cogen.SqDual` into equivariant maps `D(A_ρ) → T` and, composed with
`x = 1 + τ`, `D(A_ρ) → T`; the twisted part of `D(A_ρ)` is semisimple
(`W20CogenSL.exists_twistedMaps`, from `Cited.steinberg_twistProduct_absIrred`). `M` has no fixed
vectors and no natural, dual or trivial submodules (the transvections, `W20CogenSL.sq_hom_zero`), so
the maps kill the type images, and their common kernel lies in the classes `Γ/A ⊆ T/A`, spanned by
type images (`W20CogenSL.sym_eq_typeQ`, `W20CogenSL.envCovM_sq`). -/
theorem envCoverK_fqOut_square (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true ∧ c.length = 2)
    (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hlin : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .SL) (δ : Bool)
    (hsq : ∀ c ∈ I.shape, W20CogenSL.sqB δ c = true) :
    W18Cogen.EnvCoverK I (fqOut I) :=
  W20CogenSL.square_block hI hp a hZ h2 hlin δ hsq

/-- **The adjoint block of a special linear factor** (`family:combined-characteristic-two-action`, `family:representation-reduction`). As
`envCoverK_fqOut_linear`, when moreover every component is an adjoint product `V_a ⊗ V_a^*` or
`V_a^* ⊗ V_a` (one factor dual): `M` is a sum of copies of `V_a ⊗_{F_2} V_a^*`.

Why it holds (`family:binary-images` and `family:binary-adjoint`, `family:combined-characteristic-two-action`, `family:representation-reduction`): over `F_2`, `V ⊗_{F_2} V^* = res(gl_n) ⊕ ⊕_{0 < j < f}
res(V ⊗_K V^{*[j]})` (`W15Cogen.fieldData_twistSplit`); the twisted products are simple and
composition-disjoint from `gl_n`, so `A_ρ` splits into `A_{F_2}(res gl_n)` and a semisimple factor.
By `family:augmentation-descent`, `A_{F_2}(res gl_n) = F_2 I ⊕ ker α`; its injectives are the chain
injectives of `family:binary-adjoint` (for even `n` the uniserial `gl_n` with socle `KI` and
`gl_n/KI` with socle `sl_n/KI`; for odd `n`, `KI` and `sl_n`), with the trace relation of the
trivial type (`family:binary-images`). The maps to `M/M^D` are the projection `gl_n → gl_n/KI`
(kernel the scalar socle), the identity of `gl_n/KI` (resp. `sl_n`), and the
identity maps of the twisted products; the only type images of `D(A_ρ)` are the fixed vectors (the
scalar socle), since `V` and `V^*` are not composition factors of `M`.

Proof (wave 20, `W20CogenSL.adjoint_block`, `Classical/Alg/Cogen/W20/Adj*.lean`): the components
`V^e ⊗ V^{!e}` are all the same `F_2`-module up to exchanging the tensor factors (twists act
trivially on `F_2`-coordinates), so it suffices to treat one (`W20CogenSL.envCovM_of_head`). An
element of `F_2[D]` acts as the identity on `gl_n(K)` and as `0` on the twisted products (the
composition-disjointness of the adjoint conjugates from the twisted products and its trace
descent, `W20CogenSL.exists_xS`), and the chain blocks `R` (the `K`-linear maps killing `KI` with
values in `sl_n`) lie in `A_ρ` (`W20CogenSL.exists_chainLift`, from `family:binary-adjoint`), so
`A_ρ = F_2 e + R + A_ρ (1 - e)` (`W20CogenSL.elemA_decomp`). The field-trace functional of
`f ∈ D(A_ρ)` on `R` gives maps `D(A_ρ) → gl_n` equivariant modulo the scalars
(`W20CogenSL.piYA_equivariant`; the injective `gl_n/KI`, resp. `sl_n`); with the semisimple twisted
part (`W20CogenSL.exists_twistedMapsA`) their common kernel modulo `M^D = KI` consists of fixed
vectors (`W20CogenSL.fixed_of_kernel`: the trivial-type socle of the trace relation), and `M/M^D`
has no natural, dual or trivial submodules (`W20CogenSL.adj_kill`, from the transvections). -/
theorem envCoverK_fqOut_adjoint (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true ∧ c.length = 2)
    (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hlin : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .SL)
    (hadj : ∀ c ∈ I.shape, W20CogenSL.adjB c = true) :
    W18Cogen.EnvCoverK I (fqOut I) :=
  W20CogenSL.adjoint_block hI hp a hZ h2 hlin hadj

/-- `EnvCovM` of an instance whose components have length two, from `EnvCoverK` with the answer
`fqOut` when the shape is nonempty. -/
theorem envCovM_of_fq (J : ReprRedInst) [Fact J.p.Prime] (hJ : J.Valid)
    (hall : ∀ c ∈ J.shape, c.length = 2)
    (h : (∃ c ∈ J.shape, c.length = 2) → W18Cogen.EnvCoverK J (fqOut J)) :
    W20CogenSL.EnvCovM J := by
  by_cases hne : J.shape = []
  · exact W20CogenSL.envCovM_nil J hne
  · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
    rw [← W20CogenSL.envCoverK_fqOut_iff J hJ
      (List.filter_eq_self.2 fun c hc => by simp [deg2B, hall c hc])]
    exact h ⟨c, hc, hall c hc⟩

/-- **The components of degree two of a special linear factor: maps from the dual of the enveloping
algebra that kill the type images** (`family:combined-characteristic-two-action`, `family:representation-reduction`). For `p = 2`, an ambient
module `M` all of whose components are same-factor products `V_a^{(∗)} ⊗ V_a^{(∗)}` of degree two
(the block of one factor `a`, nonempty), and a factor `a` of special linear type for every
classical witness: there are finitely many maps `π_k : D(A_ρ) → fqOut I` from the dual of the
enveloping algebra of `M` to `M` modulo its fixed vectors, into the numerator, compatible with
the listed generators modulo the denominator, whose common kernel lies in the span of the images
of the trivial line, the natural modules of the factors and their duals, and which send each of
these images into the denominator (`W18Cogen.EnvCoverK`; so the common kernel is exactly that
span).

Why it holds (`family:binary-images`, `family:combined-characteristic-two-action`, and `family:representation-reduction`): `D(A_ρ)` is
a direct sum of indecomposable injective `A_ρ`-modules, which for `SL_n(K)`, `K = F_{2^f}`,
`n ≥ 64`, are, over `F_2` (`family:binary-images`: "the right ideal `e𝒜` is unchanged by prime-field
restriction"): the tensor squares `T = V ⊗_K V` and `V^* ⊗_K V^*` (injective with socle `A ≅ Λ²V`,
`family:gl-square`, `W15Cogen.sl_square_models`); their quotients `T/A = Sym² V` (socle
`Γ/A ≅ V^{[1]}`); the simple twisted products `V^{δ₁} ⊗_K (V^{δ₂})^{[j]}`, `0 < j < f`
([SteinbergLectures, Thms 41, 43], `family:binary-images`); the chain injectives of the adjoint
modules `V ⊗_K V^*` (`family:binary-adjoint`: for even `n` the uniserial
`gl_n` with socle `KI` and `gl_n/KI` with socle `sl_n/KI`; for odd `n`, `KI` and `sl_n`), with the
trace relation of the trivial type (`family:binary-images`). The identity maps of `T`, of the simple
twisted products and of `gl_n/KI` (inside `M/M^D`, on the summands of the components,
`W15Cogen.fieldData_twistSplit`), the map `x = 1 + τ : T/A → T` (kernel `Γ/A`, a twisted natural
module), and the projection `gl_n → gl_n/KI` (kernel the scalar socle) have
kernels of twisted natural and trivial modules, and these are the only natural, dual or trivial
simple submodules of the injectives (their socles); over `F_2` a Frobenius twist of a natural
module is isomorphic to it. This deviates from the paper only in using `x` on `T/A` instead of
keeping `T/A` in the target; both satisfy the specification.

Proof (wave 20): in the coordinates of `M` (`W20CogenSL.envCoverK_fqOut_iff`) the condition says
that `D(A_ρ)` maps to `M/M^D` with kernel the span of the type images (`W20CogenSL.EnvCovM`).
"Disjoint composition types separate by the two-sided Chinese remainder argument" (`family:binary-images`): over the defining field `K`, the twisted squares `V_δ^{[i]} ⊗ V_δ^{[j]}` are
composition-disjoint from the other twisted products (`W20CogenSL.sq_compDisjoint`, from the cited
Steinberg theorems), so some element of `K[D]` acts as `1` on the former and `0` on the latter, and
its trace descent is an element `e_δ ∈ F_2[D]` acting as the identity on the components
`V^δ ⊗ V^δ` and as `0` on the others (`W20CogenSL.sq_idem`, `family:binary-images`). Its image in
`A_ρ` is a central idempotent, so the maps glue along the split of the shape into the square and
dual-square components and the adjoint components, and then into the square and the dual-square
components (`W20CogenSL.envCovM_glue`); the blocks are `envCoverK_fqOut_square` (proved,
`W20CogenSL.square_block`) and `envCoverK_fqOut_adjoint` (proved, `W20CogenSL.adjoint_block`; an
empty block is trivial). -/
theorem envCoverK_fqOut_linear (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true ∧ c.length = 2)
    (_h2 : ∃ c ∈ I.shape, c.length = 2)
    (hlin : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .SL) :
    W18Cogen.EnvCoverK I (fqOut I) := by
  open W20CogenSL in
  have hsub : ∀ Z : TensorShape, (∀ c ∈ Z, c ∈ I.shape) → (W12Cogen.subInst I Z).Valid :=
    fun Z hZ' => W13Cogen.subInst_valid hI Z hZ'
  -- the square idempotents
  obtain ⟨e₀, he₀⟩ := sq_idem I hI hp a hZ hlin false
  obtain ⟨e₁, he₁⟩ := sq_idem I hI hp a hZ hlin true
  have hcls : ∀ c : Component, (sqB false c = true ∧ sqB true c = false ∧ adjB c = false) ∨
      (sqB false c = false ∧ sqB true c = true ∧ adjB c = false) ∨
      (sqB false c = false ∧ sqB true c = false ∧ adjB c = true) := by
    intro c
    simp only [sqB, adjB]
    cases dualAt c 0 <;> cases dualAt c 1 <;> simp
  rw [envCoverK_fqOut_iff I hI (List.filter_eq_self.2 fun c hc => by simp [deg2B, (hZ c hc).2])]
  -- first split: squares and dual squares against adjoints
  obtain ⟨b₁, b₂, hsum⟩ := W13Cogen.exists_blks (I := I) fun c => !adjB c
  obtain ⟨z, hz₁, hz₂⟩ := exists_idem_of_elem (fun c => !adjB c) b₁ b₂ (e₀ + e₁) fun c hc => by
    rw [map_add, he₀ c hc, he₁ c hc]
    rcases hcls c with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]
  refine envCovM_glue b₁ b₂ hsum z hz₁ hz₂ ?_ ?_
  · -- second split: squares against dual squares
    set J := W12Cogen.subInst I (I.shape.filter fun c => !adjB c) with hJdef
    have hJs : ∀ c ∈ J.shape, c ∈ I.shape := fun c hc => List.mem_of_mem_filter hc
    have hJ : J.Valid := hsub _ hJs
    have hZJ : ∀ c ∈ J.shape, W12Cogen.blockB a c = true ∧ c.length = 2 :=
      fun c hc => hZ c (hJs c hc)
    obtain ⟨f₀, hf₀⟩ := sq_idem J hJ hp a hZJ hlin false
    obtain ⟨b₁', b₂', hsum'⟩ := W13Cogen.exists_blks (I := J) (sqB false)
    obtain ⟨z', hz₁', hz₂'⟩ := exists_idem_of_elem (sqB false) b₁' b₂' f₀ hf₀
    refine envCovM_glue b₁' b₂' hsum' z' hz₁' hz₂' ?_ ?_
    · refine envCovM_of_fq _ (W13Cogen.subInst_valid hJ _ fun c hc => List.mem_of_mem_filter hc)
        (fun c hc => (hZJ c (List.mem_of_mem_filter hc)).2) fun h2' =>
          envCoverK_fqOut_square _ (W13Cogen.subInst_valid hJ _ fun c hc =>
            List.mem_of_mem_filter hc) hp a
            (fun c hc => hZJ c (List.mem_of_mem_filter hc)) h2' hlin false fun c hc =>
              (List.mem_filter.1 hc).2
    · refine envCovM_of_fq _ (W13Cogen.subInst_valid hJ _ fun c hc => List.mem_of_mem_filter hc)
        (fun c hc => (hZJ c (List.mem_of_mem_filter hc)).2) fun h2' =>
          envCoverK_fqOut_square _ (W13Cogen.subInst_valid hJ _ fun c hc =>
            List.mem_of_mem_filter hc) hp a
            (fun c hc => hZJ c (List.mem_of_mem_filter hc)) h2' hlin true fun c hc => ?_
      obtain ⟨hcJ, hc0⟩ := List.mem_filter.1 hc
      obtain ⟨-, hca⟩ := List.mem_filter.1 hcJ
      rcases hcls c with ⟨h1, -, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3⟩
      · rw [h1] at hc0; exact absurd hc0 (by decide)
      · exact h2
      · rw [h3] at hca; exact absurd hca (by decide)
  · -- the adjoint components
    refine envCovM_of_fq _ (hsub _ fun c hc => List.mem_of_mem_filter hc)
      (fun c hc => (hZ c (List.mem_of_mem_filter hc)).2) fun h2' =>
        envCoverK_fqOut_adjoint _ (hsub _ fun c hc => List.mem_of_mem_filter hc) hp a
          (fun c hc => hZ c (List.mem_of_mem_filter hc)) h2' hlin fun c hc => ?_
    simpa using (List.mem_filter.1 hc).2

/-- **The dual of the enveloping algebra maps to the degree-two part modulo its fixed vectors, for
a special linear factor** (`family:combined-characteristic-two-action`, `family:representation-reduction`). For `p = 2`, an ambient module `M`
of degree two all of whose components belong to the block of one factor `a`, with a component of
degree two, and a factor `a` of special linear type for every classical witness: there are finitely
many maps `π_k : D(A_ρ) → fqOut I` from the dual of the enveloping algebra of `M` to the degree-two
part `M₂` of `M` modulo its fixed vectors, compatible with `D`, sending the fixed vectors of
`D(A_ρ)` into the denominator, whose common kernel lies in the span of the images of the trivial
line, the natural modules of the factors and their duals (`W12Cogen.EnvCover0`).

Proof (wave 18): the components of degree two form the instance `J = subInst I M₂`, with the same
answer `fqOut J = fqOut I`, and `envCoverK_fqOut_linear` gives maps `D(A_J) → M₂/M₂^D` that kill
every type image. The degree-one components (natural modules and duals, `family:binary-images`:
"adjoining a natural occurrence whose simple type already occurs in a square adds no new algebra
factor"; `family:representation-reduction`: `π_lin = 0`) only add type images to `D(A_ρ)`, and `M₂/M₂^D` has
no nonzero fixed vectors (`D` is perfect), so these maps extend to `D(A_ρ)`
(`W18Cogen.envCover0_of_deg2`, `W18Cogen.fqOut_noFix`). -/
theorem envCover0_fqOut_linear (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true) (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hlin : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .SL) :
    W12Cogen.EnvCover0 I (fqOut I) := by
  set J := W12Cogen.subInst I (I.shape.filter deg2B) with hJdef
  have hJ : J.Valid := W13Cogen.subInst_valid hI _ fun c hc => List.mem_of_mem_filter hc
  have hZJ : ∀ c ∈ J.shape, W12Cogen.blockB a c = true ∧ c.length = 2 := by
    intro c hc
    obtain ⟨hcI, hc2⟩ := List.mem_filter.1 hc
    exact ⟨hZ c hcI, by simpa [deg2B] using hc2⟩
  have h2J : ∃ c ∈ J.shape, c.length = 2 := by
    obtain ⟨c, hc, hc2⟩ := h2
    exact ⟨c, List.mem_filter.2 ⟨hc, by simp [deg2B, hc2]⟩, hc2⟩
  have hK := envCoverK_fqOut_linear J hJ hp a hZJ h2J hlin
  have hsh : J.shape.filter deg2B = I.shape.filter deg2B := by
    simp only [hJdef, List.filter_filter, Bool.and_self]
  have hfq : fqOut J = fqOut I := by
    unfold fqOut
    rw [hsh]
  rw [hfq] at hK
  exact W18Cogen.envCover0_of_deg2 I hI (fqOut I) (W18Cogen.fqOut_noFix I hI) hK

/-- **The characteristic-two target model for the components of one factor of a given type other
than special linear** (`family:combined-characteristic-two-action`, `family:representation-reduction`, `family:binary-target-models`). For `τ` unitary, symplectic
or orthogonal: for `p = 2`, given the field data of the factors (`W4Cogen.FieldDataOK`), and an
ambient module `M` of degree two all of whose components belong to the block of one factor `a`
(nonempty, with all factors of index `a`), with at least one component of degree two, and a factor
`a` of type `τ` for every classical witness, compute an answer `E₀` that is a characteristic-two
target model in explicit coordinates with vanishing first cohomology (`W8Cogen.TwoTargetFacts`),
together with finitely many maps `π_k : D(A_ρ) → E₀` from the dual of the enveloping algebra of
`M`, compatible with `D`, that send the fixed vectors of `D(A_ρ)` into the denominator and whose
common kernel lies in the span of the images of the trivial line, the natural modules of the
factors and their duals (`W12Cogen.EnvCover0`).

This is `W16Cogen.factorEnvCover_typed` for the factors of type `τ` (with the type fixed, the
list of types is not needed); the special linear case is proved (`W16Cogen.factorEnvCover_typed`,
from `fqOut`, `W17Cogen.twoTargetFacts_fqOut` and `envCover0_fqOut_linear`).

Why it holds: the proof sketched at `W14Cogen.factorEnvCover_alg` for the type `τ`, with the
models allowed by the table of `family:binary-target-models`: for `SU_n(K/K_0)` the squares `T, T/A`
(`family:su-square`), the twisted products, and the Hermitian adjoint models of
`family:binary-adjoint` (twist difference `f`, `family:binary-images`); for `Sp_{2m}(K)` the models
`T/Kω, T/A, I_0` (`family:sp-square`, `family:sp-injectives`), whose first cohomology vanishes by
`family:binary-acyclic`; for `Ω(Q)` the projections of `family:orthogonal-projection` onto copies
of `T/Kω` with natural or trivial kernels, whose first cohomology vanishes by
`family:orthogonal-h1` (`family:representation-reduction`); the explicit coordinates of `family:representation-reduction`.

Proof (wave 19): a split on the type. For `SU` the answer is `fqOut`, as for `SL`
(`W19CogenTy.factorEnvCover_unitary`: the target facts `W19CogenTy.twoTargetFacts_fqOut_unitary`
are proved, from `family:binary-acyclic` for `SU_n`, `family:binary-acyclic`; the maps from `D(A_ρ)`
reduce to the elementary sub-step `W19CogenTy.envCoverK_fqOut_unitary`). For `Sp` and `Ω` it is
the algorithmic sub-step `W19CogenTy.factorEnvCover_spOmega`. -/
theorem factorEnvCover_type (τ : ClassicalType) (hτ : τ ≠ .SL) :
    ∃ tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 → ∀ a : ℕ,
            (∀ c ∈ I.shape, W12Cogen.blockB a c = true) → (∃ c ∈ I.shape, c.length = 2) →
            (∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
              ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = τ) →
            W8Cogen.TwoTargetFacts I (tgt (I, fd)) ∧ W12Cogen.EnvCover0 I (tgt (I, fd)) := by
  cases τ with
  | SL => exact absurd rfl hτ
  | SU => exact W19CogenTy.factorEnvCover_unitary
  | Sp => exact W19CogenTy.factorEnvCover_spOmega .Sp (Or.inl rfl)
  | Omega => exact W19CogenTy.factorEnvCover_spOmega .Omega (Or.inr rfl)

end GroupIso.W17Cogen
