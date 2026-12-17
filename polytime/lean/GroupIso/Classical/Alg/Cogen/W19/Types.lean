import GroupIso.Classical.Alg.Cogen.W12.SepBlock
import GroupIso.Classical.Alg.Cogen.W17.FixOut
import GroupIso.Classical.Alg.Cogen.W18.DegOne
import GroupIso.Classical.Alg.Cogen.W19.UnitFix
import GroupIso.Classical.Alg.Cogen.W20SU.Models
import GroupIso.Classical.Alg.Cogen.W20.FixPair
import GroupIso.Classical.Alg.Cogen.W20.SymSpec
import GroupIso.Classical.Alg.Cogen.W4.FieldMain
import GroupIso.Classical.Alg.Cogen.W11.SumPoly
import GroupIso.Classical.Alg.Cogen.W11.SumMain
import GroupIso.Classical.Alg.Cogen.W21O.Block
import GroupIso.Classical.Alg.Cogen.W21Sp.Main

/-!
# The characteristic-two target model for one factor of type `SU`, `Sp` or `Ω`

Helpers for `W17Cogen.factorEnvCover_type` (`family:combined-characteristic-two-action`, `family:representation-reduction`, `family:binary-target-models`),
namespace `GroupIso.W19CogenTy`, split by the classical type of the factor of the block:

* special unitary (`factorEnvCover_unitary`, proved modulo `W20CogenSU.su_fqOut_injective_models`):
  as for a special linear factor (`W16Cogen.factorEnvCover_typed`), the answer is
  `W17Cogen.fqOut`, the degree-two part `M₂` of `M` modulo its fixed vectors. The table of
  `family:binary-target-models` gives the same square models `T, T/A` for special linear and special unitary
  factors, and the other models are Hermitian matrix spaces modulo fixed scalar subspaces and
  simple two-factor tensor modules (`family:binary-target-models`). The target facts are
  `twoTargetFacts_fqOut_unitary` (`UnitFix.lean`, proved: `family:binary-acyclic` for `SU_n`); the
  maps from `D(A_ρ)` come from the components of degree two (`envCoverK_fqOut_unitary`, the
  analogue of `W17Cogen.envCoverK_fqOut_linear`) by `W18Cogen.envCover0_of_deg2`.
  `envCoverK_fqOut_unitary` is proved (wave 20, `Classical/Alg/Cogen/W20SU/`) from the remaining
  elementary sub-step `W20CogenSU.su_fqOut_injective_models` (`M₂/M₂^D` is injective over the
  enveloping algebra and contains every non-type simple subquotient of `M`);
* orthogonal (`factorEnvCover_omega`, proved): the answer is again
  `W17Cogen.fqOut`; its square summands `T` modulo their fixed lines are the models `T/Kω`, the only
  square models allowed for `Ω(Q)` (`family:binary-target-models`) and the targets of the maps of
  `family:orthogonal-projection`. The target facts are `twoTargetFacts_fqOut_omega` (proved:
  `FactorH1` for `Ω(Q)` from `family:orthogonal-h1` and polar duality,
  `W20CogenSpO.factorH1_orthogonal_two`); the maps from `D(A_ρ)` come from the components of degree
  two (`envCoverK_fqOut_omega`, proved in wave 21, `Classical/Alg/Cogen/W21O/`);
* symplectic (`factorEnvCover_symplectic`, proved, wave 21): the answer is
  `fqOut ⊕ T/A`, where `T/A = Sym²_K V` is the injective `I_W` of `family:sp-injectives` in explicit
  coordinates (`W20CogenSpO.symOut`, for the field data computed by `W4Cogen.fieldData`). The
  summand `T/A` is needed: every map `T/A → M₂/M₂^D` kills a nonsplit extension of the trivial
  module by `Γ/A ≅ V^{[1]}`. The target facts are proved (`twoTargetFacts_fqOut_symplectic`, from
  the pair clause of `FactorH1`, since `H^1(Sp_{2m}(K), V) ≠ 0` in characteristic two, and
  `twoTargetFacts_symOut`, from `family:binary-acyclic` for `T/A`); the maps from `D(A_ρ)` are
  `envCover0_symplectic`, proved (wave 21, `Classical/Alg/Cogen/W21Sp/`; for the square `V ⊗ V` of
  the natural module, `W21CogenSp.envCover0_spSquare`).
  The injective `I_0` needs no summand of its own: the dual of `𝒜₀ = {b ∈ End_C(T) : b ω = 0}`
  embeds in copies of `T/Kω` and `T/A` (`W21CogenSp.b0Dual_jointKer`).
-/

namespace GroupIso.W19CogenTy

open GroupIso.Classical GroupIso.W9Cogen GroupIso.Deg2 GroupIso.W16Cogen GroupIso.W17Cogen
  Turing.MultiTapeTM

/-- **The components of degree two of a special unitary factor: maps from the dual of the
enveloping algebra that kill the type images** (`family:combined-characteristic-two-action`, `family:representation-reduction`, `family:binary-adjoint`, `family:su-square`). For `p = 2`, an ambient module `M` all of whose components are same-factor products
`V_a^{(∗)} ⊗ V_a^{(∗)}` of degree two (the block of one factor `a`, nonempty), and a factor `a` of
special unitary type for every classical witness: there are finitely many maps
`π_k : D(A_ρ) → fqOut I` from the dual of the enveloping algebra of `M` to `M` modulo its fixed
vectors, into the numerator, compatible with the listed generators modulo the denominator, whose
common kernel lies in the span of the images of the trivial line, the natural modules of the
factors and their duals, and which send each of these images into the denominator
(`W18Cogen.EnvCoverK`; so the common kernel is exactly that span).

This is `W17Cogen.envCoverK_fqOut_linear` for a special unitary factor `SU_n(K/K₀)`,
`|K₀| = 2^f`, `|K| = 2^{2f}`, `n ≥ 64`. Why it holds (`family:binary-images`, `family:combined-characteristic-two-action`, and `family:representation-reduction`): `D(A_ρ)` is a direct sum of indecomposable injective
`A_ρ`-modules, which over `F_2` (`family:binary-images`) are: the tensor squares `T = V ⊗_K V` and
their duals (injective with socle `A ≅ Λ²V`) and their quotients `T/A` (socle `Γ/A ≅ V^{[1]}`):
"the same two injective types as Lemma `family:gl-square`" (`family:su-square`); the simple twisted products `V^{δ₁} ⊗_K (V^{δ₂})^{[j]}` with relative twist
`j ≢ 0, f (mod 2f)` ([SteinbergLectures, Thms 41, 43], `family:binary-images`); and, for relative
twist `f` (`V^{[f]} ≅ V^*` through the Hermitian form, `family:binary-images`), the chain injectives
of the Hermitian adjoint module `M` over `K₀` (`family:binary-adjoint`: for
even `n` the nonsplit chain `K₀I < M₀ < M`, for odd `n`, `M = K₀I ⊕ M₀`), with the trace relation
of the trivial type (`family:binary-images`). As for `SL_n`, the identity maps of `T`, of the simple
twisted products and of the adjoint modules modulo their scalar lines (inside `M/M^D`, on the
summands of the components), the map `x = 1 + τ : T/A → T` (kernel `Γ/A`, a twisted natural
module), and the projections onto the adjoint modules modulo their scalar socles have kernels of
twisted natural and trivial modules, the only natural, dual or trivial simple submodules of the
injectives (their socles); over `F_2` a Frobenius twist of a natural module is isomorphic to it,
and `M/M^D` has no natural, dual or trivial simple submodule. This deviates from the paper only
in using `x` on `T/A` instead of keeping `T/A` in the target (as for `SL_n`).

Proof (wave 20, `W20CogenSU.envCoverK_fqOut_unitary_of_models`): the paper's identification of
the injective summands of `D(A_ρ)` is replaced by an abstract criterion
(`W20CogenSU.envCoverK_of_injective`): the conclusion holds when `M/M^D` is injective over `A_ρ`,
every simple subquotient of `M` without type images embeds into it, and `D(A_ρ)/K` contains no
image of the trivial line, a natural module or a dual. The last condition is proved
(`W20CogenSU.noTypeSub_dualA`) from `H^1(D, Hom(U_τ, U_τ')) = 0` for these type modules
(`family:binary-acyclic` for `SU_n` through `family:odd-whole-hom`); it replaces the type
injectives `T/A`, the trace relation of the trivial type and the maps `x`. The first two are the
injective models of `W20CogenSU.su_fqOut_injective_models`. -/
theorem envCoverK_fqOut_unitary (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true ∧ c.length = 2)
    (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hsu : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .SU) :
    W18Cogen.EnvCoverK I (fqOut I) :=
  W20CogenSU.envCoverK_fqOut_unitary_of_models I hI hp a hZ h2 hsu

/-- **The dual of the enveloping algebra maps to the degree-two part modulo its fixed vectors, for
a special unitary factor** (`family:combined-characteristic-two-action`, `family:representation-reduction`). For `p = 2`, an ambient module `M`
of degree two all of whose components belong to the block of one factor `a`, with a component of
degree two, and a factor `a` of special unitary type for every classical witness: maps
`π_k : D(A_ρ) → fqOut I` as in `W12Cogen.EnvCover0`.

Proof: as `W17Cogen.envCover0_fqOut_linear`, from `envCoverK_fqOut_unitary` on the components of
degree two (`J = subInst I M₂`, with `fqOut J = fqOut I`) and `W18Cogen.envCover0_of_deg2`. -/
theorem envCover0_fqOut_unitary (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true) (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hsu : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .SU) :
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
  have hK := envCoverK_fqOut_unitary J hJ hp a hZJ h2J hsu
  have hsh : J.shape.filter deg2B = I.shape.filter deg2B := by
    simp only [hJdef, List.filter_filter, Bool.and_self]
  have hfq : fqOut J = fqOut I := by
    unfold fqOut
    rw [hsh]
  rw [hfq] at hK
  exact W18Cogen.envCover0_of_deg2 I hI (fqOut I) (W18Cogen.fqOut_noFix I hI) hK

/-- **The characteristic-two target model for the components of one special unitary factor**
(`family:combined-characteristic-two-action`, `family:representation-reduction`, `family:binary-target-models`): `W17Cogen.factorEnvCover_type` for `τ = SU`.

Proof: the answer is `W17Cogen.fqOut`, the degree-two part `M₂` of `M` modulo its fixed vectors
(computed in polynomial time, `W17Cogen.fqOut_polyTime`), as for a special linear factor ("The
nonorthogonal square models are exactly `T, T/A` in the linear and unitary cases [...] The adjoint
constructions use matrix or Hermitian matrix spaces modulo the fixed scalar subspaces", `family:representation-reduction`); `twoTargetFacts_fqOut_unitary` gives the target facts and `envCover0_fqOut_unitary`
the maps from `D(A_ρ)`. -/
theorem factorEnvCover_unitary :
    ∃ tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 → ∀ a : ℕ,
            (∀ c ∈ I.shape, W12Cogen.blockB a c = true) → (∃ c ∈ I.shape, c.length = 2) →
            (∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
              ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .SU) →
            W8Cogen.TwoTargetFacts I (tgt (I, fd)) ∧ W12Cogen.EnvCover0 I (tgt (I, fd)) := by
  refine ⟨fun x => fqOut x.1, fqOut_polyTime, fun I fd hI => ?_⟩
  have := Fact.mk hI.prime
  intro _ hp a hZ h2 hsu
  exact ⟨twoTargetFacts_fqOut_unitary I hI hp a hZ hsu, envCover0_fqOut_unitary I hI hp a hZ h2 hsu⟩

/-- **The components of degree two of an orthogonal factor: maps from the dual of the enveloping
algebra that kill the type images** (`app:classical-char2`, `family:combined-characteristic-two-action`, `family:representation-reduction`). For `p = 2`,
an ambient module `M` all of whose components are same-factor products `V_a^{(∗)} ⊗ V_a^{(∗)}` of
degree two (the block of one factor `a`, nonempty), and a factor `a` of orthogonal type `Ω(Q)` for
every classical witness: there are finitely many maps `π_k : D(A_ρ) → fqOut I` from the dual of
the enveloping algebra of `M` to `M` modulo its fixed vectors, into the numerator, compatible with
the listed generators modulo the denominator, whose common kernel lies in the span of the images
of the trivial line, the natural modules of the factors and their duals, and which send each of
these images into the denominator (`W18Cogen.EnvCoverK`).

This is `W17Cogen.envCoverK_fqOut_linear` for an orthogonal factor `Ω(Q)`, `n ≥ 64`. Why it holds
(`family:binary-images`, `family:combined-characteristic-two-action`, and `family:representation-reduction`): over `F_2`, `D(A_ρ)` is a
direct sum of indecomposable injective `A_ρ`-modules (`family:binary-images`). By polar duality
(`family:binary-images`) every component is `V ⊗_{F_2} V ≅ ⊕_{j} V ⊗_K V^{[j]}`
(`W15Cogen.fieldData_twistSplit`); the twisted products `j ≢ 0` are simple
([SteinbergLectures, Thms 41, 43]), and for `j = 0` the injectives are `I_H = T/Kω`, `I_W` and
`I_0` of `family:orthogonal-image`. The maps of `family:orthogonal-projection`
(`family:orthogonal-projection`: `I_H → I_H` the identity, `I_W → I_H`, `[Y] ↦ xY + Kω`, `I_0 → I_H` or
`I_H²`) have Frobenius-twisted natural or trivial kernels and kill the scalar socle; their targets
`T/Kω` are the summands `T` of the components of `M` modulo their fixed line `Kω`, inside
`M/M^D = fqOut I`; the identity maps of the simple twisted products land in `fqOut I` as well. Over
`F_2` a Frobenius twist of a natural module is isomorphic to it, and `M/M^D` has no natural, dual
or trivial simple submodule, so every type image is sent to the denominator.

Proof (wave 21, `W21CogenO.envCoverK_fqOut_omega_of`, helpers in `Classical/Alg/Cogen/W21O/`):
every component is conjugate over `F_2` to the model `V_a ⊗ V_a` (polar duality,
`W21CogenO.natMat_dual_conj`), so it suffices to treat the model (`W21CogenO.envCovM_of_blk`). For
it, in the field data of the witness (`W21CogenO.exists_omData`): an element `e ∈ A_ρ` acts as `1`
on `T` and as `0` on the twisted products (`W21CogenO.sep_omega`, from the cited Steinberg
theorems); `A_ρ = F_2 e + 𝓑₀ + A_ρ (1 - e)` with `𝓑₀ = 𝓑 ∩ ker α` (`W21CogenO.elemOf_decomp`,
`family_orthogonal_image`); the field-trace functional of `f ∈ D(A_ρ)` on `𝓑₀`, read on the
spanning elements `s_{p,q}`, `r_{p,q}` of `𝓑₀`, gives the coordinates of `f` in `I_H = T/Kω` and in
`I_W = T/(A + K X)` (`W21CogenO.zSO`, `W21CogenO.zRO`), and the maps are the `I_H`-coordinates,
`x` applied to the `I_W`-coordinates, and the twisted coordinates (`W21CogenO.envCovM_om`).
`M/M^D` has no natural, dual or trivial submodule (`W21CogenO.om_hom_fix`: every `s_{p,q}` lies in
`𝓑`, so an invariant subspace of `T` of dimension at most `n + 1` lies in `Kω`,
`W21CogenO.le_span_omega`; this replaces `Hom_G(W, T) = 0` and `Ext^1_G(W, K) = H^1(G, W^*) = 0`,
`family:orthogonal-image`). On the common kernel the
`I_W`-coordinates lie in the socle `Γ/A ≅ V^{[1]}`, spanned by type images, and the elements killed
by all coordinates form a line of fixed vectors (the trivial socle of `I_0`); type maps lift over it
by `H^1(G, U_τ^*) = 0` (`family:orthogonal-h1`), so the common kernel is spanned by type images
(`W21CogenO.mem_closure_of_ker`). The injective `I_0` and its maps are not needed separately. -/
theorem envCoverK_fqOut_omega (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true ∧ c.length = 2)
    (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hom : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .Omega) :
    W18Cogen.EnvCoverK I (fqOut I) :=
  W21CogenO.envCoverK_fqOut_omega_of hI hp a hZ h2 hom

/-- **The dual of the enveloping algebra maps to the degree-two part modulo its fixed vectors, for
an orthogonal factor** (`app:classical-char2`, `family:representation-reduction`): `envCover0_fqOut_unitary` for a factor
of orthogonal type, from `envCoverK_fqOut_omega` on the components of degree two and
`W18Cogen.envCover0_of_deg2`. -/
theorem envCover0_fqOut_omega (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true) (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hom : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .Omega) :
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
  have hK := envCoverK_fqOut_omega J hJ hp a hZJ h2J hom
  have hsh : J.shape.filter deg2B = I.shape.filter deg2B := by
    simp only [hJdef, List.filter_filter, Bool.and_self]
  have hfq : fqOut J = fqOut I := by
    unfold fqOut
    rw [hsh]
  rw [hfq] at hK
  exact W18Cogen.envCover0_of_deg2 I hI (fqOut I) (W18Cogen.fqOut_noFix I hI) hK

/-- **The degree-two part modulo its fixed vectors is a target model, for an orthogonal factor**
(`family:first-cohomology-characteristic-two`, `family:representation-reduction`): `twoTargetFacts_fqOut_of_factorH1` with
`W20CogenSpO.factorH1_orthogonal_two` (`family:orthogonal-h1` and polar duality). -/
theorem twoTargetFacts_fqOut_omega (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime]
    (hp : I.p = 2) (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true)
    (hom : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .Omega) :
    W8Cogen.TwoTargetFacts I (fqOut I) := by
  refine twoTargetFacts_fqOut_of_factorH1 I hI hp a hZ fun Fs Φ hw ha => ?_
  have hk := hom Fs Φ hw ha
  rcases hF : (Fs ⟨a, ha⟩).form with _ | J | ⟨σ, H⟩ | Q
  all_goals rw [hF] at hk
  all_goals simp [clKind] at hk
  exact W20CogenSpO.factorH1_orthogonal_two hp _ Q hF (hw.1 ⟨a, ha⟩).1 (hw.1 ⟨a, ha⟩).2

/-- **The characteristic-two target model for the components of one orthogonal factor**
(`app:classical-char2`, `family:representation-reduction`, `family:binary-target-models`): `W17Cogen.factorEnvCover_type` for `τ = Ω`.

Proof: the answer is `W17Cogen.fqOut`, the degree-two part `M₂` of `M` modulo its fixed vectors
(computed in polynomial time, `W17Cogen.fqOut_polyTime`): its square summands `T` modulo the fixed
lines `Kω` are the only square model allowed for an orthogonal factor, `T/Kω` (`family:binary-target-models`), and the targets of the maps of `family:orthogonal-projection`;
`twoTargetFacts_fqOut_omega` gives the target facts and `envCover0_fqOut_omega` the maps from
`D(A_ρ)`. -/
theorem factorEnvCover_omega :
    ∃ tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 → ∀ a : ℕ,
            (∀ c ∈ I.shape, W12Cogen.blockB a c = true) → (∃ c ∈ I.shape, c.length = 2) →
            (∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
              ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .Omega) →
            W8Cogen.TwoTargetFacts I (tgt (I, fd)) ∧ W12Cogen.EnvCover0 I (tgt (I, fd)) := by
  refine ⟨fun x => fqOut x.1, fqOut_polyTime, fun I fd hI => ?_⟩
  have := Fact.mk hI.prime
  intro _ hp a hZ h2 hom
  exact ⟨twoTargetFacts_fqOut_omega I hI hp a hZ hom, envCover0_fqOut_omega I hI hp a hZ h2 hom⟩

/-- **The degree-two part modulo its fixed vectors is a target model, for a symplectic factor**
(`family:binary-acyclic`, `family:representation-reduction`): `W20CogenSpO.twoTargetFacts_fqOut_of_pairH1`
with `W20CogenSpO.factorPairH1_symplectic_two` (`family:binary-acyclic` for `Sp_{2m}(K)` on
`V^{[a]} ⊗ V^{[b]}`, and polar duality). Its square summands are the models `T/Kω` of
`family:sp-injectives`. -/
theorem twoTargetFacts_fqOut_symplectic (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime]
    (hp : I.p = 2) (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true)
    (hsp : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .Sp) :
    W8Cogen.TwoTargetFacts I (fqOut I) := by
  refine W20CogenSpO.twoTargetFacts_fqOut_of_pairH1 I hI hp a hZ fun Fs Φ hw ha => ?_
  have hk := hsp Fs Φ hw ha
  rcases hF : (Fs ⟨a, ha⟩).form with _ | J | ⟨σ, H⟩ | Q
  all_goals rw [hF] at hk
  all_goals simp [clKind] at hk
  rw [← hF]
  exact W20CogenSpO.factorPairH1_symplectic_two hp _ J hF (hw.1 ⟨a, ha⟩).1 (hw.1 ⟨a, ha⟩).2

/-- **The symmetric-square model of a symplectic factor is a target model** (`family:general-linear-symplectic-unitary-tensor-squares`, `family:binary-acyclic`, `family:representation-reduction`). For `p = 2`, an ambient module `M` all of whose components
belong to the block of one factor `a` (nonempty), with a component of degree two, and a factor `a`
of symplectic type for every classical witness: the answer `W20CogenSpO.symOut I (fieldData I)`
(the model `T/A = Sym²_K V` of the factor `a` in the coordinates of the computed field data
`W4Cogen.fieldData`, a square summand of kind `T/A`) satisfies `W8Cogen.TwoTargetFacts`: its
action matrices are those of a representation `ρ_E` of `D` (`A ↦ ρ(g) A ρ(g)ᵀ` on `Mat(n, L)²` in
flattened coordinates, `ρ` the natural representation of the field data), its numerator and
denominator are the first copy and the flattened alternating matrices `A = im(1 + τ)`,
`H^1(D, T/A) = 0`, it is isomorphic to a binary target model with one square summand of kind
`T/A` for every classical witness, and the listed model (with `toModel` the identity) is correct
(`ReprRedInst.ModelOK`).

Why it holds: the field `L` of the field data is the defining field `K_a` (the commutant,
`W4Cogen.witness_key`: `[L : F_2] n = d_a`, `n = n_a`, and a field map `τ : L → K_a`), so the
summand is the tensor square `T = V ⊗_K V ≅ Mat(n_a, K_a)` of the natural module modulo
`A = im(1 + τ)`, a model allowed for symplectic factors (`family:binary-target-models`); `H^1(Sp(J), T/A) = 0`
is the second clause of `sp_square_h1` (`family:binary-acyclic`), transported
along `τ`, the basis of `W4Cogen.isBasicRep_nat` and the inflation from the factor `a` to the
product of the factors (`family:trivial-h2`); the action matrices are the coefficients of
`ρ(g)_{xu} θ^s ρ(g)_{yv}` in the power basis, computed from `R = E g E⁻¹`.

Proof: `W20CogenSpO.symOut_twoTargetFacts` (`Classical/Alg/Cogen/W20/SymSpec.lean`). -/
theorem twoTargetFacts_symOut (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true) (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hsp : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .Sp) :
    W8Cogen.TwoTargetFacts I (W20CogenSpO.symOut I (W4Cogen.fieldData I)) :=
  W20CogenSpO.symOut_twoTargetFacts I hI hp a hZ h2 hsp

/-- **The dual of the enveloping algebra maps to `M₂/M₂^D ⊕ T/A`, for a symplectic factor**
(`family:general-linear-symplectic-unitary-tensor-squares`, `family:combined-characteristic-two-action`, `family:representation-reduction`). For `p = 2`, an ambient module `M` of degree two
all of whose components belong to the block of one factor `a`, with a component of degree two,
and a factor `a` of symplectic type `Sp_{2m}(K)` for every classical witness: there are finitely
many maps `π_k : D(A_ρ) → fqOut I ⊕ symOut I (fieldData I)` from the dual of the enveloping
algebra of `M`, compatible with `D`, sending the fixed vectors of `D(A_ρ)` into the denominator,
whose common kernel lies in the span of the images of the trivial line, the natural modules of
the factors and their duals (`W12Cogen.EnvCover0`).

Why it holds (`family:binary-images`, `family:combined-characteristic-two-action`, and `family:representation-reduction`): `D(A_ρ)` is
a direct sum of indecomposable injective `A_ρ`-modules over `F_2` (`family:binary-images`). By polar
duality every component is `V ⊗_{F_2} V ≅ ⊕_j V ⊗_K V^{[j]}` (`W15Cogen.fieldData_twistSplit`);
for `j ≢ 0` the twisted products are simple (identity maps into `fqOut I`), and for `j = 0` the
injectives are `I_H = T/Kω`, `I_W = T/A` and `I_0` of `family:sp-injectives`. Use
the identity of `I_H` onto the summand `T/Kω` of `M₂/M₂^D = fqOut I` and the identity of `I_W`
onto `symOut`; for odd `m`, `I_0 = T/ker ℓ → T/A` (kernel the scalar socle `A/ker ℓ`); for even
`m`, `I_0 = (T ⊕ T)/{(a, ℓ(a) ω)}` contains `T` (second copy) with quotient `T/A`, and the pair of
the quotient `I_0 → T/A` and an extension `I_0 → T/Kω` of `T → T/Kω` (which exists since `I_H` is
injective) has kernel the scalar line `Kω` of the second copy. All these maps kill the scalar
socle, so they define maps on the trivial-type injective (`family:representation-reduction`); their kernels
are trivial or Frobenius-twisted natural modules. The degree-one components only add type images
(`family:binary-images`), and neither `M₂/M₂^D` nor `T/A` has a nonzero fixed vector (`D` is
perfect; `T/A` has socle `Γ/A ≅ V^{[1]}`). The joint map from `I_0` to `T/Kω ⊕ T/A` has kernel its scalar socle (`family:representation-reduction`).

Proof (wave 21, `W21CogenSp.envCover0_sp`): every component of `M` is, over `F_2`, isomorphic to a
subquotient of the square `V ⊗ V` of the natural module (polar duality, `W21CogenSp.dual_iso`; and
`V ≅ Γ/A ⊆ T/A`, `W21CogenSp.kill_nat`), and some component is isomorphic to `V ⊗ V`, so `M` and
`V ⊗ V` have the same annihilator in `F_2[D]` (`W21CogenSp.ann_equiv`) and isomorphic enveloping
algebras ("adjoining a natural occurrence whose simple type already occurs [...] adds no new
algebra factor", `family:binary-images`; `W21CogenSp.envCover0_of_ann`). The maps for `V ⊗ V` are
`W21CogenSp.envCover0_spSquare`: the idempotent `e` of the untwisted square `T` (the trace descent
of a Chinese-remainder element separating the Frobenius twists of `T` from the absolutely
irreducible twisted products), the lift of `𝒜₀` into `A_ρ` (`family:sp-square`), the trace pairing
and `W21CogenSp.b0Dual_jointKer` for the part on `𝒜₀` (targets `T/Kω ⊆ M₂/M₂^D` through a component
of degree two, and `T/A = symOut`), and a section of the semisimple twisted part. -/
theorem envCover0_symplectic (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true) (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hsp : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .Sp) :
    W12Cogen.EnvCover0 I (W11Cogen.sumOut (fqOut I) (W20CogenSpO.symOut I (W4Cogen.fieldData I))) :=
  W21CogenSp.envCover0_sp I hI hp a hZ h2 hsp

/-- **The characteristic-two target model for the components of one symplectic factor**
(`family:general-linear-symplectic-unitary-tensor-squares`, `family:representation-reduction`, `family:binary-target-models`): `W17Cogen.factorEnvCover_type` for `τ = Sp`.

Proof: the answer is `M₂/M₂^D ⊕ T/A`, the direct sum (`W11Cogen.sumOut`) of `W17Cogen.fqOut`
(whose square summands give the models `T/Kω`) and `W20CogenSpO.symOut` for the field data
computed by `W4Cogen.fieldData` (the model `T/A`), both computed in polynomial time
(`W17Cogen.fqOut_polyTime`, `W20CogenSpO.symOut_polyTime`, `W4Cogen.fieldData_polyTime`,
`W11Cogen.sumOut_polyTime`). The target facts of the sum follow from those of the summands
(`W11Cogen.twoTargetFacts_sumOut`, `twoTargetFacts_fqOut_symplectic`, `twoTargetFacts_symOut`);
the maps from `D(A_ρ)` are `envCover0_symplectic`. -/
theorem factorEnvCover_symplectic :
    ∃ tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 → ∀ a : ℕ,
            (∀ c ∈ I.shape, W12Cogen.blockB a c = true) → (∃ c ∈ I.shape, c.length = 2) →
            (∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
              ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .Sp) →
            W8Cogen.TwoTargetFacts I (tgt (I, fd)) ∧ W12Cogen.EnvCover0 I (tgt (I, fd)) := by
  have hI1 : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData => x.1)
      (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedInst.enc := ComputableInPolyTime.fst _ _
  have hS : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
      W20CogenSpO.symOut x.1 (W4Cogen.fieldData x.1)) (encPair ReprRedInst.enc W4Cogen.encFD)
      ReprRedOut.enc :=
    W20CogenSpO.symOut_polyTime.comp (g := fun x : ReprRedInst × W4Cogen.FieldData =>
      (x.1, W4Cogen.fieldData x.1)) (hI1.prod (W4Cogen.fieldData_polyTime.comp hI1))
  refine ⟨fun x => W11Cogen.sumOut (fqOut x.1) (W20CogenSpO.symOut x.1 (W4Cogen.fieldData x.1)),
    W11Cogen.sumOut_polyTime.comp (g := fun x : ReprRedInst × W4Cogen.FieldData =>
      (fqOut x.1, W20CogenSpO.symOut x.1 (W4Cogen.fieldData x.1))) (fqOut_polyTime.prod hS),
    fun I fd hI => ?_⟩
  have := Fact.mk hI.prime
  intro _ hp a hZ h2 hsp
  exact ⟨W11Cogen.twoTargetFacts_sumOut I hp _ _ (twoTargetFacts_fqOut_symplectic I hI hp a hZ hsp)
      (twoTargetFacts_symOut I hI hp a hZ h2 hsp),
    envCover0_symplectic I hI hp a hZ h2 hsp⟩

/-- **The characteristic-two target model for the components of one symplectic or orthogonal
factor** (`family:combined-characteristic-two-action`, `family:representation-reduction`, `family:binary-target-models`). For `τ` symplectic or orthogonal: for
`p = 2`, given the field data of the factors (`W4Cogen.FieldDataOK`), and an ambient module `M` of
degree two all of whose components belong to the block of one factor `a` (nonempty, with all
factors of index `a`), with at least one component of degree two, and a factor `a` of type `τ` for
every classical witness, compute an answer `E₀` that is a characteristic-two target model in
explicit coordinates with vanishing first cohomology (`W8Cogen.TwoTargetFacts`), together with
finitely many maps `π_k : D(A_ρ) → E₀` from the dual of the enveloping algebra of `M`, compatible
with `D`, that send the fixed vectors of `D(A_ρ)` into the denominator and whose common kernel lies
in the span of the images of the trivial line, the natural modules of the factors and their duals
(`W12Cogen.EnvCover0`).

This is `W17Cogen.factorEnvCover_type` for these two types (the special unitary case is
`factorEnvCover_unitary`).

Proof (wave 20): a split on the type. For `Ω(Q)` the answer is `fqOut`
(`factorEnvCover_omega`: the models `T/Kω` with the projections of `family:orthogonal-projection`, whose first cohomology vanishes by `family:orthogonal-h1`, `family:representation-reduction`); for `Sp_{2m}(K)` it is `fqOut ⊕ T/A` (`factorEnvCover_symplectic`: the models
`T/Kω, T/A` of `family:sp-injectives`, `family:general-linear-symplectic-unitary-tensor-squares`, with vanishing first cohomology by
`family:binary-acyclic`, and the explicit coordinates of `family:representation-reduction`). The
maps from `D(A_ρ)` are `envCoverK_fqOut_omega` and `envCover0_symplectic`, both proved in
wave 21. -/
theorem factorEnvCover_spOmega (τ : ClassicalType) (hτ : τ = .Sp ∨ τ = .Omega) :
    ∃ tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 → ∀ a : ℕ,
            (∀ c ∈ I.shape, W12Cogen.blockB a c = true) → (∃ c ∈ I.shape, c.length = 2) →
            (∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
              ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = τ) →
            W8Cogen.TwoTargetFacts I (tgt (I, fd)) ∧ W12Cogen.EnvCover0 I (tgt (I, fd)) := by
  rcases hτ with rfl | rfl
  · exact factorEnvCover_symplectic
  · exact factorEnvCover_omega

end GroupIso.W19CogenTy
