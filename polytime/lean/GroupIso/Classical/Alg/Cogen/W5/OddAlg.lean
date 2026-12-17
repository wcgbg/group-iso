import GroupIso.Classical.Alg.Cogen.W5.UnivEmbM
import GroupIso.Classical.Alg.Cogen.W5.UnivPoly
import GroupIso.Classical.Alg.Cogen.W6.ChainEmb

/-!
# The odd-characteristic cogenerator: the explicit universal model

The algorithmic sub-step of `W3Cogen.oddModel_of_fieldData` (`family:representation-reduction`), namespace
`GroupIso.Classical.W5Cogen`: `oddModel_univ_alg`, the computation, in explicit coordinates, of an
odd-characteristic target model (`W3Cogen.OddModelFacts`) that contains the universal model of
`W4OddR.univ_detect` (`UnivEmb`). The cogeneration of `Q = N/P` by such a model is proved
(`cogenerates_of_univEmb`, from `family:odd-image` and `family:chain-injectives`).

The model is `univOut` (`UnivDefs.lean`): the tensor module of `M` and `2t` chain components
`V_i ⊗ V_i^*`, with the numerators and denominators of the chain injectives, and the explicit
coordinates over the fields of the field data. It is computed in polynomial time
(`univOut_polyTime`, `UnivPoly.lean`) and is an odd-characteristic target model in explicit
coordinates (`univOut_oddModelFacts`, `UnivFacts.lean`); `M` is its first part (`univEmb_M`).

* `univEmb_M`: the first clause of `UnivEmb` (proved).
* `univEmb_chain`: the second clause of `UnivEmb`, the chain injectives (proved in wave 6,
  `W6Cogen.univEmb_chain_proof`, `Classical/Alg/Cogen/W6/`).
* `oddModel_univ_alg`: proved from these.
-/

namespace GroupIso.Classical.W5Cogen

open Matrix Turing.MultiTapeTM GroupIso.Classical GroupIso.GroupIsoSec.CohomAlg2

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- **`M` is the first part of the universal model** (`family:representation-reduction`: "The semisimple types are
already summands of the input matrix spaces"): the first clause of `UnivEmb` for `univOut`. The
inclusion of the first `dim M` coordinates lies in the numerator, commutes with the generator
matrices and meets the denominator in `0` (`embM_mem`, `embM_equiv`, `embM_inj`). -/
theorem univEmb_M (hI : I.Valid) :
    ∃ hM : (Fin I.D → ZMod I.p) →+ (Fin (univOut I).modI.dim → ZMod I.p),
      (∀ v, hM v ∈ I.numOf (univOut I).modI) ∧
      (∀ j < I.gens.length, ∀ v, hM (I.genMat j *ᵥ v) -
        decMat (decFp I.p) (univOut I).modI.dim (univOut I).modI.dim
          ((univOut I).modI.act.getD j []) *ᵥ hM v ∈ I.denOf (univOut I).modI) ∧
      ∀ v, hM v ∈ I.denOf (univOut I).modI → v = 0 := by
  have key : ∀ N (hN : N = shapeDim I.d (extZ I)), ∃ hM : (Fin I.D → ZMod I.p) →+ (Fin N → ZMod I.p),
      (∀ v, hM v ∈ (spanVecs (decFp I.p) N
        (numVecsL I.p I.dims I.gens (shapeT I.shape) I.budget)).toAddSubgroup) ∧
      (∀ j < I.gens.length, ∀ v, hM (I.genMat j *ᵥ v) - decMat (decFp I.p) N N
        ((Alg.genMatsL I.p N I.dims I.gens (extShape I.dims.length (shapeT I.shape))).getD j []) *ᵥ
          hM v ∈ (spanVecs (decFp I.p) N
            (denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget)).toAddSubgroup) ∧
      ∀ v, hM v ∈ (spanVecs (decFp I.p) N
        (denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget)).toAddSubgroup → v = 0 := by
    rintro N rfl
    exact ⟨embM I, embM_mem I hI, fun j hj v => by rw [embM_equiv I hI hj, sub_self]; exact zero_mem _,
      embM_inj I hI⟩
  exact key _ (dimIL_eq I hI)

/-- **The chain injectives embed in the universal model** (`family:representation-reduction`, with the chain
injectives `M_i/K_i I` and `(⊕_i M_i)/P_*` of `family:chain-injectives`): the
second clause of `UnivEmb` for `univOut`. For a classical witness, every chain injective
`chainN e / chainP e` of the factors with `p ∣ n_i` maps to the numerator of `I`, sends `chainP e`
into the denominator, is compatible with the listed generators modulo the denominator, and is
injective modulo the denominators.

Proof (`W6Cogen.univEmb_chain_proof`, `Classical/Alg/Cogen/W6/`): through the identifications
`e_i : F_p^{d_i} ≅ K_i^{n_i}` of the witness (`W4Cogen.witness_key`, with `θ_i = e_i⁻¹ ℓ_i e_i`
and `τ_i : L_i ≅ K_i`), a matrix `Y` over `K_i` gives the `θ_i`-linear map
`ψ_i(Y) = e_i⁻¹ (λ_i Y) e_i`, equivariant for conjugation. For `e = some k` (factor `i`), place
`ψ_i(y_k)` in the chain component `i` (`placedX`): scalars `c I` go to `F_p[θ_i]`, spanned by
the listed vectors `θ_i^s`, and conversely a block in the denominator is a polynomial in `θ_i`,
hence `y_k` is scalar. For `e = none`, place `ψ_i(y_k)` in the chain component `t + i`; `λ_i` is
chosen (nondegeneracy of the trace form of `K_i/F_p`) so that `(ψ_i(c I))_{00} = trDef(c)`
(`Tr_{K_i/F_p}(c)`, with the factor `θ + σθ = 1` for unitary factors); the denominator meets the
image of `⊕_i M_i` exactly in `{(c_i I)_i : Σ_i (c_i I)_{00} = 0}`, the image of `P_*`. -/
theorem univEmb_chain (hI : I.Valid) (hp : I.p ≠ 2) :
    ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ e : Option (Fin (W4OddR.divSet Fs).card),
        ∃ h : P6bC2Adj.JW (W4OddR.subFam Fs (W4OddR.divIdx Fs)) →+
            (Fin (univOut I).modI.dim → ZMod I.p),
          (∀ y, h y ∈ I.numOf (univOut I).modI) ∧
          (∀ y ∈ W4OddR.chainP Fs (W4OddR.divIdx Fs) e, h y ∈ I.denOf (univOut I).modI) ∧
          (∀ j < I.gens.length, ∀ g, IsGen I Φ j g → ∀ y,
            h (W4OddR.chainRep Fs (W4OddR.divIdx Fs) g y) -
              decMat (decFp I.p) (univOut I).modI.dim (univOut I).modI.dim
                ((univOut I).modI.act.getD j []) *ᵥ h y ∈ I.denOf (univOut I).modI) ∧
          ∀ y ∈ W4OddR.chainN Fs (W4OddR.divIdx Fs) e, h y ∈ I.denOf (univOut I).modI →
            y ∈ W4OddR.chainP Fs (W4OddR.divIdx Fs) e :=
  GroupIso.W6Cogen.univEmb_chain_proof I hI hp

/-- **The explicit universal model, odd characteristic** (`family:representation-reduction`, with the models of
`family:odd-target-models`, and the chain injectives of
`family:chain-injectives`). For odd `p`, given the field data of the factors
(`W4Cogen.FieldDataOK`), compute an answer `o` with `E = I`, `π` the identity matrix, an empty
kernel presentation and the explicit coordinates of `I` as an odd-characteristic target model
(`W3Cogen.OddModelFacts`), such that `I` contains the universal model (`UnivEmb`): the input
module `M` itself (compatibly with the generator matrices, injectively modulo the denominator),
and, for every classical witness, each chain injective `M_i/K_i I` and `(⊕_i M_i)/P_*` of the
factors with `p ∣ n_i`.

Proof: the answer is `univOut I` (`UnivDefs.lean`; the input `fd` is not used, the field data
`W4Cogen.fieldData I` of the instance are recomputed, because `W4Cogen.FieldDataOK` admits proper
subfields `L_i < K_i`, for instance `L_i = F_p`, for which `K_i I` is not a relation allowed in
`Σ`). `I` is the tensor module over `F_p` of the components of `M` followed by `2t` chain
components `V_i ⊗ V_i^*`; the numerator of a chain component is the commutant of the primitive
element `θ_i`, and the denominator is spanned by the scalars `θ_m^s` of the component `m < t` and
the trace relation `{(c_i I)_i : Σ_i (c_i I)_{00} = 0}` in the components `t + i` (`family:chain-injectives`). The model has the summands `Hom_{F_p}(X, Y)` of the components of `M` over the
presented prime field and `Mat(n_i, L_i)` over the fields of the field data, with the natural and
dual coordinates `E_i`, `E_i^*`, and `toModel` reads a `θ_i`-linear map as a matrix over `L_i`.
It is computed in polynomial time (`univOut_polyTime`) and is an odd-characteristic target model
in explicit coordinates (`univOut_oddModelFacts`); `M` is its first part (`univEmb_M`) and the
chain injectives embed in it (`univEmb_chain`). -/
theorem oddModel_univ_alg :
    ∃ cog : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime cog (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p ≠ 2 →
            W3Cogen.OddModelFacts I (cog (I, fd)) ∧ UnivEmb I (cog (I, fd)) := by
  refine ⟨fun x => univOut x.1, univOut_polyTime, fun I fd hI => ?_⟩
  have := Fact.mk hI.prime
  intro _ hp
  exact ⟨univOut_oddModelFacts I hI hp, univEmb_M I hI, univEmb_chain I hI hp⟩

end GroupIso.Classical.W5Cogen
