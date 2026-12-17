import GroupIso.Classical.Alg.Cogen.W20SU.Ext
import GroupIso.Classical.Alg.Cogen.W13.BlkSep
import GroupIso.Classical.Alg.Cogen.W20SU.Descent
import GroupIso.Classical.Alg.Cogen.W20SU.Blocks
import GroupIso.Classical.Alg.Cogen.W20SU.SquareT
import GroupIso.Classical.Alg.Cogen.W21SU.Main

/-!
# The degree-two part modulo its fixed vectors is an injective cogenerating target, for `SU`

A helper for `W19CogenTy.envCoverK_fqOut_unitary` (`family:combined-characteristic-two-action`, `family:representation-reduction`, `family:adjoint-modules`, `family:general-linear-symplectic-unitary-tensor-squares`), namespace `GroupIso.W20CogenSU`.

* `su_fqOut_injective_models`: for one special unitary factor in characteristic two, `M₂/M₂^D`
  (`W17Cogen.fqOut`) is injective over the enveloping algebra of `M`, and every simple subquotient
  of `M` without images of the trivial line, a natural module or a dual embeds into it; proved in
  `W21SU/` from `W21CogenSU.su_std_models` for the standard model of `V ⊗_{F_2} V` (injectivity
  `W21CogenSU.su_std_isAInjective`, embeddings `W21CogenSU.su_std_socle`);
* `envCoverK_fqOut_unitary_of_models`: `W19CogenTy.envCoverK_fqOut_unitary`, from it with the
  criterion `envCoverK_of_injective` (`Crit.lean`) and `noTypeSub_dualA` (`Ext.lean`).
-/

namespace GroupIso.W20CogenSU

open GroupIso.Classical GroupIso.W9Cogen GroupIso.Deg2 GroupIso.W16Cogen GroupIso.W17Cogen Matrix
  GroupIso.Classical.Alg GroupIso.Classical.W5Cogen GroupIso.W11Cogen GroupIso.GroupIsoSec.ModAlg
  GroupIso.GroupIsoSec.CohomAlg2

/-- **The degree-two part modulo its fixed vectors is injective and contains the non-type
socles, for a special unitary factor** (`family:combined-characteristic-two-action`, `family:binary-images`, for the
same-factor squares and Hermitian adjoints of one special unitary factor; `family:general-linear-symplectic-unitary-tensor-squares`,
`family:su-square`; `family:adjoint-modules`, `family:binary-adjoint`; `family:binary-images`, the simple
twisted products [SteinbergLectures, Thms 41, 43]; `family:representation-reduction`). For `p = 2`, an ambient
module `M` all of whose components are same-factor products `V_a^{(∗)} ⊗ V_a^{(∗)}` of degree two
(nonempty), a factor `a` of special unitary type `SU_n(K/K₀)` for every classical witness, and the
representation `ρ` of `D` on `M` presenting `E₀ = M/M^D` (`W17Cogen.fqOut`):

1. `E₀` is injective over the enveloping algebra `A` of `M` over `F_2` (`IsAInjective`);
2. every simple subquotient `X₁/X₀` of `M` that contains no image of the trivial line, a natural
   module or a dual (`NoTypeSub`) embeds equivariantly into `E₀`.

Why it holds. Over `F_2` the natural module `V` of `SU_n(K/K₀)` is isomorphic to its dual
(`V^* ≅ V^{[f]}` through the Hermitian form, `W19CogenTy.twistDual_conj`, and a Frobenius twist is
isomorphic to `V` over `F_2`), so every component of `M` is isomorphic to
`V ⊗_{F_2} V ≅ ⊕_{j mod 2f} V ⊗_K V^{[j]}` (`W15Cogen.fieldData_twistSplit`): the square
`T = V ⊗_K V` (`j = 0`), the Hermitian adjoint `V ⊗_K V^{[f]} ≅ End_K(V)`, which over `F_2` is two
copies of the Hermitian matrices `H` over `K₀` (`j = f`, `family:binary-images`), and simple
twisted products (other `j`). These three kinds have no common composition factor, so `A` is the
product of their enveloping algebras (two-sided Chinese remainder argument, `family:binary-images`). Hence `E₀ = M/M^D` is a sum of copies of `T` (injective over `End_{K[x]}(T)`,
`family:su-square`, with `K · 1` in the prime-field algebra, `family:su-square`), of the simple
twisted products (a semisimple block), and of `H/K₀ I` (for `n` even: injective,
`family:binary-adjoint` (3); for `n` odd: `H = K₀ I ⊕ H₀`, so the Hermitian part of `M/M^D` is
`H₀ ⊕ H₀`, a sum of simple modules over a semisimple block, and needs no injectivity argument).
Its socle contains `im x ≅ Λ² V` (the socle of `T`), the twisted products, and
`H₀/(H₀ ∩ K₀ I)`; the other composition factors of `M` are the trivial module and
`Γ/im x ≅ V^{[1]}`, which are of type. Here `x = 1 + τ` on `T` and `Γ = ker x` (the symmetric
tensors); the paper writes `A = im x` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:sp-square`), a letter used above for the
enveloping algebra.

Proof (`W21SU/`). Through the classical witness every component of `M` is isomorphic to the
standard model `E = ⊕_{j < e} V ⊗_K V^{[j]}` of `V ⊗_{F_2} V` (`W21CogenSU.exists_shapeIso`: the
basic modules of `IsBasicOf`, `W19CogenTy.twistDual_conj` and an entrywise Frobenius power give
`F_2`-coordinates of `K^n`, and `W15Cogen.twistSplit` splits each component), so `M ≅ E^m`. The
injectivity and the embeddings for `E` are `W21CogenSU.su_std_models` (the injectivity
`W21CogenSU.su_std_isAInjective`, the embeddings `W21CogenSU.su_std_socle`); they pass to
`E^m` and back to `M` (`W21CogenSU.injective_models_of_pow`: same relations, corresponding
denominators, a simple subquotient of `E^m` is isomorphic to one of `E`), the type modules of the
instance pull back to the trivial line and the natural module of `E`
(`W21CogenSU.stdNoType_of_noTypeSub`), and `fqOut I` is `M` with the denominator `M^D`
(`W21CogenSU.models_of_repM`). -/
theorem su_fqOut_injective_models (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime]
    (hp : I.p = 2) (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true ∧ c.length = 2)
    (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hsu : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .SU)
    (ρ : I.grp →* GL (Fin (fqOut I).modI.dim) (ZMod I.p)) (hρ : I.PresRep (fqOut I).modI ρ) :
    IsAInjective I.repM (matRepZ ρ) (I.numOf (fqOut I).modI) (I.denOf (fqOut I).modI) ∧
      ∀ X₁ X₀ : AddSubgroup (Fin I.D → ZMod I.p), IsSimpleAdd I.repM X₁ X₀ →
        NoTypeSub I I.repM X₁ X₀ →
          EmbedsAdd I.repM X₁ X₀ (matRepZ ρ) (I.numOf (fqOut I).modI)
            (I.denOf (fqOut I).modI) :=
  W21CogenSU.models_of_repM I hI (List.filter_eq_self.2 fun c hc => by simp [deg2B, (hZ c hc).2])
    ρ hρ (W21CogenSU.repM_models I hI hp a hZ h2 hsu)

/-- **`W19CogenTy.envCoverK_fqOut_unitary`, from the injective models** (`family:combined-characteristic-two-action`, `family:representation-reduction`): the representation of `D` presenting `fqOut I` (`W11Cogen.shapeOut_facts`) has the
fixed vectors as its invariant denominator; `su_fqOut_injective_models` gives the injectivity and
the embeddings of the non-type simple subquotients of `M`, and `noTypeSub_dualA` excludes type
images from `D(A)/K`; the criterion `envCoverK_of_injective` concludes. -/
theorem envCoverK_fqOut_unitary_of_models (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime]
    (hp : I.p = 2) (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true ∧ c.length = 2)
    (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hsu : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .SU) :
    W18Cogen.EnvCoverK I (fqOut I) := by
  set J := W12Cogen.subInst I (I.shape.filter deg2B) with hJdef
  have hJ : J.Valid := W13Cogen.subInst_valid hI _ fun c hc => List.mem_of_mem_filter hc
  obtain ⟨-, -, -, ρ₀, hpres₀, -, -, -⟩ := W11Cogen.shapeOut_facts J hJ
  set Q := (fqOut I).modI with hQdef
  obtain ⟨ρ, hρ⟩ : ∃ ρ : I.grp →* GL (Fin Q.dim) (ZMod I.p), I.PresRep Q ρ := ⟨ρ₀, hpres₀⟩
  have hlen : Q.act.length = I.gens.length := by
    change (Alg.genMatsL J.p (shDimL J.dims (shapeT J.shape)) J.dims J.gens
      (shapeT J.shape)).length = _
    rw [Alg.genMatsL, List.length_map]
  have hF : ∀ v, v ∈ I.denOf Q ↔ ∀ g, ((ρ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ v = v := by
    intro v
    change v ∈ spanVecs (decFp I.p) Q.dim (fixL I.p Q.dim Q.act) ↔ _
    rw [mem_fixL_iff, fixed_iff_gens I hI Q ρ hρ hlen]
  have hden : IsInv (matRepZ ρ) (I.denOf Q) := by
    intro g v hv
    have hv' := (hF v).1 hv
    change ((ρ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ v ∈ I.denOf Q
    rw [hv' g]
    exact hv
  have hZa : ∀ c ∈ I.shape, ∀ f ∈ c, f.idx = a := fun c hc =>
    ((W12Cogen.blockB_iff a c).1 (hZ c hc).1).2
  have ha : a < I.t := by
    obtain ⟨c, hc, hc2⟩ := h2
    obtain ⟨f, hf⟩ : ∃ f, f ∈ c := List.exists_mem_of_length_pos (by omega)
    rw [← hZa c hc f hf]
    exact hI.factors c hc f hf
  obtain ⟨hinj, hemb⟩ := su_fqOut_injective_models I hI hp a hZ h2 hsu ρ hρ
  exact envCoverK_of_injective (fqOut I) ρ hρ hden hinj hemb (noTypeSub_dualA I hI hp ha hZa hsu)

end GroupIso.W20CogenSU
