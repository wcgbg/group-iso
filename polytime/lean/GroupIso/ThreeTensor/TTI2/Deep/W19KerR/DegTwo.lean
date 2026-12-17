import GroupIso.ThreeTensor.TTI2.Deep.W18KerR.Call
import GroupIso.ThreeTensor.TTI2.Deep.G6.Exit
import GroupIso.ThreeTensor.Alg3.W19KerR.EndT
import GroupIso.ThreeTensor.TTI2.Deep.W20KerR.Layers
import GroupIso.ThreeTensor.TTI2.Deep.W20KerR.Glue

/-!
# The composition factors of the conjugation module occur in degree at most two for `D`

The first of the two steps of "The restriction of `c` to `R`" in the proof of
`tensor:affine-normalization` (`tensor:restriction-c-r`): "By Theorem `thm:large-component`, each
`X_{a,j}`, restricted to `D`, is a direct sum of natural, dual, or Frobenius-twisted natural
modules and trivial modules. Since `Hom_{F_p}(X_{a,j}, X_{a,i}) ≅ X_{a,j}^* ⊗ X_{a,i}`, each of its
composition factors occurs in a tensor product of at most two such natural modules, including
their duals and twists."

* `argM C f ρ k`: the action of the preimage `D̂ ≤ H` of the selected classical product
  (`W12Cubic.Dh`, `W11Deep.InD`) on the argument `V_k`; over `F_p` the natural, dual and twisted
  natural modules of the factors of `D` are the arguments and their contragredients (each factor of
  `D` acts on some argument, through a natural or dual module, `W11Deep.g6_cover`; a twisted
  natural module is isomorphic over `F_p` to the natural module by the Frobenius map of the
  coordinates).
* `kerR_degTwo`: on a call reaching Step G6, every simple subquotient of the conjugation module
  `∏_a End_{F_p}(U_a)` of the original spaces, as a module for `D̂`, on which the kernel `K` of the
  action on the arguments acts trivially, occurs in degree at most two (`Deg2M`) for the modules
  `argM C f ρ k`. Proved by cases on the length of the module list:
  * `deg2M_not_six` (proved): on a call listing three modules the original spaces are the
    arguments (`origIdx f a = a`), and `End(V_a) ≅ V_a ⊗ V_a^*` (`W19KerR.conj_tensor`), so every
    simple subquotient of `∏_a End(V_a)` occurs in some `V_a ⊗ V_a^*` (`W19KerR.deg2M_of_proj`);
  * `kerR_degTwo_six` (proved from `orig_layers`): the same on a call listing six modules,
    where the original spaces `U_a` (modules `3 + a`) differ from the arguments. Over a subgroup
    `E ≤ D̂` covering `D̂` modulo `K`, each `U_a` has a flag whose layers are trivial or
    isomorphic to an argument or its dual (`orig_layers`, in `W20KerR/Glue.lean`); then
    `End(U_a) ≅ U_a ⊗ U_a^*` has its composition factors in the tensor products of two layers
    (`W20KerR.allDeg2_conj`), and the conclusion passes from `E` to `D̂` because `K` acts
    trivially (`W20KerR.deg2M_of_restrict`).

The first sentence of the step (`tensor:restriction-c-r`) is `orig_layers` (`W20KerR/Glue.lean`),
proved from the comparison of the components of the original spaces with the selected classical
product (`W20KerR.le_sup_iSup_of_mod`, `W20KerR.arg_factor`) and Steinberg's theorem
(`W20KerR.nat_iso`), and the reading of `thm:large-component` on the arguments
(`W20KerR.arg_natural`, proved), and the reading of `thm:large-component` on the original spaces,
`W20KerR.orig_blocks` (proved in wave 21).
-/

namespace GroupIso.W19KerR

open Matrix GroupIso.Classical
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W12Glue (OrigInv origSum)
open GroupIso.W18KerR (origConj OrigEnd)

/-- **The action of the preimage `D̂ ≤ H` of the selected classical product on the argument
`V_k`** (`tensor:pairing-map-its-parameters`): the restriction of `ρ_k` to `W12Cubic.Dh C f ρ`. -/
noncomputable abbrev argM (C : ℕ) (f : CallSt) [Fact f.1.field.p.Prime]
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p))
    (k : Fin 3) : ↥(GroupIso.W12Cubic.Dh C f ρ) →* Matrix (Fin (f.1.d k)) (Fin (f.1.d k))
      (ZMod f.1.field.p) :=
  (ρ k).comp (GroupIso.W12Cubic.Dh C f ρ).subtype

/-- **On a call listing three modules, the composition factors of the conjugation module of the
original spaces occur in degree at most two** (`tensor:restriction-c-r`, the case where the original
spaces are the arguments: `Hom_{F_p}(V_a, V_a) ≅ V_a ⊗ V_a^*`). If the module list does not have
length six, `origIdx f a = a`, and every simple subquotient of `∏_{a<3} End_{F_p}(V_a)`, as a
module for any group acting through the arguments, here the preimage `D̂` of the selected classical
product, is isomorphic to a simple subquotient of `V_a ⊗ V_a^*` for some `a` (`conj_tensor`,
`deg2M_of_proj`). -/
theorem deg2M_not_six (C : ℕ) (f : CallSt) (h6 : f.1.dims.length ≠ 6) [Fact f.1.field.p.Prime]
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)))
    {N P : Submodule (ZMod (pOf f)) (OrigEnd f)}
    (hs : IsSimpleSubquot ((origConj f ρ).comp (GroupIso.W12Cubic.Dh C f ρ).subtype) N P) :
    Deg2M (d := fun k => f.1.d k) (argM C f ρ)
      ((origConj f ρ).comp (GroupIso.W12Cubic.Dh C f ρ).subtype) N P := by
  have hidx : ∀ a : Fin 3, origIdx f a = a := fun a => by simp [origIdx, h6]
  let M : (i : ℕ) → ↥(GroupIso.W12Cubic.Dh C f ρ) →*
      Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)) :=
    fun i => (ρ i).comp (GroupIso.W12Cubic.Dh C f ρ).subtype
  choose π hπi hπe using fun a : Fin 3 => conj_tensor_idx (d := fun i => f.1.d i) M (hidx a)
  refine deg2M_of_proj (argM C f ρ) _ (fun a => (π a).comp (LinearMap.proj a))
    (fun a g x => ?_) (fun x hx => funext fun a => hπi a (by simpa using hx a)) hs
  show π a ((origConj f ρ (g : f.1.H) x) a) = _
  rw [origConj, GroupIso.W18KerR.conjRep_apply]
  exact hπe a g (x a)

/-- **The composition factors of the conjugation module of the original spaces on which the
kernel on the arguments acts trivially occur in degree at most two for the selected classical
product, on a call listing six modules** (the first step of "The restriction of `c` to `R`" in
the proof of `tensor:affine-normalization`, `tensor:restriction-c-r`, from `thm:large-component`, applied to the image of `H` on the original spaces `U_0 ⊕ U_1 ⊕ U_2`,
compared with the selected classical product `D` built from the arguments).

There is `C₁` such that for every threshold constant `C ≥ C₁`, on every call `f` listing six
modules (the arguments and the original spaces `U_a`, modules `3 + a`) with the
hypotheses of `W18KerR.kerR_insertion` (the invariant `TInv`, the original spaces listed with
`d₀ = 2 Σ_a dim U_a`, the invariant `W13Glue.KerI`, initialized, `N ≠ 0`, irreducible primitive
arguments, failing the reset test, Step G5 not applicable, three large classical components), for
every representation `ρ` with the listed matrices: every simple subquotient `N/P` of the
conjugation module `∏_{a<3} End_{F_p}(U_a)` (`W18KerR.origConj`) as a module for the preimage
`D̂ ≤ H` of the selected classical product (`W12Cubic.Dh`), on which every element of `H` acting
trivially on the three arguments acts trivially, occurs in degree at most two (`Deg2M`): it is
trivial, or isomorphic to a simple subquotient of an argument `V_k` or of its contragredient
`V_k^*` (restricted to `D̂`), or of a tensor product of two such.

Proof, following `tensor:restriction-c-r`: by `orig_layers` (the first sentence, `tensor:restriction-c-r`) there
is `E ≤ D̂` covering `D̂` modulo the kernel `K` on the arguments, over which each `U_a` has a flag
with trivial and natural layers. Since `K` acts trivially on `N/P` and on the arguments, `N/P`
is a simple subquotient for `E`, and occurrence in degree at most two passes from `E` to `D̂`
(`W20KerR.isSimple_restrict`, `W20KerR.deg2M_of_restrict`). For `E`, the simple subquotients of
`∏_a End(U_a)` are those of the factors (`W20KerR.allDeg2_of_proj`), and those of
`End(U_a) ≅ U_a ⊗ U_a^*` occur in the tensor products of two layers of the flag
(`Hom(X_{a,j}, X_{a,i}) ≅ X_{a,j}^* ⊗ X_{a,i}`, `tensor:restriction-c-r`; `W20KerR.allDeg2_conj`). -/
theorem kerR_degTwo_six : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt),
    TInv R f → f.1.dims.length = 6 → OrigInv f →
    (Initialized f → ¬ ZeroN f → origDim f = 2 * origSum f) →
    GroupIso.W13Glue.KerI f →
    Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → (∀ k < 3, PrimArg f k) →
    ¬ SmallerNow f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    ∀ [Fact f.1.field.p.Prime]
      (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
      f.1.RepOK (decFp (pOf f)) ρ →
      ∀ N P : Submodule (ZMod (pOf f)) (OrigEnd f),
        IsSimpleSubquot ((origConj f ρ).comp (GroupIso.W12Cubic.Dh C f ρ).subtype) N P →
        (∀ h : f.1.H, (∀ k < 3, ρ k h = 1) → ∀ x ∈ N, origConj f ρ h x - x ∈ P) →
        Deg2M (d := fun k => f.1.d k) (argM C f ρ)
          ((origConj f ρ).comp (GroupIso.W12Cubic.Dh C f ρ).subtype) N P := by
  obtain ⟨C₁, hL⟩ := orig_layers
  refine ⟨C₁, fun C hC R f hT h6 hO hD hK hi hz hirr hprim hsm hg5 hG5 hG2 _ ρ hρ N P hs hk => ?_⟩
  obtain ⟨E, hED, hcov, hfl⟩ := hL C hC R f hT h6 hO hD hK hi hz hirr hprim hsm hg5 hG5 hG2 ρ hρ
  set D := GroupIso.W12Cubic.Dh C f ρ with hDdef
  let ι : ↥E →* ↥D := Subgroup.inclusion hED
  have hcov' : ∀ g : D, ∃ e : E, (∀ k : Fin 3, argM C f ρ k ((ι e)⁻¹ * g) = 1) ∧
      ∀ x ∈ N, ((origConj f ρ).comp D.subtype) ((ι e)⁻¹ * g) x - x ∈ P := by
    intro g
    obtain ⟨e, heE, he⟩ := hcov g g.2
    refine ⟨⟨e, heE⟩, fun k => he k k.2, fun x hx => hk _ (fun k hk' => he k hk') x hx⟩
  refine GroupIso.W20KerR.deg2M_of_restrict ι _ hs hcov' ?_
  have hs' := GroupIso.W20KerR.isSimple_restrict ι _ hs fun g => (hcov' g).imp fun _ h => h.2
  refine (?_ : GroupIso.W20KerR.AllDeg2 _ _) N P hs'
  -- the factors `End(U_a)`
  let τ : (a : Fin 3) → ↥E →* Matrix (Fin (f.1.d (origIdx f a))) (Fin (f.1.d (origIdx f a)))
      (ZMod (pOf f)) := fun a => (ρ (origIdx f a)).comp E.subtype
  refine GroupIso.W20KerR.allDeg2_of_proj _ (fun a => GroupIso.W20KerR.bRep (τ a) (τ a))
    (fun a => LinearMap.proj a) (fun a g x => ?_) (fun x hx => funext hx) (fun a => ?_)
  · show (origConj f ρ (g : f.1.H) x) a = τ a g * x a * τ a g⁻¹
    rw [origConj, GroupIso.W18KerR.conjRep_apply]
    rfl
  obtain ⟨n, Fl, h0, htop, hmono, hinv, hlay⟩ := hfl a
  refine GroupIso.W20KerR.allDeg2_conj (τ a) Fl n h0 htop hmono
    (fun i hi g v hv => hinv i hi g g.2 v hv) fun i hi => ?_
  rcases hlay i hi with htr | ⟨k, b, φ, h1, h2, h3, h4⟩
  · exact Or.inl fun g v hv => htr g g.2 v hv
  · refine Or.inr ⟨k, b, φ, h1, h2, h3, fun g v => ?_⟩
    have e : GroupIso.W20KerR.slotMat ((argM C f ρ k).comp ι) b g =
        (if b then dualMat (ρ k) else ρ k) (g : f.1.H) := by
      cases b <;> rfl
    rw [e]
    exact h4 g g.2 v

/-- **The composition factors of the conjugation module of the original spaces on which the
kernel on the arguments acts trivially occur in degree at most two for the selected classical
product** (the first step of "The restriction of `c` to `R`" in the proof of
`tensor:affine-normalization`, `tensor:restriction-c-r`). The hypotheses are those of
`kerR_degTwo_six` without the length of the module list. Proof: on a call listing six modules this
is `kerR_degTwo_six`; otherwise the original spaces are the arguments, `deg2M_not_six`. -/
theorem kerR_degTwo : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt),
    TInv R f → OrigInv f → (Initialized f → ¬ ZeroN f → origDim f = 2 * origSum f) →
    GroupIso.W13Glue.KerI f →
    Initialized f → ¬ ZeroN f → (∀ k < 3, IrredArg f k) → (∀ k < 3, PrimArg f k) →
    ¬ SmallerNow f → GroupIso.W6Deep.g5A C f = none →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    ∀ [Fact f.1.field.p.Prime]
      (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
      f.1.RepOK (decFp (pOf f)) ρ →
      ∀ N P : Submodule (ZMod (pOf f)) (OrigEnd f),
        IsSimpleSubquot ((origConj f ρ).comp (GroupIso.W12Cubic.Dh C f ρ).subtype) N P →
        (∀ h : f.1.H, (∀ k < 3, ρ k h = 1) → ∀ x ∈ N, origConj f ρ h x - x ∈ P) →
        Deg2M (d := fun k => f.1.d k) (argM C f ρ)
          ((origConj f ρ).comp (GroupIso.W12Cubic.Dh C f ρ).subtype) N P := by
  obtain ⟨C₁, h⟩ := kerR_degTwo_six
  refine ⟨C₁, fun C hC R f hT hO hD hK hi hz hirr hprim hsm hg5 hG5 hG2 _ ρ hρ N P hs hk => ?_⟩
  by_cases h6 : f.1.dims.length = 6
  · exact h C hC R f hT h6 hO hD hK hi hz hirr hprim hsm hg5 hG5 hG2 ρ hρ N P hs hk
  · exact deg2M_not_six C f h6 ρ hs

end GroupIso.W19KerR
