import GroupIso.Classical.Alg.Cogen.W20.AdjFK
import GroupIso.Classical.Alg.Cogen.W20.AdjSemi

/-!
# One adjoint component of a special linear factor: maps from the dual of `A_ρ`

A helper for `W17Cogen.envCoverK_fqOut_adjoint` (`family:matrix-enveloping-algebras-injective-quotients`, `family:combined-characteristic-two-action`, `family:representation-reduction`),
namespace `GroupIso.W20CogenSL`. For the single component `V^δ ⊗ V^{!δ}` of a special linear
factor in characteristic two (`adjJ`, field data `SqData`), `D(A_ρ)` maps to `M` modulo `M^D` as
required by `EnvCovM` (`envCovM_adj`). The maps:

* `f ↦ piYA Y f ∈ gl_n(L) ⊆ M` for `Y ∈ gl_n(L)`: the injective `gl_n/KI` (for odd `n`, `sl_n`) of
  the simple type `sl_n/KI` (`family:chain-injectives`), mapped into `gl_n` modulo its scalar socle; they
  are equivariant modulo the scalars `KI = M^D` (`piYA_equivariant`, `family:representation-reduction`: "first
  quotient by its entire scalar socle");
* the coordinates of a section of the twisted part (`exists_twistedMapsA`; the identity maps of
  the simple twisted products, `family:representation-reduction`).

Their common kernel modulo `M^D` consists of the `f` vanishing on the chain blocks `R`
(`fKA_eq_zero_of_scalar`) and killed by `1 - e`; by the decomposition
`a = ε(a) e + lift(a|_{gl} - ε(a)) + a (1 - e)` (`elemA_decomp`) such an `f` is `ε ⊗ f(e)`, a fixed
vector of `D(A_ρ)`: the common trivial-type socle of `I_triv` (`family:binary-images`, where with one
chain the trace relation identifies `I_triv/(KI/P_*)` with `gl_n/KI`), the image of the trivial
line. The type images are killed: `M/M^D` has no type submodules (`adj_kill`).

All proved; the cited inputs are those of `AdjElem.lean` and `AdjSemi.lean`.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [CharP L (adjJ I a δ t₁ t₂).p]
  [Algebra (ZMod I.p) L]

local notation "𝒜" => adjJ I a δ t₁ t₂

variable (hp : I.p = 2) (S : SqData (adjJ I a δ t₁ t₂) a L)

include hp in
/-- **An element of the common kernel is a fixed vector**: if `f` vanishes on the chain blocks
and is killed by `1 - e`, then `g f = f` for all `g`. -/
theorem fixed_of_kernel {w : DualA 𝒜} (hfK : fKA hp S w = 0) (h1e : (1 - eS hp S) • w = 0)
    (g : (𝒜).grp) : σA 𝒜 g w = w := by
  have key : ∀ x : kD 𝒜, w.toDual (elemA x) = augA x • w.toDual (eS hp S) := by
    intro x
    have h3 : w.toDual (elemA x * (1 - eS hp S)) = 0 := by
      have := congrArg (fun w' : DualA 𝒜 => w'.toDual (elemA x)) h1e
      simpa [DualReg.smul_apply] using this
    conv_lhs => rw [elemA_decomp hp S x]
    rw [map_add, map_add, h3, fKA_eq_zero hp S hfK, add_zero, add_zero, map_smul]
  refine DualReg.ext fun c => ?_
  obtain ⟨x, rfl⟩ := elemA_surj c
  rw [σA_apply, DualReg.smul_apply, elemA_of, elemA_mul, key, key, map_mul, augA_of, mul_one]

include hp S in
/-- **The adjoint component** (`family:combined-characteristic-two-action`, `family:representation-reduction`): maps from `D(A_ρ)` as in
`EnvCovM`. -/
theorem envCovM_adj (hJ : (𝒜).Valid) : EnvCovM 𝒜 := by
  classical
  obtain ⟨πW, hπWe, hπWk, hπW0⟩ := exists_twistedMapsA hp S
  let ι := Matrix (Fin S.n) (Fin S.n) L ⊕ Fin (𝒜).D
  let πA : ι → (DualA 𝒜 →+ (Fin (𝒜).D → ZMod I.p)) := fun i =>
    match i with
    | Sum.inl Y => (emb0A S).comp (piYA hp S Y)
    | Sum.inr b => πW b
  have hπA : ∀ i g w, πA i (σA 𝒜 g w) - (𝒜).repM g (πA i w) ∈ fixM 𝒜 := by
    rintro (Y | b) g w
    · change emb0A S (piYA hp S Y (σA 𝒜 g w)) - (𝒜).repM g (emb0A S (piYA hp S Y w)) ∈ _
      obtain ⟨c, hc⟩ := piYA_equivariant hp S Y g w
      rw [emb0A_repM, ← map_sub, hc]
      exact emb0A_scalar_mem S c
    · change πW b (σA 𝒜 g w) - (𝒜).repM g (πW b w) ∈ _
      rw [hπWe, sub_self]
      exact zero_mem _
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let π : Fin (Fintype.card ι) → (DualA 𝒜 →+ (Fin (𝒜).D → ZMod I.p)) := fun k => πA (eι.symm k)
  have hπ : ∀ k g w, π k (σA 𝒜 g w) - (𝒜).repM g (π k w) ∈ fixM 𝒜 := fun k => hπA _
  refine ⟨Fintype.card ι, π, hπ, fun w hw => ?_, fun k w hw => ?_⟩
  · -- the common kernel consists of fixed vectors
    have hw' : ∀ i, πA i w ∈ fixM 𝒜 := fun i => by
      have := hw (eι i)
      simpa [π] using this
    have hY : ∀ Y, ∃ c : L, piYA hp S Y w = c • 1 := by
      intro Y
      obtain ⟨-, c, hc⟩ := psiMA_of_fixM hp S (hw' (Sum.inl Y))
      refine ⟨c, ?_⟩
      change psiMA S (emb0A S (piYA hp S Y w)) ⟨0, S.hf1⟩ = c • 1 at hc
      rwa [psiMA_emb0A, Pi.single_eq_same] at hc
    have hW : ∀ b, πW b w = 0 := by
      intro b
      have h1 := (psiMA_of_fixM hp S (hw' (Sum.inr b))).1
      have := eq_emb0A_of_psi S (c := 0) h1 (by rw [zero_smul]; exact hπW0 b w)
      rw [zero_smul, map_zero] at this
      exact this
    have hfix := fixed_of_kernel hp S (fKA_eq_zero_of_scalar hp S hY) (hπWk w hW)
    -- a fixed vector is the image of the trivial line
    have hcomm : ∀ (g : (𝒜).grp) (r : ZMod I.p), σA 𝒜 g (r • w) = r • w := by
      intro g r
      conv_rhs => rw [← hfix g]
      refine DualReg.ext fun c => ?_
      simp [σA_apply, DualReg.smul_apply, DualReg.fsmul_apply]
    let X : (Fin ((𝒜).udim none) → ZMod I.p) →+ DualA 𝒜 :=
      { toFun := fun t => (∑ i, t i) • w
        map_zero' := by simp
        map_add' := fun t t' => by simp [add_smul, Finset.sum_add_distrib] }
    refine AddSubgroup.subset_closure ⟨none, (fun u hu => by cases hu), X, fun g x => ?_,
      fun _ => 1, ?_⟩
    · have h1 : (((𝒜).kerTypeRep none g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x = x := by
        change ((1 : GL (Fin 1) (ZMod I.p)) : Matrix _ _ (ZMod I.p)) *ᵥ x = x
        simp
      rw [h1]
      exact (hcomm g _).symm
    · change w = (∑ _i : Fin 1, (1 : ZMod I.p)) • w
      simp
  · -- the type images are killed
    obtain ⟨τ, hτ, X, hX, x, rfl⟩ := hw
    refine adj_kill hp S hJ τ hτ ((π k).comp X) (fun g x' => ?_) x
    simp only [AddMonoidHom.comp_apply, hX]
    exact hπ k g (X x')

end GroupIso.W20CogenSL
