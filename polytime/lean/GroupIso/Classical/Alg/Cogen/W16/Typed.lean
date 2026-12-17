import GroupIso.Classical.Alg.Cogen.W12.Glue
import GroupIso.Classical.Alg.Cogen.W12.SepBlock
import GroupIso.Classical.Alg.Cogen.W16.TypeCore
import GroupIso.Classical.Alg.Cogen.W17.FixSpec
import GroupIso.Classical.Alg.Cogen.W17.Steps

/-!
# The characteristic-two target model for the components of one factor, given the types

A sub-step of `W14Cogen.factorEnvCover_alg` (`family:combined-characteristic-two-action`, `family:representation-reduction`, `family:binary-target-models`),
namespace `GroupIso.W16Cogen`: `factorEnvCover_typed`, the same computation when the classical
types of the factors are given as an additional input, one pair of bits
(`Deg2.ClassicalType.equivBool`) per factor, correct for every classical witness. The types are
computed in polynomial time by `W16Cogen.typesAlg` (`TypeAlg.lean`, the type test of
`LC.classical_form` on the natural matrices of the factors, `matrix:local-structural-input-its-construction`), and
`factorEnvCover_alg` is proved from `factorEnvCover_typed` and `typesAlg` in `W14/FacStep.lean`.

The type is needed first because the target models depend on it (the table of `family:binary-target-models`, `SqKind.Allowed`): `T, T/A` for special linear and unitary factors, `T/Kω, T/A, I_0`
for symplectic factors, `T/Kω` for orthogonal factors; the explicit models of
`family:binary-images` are `family:gl-square`, `family:sp-injectives`, `family:su-square` and
`family:orthogonal-image`, one per type.

`factorEnvCover_typed` is proved (wave 17) by a dispatch on the type of the factor of the block
(`typedAlg`, read from the list of types at the index of the first factor, `firstIdx`):

* special linear: the answer is `W17Cogen.fqOut`, the degree-two part `M₂` of `M` modulo its fixed
  vectors (`Classical/Alg/Cogen/W17/FixOut.lean`, in polynomial time); it is a characteristic-two
  target model with vanishing first cohomology (`W17Cogen.twoTargetFacts_fqOut`,
  `W17/FixSpec.lean`, proved), and the maps from `D(A_ρ)` are supplied by
  `W17Cogen.envCover0_fqOut_linear` (`W17/Steps.lean`);
* unitary, symplectic, orthogonal: the algorithm
  `W17Cogen.factorEnvCover_type` (`W17/Steps.lean`).
-/

namespace GroupIso.W16Cogen

open GroupIso.Classical GroupIso.W9Cogen GroupIso.Deg2 Turing.MultiTapeTM

/-! ### The dispatch on the type -/

/-- The index of the first factor of the first component of the shape (`0` if there is none). -/
def firstIdx (I : ReprRedInst) : ℕ := ((I.shape.getD 0 []).getD 0 ⟨0, false, 0⟩).idx

/-- `firstIdx` on tuples. -/
def firstIdxT (t : ReprRedInst.Tuple) : ℕ := ((t.2.2.2.1.getD 0 []).getD 0 (0, false, 0)).1

theorem firstIdx_eq (I : ReprRedInst) : firstIdx I = firstIdxT (ReprRedInst.equivTuple I) := by
  unfold firstIdx firstIdxT
  change _ = (((I.shape.map (List.map fun f => (f.idx, f.dual, f.twist))).getD 0 []).getD 0
    (0, false, 0)).1
  rcases I.shape with _ | ⟨c, Z⟩
  · rfl
  · rcases c with _ | ⟨f, c⟩ <;> rfl

theorem firstIdxT_polyTime : ComputableInPolyTime firstIdxT Alg.encTI encUnary := by
  have h0 : ComputableInPolyTime (fun t : ReprRedInst.Tuple => t.2.2.2.1) Alg.encTI
      (encList (encList W5Cogen.encF3)) := by polytime
  have h1 : ComputableInPolyTime (fun y : List (List (ℕ × Bool × ℕ)) => y.getD 0 [])
      (encList (encList W5Cogen.encF3)) (encList W5Cogen.encF3) := by polytime
  have h2 : ComputableInPolyTime (fun y : List (ℕ × Bool × ℕ) => y.getD 0 (0, false, 0))
      (encList W5Cogen.encF3) W5Cogen.encF3 := by polytime
  have h3 : ComputableInPolyTime (fun f : ℕ × Bool × ℕ => f.1) W5Cogen.encF3 encUnary := by polytime
  exact h3.comp (g := fun t : ReprRedInst.Tuple => (t.2.2.2.1.getD 0 []).getD 0 (0, false, 0))
    (h2.comp (g := fun t : ReprRedInst.Tuple => t.2.2.2.1.getD 0 [])
      (h1.comp (g := fun t : ReprRedInst.Tuple => t.2.2.2.1) h0))

theorem getD_bits_polyTime : ComputableInPolyTime
    (fun y : List (Bool × Bool) × ℕ => y.1.getD y.2 (false, false))
    (encPair (encList (encPair encBool encBool)) encUnary) (encPair encBool encBool) := by
  polytime

theorem firstIdx_polyTime : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
    firstIdx x.1) (encPair ReprRedInst.enc W4Cogen.encFD) encUnary := by
  have hin : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
      ReprRedInst.equivTuple x.1) (encPair ReprRedInst.enc W4Cogen.encFD) Alg.encTI :=
    (ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]).comp
      (ComputableInPolyTime.fst _ _)
  have hT := firstIdxT_polyTime
  rw [show (fun x : ReprRedInst × W4Cogen.FieldData => firstIdx x.1) =
    fun x => firstIdxT (ReprRedInst.equivTuple x.1) from funext fun x => firstIdx_eq x.1]
  exact hT.comp (g := fun x : ReprRedInst × W4Cogen.FieldData => ReprRedInst.equivTuple x.1) hin

/-- If every component lies in the block of `a` and there is a component, `firstIdx I = a`. -/
theorem firstIdx_of_block {I : ReprRedInst} {a : ℕ}
    (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true) (hne : I.shape ≠ []) : firstIdx I = a := by
  obtain ⟨c, Z, hcZ⟩ := List.exists_cons_of_ne_nil hne
  have hc := (W12Cogen.blockB_iff a c).1 (hZ c (by rw [hcZ]; exact List.mem_cons_self))
  obtain ⟨f, c', rfl⟩ := List.exists_cons_of_ne_nil hc.1
  unfold firstIdx
  rw [hcZ, List.getD_cons_zero, List.getD_cons_zero]
  exact hc.2 f List.mem_cons_self

/-- **The answer by type**: the type bits of the first factor select the degree-two part modulo its
fixed vectors (`W17Cogen.fqOut`, special linear) or the algorithms for the other types. -/
noncomputable def typedAlg (tSU tSp tOm : ReprRedInst × W4Cogen.FieldData → ReprRedOut)
    (x : (ReprRedInst × W4Cogen.FieldData) × List (Bool × Bool)) : ReprRedOut :=
  if (x.2.getD (firstIdx x.1.1) (false, false)).1 then
    (if (x.2.getD (firstIdx x.1.1) (false, false)).2 then tOm x.1 else tSp x.1)
  else (if (x.2.getD (firstIdx x.1.1) (false, false)).2 then tSU x.1 else W17Cogen.fqOut x.1.1)

theorem typedAlg_polyTime {tSU tSp tOm : ReprRedInst × W4Cogen.FieldData → ReprRedOut}
    (hSU : ComputableInPolyTime tSU (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc)
    (hSp : ComputableInPolyTime tSp (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc)
    (hOm : ComputableInPolyTime tOm (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc) :
    ComputableInPolyTime (typedAlg tSU tSp tOm)
      (encPair (encPair ReprRedInst.enc W4Cogen.encFD) (encList (encPair encBool encBool)))
      ReprRedOut.enc := by
  have hfst : ComputableInPolyTime
      (fun x : (ReprRedInst × W4Cogen.FieldData) × List (Bool × Bool) => x.1)
      (encPair (encPair ReprRedInst.enc W4Cogen.encFD) (encList (encPair encBool encBool)))
      (encPair ReprRedInst.enc W4Cogen.encFD) := ComputableInPolyTime.fst _ _
  have hidx := firstIdx_polyTime.comp
    (g := fun x : (ReprRedInst × W4Cogen.FieldData) × List (Bool × Bool) => x.1) hfst
  have hb : ComputableInPolyTime
      (fun x : (ReprRedInst × W4Cogen.FieldData) × List (Bool × Bool) =>
        x.2.getD (firstIdx x.1.1) (false, false))
      (encPair (encPair ReprRedInst.enc W4Cogen.encFD) (encList (encPair encBool encBool)))
      (encPair encBool encBool) := by
    exact getD_bits_polyTime.comp
      (g := fun x : (ReprRedInst × W4Cogen.FieldData) × List (Bool × Bool) =>
      (x.2, firstIdx x.1.1)) ((ComputableInPolyTime.snd _ _).prod hidx)
  have hb1 := (ComputableInPolyTime.fst _ _).comp (g := fun x : (ReprRedInst × W4Cogen.FieldData) ×
    List (Bool × Bool) => x.2.getD (firstIdx x.1.1) (false, false)) hb
  have hb2 := (ComputableInPolyTime.snd _ _).comp (g := fun x : (ReprRedInst × W4Cogen.FieldData) ×
    List (Bool × Bool) => x.2.getD (firstIdx x.1.1) (false, false)) hb
  have hfq := W17Cogen.fqOut_polyTime.comp
    (g := fun x : (ReprRedInst × W4Cogen.FieldData) × List (Bool × Bool) => x.1) hfst
  exact ComputableInPolyTime.ite hb1
    (ComputableInPolyTime.ite hb2 (hOm.comp (g := fun x : (ReprRedInst × W4Cogen.FieldData) ×
      List (Bool × Bool) => x.1) hfst) (hSp.comp (g := fun x : (ReprRedInst × W4Cogen.FieldData) ×
      List (Bool × Bool) => x.1) hfst))
    (ComputableInPolyTime.ite hb2 (hSU.comp (g := fun x : (ReprRedInst × W4Cogen.FieldData) ×
      List (Bool × Bool) => x.1) hfst) hfq)

/-- **The characteristic-two target model for the components of one factor, given the classical
types of the factors** (`family:combined-characteristic-two-action`, `family:representation-reduction`, `family:binary-target-models`). For `p = 2`, given the field
data of the factors (`W4Cogen.FieldDataOK`) and a list `tys` whose entry `i` is the classical type
of the factor `i` for every classical witness, and an ambient module `M` of degree two all of whose
components belong to the block of one factor `a` (nonempty, with all factors of index `a`), with
at least one component of degree two, compute an answer `E₀` that is a characteristic-two target
model in explicit coordinates with vanishing first cohomology (`W8Cogen.TwoTargetFacts`), together
with finitely many maps `π_k : D(A_ρ) → E₀` from the dual of the enveloping algebra of `M`,
compatible with `D`, that send the fixed vectors of `D(A_ρ)` into the denominator and whose common
kernel lies in the span of the images of the trivial line, the natural modules of the factors and
their duals (`W12Cogen.EnvCover0`).

This is `W14Cogen.factorEnvCover_alg` with the additional input `tys`; it follows from it (ignore
`tys`), and conversely `factorEnvCover_alg` follows from it with `tys = typesAlg` (`W14/FacStep`).

Proof (wave 17): the factor `a` of the block is the factor of the first component
(`firstIdx_of_block`), and its type, the same for every classical witness, is read from `tys`
(`typedAlg`). For a special linear factor the answer is the degree-two part modulo its fixed
vectors, `W17Cogen.fqOut` ("On a nonorthogonal nontrivial injective in `I_rem` use its identity
map [...] for special linear groups the intermediate-group assertion of Lemma `family:finite-gl`
gives the same vanishing. For adjoint modules modulo scalar subspaces, also use Lemmas
`family:trivial-h2` and `family:quotient-cocycles`", `family:representation-reduction`):
`W17Cogen.twoTargetFacts_fqOut` gives the target facts, and the sub-step
`W17Cogen.envCover0_fqOut_linear` the maps from `D(A_ρ)` (the injective summands of `D(A_ρ)`,
`family:binary-images`, `family:combined-characteristic-two-action`). For the three other types it is the algorithmic
sub-step `W17Cogen.factorEnvCover_type`. -/
theorem factorEnvCover_typed :
    ∃ tgt : (ReprRedInst × W4Cogen.FieldData) × List (Bool × Bool) → ReprRedOut,
      ComputableInPolyTime tgt
        (encPair (encPair ReprRedInst.enc W4Cogen.encFD) (encList (encPair encBool encBool)))
        ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData) (tys : List (Bool × Bool)), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd →
          (∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
            ∀ (i : ℕ) (hi : i < I.t),
              tys.getD i (false, false) = ClassicalType.equivBool (clKind (Fs ⟨i, hi⟩).form)) →
          I.p = 2 → ∀ a : ℕ,
            (∀ c ∈ I.shape, W12Cogen.blockB a c = true) → (∃ c ∈ I.shape, c.length = 2) →
            W8Cogen.TwoTargetFacts I (tgt ((I, fd), tys)) ∧
              W12Cogen.EnvCover0 I (tgt ((I, fd), tys)) := by
  obtain ⟨tSU, hSU, sSU⟩ := W17Cogen.factorEnvCover_type .SU (by decide)
  obtain ⟨tSp, hSp, sSp⟩ := W17Cogen.factorEnvCover_type .Sp (by decide)
  obtain ⟨tOm, hOm, sOm⟩ := W17Cogen.factorEnvCover_type .Omega (by decide)
  refine ⟨typedAlg tSU tSp tOm, typedAlg_polyTime hSU hSp hOm, fun I fd tys hI => ?_⟩
  have := Fact.mk hI.prime
  intro hfd htys hp a hZ h2
  obtain ⟨c₀, hc₀, hc₀2⟩ := h2
  have hfirst : firstIdx I = a := firstIdx_of_block hZ (List.ne_nil_of_mem hc₀)
  -- the factor `a` exists, and its type is read from `tys`
  have ha : a < I.t := by
    have hb₀ := (W12Cogen.blockB_iff a c₀).1 (hZ c₀ hc₀)
    obtain ⟨f, L, hfL⟩ := List.exists_cons_of_ne_nil hb₀.1
    have hf : f ∈ c₀ := by rw [hfL]; exact List.mem_cons_self
    rw [← hb₀.2 f hf]
    exact hI.factors _ hc₀ f hf
  set τ := ClassicalType.equivBool.symm (tys.getD a (false, false)) with hτ
  have hb : tys.getD a (false, false) = ClassicalType.equivBool τ := by
    rw [hτ, Equiv.apply_symm_apply]
  have hkind : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp),
      I.ClassicalWitness Fs Φ → ∀ ha' : a < I.t, clKind (Fs ⟨a, ha'⟩).form = τ := by
    intro Fs Φ hw ha'
    exact ClassicalType.equivBool.injective ((htys Fs Φ hw a ha').symm.trans hb)
  have h2 : ∃ c ∈ I.shape, c.length = 2 := ⟨c₀, hc₀, hc₀2⟩
  cases hτ' : τ with
  | SL =>
    rw [hτ'] at hb
    have halg : typedAlg tSU tSp tOm ((I, fd), tys) = W17Cogen.fqOut I := by
      unfold typedAlg; simp only [hfirst, hb]; rfl
    rw [halg]
    exact ⟨W17Cogen.twoTargetFacts_fqOut I hI hp a hZ (hτ' ▸ hkind),
      W17Cogen.envCover0_fqOut_linear I hI hp a hZ h2 (hτ' ▸ hkind)⟩
  | SU =>
    rw [hτ'] at hb
    have halg : typedAlg tSU tSp tOm ((I, fd), tys) = tSU (I, fd) := by
      unfold typedAlg; simp only [hfirst, hb]; rfl
    rw [halg]
    exact sSU I fd hI hfd hp a hZ h2 (hτ' ▸ hkind)
  | Sp =>
    rw [hτ'] at hb
    have halg : typedAlg tSU tSp tOm ((I, fd), tys) = tSp (I, fd) := by
      unfold typedAlg; simp only [hfirst, hb]; rfl
    rw [halg]
    exact sSp I fd hI hfd hp a hZ h2 (hτ' ▸ hkind)
  | Omega =>
    rw [hτ'] at hb
    have halg : typedAlg tSU tSp tOm ((I, fd), tys) = tOm (I, fd) := by
      unfold typedAlg; simp only [hfirst, hb]; rfl
    rw [halg]
    exact sOm I fd hI hfd hp a hZ h2 (hτ' ▸ hkind)

end GroupIso.W16Cogen
