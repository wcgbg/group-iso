import GroupIso.Deg2.W5Cl.FixedFinal
import GroupIso.Deg2.W5Cl.FixedPolyTime
import GroupIso.Deg2.W5Cl.Index
import GroupIso.Deg2.W6Cl.ShiftMain
import GroupIso.Deg2.W6Cl.ShiftPolyTime
import GroupIso.Deg2.W7ClTwo.Glue

/-!
# The ambient matrix step of the classical solver: its parts

The parts of Subsubsection `family:projected-equation-construction` into
which `Deg2.W3Cl.cl_ambient` is reduced (`W5Cl/Glue.lean`), following the paper:

* `cl_ambient_two` (reduced, `W7ClTwo/Glue.lean`): the whole ambient step in characteristic `2`,
  where the matrix and quadratic equations are solved together (`family:projected-equation-construction`).
  Lean also handles the additive residual for its extra `I_0` coordinates.
  `W7ClTwo.two_model_ambient` solves the comparison on the target
  coordinates, in the ambient group `W7ClTwo.qInv` (which also preserves the `D`-invariant
  quadratic forms), whose index over `D` is bounded by the budget (`W7ClTwo.qInv_index_of_valid`,
  proved, `family:derived-filter-construction`);
* `odd_shifts` (proved, `W6Cl/ShiftMain.lean`): in odd characteristic, the scalar-shift tuples
  (`family:projected-equation-construction`, with `family:scalar-shifts`): a list of shifts in the correlated scalar
  subspace `C` containing every shift realized by an element of `D`;
* `odd_fixed`: in odd characteristic, the complete solution coset of one fixed-shift branch in
  the ambient group `gInv` (`family:projected-equation-construction`), by matrix tuple congruence on `W⁺`
  using `matrix_tuple_coset_odd` (`W5Cl/OddMTC.lean`). It applies the reduction of `4.2,
  the semisimple algorithm `W7ClOdd.ssq_odd` (`linear:represented-algebra-outputs`), and the radical lift
  (`linear:represented-algebra-outputs`);
* `gInv_index` (proved, `W5Cl/Index.lean`): in odd characteristic, `D` has index at most the
  budget in `gInv` (`family:derived-filter-construction`).

Inputs of `odd_shifts` and `odd_fixed`: an instance `J`, the answer `o` of
`family:representation-reduction`, and two vectors in the flattened coordinates of the target model
of `o` (`ModelPres.unflat`).
-/

namespace GroupIso.W5Cl

open Matrix Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2 GroupIso.Deg2.Cl GroupIso.Deg2.W3Cl

/-- **Steps C3–C4, the ambient matrix step in characteristic `2`** (`family:projected-equation-construction`). For each fixed shift, `cor:form-tuples-char2` solves the augmented matrix and quadratic tuples simultaneously. The statement of `Deg2.W3Cl.cl_ambient` restricted to
`p = 2`. Proved by `W7ClTwo.cl_ambient_two_of_model` using
`W7ClTwo.two_model_ambient` on the coordinates of the target model (`family:projected-equation-construction`), whose
cosets lie in the ambient group `W7ClTwo.qInv`; `D` has index at most the budget there
(`W7ClTwo.qInv_index_of_valid`, `family:derived-filter-construction`, with `family:classical-characters`). -/
theorem cl_ambient_two : ∃ am : ClassicalQTMTInst × ReprRedOut × FVec × FVec → AmbOut,
    ComputableInPolyTime am encProjIn encAmbOut ∧
      ∀ (I : ClassicalQTMTInst) (o : ReprRedOut) (X Y : FVec), I.Valid →
        (I.factorOf.map Prod.fst).Nodup → ∀ hG : Good I.qtmt, I.qtmt.field.p = 2 →
        (haveI : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩; (toRR I.qtmt).Spec o) →
        decVec (decFp I.qtmt.field.p) o.modE.dim X ∈ (toRR I.qtmt).numOf o.modE →
        decVec (decFp I.qtmt.field.p) o.modE.dim Y ∈ (toRR I.qtmt).numOf o.modE →
        ProjAmbSpec I.qtmt o X Y (am (I, o, X, Y)) :=
  W7ClTwo.cl_ambient_two_of_model

/-- **The scalar-shift tuples in odd characteristic** (`family:projected-equation-construction`, "Collect all scalar
shifts at once using Lemma `family:scalar-shifts`, and select exactly the complete tuples
belonging to the specified correlated scalar subspace", with `family:scalar-shifts`). For odd `p`, given the answer `o` of
`family:representation-reduction` on `toRR J` and two vectors `x, y` in the flattened coordinates
of its target model, compute a list of vectors `c` whose images lie in the correlated scalar
subspace `C` (`ModelPres.relSub`) and such that every shift realized by an element of `D` is
listed: if `g·x - y ∈ C` for `g ∈ D`, then `g·x = y + c` for a listed `c`. (In the odd target
models `C` consists of `D`-fixed scalar matrices, `family:odd-target-models`. The count: summands of one
factor may sit over different subfields `L_j ⊆ K_i` (restriction of scalars), so the common-field
hypothesis of `family:scalar-shifts` is met only after base change. Over the algebraic closure,
`V_i ⊗ K̄ = ⊕_σ V^σ`, an element realizing the shifts is block diagonal and the field element
`λ ∈ K_i` acts on `V^σ` as `σ(λ)`; the `(σ₀, σ₀)`-block of the equations is a common-field
instance of `family:scalar-shifts` over `K̄`, so each factor has at most `n_i²` realized shift
tuples, and all choices number at most `∏_i n_i² ≤ p^d`. Each summand has at most
`|L_j| ≤ p^{d_i}` candidate shifts, so the realized tuples can be found by enumeration.)
Proved by the algorithm `W6Cl.shiftAlg` (a factor-by-factor search over the candidate shifts of the
active summands, keeping the paths with a nonzero common solution in the double commutant;
`W6Cl/ShiftAlg.lean`), its polynomial time (`W6Cl.shiftAlg_polyTime`) and its correctness
(`W6Cl.shiftAlg_listed`, `W6Cl.shiftAlg_realized`, with the count `W6Cl.countOK`, which splits an
`F_p`-linear solution into its Frobenius-semilinear parts instead of base changing to `K̄`). -/
theorem odd_shifts : ∃ sh : QTMTInst × ReprRedOut × FVec × FVec → List FVec,
    ComputableInPolyTime sh encStepIn (encList QTMTInst.encFVec) ∧
      ∀ (J : QTMTInst) (o : ReprRedOut) (x y : FVec) (hG : Good J), J.field.p ≠ 2 →
        (haveI : Fact (toRR J).p.Prime := ⟨hG.rr.prime⟩; (toRR J).Spec o) →
        (∀ c ∈ sh (J, o, x, y),
          o.model.unflat (decVec (decFp J.field.p) o.model.dim c) ∈ o.model.relSub J.field.p) ∧
        ∀ ρ₁ ρ₂, ModelActs (toRR J) o ρ₁ ρ₂ → ∀ g : (toRR J).grp,
          o.model.rep ρ₁ ρ₂ g (o.model.unflat (decVec (decFp J.field.p) o.model.dim x)) -
              o.model.unflat (decVec (decFp J.field.p) o.model.dim y) ∈
            o.model.relSub J.field.p →
          ∃ c ∈ sh (J, o, x, y),
            o.model.rep ρ₁ ρ₂ g (o.model.unflat (decVec (decFp J.field.p) o.model.dim x)) =
              o.model.unflat (decVec (decFp J.field.p) o.model.dim y) +
                o.model.unflat (decVec (decFp J.field.p) o.model.dim c) := by
  refine ⟨W6Cl.shiftAlg, W6Cl.shiftAlg_polyTime, fun J o x y hG hp2 hSpec => ?_⟩
  have : Fact J.field.p.Prime := ⟨hG.rr.prime⟩
  have hP : ∀ j, (o.model.S j).field.p = J.field.p := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hMod⟩, _⟩ := hSpec
    exact fun j => (hMod.1 _ (List.getElem_mem _)).2
  exact ⟨W6Cl.shiftAlg_listed J o x y hP, fun ρ₁ ρ₂ hacts g hv =>
    W6Cl.shiftAlg_realized J o x y hG hp2 hSpec ρ₁ ρ₂ hacts g hv⟩

/-- **The index of `D` in the ambient group, odd characteristic** (`family:derived-filter-construction`, "Its
image has size `p^{O(d)}`: the determinant groups have order at most the product of the original
field sizes, and each orthogonal factor adds at most four character values", with
`family:classical-characters`, and the encoding of the field multiplications and
defining forms as `D`-invariant forms on `W`, `family:projected-equation-construction`). For odd `p`, the forms on `W⁺` preserved
by `D` include, for each argument space `V_i`, the field multiplications of its defining field and
the `F_p`-coordinates of its defining form; hence `gInv` lies in the product of the containing full
classical groups, in which `D`, the product of the derived groups, has index at most
`∏_i 2 |K_i| ≤ p^d ≤ budget`. Proved in `W5Cl/Index.lean` (`gInv_index_of_valid`) from the
classical witness of `(toRR I.qtmt).Valid` alone; the hypotheses `_hI`, `_hd` are not needed. -/
theorem gInv_index (I : ClassicalQTMTInst) (_hI : I.Valid)
    (_hd : (I.factorOf.map Prod.fst).Nodup)
    (hG : Good I.qtmt) (hp : I.qtmt.field.p ≠ 2) :
    ((toRR I.qtmt).grp.subgroupOf (gInv (toRR I.qtmt))).index ≤ (toRR I.qtmt).budget :=
  gInv_index_of_valid (toRR I.qtmt) hG.rr hp

/-- **One fixed-shift branch in odd characteristic** (`family:projected-equation-construction`). For odd `p`, given the
answer `o` of `family:representation-reduction` on `toRR J` and two vectors `x, z` in the flattened
coordinates of its target model (with zero second copies), compute the complete set of `g ∈ gInv`
whose action on `W⁺` carries the encoding of `x` to that of `z`, as at most one coset in `gInv`. Its
elements in `D` are exactly the `g ∈ D` with `g·x = z`. The equations are encoded as one
instance of matrix tuple congruence on `W⁺`, whose tuple lists the forms preserved by `D` and, for
each summand of the model, the images of `x` and `z` under a basis of the `D`-equivariant maps from
the summand to the bilinear forms on `W⁺` (`family:projected-equation-construction`: "Encode matrix tensors on the
corresponding blocks of `W`"). The algorithm `matrix_tuple_coset_odd` solves this instance over
`F_p` using `W7ClOdd.ssq_odd` and the radical lift.
The output is the witness `a` and the generators of `S` (`family:projected-equation-construction`). -/
theorem odd_fixed : ∃ fx : QTMTInst × ReprRedOut × FVec × FVec → AmbOut,
    ComputableInPolyTime fx encStepIn encAmbOut ∧
      ∀ (J : QTMTInst) (o : ReprRedOut) (x z : FVec) (hG : Good J), J.field.p ≠ 2 →
        (haveI : Fact (toRR J).p.Prime := ⟨hG.rr.prime⟩; (toRR J).Spec o) →
        (∀ j, (o.model.unflat (decVec (decFp J.field.p) o.model.dim x) j).2 = 0) →
        (∀ j, (o.model.unflat (decVec (decFp J.field.p) o.model.dim z) j).2 = 0) →
        ∀ ρ₁ ρ₂, ModelActs (toRR J) o ρ₁ ρ₂ →
        ∃ cs : List ((toRR J).Amb × List (toRR J).Amb),
          List.Forall₂ (fun o c => TupRep (toRR J) o.1 c.1 ∧ List.Forall₂ (TupRep (toRR J)) o.2 c.2)
            (fx (J, o, x, z)) cs ∧
          (∀ c ∈ cs, c.1 ∈ gInv (toRR J) ∧ ∀ g ∈ c.2, g ∈ gInv (toRR J)) ∧
          ∀ g : (toRR J).grp,
            o.model.rep ρ₁ ρ₂ g (o.model.unflat (decVec (decFp J.field.p) o.model.dim x)) =
                o.model.unflat (decVec (decFp J.field.p) o.model.dim z) ↔
              ∃ c ∈ cs, c.1⁻¹ * (g : (toRR J).Amb) ∈ Subgroup.closure {h | h ∈ c.2} := by
  obtain ⟨alg, halg, salg⟩ := matrix_tuple_coset_odd
  refine ⟨fixedAlg alg, fixedAlg_polyTime halg, ?_⟩
  intro J o x z hG hp2 hSpec hx2 hz2 ρ₁ ρ₂ hacts
  have : Fact (toRR J).p.Prime := ⟨hG.rr.prime⟩
  exact fixedAlg_spec salg o x z hG hp2 hSpec hx2 hz2 ρ₁ ρ₂ hacts

end GroupIso.W5Cl
