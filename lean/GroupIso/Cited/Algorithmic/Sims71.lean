import GroupIso.Repr.PermSLP
import GroupIso.W23Clean.Succinct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import Mathlib.Data.Nat.Log
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Polynomial-time permutation-group algorithms

**Citation.** The manuscript cites these jointly (`prelim:permutation-model`): [Sims71] C. C. Sims,
*Computation with permutation groups*, Proc. Second ACM Symposium on Symbolic and Algebraic
Manipulation, 1971, pp. 23–28; [luks-dimacs] E. M. Luks, *Permutation groups and
polynomial-time computation*, DIMACS Series 11 (1993), pp. 139–175, Section 3; [Seress03]
Á. Seress, *Permutation group algorithms*, Cambridge Tracts in Math. 152, 2003, Sections 2.1.1,
3.1, 4.1–4.2 and 5.1. One file covers the joint citation.

In [luks-dimacs, Section 3] (checked against the author's PDF) the tasks are items (3.1)
(orbits, with a transversal), (3.6) (pointwise stabilizers), (3.7) (order), (3.8) (membership
test), (3.9) (point transporters, as a coset) and (3.11) (normal closure). Item (3.8) only tests
membership. The straight-line program of constructive membership comes from sifting through a
Schreier–Sims stabilizer chain [Sims71], [Seress03]; this part was checked only against
main.tex. [KantorLuks90, Section 3] states the same convention for all outputs: "All procedures
identifying elements or subgroups are constructive — i.e., computed via straight-line programs".
That sentence was read from the OCR text layer of Kantor's scanned copy; see
`KantorLuks90.lean`.

**Use in the paper.** `struct:permutation-operations` (`prelim:permutation-model`), items (i)–(vi) at
`prelim:permutation-model`, used by almost every algorithmic statement: the matrix groups of the paper are
permutation groups on their vectors (`prelim:matrix-to-permutation`, `app:matrix-operations`). Direct uses include normal closure in
`struct:additive-kernel` (`prelim:homomorphism-kernels`), point transporters in the successive equations
(`prelim:successive-equations`), and the operations of Appendix B (`app:matrix-operations`).

**Statement.** A group `G = ⟨S⟩ ≤ Sym(m)` is a `PermGrp`: the degree `m` in unary and the
generators as image lists. So the time bound, polynomial in the encoded length, is polynomial in
`|X| = m` and the input length, also when `S` is empty. Each statement is deterministic and states
correctness and polynomial running time:

* `sims71_membership` (i): given `σ ∈ Sym(m)`, decide `σ ∈ G`, and if so give a straight-line
  program in `S` computing `σ`.
* `sims71_order` (ii): `|G|`, in binary.
* `sims71_pointwiseStabilizer` (iii): `G_(A)` for a listed `A ⊆ X`; the point stabilizer `G_u` is
  the case `A = [u]`.
* `sims71_transporter` (iv): `Trans_G(u, v)`, empty or `a G_u`, in the `TransOut` format with a
  straight-line program for `a` and the generators of `G_u`.
* `sims71_normalClosure` (v): `⟨T⟩^G` for `T ⊆ G`.
* `sims71_succinctGens` (vi): for `K = ⟨T⟩`, indices of `T' ⊆ T` with `⟨T'⟩ = K` and
  `|T'| ≤ ⌊log₂ |K|⌋`.

Straight-line programs are always in `S` (`prelim:permutation-model`). For (v) the elements of `T` are
first written in `S` by (i). Item (vi) needs only `T`, so its instance is the group `⟨T⟩`.

Item (vi) has an elementary proof from (i): keep `t ∈ T` when it is not in the group generated
by the elements kept so far. Each kept element at least doubles that group, so at most
`⌊log₂ |K|⌋` are kept. Since wave 23 (key `Clean`) `sims71_succinctGens` is a theorem (same name
and type) proved this way from `sims71_membership`; the algorithm and its running time are in
`GroupIso/W23Clean/Succinct.lean`.

The orbit in item (iii) can be enumerated by testing each point `v` with
`sims71_transporter`: `v ∈ G u` exactly when `Trans_G(u, v)` is nonempty.

**Formalization status.** Axioms; to be formalized, except `sims71_succinctGens`, now a theorem
from `sims71_membership`. The algorithms are elementary (Schreier–Sims) and do not use the
classification of finite simple groups.
-/

namespace GroupIso

open Turing.MultiTapeTM

namespace PermGrp

variable (I : PermGrp)

/-- The membership answer: `none` when `σ ∉ G`, and otherwise a program in `S` computing `σ`. -/
def MembSpec (σ : List ℕ) : Option SLP → Prop
  | none => decPerm I.m σ ∉ I.G
  | some P => PermSLP I.m I.gens P [σ]

/-- The orbit answer: a duplicate-free list of the points of `G u`. -/
def OrbitSpec (u : Fin I.m) (out : List ℕ) : Prop :=
  out.Nodup ∧ ∀ v : ℕ, v ∈ out ↔ ∃ g ∈ I.G, ((g u : Fin I.m) : ℕ) = v

/-- The pointwise stabilizer `G_(A) = {g ∈ G : g a = a for all a ∈ A}`. -/
def pointwiseStab (A : List ℕ) : Set (Equiv.Perm (Fin I.m)) :=
  {g | g ∈ I.G ∧ ∀ a : Fin I.m, (a : ℕ) ∈ A → g a = a}

/-- The transporter answer `(o, P)`: `o` describes `Trans_G(u, v)` in the `TransOut` format, and
when it is nonempty, `P` is a program in `S` computing the witness followed by the stabilizer
generators. -/
def TransSpec (u v : Fin I.m) (out : TransOut × SLP) : Prop :=
  TransOutSpec I.G {g | g u = v} out.1 ∧
    ∀ w gs, out.1 = some (w, gs) → PermSLP I.m I.gens out.2 (w :: gs)

/-- The succinct generating set answer: indices into `S` of a generating subset of size at most
`⌊log₂ |G|⌋`. -/
def SuccinctSpec (out : List ℕ) : Prop :=
  (∀ i ∈ out, i < I.gens.length) ∧ out.length ≤ Nat.log 2 (Nat.card I.G) ∧
    Subgroup.closure {g | ∃ i ∈ out, decPerm I.m (I.gens.getD i []) = g} = I.G

end PermGrp

namespace Cited

/-- (i) [Sims71], [Seress03] (sifting); [luks-dimacs, (3.8)] for the membership test; [KantorLuks90,
§3, 3.1 ("Given h ∈ Sym(Ω), test whether h ∈ G. [FHL]") and the convention that all procedures
"are constructive – i.e., computed via straight-line programs"], read from the page images:
constructive membership. Given
`σ ∈ Sym(m)`, decide whether `σ ∈ G = ⟨S⟩`, and if so produce a straight-line program in `S`
computing `σ`; deterministic polynomial time in `m` and the input length. -/
axiom sims71_membership : ∃ alg : PermGrp × List ℕ → Option SLP,
  ComputableInPolyTime alg (encPair PermGrp.enc encPermL) (encOption SLP.enc) ∧
    ∀ (I : PermGrp) (σ : List ℕ), I.Valid → (∃ τ, PermRep I.m σ τ) → I.MembSpec σ (alg (I, σ))

/-- (ii) [Sims71], [luks-dimacs, (3.7)], [Seress03]: the order `|G|`, written in binary. -/
axiom sims71_order : ∃ alg : PermGrp → ℕ,
  ComputableInPolyTime alg PermGrp.enc encNat ∧
    ∀ I : PermGrp, I.Valid → alg I = Nat.card I.G

/-- (iii) [Sims71], [luks-dimacs, (3.6)], [Seress03]: the pointwise stabilizer `G_(A)` of a
listed set `A` of points, by generators with a straight-line program in `S`. The point
stabilizer `G_u` is the case `A = [u]`. -/
axiom sims71_pointwiseStabilizer : ∃ alg : PermGrp × List ℕ → ElemsOut,
  ComputableInPolyTime alg (encPair PermGrp.enc (encList encUnary)) encElemsOut ∧
    ∀ (I : PermGrp) (A : List ℕ), I.Valid → (∀ a ∈ A, a < I.m) →
      GensOutSpec I.m I.gens (alg (I, A)) (I.pointwiseStab A)

/-- (iv) [luks-dimacs, (3.9)], [Seress03]: the point transporter
`Trans_G(u, v) = {g ∈ G : g u = v}`, as `none` or a witness `a` with `a u = v` and generators
of `G_u`, with a straight-line program in `S` computing `a` and the generators. -/
axiom sims71_transporter : ∃ alg : PermGrp × ℕ × ℕ → TransOut × SLP,
  ComputableInPolyTime alg (encPair PermGrp.enc (encPair encUnary encUnary))
    (encPair (encOption (encPair encPermL encPermLs)) SLP.enc) ∧
    ∀ (I : PermGrp) (u v : ℕ) (hu : u < I.m) (hv : v < I.m), I.Valid →
      I.TransSpec ⟨u, hu⟩ ⟨v, hv⟩ (alg (I, u, v))

/-- (v) [luks-dimacs, (3.11)], [Seress03]: the normal closure `⟨T⟩^G` of listed elements
`T ⊆ G`, by generators with a straight-line program in `S`. -/
axiom sims71_normalClosure : ∃ alg : PermGrp × List (List ℕ) → ElemsOut,
  ComputableInPolyTime alg (encPair PermGrp.enc encPermLs) encElemsOut ∧
    ∀ (I : PermGrp) (T : List (List ℕ)), I.Valid → PermsOK I.m T →
      (∀ t ∈ T, decPerm I.m t ∈ I.G) →
      GensOutSpec I.m I.gens (alg (I, T)) (conjClosureIn I.G {x | ∃ t ∈ T, decPerm I.m t = x})

/-- A program in `gens` computing `[σ]` witnesses `σ ∈ ⟨gens⟩`. -/
theorem sims71_decPerm_mem_of_permSLP {m : ℕ} {gens : List (List ℕ)} (hok : PermsOK m gens) {P : SLP}
    {σ : List ℕ} (h : PermSLP m gens P [σ]) : decPerm m σ ∈ genGroup m gens := by
  obtain ⟨-, hs, h₂, hev⟩ := h
  obtain ⟨τ, u, hτ, -, hhs⟩ := List.forall₂_cons_left_iff.1 h₂
  rw [decPerm_eq hτ, genGroup_eq_closure_decPerm hok]
  refine SLP.eval_mem_closure _ P τ ?_
  rw [hev, hhs]
  exact List.mem_cons_self

/-- The group generated by the listed generators of index `< i ≤ |S|`, under `PermsOK`. -/
theorem sims71_genGroup_take {m : ℕ} {gens : List (List ℕ)} (hok : PermsOK m gens) {i : ℕ}
    (hi : i ≤ gens.length) : genGroup m (gens.take i) = Subgroup.closure
      {g | ∃ j, j < i ∧ decPerm m (gens.getD j []) = g} := by
  rw [genGroup_eq_closure_decPerm (fun l hl => hok l (List.mem_of_mem_take hl))]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨l, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, by omega, by rw [List.getD_eq_getElem]⟩
  · rintro ⟨j, hji, rfl⟩
    exact ⟨_, ⟨j, by omega, rfl⟩, by rw [List.getD_eq_getElem]⟩

/-- **Correctness of the greedy algorithm** `W23Clean.succAlg memb` for a constructive membership
algorithm `memb`: the kept generators generate `G`, and there are at most `⌊log₂ |G|⌋` of them
(`W23Clean.greedy_spec`). -/
theorem sims71_succAlg_spec {memb : PermGrp × List ℕ → Option SLP}
    (hmemb : ∀ (I : PermGrp) (σ : List ℕ), I.Valid → (∃ τ, PermRep I.m σ τ) →
      I.MembSpec σ (memb (I, σ))) (I : PermGrp) (hI : I.Valid) :
    I.SuccinctSpec (W23Clean.succAlg memb I) := by
  have hvalid : ∀ i, (⟨I.m, I.gens.take i⟩ : PermGrp).Valid := fun i l hl =>
    hI l (List.mem_of_mem_take hl)
  have hkeep : ∀ j, j < I.gens.length →
      ((!(memb (⟨I.m, I.gens.take j⟩, I.gens.getD j [])).isSome) = true ↔
        decPerm I.m (I.gens.getD j []) ∉
          Subgroup.closure {x | ∃ i, i < j ∧ decPerm I.m (I.gens.getD i []) = x}) := by
    intro j hj
    have hrep : ∃ τ, PermRep I.m (I.gens.getD j []) τ :=
      hI _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    have hs := hmemb ⟨I.m, I.gens.take j⟩ (I.gens.getD j []) (hvalid j) hrep
    rw [← sims71_genGroup_take hI hj.le]
    cases hm : memb (⟨I.m, I.gens.take j⟩, I.gens.getD j []) with
    | none =>
      rw [hm] at hs
      have hs' : decPerm I.m (I.gens.getD j []) ∉ genGroup I.m (I.gens.take j) := hs
      simpa using hs'
    | some Q =>
      rw [hm] at hs
      simpa using sims71_decPerm_mem_of_permSLP (hvalid j) hs
  obtain ⟨hgen, hlen⟩ := W23Clean.greedy_spec (fun j => decPerm I.m (I.gens.getD j []))
    (fun i => !(memb (⟨I.m, I.gens.take i⟩, I.gens.getD i [])).isSome) I.gens.length hkeep
  have hG : Subgroup.closure {x | ∃ j, j < I.gens.length ∧ decPerm I.m (I.gens.getD j []) = x} =
      I.G := by
    rw [← sims71_genGroup_take hI le_rfl, List.take_length]
    rfl
  refine ⟨fun i hi => List.mem_range.1 (List.mem_filter.1 hi).1, ?_, ?_⟩
  · rw [← hG]
    exact hlen
  · rw [← hG]
    exact hgen

/-- (vi) [Seress03]: a succinct generating set. For `K = ⟨T⟩` (the instance's generators),
indices of a subset `T' ⊆ T` with `⟨T'⟩ = K` and `|T'| ≤ ⌊log₂ |K|⌋`.

Item (vi) of `struct:permutation-operations` (`prelim:permutation-model`). A theorem since wave 23 (key
`Clean`; same name and type as the former axiom), proved from (i) `sims71_membership` by the
standard greedy argument (main.tex states the task and cites it): keep `t_i` when it is not in
the group generated by `t_0, …, t_{i-1}` (`W23Clean.succAlg`, one membership call per generator,
polynomial time by `W23Clean.succAlg_polyTime`). Each kept element at least doubles that group
(Lagrange), so at most `⌊log₂ |K|⌋` are kept (`sims71_succAlg_spec`). -/
theorem sims71_succinctGens : ∃ alg : PermGrp → List ℕ,
    ComputableInPolyTime alg PermGrp.enc (encList encUnary) ∧
      ∀ I : PermGrp, I.Valid → I.SuccinctSpec (alg I) := by
  obtain ⟨memb, hmP, hmS⟩ := sims71_membership
  exact ⟨W23Clean.succAlg memb, W23Clean.succAlg_polyTime hmP, sims71_succAlg_spec hmS⟩

end Cited

end GroupIso
