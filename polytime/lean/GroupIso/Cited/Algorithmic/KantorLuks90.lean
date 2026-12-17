import GroupIso.Repr.PermSLP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Kantor–Luks: computing in quotient groups

**Citation.** [KantorLuks90] W. M. Kantor and E. M. Luks, *Computing in quotient groups*, Proc.
22nd ACM STOC (1990), pp. 524–534. main.tex cites Sections 3–4 for the model and Sections 4
and 12 for the tasks. The tasks are problems of the "polynomial-time library" of Section 4, with
proofs or pointers in Sections 5–12:

| main.tex item | [KantorLuks90] | where solved |
| --- | --- | --- |
| (i) order | P1 | Section 4 (`|G/K| = |G|/|K|`) |
| (ii) presentation | P2(i) | Section 12 |
| (iii) normal closure | P3(i) | Section 4 (immediate from `K = 1`) |
| (iv) centralizer of a normal subgroup | P6(i) with `A = G`, `B = N` | Section 6 |
| (v) composition series | P10(iii) | [Lu2, §4], per Section 4 |
| (vi) socle | P15(i) | Section 9 |
| (vii) solvable radical | P16(i), `Σ` = groups of prime order | Section 9 |
| (viii) `ℓ`-core | P16(i), `Σ = {C_ℓ}` | Section 9 |

**How this was checked.** The problem numbers, the section pointers in the table, and the
statements quoted below were read from the text layer of Kantor's scanned copy
(`darkwing.uoregon.edu/~kantor/PAPERS/quotient.pdf`), extracted from the PDF content streams.
That layer is OCR output with visible errors (for example `PS(i)` for `P5(i)` and `Pll` for
`P11`). It was not checked against the ACM version or by reading page images, and an independent
review could not extract text from the file. Treat the problem numbers as not verified against a
clean source text; the section numbers that main.tex cites (Sections 3–4, 4 and 12) are the
paper's own.

**Citation key.** `prelim:quotient-model` cited these as `\cite{KL90}` (Kleidman–Liebeck) until
2026-11-21; they now cite `KantorLuks90`, the reference Appendix B cites for the same operations
(`app:matrix-operations`). The section numbers at `prelim:quotient-model` and `prelim:quotient-model` fit [KantorLuks90].

**Use in the paper.** `struct:permutation-operations`, the quotient group model (`prelim:quotient-model`), items (i)–(viii) at `prelim:quotient-model`; the case `K = 1` gives presentations of permutation
groups, used with [Luks92, Lemma 4.2] to compute kernels (`prelim:homomorphism-kernels`). Appendix B uses
these operations (`app:matrix-operations`).

**Statement.** An instance (`QuotGrp`) lists the degree `m` in unary, generators `S` of
`G ≤ Sym(m)` and generators `T` of `K`, with the promise `K ⊴ G`. A subgroup `U ≤ Q = G/K` is
given by representatives `g_i ∈ G`; its preimage in `G` is `K ⊔ ⟨g_i⟩` (`prelim:quotient-model`). The three
operations used in Lean have specifications on preimages:

* `kl90_presentation` (ii): representatives `g_1, …, g_t` and relator words `R` over `t` letters
  with `Q = ⟨x_1, …, x_t | R⟩` for `x_i = g_i K`: a word `w` maps into `K` exactly when it lies
  in the normal closure of `R` in the free group, and `K ⊔ ⟨g_i⟩ = G`.
* `kl90_centralizer` (iv): `C_Q(N)` for `N ⊴ Q`; its preimage is
  `{g ∈ G : [g, n] ∈ K for all n ∈ N̂}`, `N̂` the preimage of `N`.
* `kl90_compositionSeries` (v): preimages `G = P_0 ≥ P_1 ≥ ⋯ ≥ P_t = K`, each `P_{i+1}` a
  maximal proper subgroup of `P_i` among those normalized by `P_i` and containing `K` (so
  `Q_i / Q_{i+1} ≅ P_i / P_{i+1}` is simple).

Representatives of output elements come with a straight-line program in `S` (`prelim:quotient-model`; [KantorLuks90, Section 3]: all procedures are constructive, via straight-line
programs). The time is polynomial in `m` and the input length (`prelim:quotient-model`).

**Classification of finite simple groups.** [KantorLuks90, Section 5] states that its Sylow and
Frattini methods use the Sylow machinery of [Ka2, Ka3], which depends on the classification. The
centralizer algorithm (Section 6) uses the Sylow method and says so explicitly; the socle
(Section 9) uses the centralizer algorithm and `O_p`; `O_Σ` (Section 9) uses the socle and the
identification of simple groups (P12, [Kal]). So items (iv), (vi), (vii) and (viii) depend on
the classification. Item (v) does too, along the route the manuscript cites: [KantorLuks90]
takes composition series from [Lu2] (Luks, FOCS 1987), and Luks's algorithm used the
classification through Schreier's conjecture (Kantor, ICM 1998 survey, Theorem 2). Beals (ISSAC
1993, *An elementary algorithm for computing the composition factors of a permutation group*)
removed that dependence, and the passage from `G` to `G/K` is elementary, so a CFSG-free route
exists. Items (i)–(iii) are elementary.

Items (i) and (iii) follow from the other axioms by elementary reasoning: `|G/K| = |G|/|K|` from
`sims71_order`, and the normal closure in `G/K` from `sims71_normalClosure` applied to `K` and the
representatives.

**Formalization status.** Axioms; to be formalized.
-/

namespace GroupIso

open Turing.MultiTapeTM

/-- The quotient group model: `G = ⟨S⟩ ≤ Sym(m)` and `K = ⟨T⟩ ⊴ G`, for `Q = G / K`. -/
structure QuotGrp where
  /-- The degree `m`. -/
  m : ℕ
  /-- Generators `S` of `G`. -/
  gens : List (List ℕ)
  /-- Generators `T` of `K`. -/
  kgens : List (List ℕ)

namespace QuotGrp

/-- Instances as tuples. -/
def equivTuple : QuotGrp ≃ ℕ × List (List ℕ) × List (List ℕ) where
  toFun I := (I.m, I.gens, I.kgens)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding: the degree in unary, and the two generating lists. -/
noncomputable def enc : QuotGrp ↪ List Bool :=
  encOfEquiv equivTuple (encPair encUnary (encPair encPermLs encPermLs))

variable (I : QuotGrp)

/-- The group `G`. -/
def G : Subgroup (Equiv.Perm (Fin I.m)) := genGroup I.m I.gens

/-- The normal subgroup `K`. -/
def K : Subgroup (Equiv.Perm (Fin I.m)) := genGroup I.m I.kgens

/-- Validity: listed permutations, and `K ⊴ G`. -/
def Valid : Prop :=
  PermsOK I.m I.gens ∧ PermsOK I.m I.kgens ∧ I.K ≤ I.G ∧ NormalIn I.G I.K

/-- Listed representatives of elements of `Q`: permutations in `G`. -/
def RepsOK (ls : List (List ℕ)) : Prop := PermsOK I.m ls ∧ ∀ l ∈ ls, decPerm I.m l ∈ I.G

/-- The preimage `K ⊔ ⟨g_i⟩` of the subgroup of `Q` generated by the cosets `g_i K`. -/
def pre (gs : List (Equiv.Perm (Fin I.m))) : Subgroup (Equiv.Perm (Fin I.m)) :=
  I.K ⊔ Subgroup.closure {g | g ∈ gs}

/-- The preimage of the subgroup of `Q` given by listed representatives. -/
noncomputable def preL (ls : List (List ℕ)) : Subgroup (Equiv.Perm (Fin I.m)) :=
  I.pre (ls.map (decPerm I.m))

/-- The decoded outputs of a straight-line program in `S`. -/
noncomputable def evalS (P : SLP) : List (Equiv.Perm (Fin I.m)) :=
  P.eval (I.gens.map (decPerm I.m))

/-- A subgroup answer: listed representatives, computed by the program in `S`, whose preimage
`K ⊔ ⟨g_i⟩` has underlying set `S'`. -/
def RepsSpec (out : ElemsOut) (S' : Set (Equiv.Perm (Fin I.m))) : Prop :=
  PermSLP I.m I.gens out.2 out.1 ∧ (I.pre (I.evalS out.2) : Set _) = S'

/-! ### Relative notions, stated on preimages `K ≤ L ≤ G` -/

/-- `L/K` is a maximal proper normal subgroup of `P/K`, for `K ≤ L ≤ P`: `L < P`, `P`
normalizes `L`, and no subgroup normalized by `P` lies strictly between. Then `P/L` is simple. -/
def MaxNormalIn (P L : Subgroup (Equiv.Perm (Fin I.m))) : Prop :=
  I.K ≤ L ∧ L ≤ P ∧ L ≠ P ∧ NormalIn P L ∧
    ∀ L', L ≤ L' → L' ≤ P → NormalIn P L' → L' = L ∨ L' = P

/-- `M/K` is a minimal normal subgroup of `Q = G/K`. -/
def IsMinNormal (M : Subgroup (Equiv.Perm (Fin I.m))) : Prop :=
  I.K ≤ M ∧ M ≤ I.G ∧ M ≠ I.K ∧ NormalIn I.G M ∧
    ∀ L, I.K ≤ L → L ≤ M → NormalIn I.G L → L = I.K ∨ L = M

/-- `L/K` is solvable: some iterated commutator subgroup `L^{(n)}` lies in `K`. -/
def SolvableMod (L : Subgroup (Equiv.Perm (Fin I.m))) : Prop :=
  ∃ n : ℕ, (fun H : Subgroup (Equiv.Perm (Fin I.m)) => ⁅H, H⁆)^[n] L ≤ I.K

/-- `L/K` is an `ℓ`-group, for `K ≤ L`: `|L| = ℓ^k |K|`. -/
def IsPGroupMod (ℓ : ℕ) (L : Subgroup (Equiv.Perm (Fin I.m))) : Prop :=
  ∃ k : ℕ, Nat.card L = ℓ ^ k * Nat.card I.K

/-- The largest preimage normal in `G` with property `p`. -/
def IsLargestNormal (p : Subgroup (Equiv.Perm (Fin I.m)) → Prop)
    (P : Subgroup (Equiv.Perm (Fin I.m))) : Prop :=
  P ≤ I.G ∧ NormalIn I.G P ∧ p P ∧
    ∀ L, I.K ≤ L → L ≤ I.G → NormalIn I.G L → p L → L ≤ P

/-! ### Specifications -/

/-- A relator word: letters `(i, true)` for `x_i` and `(i, false)` for `x_i⁻¹` (the convention
of `FreeGroup.mk`). -/
abbrev Word := List (ℕ × Bool)

/-- A word over `t` letters as an element of the free group (letters `i ≥ t` read as `1`). -/
def wordToFree (t : ℕ) (w : Word) : FreeGroup (Fin t) :=
  (w.map fun a => if h : a.1 < t then
    (if a.2 then FreeGroup.of ⟨a.1, h⟩ else (FreeGroup.of ⟨a.1, h⟩)⁻¹) else 1).prod

/-- The presentation answer: representatives `g_1, …, g_t` (with a program in `S`) and relator
words over `t` letters such that `Q = ⟨x_1, …, x_t | R⟩` with `x_i = g_i K`. -/
def PresSpec (out : ElemsOut × List Word) : Prop :=
  PermSLP I.m I.gens out.1.2 out.1.1 ∧ (∀ r ∈ out.2, ∀ a ∈ r, a.1 < out.1.1.length) ∧
    let t := out.1.1.length
    let x : Fin t → Equiv.Perm (Fin I.m) := fun i => (I.evalS out.1.2).getD i 1
    (∀ w : FreeGroup (Fin t),
      FreeGroup.lift x w ∈ I.K ↔
        w ∈ Subgroup.normalClosure {r | ∃ r' ∈ out.2, wordToFree t r' = r}) ∧
    I.K ⊔ Subgroup.closure (Set.range x) = I.G

/-- The composition series answer: preimages `G = P_0, P_1, …, P_t = K`, each maximal normal in
the previous one modulo `K`. -/
def CompSpec (out : List ElemsOut) : Prop :=
  (∀ o ∈ out, PermSLP I.m I.gens o.2 o.1) ∧
    let P : ℕ → Subgroup (Equiv.Perm (Fin I.m)) := fun i =>
      I.pre (I.evalS (out.getD i ([], ⟨[], []⟩)).2)
    out ≠ [] ∧ P 0 = I.G ∧ P (out.length - 1) = I.K ∧
      ∀ i, i + 1 < out.length → I.MaxNormalIn (P i) (P (i + 1))

end QuotGrp

namespace Cited

/-- (ii) [KantorLuks90, P2(i) and Section 12]: a presentation `Q = ⟨x_1, …, x_t | R⟩`, with
representatives of the `x_i` computed by a straight-line program in `S`, and relators as
words. -/
axiom kl90_presentation : ∃ alg : QuotGrp → ElemsOut × List QuotGrp.Word,
  ComputableInPolyTime alg QuotGrp.enc
    (encPair encElemsOut (encList (encList (encPair encUnary encBool)))) ∧
    ∀ I : QuotGrp, I.Valid → I.PresSpec (alg I)

/-- (iv) [KantorLuks90, P6(i) and Section 6]: the centralizer `C_Q(N)` of a normal subgroup
`N ⊴ Q`, given by representatives. Depends on the classification of finite simple groups. -/
axiom kl90_centralizer : ∃ alg : QuotGrp × List (List ℕ) → ElemsOut,
  ComputableInPolyTime alg (encPair QuotGrp.enc encPermLs) encElemsOut ∧
    ∀ (I : QuotGrp) (N : List (List ℕ)), I.Valid → I.RepsOK N → NormalIn I.G (I.preL N) →
      I.RepsSpec (alg (I, N))
        {g | g ∈ I.G ∧ ∀ n ∈ I.preL N, g * n * g⁻¹ * n⁻¹ ∈ I.K}

/-- (v) [KantorLuks90, P10(iii)]: a composition series `Q = Q_0 ▷ Q_1 ▷ ⋯ ▷ Q_t = 1`, as
preimages given by representatives. -/
axiom kl90_compositionSeries : ∃ alg : QuotGrp → List ElemsOut,
  ComputableInPolyTime alg QuotGrp.enc (encList encElemsOut) ∧
    ∀ I : QuotGrp, I.Valid → I.CompSpec (alg I)

end Cited

end GroupIso
