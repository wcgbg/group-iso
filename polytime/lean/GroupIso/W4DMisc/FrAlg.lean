import GroupIso.Deg2.Controlled
import GroupIso.Deg2.R4b.PairAct
import GroupIso.Deg2.Ctrl.ExpandList
import GroupIso.ThreeTensor.TTI.TensorIso
import GroupIso.MTC.Alg.Deg1Defs
import GroupIso.Deg2.Alg2.FpArith

/-!
# `transport:frames` from `transport:degree-two-evaluation`: the algorithm

`transport:frames`, proof of `transport:alternating-dominance-inherited-control`. The group `H × GL(E)` acts on the
injections `E → V ⊗ M` by `(h, a) f = h f a⁻¹`, and the instance `frInst` of
`quadratic:evaluation-problem` has

* the group `H × GL(E)`, as permutations of `F_p^e ⊔ Ω` (`pairPermK`, `prelim:matrix-to-permutation`), with
  generators `(1, h)` for the generators `h` of `H` and `(a, 1)` for the transvections and
  diagonal generators `a` of `GL(e, p)` (`glGens`);
* the original modules `V_0, …, V_{s-1}`, then `E = F_p^e` (acted on by `a`), then the catalogue
  modules and lines (the indices `≥ s` shifted by one, `shiftF`);
* the ambient module `Z = ⊕_τ E^* ⊗ V ⊗ C_τ = Hom(E, V ⊗ C₀)` over the summands `C_τ` of `C₀`
  (`frShape`), with the two active positions `E^*` and `V` (`transport:frames`);
* `N = Hom(E, V ⊗ U₀)`, `P = Hom(E, V ⊗ K₀)` (the pulled-back quotient, `transport:actions-exact-quotient-changes`),
  zero translations, `x = f` and `y = g`, in the coordinates `frVec`;
* the catalogue of the input, with the generators `(a, 1)` acting trivially (`transport:frames`: "`GL(E)` acts trivially on the catalogue").

The answer is projected to `H` (`frOut`, `transport:frames`). Products of dimensions are capped
at `frCap r`, which exceeds `dim C₀` on valid instances; the vectors of `E` are enumerated within
the budget `budget^c ≥ p^e`.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.W3Eval GroupIso.ThreeTensor.TTI
  GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg GroupIso.MTC.Alg

/-- Insert `x` at position `s`. -/
def insAt {α : Type} (s : ℕ) (x : α) (l : List α) : List α := l.take s ++ x :: l.drop s

/-- The index of a factor after inserting the module `E` at position `s`. -/
def shiftIdx (s i : ℕ) : ℕ := if i < s then i else i + 1

/-- A factor after inserting `E` at position `s`. -/
def shiftF (s : ℕ) (f : Factor) : Factor := ⟨shiftIdx s f.idx, f.dual, f.twist⟩

section Alg

variable (r c : ℕ) (I : FramesInst)

/-- The budget for the vectors of `E`: `budget^c ≥ p^{c d} ≥ p^e`. -/
def frNB : ℕ := I.budget ^ c

/-- The number of vectors of `E`. -/
abbrev frNE : ℕ := (allVecs I.p I.e (frNB c I)).length

/-- The cap for products of dimensions. -/
def frCap : ℕ := (I.C₀.length + 1) * (I.budget + 1) ^ r

/-- `dim V`. -/
def frA : ℕ := I.dims.getD I.vIdx 0

/-- The dimension of a summand of `C₀` (capped). -/
def frCD (cc : Component) : ℕ := cprod (frCap r I) (cc.map fun f => I.dims.getD f.idx 0)

/-- `dim C₀` (from the capped summand dimensions). -/
def frD0 : ℕ := sumL (I.C₀.map (frCD r I))

/-- The coordinate where the summand `k` of `C₀` starts. -/
def frOff (k : ℕ) : ℕ := sumL ((I.C₀.take k).map (frCD r I))

/-- The coordinates of a matrix `F : E → V ⊗ C₀` in the summand `E^* ⊗ V ⊗ C_k` of `Z`: the
coordinate `t = (j, i, k')` holds the entry of row `i · dim C₀ + off_k + k'` and column `j`. -/
def frBlock (F : FMat) (k : ℕ) : FVec :=
  (List.range (I.e * (frA I * frCD r I (I.C₀.getD k [])))).map fun t =>
    ent F ((t % (frA I * frCD r I (I.C₀.getD k []))) / frCD r I (I.C₀.getD k []) * frD0 r I +
      frOff r I k + t % frCD r I (I.C₀.getD k [])) (t / (frA I * frCD r I (I.C₀.getD k [])))

/-- The coordinates of a matrix `F : E → V ⊗ C₀` in `Z = ⊕_k E^* ⊗ V ⊗ C_k`. -/
def frVec (F : FMat) : FVec := (List.range I.C₀.length).flatMap (frBlock r I F)

/-- The matrix `E → V ⊗ C₀` with column `j` equal to `e_i ⊗ u` and the other columns zero. -/
def colMat (i : ℕ) (u : FVec) (j : ℕ) : FMat :=
  (List.range (frA I * frD0 r I)).map fun rr => (List.range I.e).map fun jj =>
    if jj = j ∧ rr / frD0 r I = i then u.getD (rr % frD0 r I) [0] else [0]

/-- Spanning vectors of `Hom(E, V ⊗ S)` for `S` spanned by `us`. -/
def frHom (us : List FVec) : List FVec :=
  (List.range (frA I)).flatMap fun i => us.flatMap fun u =>
    (List.range I.e).map fun j => frVec r I (colMat r I i u j)

/-- The generators of `H × GL(E)` on `F_p^e ⊔ Ω`. -/
def frGens : List (List ℕ) :=
  I.gens.map (fun g => pairPermK I.p I.e (frNB c I) I.m (idM 1 I.e, g)) ++
    (glGens I.p 1 (frNB c I) I.e).map fun A =>
      pairPermK I.p I.e (frNB c I) I.m (A, List.range I.m)

/-- The identity matrices on the modules of the input. -/
def idRow : List FMat := (List.range I.dims.length).map fun i => idM 1 (I.dims.getD i 0)

/-- The generator matrices: `1` on `E` for `(1, h)`; `a` on `E` and `1` elsewhere for `(a, 1)`. -/
def frReps : List (List FMat) :=
  I.reps.map (insAt I.s (idM 1 I.e)) ++
    (glGens I.p 1 (frNB c I) I.e).map fun A => insAt I.s A (idRow I)

/-- The ambient module `Z = ⊕_k E^* ⊗ V ⊗ C_k`. -/
def frShape : TensorShape :=
  I.C₀.map fun cc => ⟨I.s, true, 0⟩ :: ⟨I.vIdx, false, 0⟩ :: cc.map (shiftF I.s)

/-- The quotient tensor module transporter instance. -/
def frBase : QTMTInst where
  field := FieldPres.prime I.p
  m := frNE c I + I.m
  gens := frGens c I
  dims := insAt I.s I.e I.dims
  reps := frReps c I
  shape := frShape I
  P := frHom r I I.K₀
  N := frHom r I I.U₀
  c := (frGens c I).map fun _ => (frVec r I I.f).map fun _ => [0]
  x := frVec r I I.f
  y := frVec r I I.g
  budget := I.budget * frNB c I

/-- The identity permutations of the summand indices. -/
def idPerms : List (List ℕ) := (List.range I.cat.nR).map fun t => List.range (I.cat.nSummands t)

/-- Padded lists: the first `n` entries of `l` (default `d`), then one copy of `x` for each entry
of `k`. -/
def padL {α : Type} (d : α) (x : α) (n : ℕ) (l : List α) (k : List FMat) : List α :=
  (List.range n).map (fun g => l.getD g d) ++ k.map fun _ => x

/-- The catalogue, with the generators `(a, 1)` acting trivially. -/
def frCat : CataloguePres where
  nR := I.cat.nR
  summands := I.cat.summands
  perms := padL [] (idPerms I) I.gens.length I.cat.perms (glGens I.p 1 (frNB c I) I.e)
  lines := I.cat.lines.map fun ln => (ln.1, padL ([], 0) ([1], 0) I.gens.length ln.2
    (glGens I.p 1 (frNB c I) I.e))

/-- **The instance of `quadratic:evaluation-problem`** (`transport:frames`). -/
def frInst : EvalQTMTInst := ⟨frBase r c I, I.s + 1, frCat c I⟩

/-- **The projection of the answer to `H`** (`transport:frames`). -/
def frOut (o : TransOut) : TransOut :=
  o.map fun wg => (projL (frNE c I) wg.1, wg.2.map (projL (frNE c I)))

end Alg

end GroupIso.W4DMisc
