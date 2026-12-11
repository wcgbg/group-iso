import GroupIso.Deg2.W5Cl.Defs
import GroupIso.Deg2.Alg2.FpArith
import GroupIso.Deg2.W5Cl.OddMTC
import GroupIso.MTC.Alg.Deg1Defs

/-!
# The fixed-shift branch of the classical solver in odd characteristic: the algorithm

The algorithm of `W5Cl.odd_fixed` (`family:projected-equation-construction`), on lists over `F_p`. For an instance
`J` (the group `D` given by the tuples `J.reps` of matrices on the argument spaces), the answer `o`
of `family:representation-reduction` and two points `x, z` in the flattened coordinates of the
target model of `o`:

* `wN dims = 2 Σ_i d_i + 1` and `offV dims i = 2 Σ_{i' < i} d_{i'}`: the coordinates of `W⁺`
  (`V_i` at `offV i`, `V_i^*` at `offV i + d_i`, the added coordinate last);
* `gamL p dims g`: the action of a generator on `W⁺`;
* `invForms`: a basis of the bilinear forms preserved by the generators (a kernel);
* for each summand `S` of the model: `cmatL` (the matrix `E g_src E⁻¹` of the action on a basic
  module), `rcolL`, `rrowL` (the action on the first copy of `S`), `homKer` (a basis of the
  equivariant maps from the first copy of `S` to the matrices on `W⁺`, a kernel), and the images of
  the slices of `x` and `z` (`dataS`);
* `mtcInst`: the matrix tuple congruence instance on `W⁺` (the forms, then the data), solved by the
  matrix tuple congruence algorithm `alg` (`matrix_tuple_coset_odd`);
* `prL`: the projection `G ↦ ε · (G on V_i)_i` of a solution to `∏_i GL(V_i)`.
-/

namespace GroupIso.W5Cl

open Deg2.Alg2.FpA GroupIso.Classical

/-- A default summand. -/
def defS : SumPres := ⟨⟨0, []⟩, 0, 0, none, [], none, [], 0, []⟩

/-! ### Offsets -/

/-- The sum of a list. -/
abbrev sumN (l : List ℕ) : ℕ := MTC.Alg.sumL l

/-- `d_i`. -/
def dN (dims : List ℕ) (i : ℕ) : ℕ := dims.getD i 0

/-- The offset `2 Σ_{i' < i} d_{i'}` of `V_i` in `W⁺`. -/
def offV (dims : List ℕ) (i : ℕ) : ℕ := 2 * sumN (dims.take i)

/-- The dimension `2 Σ_i d_i + 1` of `W⁺`. -/
def wN (dims : List ℕ) : ℕ := 2 * sumN dims + 1

/-! ### The action of a generator on `W⁺` -/

/-- The contribution of the blocks `V_i`, `V_i^*` to the entry `(r, c)` of the action on `W⁺`,
from the matrix `A` of the generator on `V_i` and its inverse `B`. -/
def blkEnt (p : ℕ) (dims : List ℕ) (gk invs : List FMat) (r c i : ℕ) : ℕ :=
  if offV dims i ≤ r ∧ r < offV dims i + dN dims i ∧ offV dims i ≤ c ∧
      c < offV dims i + dN dims i then
    md p (elt (gk.getD i []) (r - offV dims i) (c - offV dims i))
  else if offV dims i + dN dims i ≤ r ∧ r < offV dims i + 2 * dN dims i ∧
      offV dims i + dN dims i ≤ c ∧ c < offV dims i + 2 * dN dims i then
    md p (elt (invs.getD i []) (c - offV dims i - dN dims i) (r - offV dims i - dN dims i))
  else 0

/-- One step of the sum over the blocks. -/
def gamStep (p : ℕ) (dims : List ℕ) (gk invs : List FMat) (r c acc i : ℕ) : ℕ :=
  md p (acc + blkEnt p dims gk invs r c i)

/-- The entry `(r, c)` of the action on `W⁺`. -/
def gamEnt (p : ℕ) (dims : List ℕ) (gk invs : List FMat) (r c : ℕ) : ℕ :=
  if r = 2 * sumN dims ∧ c = 2 * sumN dims then md p 1
  else (List.range dims.length).foldl (gamStep p dims gk invs r c) 0

/-- The inverses of the matrices of a generator on the argument spaces. -/
def invsL (p : ℕ) (dims : List ℕ) (gk : List FMat) : List FMat :=
  (List.range dims.length).map fun i => matInvP p (dN dims i) (gk.getD i [])

/-- **The action of a generator on `W⁺`** (`family:projected-equation-construction`). -/
def gamL (p : ℕ) (dims : List ℕ) (gk : List FMat) : FMat :=
  (List.range (wN dims)).map fun r => (List.range (wN dims)).map fun c =>
    [gamEnt p dims gk (invsL p dims gk) r c]

/-! ### The forms preserved by the generators -/

/-- An entry of `sysInv`. -/
def sysInvEnt (p w : ℕ) (gams : List FMat) (row u' : ℕ) : ℕ :=
  md p (elt (gams.getD (row / (w * w)) []) (row % (w * w) / w) (u' / w) *
      elt (gams.getD (row / (w * w)) []) (row % (w * w) % w) (u' % w) +
    (if row % (w * w) == u' then p - 1 else 0))

/-- The matrix of `F ↦ G F Gᵀ - F` on the coordinates `u = r w + c` of `F`, for the generators
`G = gams[k]`, stacked. -/
def sysInv (p w : ℕ) (gams : List FMat) : FMat :=
  (List.range (gams.length * (w * w))).map fun row =>
    (List.range (w * w)).map fun u' => [sysInvEnt p w gams row u']

/-- A vector of length `w²` as a `w × w` matrix. -/
def reshapeL (p w : ℕ) (v : FVec) : FMat :=
  (List.range w).map fun r => (List.range w).map fun c => [md p (vel v (r * w + c))]

/-- **The forms preserved by the generators** (`family:projected-equation-construction`): a basis, as matrices. -/
def invForms (p w : ℕ) (gams : List FMat) : List FMat :=
  (FpLA.kernel p (gams.length * (w * w)) (w * w) (sysInv p w gams)).map (reshapeL p w)

/-! ### A summand of the target model -/

/-- The degree of a presented field, read from its polynomial. -/
def degL (S : Classical.SumPres) : ℕ := S.field.poly.length - 1

/-- The transpose of an `n × n` matrix. -/
def transL (p n : ℕ) (A : FMat) : FMat :=
  (List.range n).map fun r => (List.range n).map fun c => [md p (elt A c r)]

/-- **The matrix `E g_src E⁻¹` of the action of a generator on a basic module** (`family:representation-reduction`): `1` for a trivial module. -/
def cmatL (p n : ℕ) (src : Option (ℕ × Bool)) (E : FMat) (gk : List FMat) : FMat :=
  src.elim (idMatP p n) fun s =>
    matMulP p n (matMulP p n E
      (if s.2 then transL p n (matInvP p n (gk.getD s.1 [])) else gk.getD s.1 [])) (matInvP p n E)

/-- An entry of `rcolL`. -/
def rcolEnt (p b f : ℕ) (C : FMat) (r c : ℕ) : ℕ :=
  if r / f % b == c / f % b then md p (elt C (r / f / b * f + r % f) (c / f / b * f + c % f))
  else 0

/-- An entry of `rrowL`. -/
def rrowEnt (p b f : ℕ) (C : FMat) (r c : ℕ) : ℕ :=
  if r / f / b == c / f / b then md p (elt C (r / f % b * f + r % f) (c / f % b * f + c % f))
  else 0

/-- The action by `C` on every column of the first copy of an `a × b` summand over a field of
degree `f`. -/
def rcolL (p a b f : ℕ) (C : FMat) : FMat :=
  (List.range (a * b * f)).map fun r => (List.range (a * b * f)).map fun c =>
    [rcolEnt p b f C r c]

/-- The action by `C` on every row of the first copy. -/
def rrowL (p a b f : ℕ) (C : FMat) : FMat :=
  (List.range (a * b * f)).map fun r => (List.range (a * b * f)).map fun c =>
    [rrowEnt p b f C r c]

/-- **The action of a generator on the first copy of a summand.** -/
def ractL (p : ℕ) (S : Classical.SumPres) (gk : List FMat) : FMat :=
  matMulP p (S.a * S.b * degL S)
    (rcolL p S.a S.b (degL S) (cmatL p (S.a * degL S) S.src₁ S.coord₁ gk))
    (rrowL p S.a S.b (degL S) (cmatL p (S.b * degL S) S.src₂ S.coord₂ gk))

/-- The first part `δ_{u u'} R_k[mm][m']` of an entry of `sysHom`. -/
def sysHomA (w m : ℕ) (racts : List FMat) (row col : ℕ) : ℕ :=
  if row / m % (w * w) == col / m then
    elt (racts.getD (row / m / (w * w)) []) (col % m) (row % m) else 0

/-- The second part `-(G_k ⊗ G_k)[u][u'] δ_{mm m'}` of an entry of `sysHom`. -/
def sysHomB (p w m : ℕ) (gams : List FMat) (row col : ℕ) : ℕ :=
  if col % m == row % m then
    p - md p (elt (gams.getD (row / m / (w * w)) []) (row / m % (w * w) / w) (col / m / w) *
      elt (gams.getD (row / m / (w * w)) []) (row / m % (w * w) % w) (col / m % w))
  else 0

/-- An entry of `sysHom`. -/
def sysHomEnt (p w m : ℕ) (gams racts : List FMat) (row col : ℕ) : ℕ :=
  md p (sysHomA w m racts row col + sysHomB p w m gams row col)

/-- The equations `Φ R_k = (G_k ⊗ G_k) Φ` of the equivariant maps `Φ` from `F_p^m` to the
matrices on `W⁺`, with unknowns `Φ[u][mm]` at `u m + mm`. -/
def sysHom (p w m : ℕ) (gams racts : List FMat) : FMat :=
  (List.range (gams.length * (w * w) * m)).map fun row =>
    (List.range (w * w * m)).map fun col => [sysHomEnt p w m gams racts row col]

/-- **A basis of the equivariant maps** from the first copy of a summand to the matrices on `W⁺`. -/
def homKer (p w m : ℕ) (gams racts : List FMat) : List FVec :=
  FpLA.kernel p (gams.length * (w * w) * m) (w * w * m) (sysHom p w m gams racts)

/-- One step of the sum `Σ_mm φ[u m + mm] v[mm]`. -/
def applyStep (p m : ℕ) (φ v : FVec) (u acc mm : ℕ) : ℕ := md p (acc + vel φ (u * m + mm) * vel v mm)

/-- The entry `u` of `Φ v`. -/
def applyEnt (p m : ℕ) (φ v : FVec) (u : ℕ) : ℕ := (List.range m).foldl (applyStep p m φ v u) 0

/-- The image `Φ v` (a vector of length `w²`) of `v` under the map with coefficients `φ`. -/
def applyHom (p w m : ℕ) (φ v : FVec) : FVec :=
  (List.range (w * w)).map fun u => [applyEnt p m φ v u]

/-- The coordinates `[off, off + m)` of a vector. -/
def sliceL (x : FVec) (off m : ℕ) : FVec := (List.range m).map fun k => x.getD (off + k) []

/-- The offset of a summand in the flattened model. -/
def offM (S : List Classical.SumPres) (j : ℕ) : ℕ :=
  sumN ((S.take j).map fun S => 2 * (S.a * S.b * degL S))

/-- The pair `(Φ(z_S), Φ(x_S))` for the map with coefficients `φ`. -/
def dataPair (p w m off : ℕ) (x z φ : FVec) : FMat × FMat :=
  (reshapeL p w (applyHom p w m φ (sliceL z off m)), reshapeL p w (applyHom p w m φ (sliceL x off m)))

/-- **The data of one summand**: for each equivariant map `Φ` of the basis, the pair
`(Φ(z_S), Φ(x_S))` of matrices on `W⁺`. -/
def dataS (p : ℕ) (dims : List ℕ) (reps : List (List FMat)) (summ : List Classical.SumPres)
    (x z : FVec) (j : ℕ) : List (FMat × FMat) :=
  (homKer p (wN dims) ((summ.getD j defS).a * (summ.getD j defS).b * degL (summ.getD j defS))
      (reps.map (gamL p dims)) (reps.map (ractL p (summ.getD j defS)))).map
    (dataPair p (wN dims) ((summ.getD j defS).a * (summ.getD j defS).b * degL (summ.getD j defS))
      (offM summ j) x z)

/-- **The matrix tuple congruence instance** (`family:projected-equation-construction`): the forms preserved by the
generators, then the data of all summands. -/
def mtcInst (J : QTMTInst) (o : ReprRedOut) (x z : FVec) : MTC.MTCInst :=
  let p := J.field.p
  let w := wN J.dims
  let F := invForms p w (J.reps.map (gamL p J.dims))
  let dat := (List.range o.model.summands.length).flatMap
    (dataS p J.dims J.reps o.model.summands x z)
  ⟨⟨p, [0, 1]⟩, w, F ++ dat.map Prod.fst, F ++ dat.map Prod.snd, p * J.budget * J.budget⟩

/-- **The projection to `∏_i GL(V_i)`**: `ε · (G on V_i)_i`, `ε` the entry on the added
coordinate. -/
def prL (p : ℕ) (dims : List ℕ) (G : FMat) : List FMat :=
  (List.range dims.length).map fun i => (List.range (dN dims i)).map fun a =>
    (List.range (dN dims i)).map fun b =>
      [md p (elt G (2 * sumN dims) (2 * sumN dims) * elt G (offV dims i + a) (offV dims i + b))]

/-- **The fixed-shift branch** (`family:projected-equation-construction`), from a matrix tuple congruence algorithm. -/
def fixedAlg (alg : MTC.MTCInst → MTC.MatCosetOut)
    (q : QTMTInst × ReprRedOut × FVec × FVec) : Deg2.W3Cl.AmbOut :=
  (alg (mtcInst q.1 q.2.1 q.2.2.1 q.2.2.2)).elim [] fun r =>
    [(prL q.1.field.p q.1.dims r.1, r.2.map (prL q.1.field.p q.1.dims))]

end GroupIso.W5Cl
