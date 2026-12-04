import GroupIso.Deg2.Cl.Steps
import GroupIso.Deg2.Cl.Block

/-!
# Step C5: the residual instance, on lists

`transport:two-reductions-before-solving-matrices`, `family:embedding-projection-construction`, `prop:deg2-classical`. After the projected step has returned the
coset `a S` of the linear transporter in `E`, with a straight-line program in the generators of
`H` for `a` and the generators `s_k` of `S`, the residual equation
`β_s(0) = w` (`β_s(u) = L^I_s u + ι(α_s(x) - x)`, `w = ι(α_{a⁻¹}(y) - x)`,
`family:affine-projection`) is an instance of `prop:affine-transporter-flag` (`MTC.ATInst`) in the
coordinates of the degree-one presentation `ker π ≅ ⊕_λ U_λ ⊗ F_p^{m_λ}`:

* the coordinates (`kDim`, `kOff`, `kN`, `kU`): the summand `λ` occupies a block of `m_λ dim U_λ`
  consecutive coordinates, copy-major: the coordinate `k dim U_λ + u` is `u ⊗ e_k`;
* the action of `s_k` (`resL`): block diagonal, `1_{m_λ} ⊗ ρ_{U_λ}(s_k)` on the block of `λ`,
  from the matrices `ρ_i(s_k)` obtained by evaluating the program on the representation matrices
  (`repsE`);
* the translations (`deltaL`, `crdL`): `ι(α_{s_k}(x) - x)` from the affine matrices
  `[[L_g, c_g], [0, 1]]` of the generators (`affJ`) evaluated by the program (`affE`), written in
  the coordinates of `ker π` by solving one linear system modulo the denominator of `I`;
* the target `w` (`targetL`), from the inverse of the affine matrix of `a`;
* the flag (`boundsL`, `flagL`): the prefixes ending at the copies (`family:embedding-projection-construction`), with
  quotients of dimension `dim U_λ ≤ d`.

The field is `F_p` presented by `X` (`FieldPres.prime p`); the bound on the flag quotients is
`Σ d_i + 1` and the budget `p · budget`.
-/

namespace GroupIso.Deg2.Cl

open GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3 GroupIso.GroupIsoSec.ModAlg
  GroupIso.Classical

/-- The default kernel summand. -/
abbrev ks0 : Option (ℕ × Bool) × ℕ × FMat := (none, 0, [])

/-- The type of the kernel summand `e`. -/
def kTy (ker : List (Option (ℕ × Bool) × ℕ × FMat)) (e : ℕ) : Option (ℕ × Bool) :=
  (ker.getD e ks0).1

/-- The multiplicity of the kernel summand `e`. -/
def kMu (ker : List (Option (ℕ × Bool) × ℕ × FMat)) (e : ℕ) : ℕ := (ker.getD e ks0).2.1

/-- The embedding matrix of the kernel summand `e`. -/
def kEmb (ker : List (Option (ℕ × Bool) × ℕ × FMat)) (e : ℕ) : FMat := (ker.getD e ks0).2.2

/-- `dim U_λ` for a kernel summand type: `1` for the trivial line, `d_i` for the factor `i`. -/
def kU (dims : List ℕ) (u : Option (ℕ × Bool)) : ℕ :=
  match u with
  | none => 1
  | some v => dims.getD v.1 0

theorem kU_eq_elim (dims : List ℕ) (u : Option (ℕ × Bool)) :
    kU dims u = u.elim 1 fun v => dims.getD v.1 0 := by
  cases u <;> rfl

/-- The size `m_λ dim U_λ` of the block of a kernel summand. -/
def kN (dims : List ℕ) (e : Option (ℕ × Bool) × ℕ × FMat) : ℕ := e.2.1 * kU dims e.1

/-- The offset of the block of the summand `e`. -/
def kOff (dims : List ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat)) (e : ℕ) : ℕ :=
  MTC.Alg.sumL ((ker.take e).map (kN dims))

/-- The dimension of the coordinates of `ker π`. -/
def kDim (dims : List ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat)) : ℕ :=
  MTC.Alg.sumL (ker.map (kN dims))

/-- The transpose of an `n × n` matrix. -/
def trP (n : ℕ) (A : FMat) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j => ent A j i

/-- The matrix of `U_λ`, from the matrices `Ms[i]` of the natural modules: `1` (`1 × 1`) for the
trivial line, `Ms[i]` for the factor `i`, and its inverse transpose for the dual. -/
def tyMat (p : ℕ) (dims : List ℕ) (Ms : List FMat) (u : Option (ℕ × Bool)) : FMat :=
  u.elim [[[1]]] fun v =>
    if v.2 = true then trP (dims.getD v.1 0) (matInvP p (dims.getD v.1 0) (Ms.getD v.1 []))
    else Ms.getD v.1 []

/-- The entry `(j, j')` of `1_m ⊗ A` (`A` of size `u`), copy-major. -/
def copyEnt (u : ℕ) (A : FMat) (j j' : ℕ) : ℕ :=
  if (j / u == j' / u) = true then elt A (j % u) (j' % u) else 0

/-- The row `j` of the block of the summand `e` in the matrix of the action on the coordinates of
`ker π`. -/
def resRow (p : ℕ) (dims : List ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat)) (Ms : List FMat)
    (e j : ℕ) : FVec :=
  (List.range (kDim dims ker)).map fun c =>
    [md p (if kOff dims ker e ≤ c then
      (if c < kOff dims ker e + kN dims (ker.getD e ks0) then
        copyEnt (kU dims (kTy ker e)) (tyMat p dims Ms (kTy ker e)) j
          (c - kOff dims ker e) else 0) else 0)]

/-- The rows of the block of the summand `e`. -/
def resBlock (p : ℕ) (dims : List ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat))
    (Ms : List FMat) (e : ℕ) : FMat :=
  (List.range (kN dims (ker.getD e ks0))).map (resRow p dims ker Ms e)

/-- The block-diagonal matrix of the action on the coordinates of `ker π`. -/
def resL (p : ℕ) (dims : List ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat)) (Ms : List FMat) :
    FMat :=
  (List.range ker.length).flatMap (resBlock p dims ker Ms)

/-- The column `j` of the block of the summand `e` of the embedding of `ker π` into `I`. -/
def kcCol (dims : List ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat)) (dI e j : ℕ) : FVec :=
  (List.range dI).map fun r =>
    ent (kEmb ker e) r (j / kU dims (kTy ker e) +
      (kMu ker e) * (j % kU dims (kTy ker e)))

/-- The columns of the block of the summand `e`. -/
def kcBlock (dims : List ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat)) (dI e : ℕ) :
    List FVec :=
  (List.range (kN dims (ker.getD e ks0))).map (kcCol dims ker dI e)

/-- The columns of the embedding of `ker π` into `I`, in the copy-major coordinates: the
coordinate `k dim U_λ + u` of the block of `λ` is the column `k + m_λ u` of the listed
embedding (whose coordinates are `u ⊗ e_k ↦ k + m_λ u`). -/
def kerCols (dims : List ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat)) (dI : ℕ) : List FVec :=
  (List.range ker.length).flatMap (kcBlock dims ker dI)

/-- The coordinates in `ker π` of a vector `y` of `I`: a solution of `Σ_c z_c Zc_c + Σ_l t_l B_l =
y`, truncated to the first `D1` coordinates, in normal form. -/
def crdL (p dI D1 : ℕ) (Zc B : List FVec) (y : FVec) : FVec :=
  (List.range D1).map fun i => [md p (vel ((FpLA.solve p dI (Zc.length + B.length)
    (repMat dI (Zc.length + B.length) (Zc ++ B)) y).getD []) i)]

/-- The `(D+1) × (D+1)` matrix `[[L, c], [0, 1]]` over `F_p`. -/
def affP (p D : ℕ) (L : FMat) (c : FVec) : FMat :=
  (List.range (D + 1)).map fun i => (List.range (D + 1)).map fun j =>
    [md p (if i < D then (if j < D then elt L i j else vel c i) else (if j < D then 0 else 1))]

/-- The point `(x, 1)`. -/
def extP (p D : ℕ) (x : FVec) : FVec :=
  (List.range (D + 1)).map fun i => [md p (if i < D then vel x i else 1)]

/-- The first `D` coordinates. -/
def headP (D : ℕ) (v : FVec) : FVec := (List.range D).map fun i => v.getD i []

/-- `ι(pr(z) - x)` for a point `z = (z', 1)` of `F_p^{D+1}`. -/
def iotaDiff (p D dI : ℕ) (iota : FMat) (z x : FVec) : FVec :=
  matVecR p dI D iota (vecAddP p D (headP D z) (vecNegP p D x))

/-- The affine matrices of the generators of `H`. -/
def affJ (J : QTMTInst) : List FMat :=
  (List.range J.gens.length).map fun j =>
    affP J.field.p J.x.length
      ((Classical.Alg.genMatsL J.field.p J.x.length J.dims J.reps (MTC.Alg.shapeT J.shape)).getD
        j [])
      (J.c.getD j [])

/-- The program evaluated on the affine matrices of the generators. -/
def affE (J : QTMTInst) (P : SLP) : List FMat :=
  matOps.evalL (J.field.p, J.x.length + 1) (affJ J) P

/-- The program evaluated on the matrices of the argument space `i`. -/
def repsE (J : QTMTInst) (P : SLP) (i : ℕ) : List FMat :=
  matOps.evalL (J.field.p, J.dims.getD i 0) (J.reps.map fun r => r.getD i []) P

/-- The matrices `ρ_i(s)` of the output `k` of the program, for every argument space `i`. -/
def msOf (J : QTMTInst) (P : SLP) (k : ℕ) : List FMat :=
  (List.range J.dims.length).map fun i => (repsE J P i).getD k []

/-- The ends of the copies of the summand `e` (none when `dim U_λ = 0`). -/
def bBlock (dims : List ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat)) (e : ℕ) : List ℕ :=
  if 0 < kU dims (kTy ker e) then
    (List.range (kMu ker e)).map fun k =>
      kOff dims ker e + (k + 1) * kU dims (kTy ker e)
  else []

/-- The prefix ends of the flag of `ker π`: the ends of the copies, block by block. -/
def boundsL (dims : List ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat)) : List ℕ :=
  (List.range ker.length).flatMap (bBlock dims ker)

/-- The flag: the unit vectors below each prefix end. -/
def flagL (D1 : ℕ) (bs : List ℕ) : List (List FVec) :=
  bs.map fun b => (List.range b).map (unitV D1)

/-- The residual target `ι(α_{a⁻¹}(y) - x)` from the affine matrix `A` of `a`. -/
def targetL (J : QTMTInst) (o : ReprRedOut) (A : FMat) : FVec :=
  iotaDiff J.field.p J.x.length o.modI.dim o.iota
    (matVecP J.field.p (J.x.length + 1) (matInvP J.field.p (J.x.length + 1) A)
      (extP J.field.p J.x.length J.y)) J.x

/-- **The residual instance** of `prop:affine-transporter-flag`, for the stabilizer generators
`gs` of the projected transporter and the program `P` computing the witness and `gs`. -/
def resAT (J : QTMTInst) (o : ReprRedOut) (gs : List (List ℕ)) (P : SLP) : MTC.ATInst where
  field := FieldPres.prime J.field.p
  m := J.m
  gens := gs
  D := kDim J.dims o.ker
  Lmat := (List.range gs.length).map fun k => resL J.field.p J.dims o.ker (msOf J P (k + 1))
  c := (List.range gs.length).map fun k =>
    crdL J.field.p o.modI.dim (kDim J.dims o.ker) (kerCols J.dims o.ker o.modI.dim) o.modI.B
      (iotaDiff J.field.p J.x.length o.modI.dim o.iota
        (matVecP J.field.p (J.x.length + 1) ((affE J P).getD (k + 1) [])
          (extP J.field.p J.x.length J.x)) J.x)
  flag := flagL (kDim J.dims o.ker) (boundsL J.dims o.ker)
  u := (List.range (kDim J.dims o.ker)).map fun _ => [0]
  v := crdL J.field.p o.modI.dim (kDim J.dims o.ker) (kerCols J.dims o.ker o.modI.dim) o.modI.B
    (targetL J o ((affE J P).getD 0 []))
  d := MTC.Alg.sumL J.dims + 1
  budget := J.field.p * J.budget

/-- **The residual step**, given an algorithm `atA` for `prop:affine-transporter-flag`: if the
projected transporter is `a S`, solve the residual instance and return `a h₀` with the residual
stabilizer generators. -/
def resAlg (atA : MTC.ATInst → TransOut) (x : QTMTInst × ReprRedOut × (TransOut × SLP)) :
    TransOut :=
  x.2.2.1.elim none fun ws =>
    (atA (resAT x.1 x.2.1 ws.2 x.2.2.2)).elim none fun r => some (pmul x.1.m ws.1 r.1, r.2)

end GroupIso.Deg2.Cl
