import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Poly

/-!
# The high-rank marked family: the lists of the algorithm

The algorithm of case (iii) of `tensor:g7-unbalanced-pairing` (proof of `tensor:g7-unbalanced-pairing`) at a comparison `I` with the unbalanced one-pair pattern, at the unpaired position
`k` (`W17Unbal.uIdx`), with `X = A_j`, `Y = A_l`, `C = V_k` (`j = othJ k`, `l = othL k`) and the
listed basis `η_1, …, η_n` of the invariant pairings `B_k` (`W16Jz.bB`).

* `nRow`, `nMat`, `nVec`: the pairing matrix `N_η` (rows `s`, columns `c`, entry `η(c + d_l s)`)
  and `N_η w`;
* `xVs`: the vectors `x_m` with `N_{η_1} x_m = N_{η_m} w`, spanning the `𝔽`-line through `w`
  (`TTI2/Deep/W18Unbal/Proj.lean`);
* `aMat`, `zMat`, `pMat`, `projL`: the matrix `A = Q_v W` of the pairing values on that line, and
  the projection `P_{v,w} = 1 - W A⁻¹ Q_v` onto `ker Q(v, -)` along it (`tensor:g7-unbalanced-pairing`:
  `P_{v,w}(y) = y - w Q(v,y)/Q(v,w)`);
* `oVec`, `obsK`: **the compressed contraction** `D_{v,w}(T) = T(v, -) ∘ P_{v,w}`, listed in the
  coordinates of `V_k ⊗ V_l`;
* `shapeU`, `instU`, `evalU`: the degree-2 comparison of `(v, D_{v,w}(T))` with
  `(v', D_{v',w'}(T'))` in `A_j ⊕ (V_k ⊗ V_l)` (`tensor:g7-unbalanced-pairing`: "the compressed observation
  is an ordinary simultaneous linear-map comparison");
* `pairsK`, `okPair`, `firstPair`: the marks `(v, w) ∈ X × Y`, and the first source pair with
  compressed rank at least `dim X / 64` and `Q(v, w) ≠ 0` (`tensor:g7-unbalanced-pairing`);
* `ansU`, `cosU`, `hrK`, `hrWith`: **the high-rank marked family**: for every candidate target
  pair the degree-2 comparison; the nonempty answers are cosets `u K` of the common group
  `K = Stab_H(v, D_{v,w}(T))`, in each of which the whole tensor equation is retained.

Deviation from the paper (`tensor:g7-unbalanced-pairing`). As in Step T1 (`W11DeepT.t1With`), one degree-2
comparison of `(v, D_{v,w}(T))` with `(v', D_{v',w'}(T'))` per candidate target pair replaces the
orbit enumeration with lifts `r_ξ` and the comparison under `H_0 = Stab_H(v, w)`. The common group
of the cosets is then `K = Stab_H(v, D_{v,w}(T))`, which need not fix `w` and contains the group
`Stab_{H_0}(D_{v,w}(T))` of the paper, possibly strictly; two target pairs with the same
compressed observation give the same coset. The family is correct (it still covers the
transporter, `cosU_ok`), it has at most `p^{2b}` candidates (`tensor:g7-unbalanced-pairing`), `K ≤ H_v < H` since
`v ≠ 0`, and `D_{v,w}(T)` is still `K`-equivariant, which is all the loss in `ν` uses.

Not a numbered environment.
-/

namespace GroupIso.W18Unbal

open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt compress)
open GroupIso.Deg2.Alg2.FpA (dotP colL matInvP md vel)
open GroupIso.W9Deep (othJ othL)
open GroupIso.W16Jz (bB solN)
open GroupIso.W17Unbal (uIdx conM qM)
open GroupIso.W11DeepT (TCore vec2 zeroV cat0)
open GroupIso.W10DeepG2 (unitRows)
open GroupIso.GroupIsoSec.ModAlg (allVecs)
open GroupIso.W5Deep (sgT)
open GroupIso.W14G7P (AltOut)
open GroupIso.W15Alt (emptyOut)

/-! ### The projection along the `𝔽`-line -/

/-- The row `s` of the pairing matrix `N_η` (`η` in the coordinates `c + d_l s`). -/
def nRow (dl : ℕ) (η : FVec) (s : ℕ) : FVec := (List.range dl).map fun c => [vel η (c + dl * s)]

/-- The pairing matrix `N_η`, `d_j × d_l`. -/
def nMat (dj dl : ℕ) (η : FVec) : FMat := (List.range dj).map (nRow dl η)

/-- `N_η w`. -/
def nVec (p dj dl : ℕ) (η w : FVec) : FVec :=
  (List.range dj).map fun s => [dotP p dl (nRow dl η s) w]

/-- `x` with `N_{η₀} x = N_η w`. -/
noncomputable def xV (p dj dl : ℕ) (η₀ η w : FVec) : FVec :=
  solN p dj dl (nMat dj dl η₀) (nVec p dj dl η w)

/-- **The vectors `x_m`** with `N_{η_1} x_m = N_{η_m} w`, spanning the `𝔽`-line through `w`. -/
noncomputable def xVs (p dj dl : ℕ) (ηs : List FVec) (w : FVec) : List FVec :=
  ηs.map fun η => xV p dj dl (ηs.getD 0 []) η w

/-- The row `t` of the matrix `W` with the columns `x_m`. -/
def wRow (n : ℕ) (xs : List FVec) (t : ℕ) : FVec := (List.range n).map fun m => [vel (xs.getD m []) t]

/-- **The matrix `A = Q W`** of the pairing values on the `𝔽`-line. -/
def aMat (p dl n : ℕ) (Q : FMat) (xs : List FVec) : FMat :=
  (List.range n).map fun m => (List.range n).map fun k => [dotP p dl (Q.getD m []) (xs.getD k [])]

/-- `Z = A⁻¹ Q`, from the listed inverse `A⁻¹`. -/
def zMat (p dl n : ℕ) (Ai Q : FMat) : FMat :=
  (List.range n).map fun k => (List.range dl).map fun c => [dotP p n (Ai.getD k []) (colL n c Q)]

/-- `P = 1 - W Z`. -/
def pMat (p dl n : ℕ) (xs : List FVec) (Z : FMat) : FMat :=
  (List.range dl).map fun t => (List.range dl).map fun c =>
    [md p ((if t = c then 1 else 0) + (p - md p (dotP p n (wRow n xs t) (colL n c Z))))]

/-- **The projection `P_{v,w} = 1 - W A⁻¹ Q_v`** onto `ker Q(v, -)` along the `𝔽`-line
(`tensor:g7-unbalanced-pairing`). -/
noncomputable def projL (p dl n : ℕ) (Q : FMat) (xs : List FVec) : FMat :=
  pMat p dl n xs (zMat p dl n (matInvP p n (aMat p dl n Q xs)) Q)

/-- The product `C P` of a `d_i × d_l` and a `d_l × d_l` matrix, listed in the coordinates
`c + d_l r` of `V_i ⊗ V_l`. -/
def oVec (p di dl : ℕ) (Cm P : FMat) : FVec :=
  (List.range (di * dl)).map fun z => [dotP p dl (Cm.getD (z / dl) []) (colL dl (z % dl) P)]

/-- **The compressed contraction** `D_{v,w}(T) = T(v, -) ∘ P_{v,w}` at the position `k`
(`tensor:g7-unbalanced-pairing`). -/
noncomputable def obsK (C k : ℕ) (I : QTMTInst) (v w T : FVec) : FVec :=
  oVec I.field.p (I.d k) (I.d (othL k)) (conM I k v T)
    (projL I.field.p (I.d (othL k)) (bB C I k).length (qM I k (bB C I k) v)
      (xVs I.field.p (I.d (othJ k)) (I.d (othL k)) (bB C I k) w))

/-! ### The degree-2 comparison -/

/-- **The degree-2 module** `A_j ⊕ (V_k ⊗ V_l)`. -/
def shapeU (k : ℕ) : TensorShape := [[⟨othJ k, true, 0⟩], [⟨k, false, 0⟩, ⟨othL k, false, 0⟩]]

/-- **The degree-2 instance** comparing the listed vectors `x` and `y` of `A_j ⊕ (V_k ⊗ V_l)`,
with the group, the modules and the matrices of `I`, `N` the whole module and no translations. -/
def instU (k : ℕ) (I : QTMTInst) (x y : FVec) : QTMTInst where
  field := I.field
  m := I.m
  gens := I.gens
  dims := I.dims
  reps := I.reps
  shape := shapeU k
  P := []
  N := unitRows (I.d (othJ k) + I.d k * I.d (othL k))
  c := I.gens.map fun _ => zeroV (I.d (othJ k) + I.d k * I.d (othL k))
  x := x
  y := y
  budget := I.budget

/-- The degree-2 instance with the empty catalogue. -/
def evalU (k : ℕ) (I : QTMTInst) (x y : FVec) : EvalQTMTInst := ⟨instU k I x y, I.dims.length, cat0⟩

/-- The listed vector `(v, D_{v,w}(T))`. -/
noncomputable def pairV (C k : ℕ) (I : QTMTInst) (v w T : FVec) : FVec :=
  vec2 I.field.p (I.d (othJ k)) v (obsK C k I v w T)

/-! ### The marks and the family -/

/-- **The marks** `(v, w) ∈ X × Y` (all `p^{2b}` of them when `p^b` is within the budget). -/
def pairsK (k : ℕ) (I : QTMTInst) : List (FVec × FVec) :=
  (allVecs I.field.p (I.d (othJ k)) I.budget).flatMap fun v =>
    (allVecs I.field.p (I.d (othL k)) I.budget).map fun w => (v, w)

/-- **The test of a source pair** (`tensor:g7-unbalanced-pairing`): compressed rank at least `dim X / 64`
and `Q(v, w) ≠ 0`. -/
noncomputable def okPair (C k : ℕ) (I : QTMTInst) (T : FVec) (vw : FVec × FVec) : Bool :=
  decide (I.d (othJ k) ≤ 64 * GroupIso.W17Unbal.crkK C k I T vw.1) &&
    (qM I k (bB C I k) vw.1).any fun row => decide (0 < dotP I.field.p (I.d (othL k)) row vw.2)

/-- The first source pair. -/
noncomputable def firstPair (C k : ℕ) (I : QTMTInst) (T : FVec) : Option (FVec × FVec) :=
  (pairsK k I).find? (okPair C k I T)

/-- The nonempty answers of the degree-2 comparisons, one per candidate target pair. -/
noncomputable def ansU (alg2 : EvalQTMTInst → TransOut) (C k : ℕ) (I : QTMTInst)
    (vw : FVec × FVec) : List (List ℕ × List (List ℕ)) :=
  (pairsK k I).filterMap fun vw' =>
    alg2 (evalU k I (pairV C k I vw.1 vw.2 I.x) (pairV C k I vw'.1 vw'.2 I.y))

/-- **The cosets of the family**: the witnesses of the nonempty answers, with a succinct
generating set of the common group `K`. -/
noncomputable def cosU (alg2 : EvalQTMTInst → TransOut) (C k : ℕ) (I : QTMTInst)
    (vw : FVec × FVec) : TCore :=
  (none, (ansU alg2 C k I vw).map Prod.fst,
    compress sgT I.m ((ansU alg2 C k I vw).headD ([], [])).2)

/-- **The high-rank marked family at the position `k`** (`tensor:g7-unbalanced-pairing`). -/
noncomputable def hrK (alg2 : EvalQTMTInst → TransOut) (C k : ℕ) (g : CallSt) : AltOut :=
  (firstPair C k g.1 g.1.x).elim emptyOut fun vw => (none, cosU alg2 C k g.1 vw)

/-- **The high-rank marked family** at the unpaired position. -/
noncomputable def hrWith (alg2 : EvalQTMTInst → TransOut) (C : ℕ) (g : CallSt) : AltOut :=
  hrK alg2 C (uIdx C g.1) g

end GroupIso.W18Unbal
