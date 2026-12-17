import GroupIso.Deg2.W5Cl.OddMTC.Math
import GroupIso.Deg2.W5Cl.OddMTC.Defs
import GroupIso.MTC.Alg.W6.Lift

/-!
# Lifting through the radical in odd characteristic: the algorithm

`linear:represented-algebra-outputs`, on lists. The norm equation solver `oddNormAlg` for an instance `x` over an
odd prime field (`ValidOdd`), from the semisimple step `ssqA` (`ssq_odd`) and the radical of
`struct:algebra` (`radA`, `GroupIso.Cited.ron90_radical`):

* `newtonL`, `newtonRun`: the Newton step `x ↦ x - c x h⁻¹ (x^* x - h)` with `c = (p + 1)/2`
  (`(eq:lift-correction)` with `y + J^{i+1} = δ(x)/2`, `linear:represented-algebra-outputs`), iterated `2n²` times;
  since `J^{2n²+1} = 0`, it turns a solution modulo `J` into an exact solution.
* `radL`: a spanning list of `J = rad F` (the radical of `ι(F)` read back in `F`).
* `basisP`, `prodsP`, `layStep`, `layRun`: bases `L_i` of `J^i = J^{i-1} J`, `i = 1, …, 2n²`,
  collected in one list.
* `kerStart b = 1 + c (b - b^*)`, the generators of the kernel layers (`linear:represented-algebra-outputs`).
* `oddNormAlg`: the lifted solution of the semisimple step, the unitary lifts of its generators of
  `U(F/J)`, and the unitary lifts of `1 + skew(b)` for the elements `b` of the bases of the `J^i`.
-/

namespace GroupIso.W7ClOdd

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC
  GroupIso.FqLA Matrix

variable (F : FieldPres)

/-! ### Definitions -/

/-- The matrix `a A + b B`, in normal form. -/
def linMat (n a : ℕ) (A : FMat) (b : ℕ) (B : FMat) : FMat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    rd F (addE (scaleE a (entry A i j)) (scaleE b (entry B i j)))

/-- The pair `a w + b w'`. -/
def linPair (n a : ℕ) (w : FPair) (b : ℕ) (w' : FPair) : FPair :=
  (linMat F n a w.1 b w'.1, linMat F n a w.2 b w'.2)

/-- The product of pairs. -/
def mulPairL (n : ℕ) (w w' : FPair) : FPair := (matMul F n w.1 w'.1, matMul F n w.2 w'.2)

/-- The unit `(I, I)`. -/
def oneP (n : ℕ) : FPair := (idMat F n, idMat F n)

/-- The inverse of a pair. -/
def invPairL (n : ℕ) (w : FPair) : FPair := (invMat F n w.1, invMat F n w.2)

/-- **The Newton step** `x ↦ x + ((p-1)/2) x h⁻¹ (x^* x + (p-1) h)`, that is
`x - c x h⁻¹ (x^* x - h)` with `c = 1/2` (`linear:represented-algebra-outputs`). -/
def newtonL (n : ℕ) (hinv h x : FPair) : FPair :=
  linPair F n 1 x ((F.p - 1) / 2) (mulPairL F n (mulPairL F n x hinv)
    (linPair F n 1 (mulPairL F n (starPairL n x) x) (F.p - 1) h))

/-- `fuel` Newton steps. -/
def newtonRun (n : ℕ) (hinv h x : FPair) (fuel : ℕ) : FPair :=
  loopFuel (fun _ => false) (newtonL F n hinv h) fuel x

/-- `1 + c (b - b^*)`, `c = (p + 1)/2`. -/
def kerStart (n : ℕ) (b : FPair) : FPair :=
  linPair F n 1 (oneP F n) 1 (linPair F n ((F.p + 1) / 2) b ((F.p - 1) / 2) (starPairL n b))

/-- The coordinates of a pair: `v[a n + b] = U_{ab}`, `v[n² + a n + b] = V_{ab}`. -/
def pairToVec (n : ℕ) (w : FPair) : FVec :=
  (List.range (n * n + n * n)).map fun c =>
    if c < n * n then entry w.1 (c / n) (c % n) else entry w.2 ((c - n * n) / n) ((c - n * n) % n)

/-- A basis of the span of `ws`, as normalized pairs. -/
def basisP (n : ℕ) (ws : List FPair) : List FPair :=
  ((spanBasis F (n * n + n * n) (ws.map (pairToVec n))).take (n * n + n * n)).map fun v =>
    normPairL F n (vecToPair n v)

/-- All products `w r`. -/
def prodsP (n : ℕ) (ws rs : List FPair) : List FPair :=
  ws.flatMap fun w => rs.map fun r => mulPairL F n w r

/-- A spanning list of `J = rad F`: the radical of `ι(F)` (`struct:algebra`) read back in `F`. -/
def radL (radA : AlgInst → List FMat) (x : NormInst) : List FPair :=
  (radA (toAlgInst x.toSSQ)).map (recoverL x.field x.n x.basis)

/-- One layer: from a basis `L` of `J^i` to a basis of `J^{i+1}`, collecting `L`. -/
def layStep (z : NormInst × List FPair) (st : List FPair × List FPair) : List FPair × List FPair :=
  (basisP z.1.field z.1.n (prodsP z.1.field z.1.n st.1 z.2), st.2 ++ st.1)

/-- The bases of `J^1, …, J^{2n²}`, collected in one list (`.2`). -/
def layRun (radA : AlgInst → List FMat) (x : NormInst) : List FPair × List FPair :=
  loopFuel (fun _ => false) (layStep (x, radL radA x)) (2 * x.n * x.n)
    (basisP x.field x.n (radL radA x), [])

/-- **The norm equation solver in odd characteristic** (`linear:represented-algebra-outputs`). -/
def oddNormAlg (ssqA : NormInst → SSQOut) (radA : AlgInst → List FMat) (x : NormInst) :
    Option FPair × List FPair :=
  ((ssqA x).1.map fun w => newtonRun x.field x.n (invPairL x.field x.n x.h) x.h w (2 * x.n * x.n),
    (ssqA x).2.map (fun g => newtonRun x.field x.n (oneP x.field x.n) (oneP x.field x.n) g
        (2 * x.n * x.n)) ++
      (layRun radA x).2.map fun b => newtonRun x.field x.n (oneP x.field x.n) (oneP x.field x.n)
        (kerStart x.field x.n b) (2 * x.n * x.n))

/-! ### Decoding -/

variable {F} (hF : F.Valid)

include hF in
theorem decMat_linMat (n a : ℕ) (A : FMat) (b : ℕ) (B : FMat) :
    decMat F.dec n n (linMat F n a A b B) =
      (a : F.K) • decMat F.dec n n A + (b : F.K) • decMat F.dec n n B := by
  ext i j
  rw [decMat, linMat, getD_getD_map_range _ _ _ _ i.2 j.2, dec_rd hF, dec_addE, dec_scaleE,
    dec_scaleE]
  rfl

include hF in
theorem decPair_linPair (n a : ℕ) (w : FPair) (b : ℕ) (w' : FPair) :
    decPair F.dec n (linPair F n a w b w') =
      (a : F.K) • decPair F.dec n w + (b : F.K) • decPair F.dec n w' := by
  simp only [linPair, decPair, decMat_linMat hF]; rfl

include hF in
theorem decPair_mulPairL (n : ℕ) (w w' : FPair) :
    decPair F.dec n (mulPairL F n w w') = decPair F.dec n w * decPair F.dec n w' := by
  simp only [mulPairL, decPair, decMat_matMul hF]; rfl

include hF in
theorem decPair_oneP (n : ℕ) : decPair F.dec n (oneP F n) = 1 := by
  simp only [oneP, decPair, decMat_idMat hF]; rfl

include hF in
theorem decPair_invPairL (n : ℕ) {w : FPair} {hinv : E n F.K}
    (h : decPair F.dec n w * hinv = 1) : decPair F.dec n (invPairL F n w) = hinv := by
  have h1 : decMat F.dec n n w.1 * hinv.1 = 1 := congrArg Prod.fst h
  have h2 : decMat F.dec n n w.2 * hinv.2 = 1 := congrArg Prod.snd h
  simp only [invPairL, decPair, decMat_invMat hF _ _ h1, decMat_invMat hF _ _ h2]

/-- The scalar `c = (p + 1)/2`. -/
noncomputable def cK (F : FieldPres) : F.K := ((F.p + 1) / 2 : ℕ)

theorem odd_of_prime_ne_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : p % 2 = 1 :=
  Nat.odd_iff.1 (hp.odd_of_ne_two h2)

include hF in
theorem two_mul_cK (h2 : F.p ≠ 2) : 2 * cK F = 1 := by
  have hodd := odd_of_prime_ne_two hF.prime h2
  have e : 2 * ((F.p + 1) / 2) = F.p + 1 := by omega
  have := congrArg (fun m : ℕ => (m : F.K)) e
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, natCast_p, zero_add] at this
  rw [cK, ← this]; norm_num

include hF in
theorem cast_pred_half (h2 : F.p ≠ 2) : (((F.p - 1) / 2 : ℕ) : F.K) = -cK F := by
  have hodd := odd_of_prime_ne_two hF.prime h2
  have e : (F.p - 1) / 2 + (F.p + 1) / 2 = F.p := by omega
  have := congrArg (fun m : ℕ => (m : F.K)) e
  simp only [Nat.cast_add, natCast_p] at this
  rw [cK]; exact eq_neg_of_add_eq_zero_left this

include hF in
theorem cast_pred : ((F.p - 1 : ℕ) : F.K) = -1 := by
  rw [Nat.cast_sub hF.prime.one_le, natCast_p, Nat.cast_one, zero_sub]

include hF in
theorem decPair_newtonL (h2 : F.p ≠ 2) (n : ℕ) (hinv h x : FPair) :
    decPair F.dec n (newtonL F n hinv h x) =
      newtonE (cK F) (decPair F.dec n hinv) (decPair F.dec n h) (decPair F.dec n x) := by
  simp only [newtonL, newtonE, decPair_linPair hF, decPair_mulPairL hF, decPair_starPairL,
    Nat.cast_one, one_smul, cast_pred_half hF h2, cast_pred hF, neg_smul, ← sub_eq_add_neg]

include hF in
theorem decPair_newtonRun (h2 : F.p ≠ 2) (n : ℕ) (hinv h x : FPair) (fuel : ℕ) :
    decPair F.dec n (newtonRun F n hinv h x fuel) =
      (newtonE (cK F) (decPair F.dec n hinv) (decPair F.dec n h))^[fuel] (decPair F.dec n x) := by
  rw [newtonRun, loopFuel_eq_iterate]
  have e : (fun s : FPair => if (fun _ => false) s = true then s else newtonL F n hinv h s) =
      newtonL F n hinv h := by funext s; simp
  rw [e]
  induction fuel generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, decPair_newtonL hF h2]

include hF in
theorem decPair_kerStart (h2 : F.p ≠ 2) (n : ℕ) (b : FPair) :
    decPair F.dec n (kerStart F n b) = 1 + skew (cK F) (decPair F.dec n b) := by
  simp only [kerStart, decPair_linPair hF, decPair_oneP hF, decPair_starPairL, Nat.cast_one,
    one_smul, cast_pred_half hF h2, skew, neg_smul, smul_sub, ← sub_eq_add_neg]
  rfl

theorem decVec_pairToVec {K : Type*} [CommRing K] (dec : FElt → K) (n : ℕ) (w : FPair) :
    decVec dec (n * n + n * n) (pairToVec n w) = ofE (decPair dec n w) := by
  funext c
  simp only [decVec, pairToVec, ofE, decPair, decMat]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  split_ifs <;> rfl

end GroupIso.W7ClOdd
