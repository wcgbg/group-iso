import GroupIso.Deg2.Enc.SymDefs
import GroupIso.Deg2.Alg2.FibSize
import GroupIso.Cited.Algorithmic.KantorLuks90

/-!
# Encoded group elements with their affine data

Supporting definitions for the original encoding with an additive kernel
(`Deg2/Enc/SymDefs.lean`, `prelim:group-encoding`). The algorithms of `GroupIso/F2Enc/` compute with
group elements in the original encoding (`prelim:group-encoding`: "All subgroup generators, witnesses, and
kernel elements are returned in the original group encoding") together with their affine data in
quotient coordinates (`transport:local-size`: `(L_g, c_g)(L_h, c_h) = (L_g L_h, c_g + L_g c_h)`),
the data `QData` of `Deg2/Alg2/FibData.lean`. A *carried element* is a pair (encoding, data).

* `cOne`, `cMul`, `cInv`: the scheme's operations on encodings, with `qdOne`, `qdMul`, `qdInv`.
* `cEval`: evaluation along a straight-line program; `cWord`: evaluation of a word.
* `cConj`, `cPow`, `cComb`: conjugates, powers, and products `∏ b_i^{α_i}`.
* `cBound`: a polynomial bound on the length of every carried element produced by the operations.
* Certificates of polynomial time.
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.CohomAlg2
  Turing.MultiTapeTM ComputableInPolyTime

variable (S : GrpEncScheme)

/-- A carried element: an encoding and its affine data. -/
abbrev Car : Type := S.El × QData

/-- The parameters: the description and the parameters of the affine data. -/
abbrev CPar : Type := S.Dsc × QPar

/-- The encoding of carried elements. -/
abbrev encCar : Car S ↪ List Bool := encPair S.encEl encQData

/-- The encoding of the parameters. -/
abbrev encCPar : CPar S ↪ List Bool := encPair S.encDsc encQPar

variable {S}

/-! ### Definitions -/

/-- The identity. -/
def cOne (par : CPar S) : Car S := (S.one par.1, qdOne par.2)

/-- Products. -/
def cMul (par : CPar S) (a b : Car S) : Car S := (S.mul par.1 a.1 b.1, qdMul par.2 a.2 b.2)

/-- Inverses. -/
def cInv (par : CPar S) (a : Car S) : Car S := (S.inv par.1 a.1, qdInv par.2 a.2)

/-- Evaluation along a straight-line program. -/
def cEval (par : CPar S) (gens : List (Car S)) (P : SLP) : List (Car S) :=
  slpEval cOne cMul cInv par gens P

/-- The value of a letter of a word. -/
def cLetter (par : CPar S) (gens : List (Car S)) (a : ℕ × Bool) : Car S :=
  if a.1 < gens.length then
    (if a.2 then cMul par (cOne par) (gens.getD a.1 (cOne par))
      else cInv par (gens.getD a.1 (cOne par)))
  else cOne par

/-- Evaluation of a word, from the left. -/
def cWord (par : CPar S) (gens : List (Car S)) (w : List (ℕ × Bool)) : Car S :=
  w.foldl (fun acc a => cMul par acc (cLetter par gens a)) (cOne par)

/-- The conjugate `g b g⁻¹`. -/
def cConj (par : CPar S) (g b : Car S) : Car S := cMul par (cMul par g b) (cInv par g)

/-- The power `x^n`. -/
def cPow (par : CPar S) (x : Car S) (n : ℕ) : Car S :=
  (List.range n).foldl (fun acc _ => cMul par acc x) (cOne par)

/-- The exponent read from a coordinate. -/
def expo (p : ℕ) (α : FVec) (i : ℕ) : ℕ := (α.getD i []).headD 0 % p

/-- The product `∏_i b_i^{α_i}`. -/
def cComb (par : CPar S) (B : List (Car S)) (α : FVec) : Car S :=
  (List.range B.length).foldl
    (fun acc i => cMul par acc (cPow par (B.getD i (cOne par)) (expo par.2.1 α i))) (cOne par)

/-- The additive coordinates of a carried element. -/
def cEta (par : CPar S) (x : Car S) : FVec := S.eta par.1 x.1

/-! ### Sizes -/

/-- The bound on the length of produced carried elements, for the constants `C, k` of the
scheme. -/
def cBound (C k : ℕ) (par : CPar S) : ℕ :=
  2 * (C * ((S.encDsc par.1).length + 1) ^ k) + 1 + 200 * ((encQPar par.2).length + 1) ^ 5

theorem cBound_poly (C k : ℕ) :
    PolyBounded (fun par : CPar S => (encCPar S par).length) (cBound C k) := by
  refine PolyBounded.of_forall_le (2 * C + 201) (k + 5) fun par => ?_
  have h1 : (S.encDsc par.1).length ≤ (encCPar S par).length := length_le_encPair_left _ _ _
  have h2 : (encQPar par.2).length ≤ (encCPar S par).length := length_le_encPair_right _ _ _
  set N := (encCPar S par).length
  have e1 : ((S.encDsc par.1).length + 1) ^ k ≤ (N + 1) ^ (k + 5) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have e2 : ((encQPar par.2).length + 1) ^ 5 ≤ (N + 1) ^ (k + 5) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have e3 : 1 ≤ (N + 1) ^ (k + 5) := Nat.one_le_pow _ _ (by omega)
  unfold cBound
  nlinarith

section Size

variable {C k : ℕ}
  (hS : ∀ d x y, (S.encEl (S.one d)).length ≤ C * ((S.encDsc d).length + 1) ^ k ∧
    (S.encEl (S.mul d x y)).length ≤ C * ((S.encDsc d).length + 1) ^ k ∧
    (S.encEl (S.inv d x)).length ≤ C * ((S.encDsc d).length + 1) ^ k)
include hS

theorem size_cOne (par : CPar S) : (encCar S (cOne par)).length ≤ cBound C k par := by
  have h1 := (hS par.1 (S.one par.1) (S.one par.1)).1
  have h2 := size_BQ (BQ_qdOne par.2)
  unfold cBound; erw [length_encPair]; dsimp only [cOne]; omega

theorem size_cMul (par : CPar S) (a b : Car S) :
    (encCar S (cMul par a b)).length ≤ cBound C k par := by
  have h1 := (hS par.1 a.1 b.1).2.1
  have h2 := size_BQ (BQ_qdMul par.2 a.2 b.2)
  unfold cBound; erw [length_encPair]; dsimp only [cMul]; omega

theorem size_cInv (par : CPar S) (a : Car S) :
    (encCar S (cInv par a)).length ≤ cBound C k par := by
  have h1 := (hS par.1 a.1 a.1).2.2
  have h2 := size_BQ (BQ_qdInv par.2 a.2)
  unfold cBound; erw [length_encPair]; dsimp only [cInv]; omega

theorem size_cConj (par : CPar S) (g b : Car S) :
    (encCar S (cConj par g b)).length ≤ cBound C k par := size_cMul hS _ _ _

theorem size_foldl_cMul {α : Type} (par : CPar S) (f : Car S → α → Car S) (l : List α) :
    (encCar S (l.foldl (fun acc a => cMul par acc (f acc a)) (cOne par))).length ≤
      cBound C k par := by
  cases l using List.reverseRecOn with
  | nil => exact size_cOne hS _
  | append_singleton l a _ => rw [List.foldl_append]; exact size_cMul hS _ _ _

end Size

/-! ### Polynomial time -/

theorem cOne_polyTime : ComputableInPolyTime (cOne (S := S)) (encCPar S) (encCar S) := by
  have h1 := S.one_polyTime
  have h2 := qdOne_polyTime
  unfold cOne
  polytime

theorem cMul_polyTime : ComputableInPolyTime
    (fun x : CPar S × Car S × Car S => cMul x.1 x.2.1 x.2.2)
    (encPair (encCPar S) (encPair (encCar S) (encCar S))) (encCar S) := by
  have h1 := S.mul_polyTime
  have h2 := qdMul_polyTime
  unfold cMul
  exact (h1.comp (g := fun x : CPar S × Car S × Car S => (x.1.1, x.2.1.1, x.2.2.1))
      ((fst _ _).fst'.prod ((snd _ _).fst'.fst'.prod (snd _ _).snd'.fst'))).prod
    (h2.comp (g := fun x : CPar S × Car S × Car S => (x.1.2, x.2.1.2, x.2.2.2))
      ((fst _ _).snd'.prod ((snd _ _).fst'.snd'.prod (snd _ _).snd'.snd')))

theorem cInv_polyTime : ComputableInPolyTime (fun x : CPar S × Car S => cInv x.1 x.2)
    (encPair (encCPar S) (encCar S)) (encCar S) := by
  have h1 := S.inv_polyTime
  have h2 := qdInv_polyTime
  unfold cInv
  exact (h1.comp (g := fun x : CPar S × Car S => (x.1.1, x.2.1))
      ((fst _ _).fst'.prod (snd _ _).fst')).prod
    (h2.comp (g := fun x : CPar S × Car S => (x.1.2, x.2.2)) ((fst _ _).snd'.prod (snd _ _).snd'))

theorem cEta_polyTime : ComputableInPolyTime (fun x : CPar S × Car S => cEta x.1 x.2)
    (encPair (encCPar S) (encCar S)) QTMTInst.encFVec := by
  have h1 := S.eta_polyTime
  unfold cEta
  exact h1.comp (g := fun x : CPar S × Car S => (x.1.1, x.2.1)) ((fst _ _).fst'.prod (snd _ _).fst')

end GroupIso.F2Enc
