import GroupIso.F3Enc.SLPKit
import GroupIso.F3Enc.KerBW
import GroupIso.F2Enc.Alg

/-!
# Straight-line programs for the answers in the original encoding with an additive kernel

`prelim:group-encoding`: "All subgroup generators, witnesses, and kernel
elements are returned in the original group encoding, with straight-line programs in `𝒮`"
(straight-line programs: `prelim:permutation-model`), for groups in the original encoding with an
additive kernel (`QTMTSymInst`, `prelim:group-encoding`).

The reduction `F2Enc.symAlg` builds every element it returns from the generators: the lifts of
the presentation generators of `J` (a program in `𝒮`), relators and corrections (`prelim:homomorphism-kernels`), conjugates of these by generators (the span closure, `transport:local-size`, run with
tags in `kerBW`), products `∏ b_i^{γ_i}` of the kernel basis, and the lifts of the answers of the
permutation-group algorithm (membership programs). `symSLP` builds, along the same steps, one
straight-line program in `𝒮` for each listed element of the answer:

* `liftsP`, `relPs`, `overP`, `corrPs`, `K0Ps`: programs for the lifts, the relators and the
  corrections (the generators of the kernel as a normal subgroup);
* `gsPMP`, `basisP`: the generators and their inverses, and the basis elements `u k u⁻¹`;
* `combP`, `liftP`, `fixP`, `kerGensP`: the products, the lifts, the corrected lifts and the
  kernel generators;
* `symSLP`: the programs of the answer, in order.

`symSLP_spec`: every program is well formed and computes the corresponding element of the answer
from the decoded generators `𝒮`, for every instance (`SymSLPSpec`). The proof follows the
computation: it uses only the group laws of the encoding scheme, not the validity of the instance.
-/

namespace GroupIso.F3Enc

open GroupIso.F2Enc GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  GroupIso.GroupIsoSec.CohomAlg2

variable {S : GrpEncScheme}

/-! ### The specification -/

/-- The listed elements of an answer: the witness, then the stabilizer generators. -/
def elemsOfS : QTMTSymInst.Out S → List S.El
  | none => []
  | some (w, gs) => w :: gs

/-- **Straight-line programs for an answer in the original encoding** (`prelim:group-encoding`, `prelim:permutation-model`): one program for each listed element of `out`, in order; each program is well formed
for the `|𝒮|` generators and computes that element from the decoded generators `𝒮`. -/
def SymSLPSpec (I : QTMTSymInst S) (out : QTMTSymInst.Out S) (slps : List SLP) : Prop :=
  List.Forall₂ (fun e P => P.WellFormed I.gensE.length ∧ P.eval (I.gensE.map I.de) = [I.de e])
    (elemsOfS out) slps

/-! ### The programs -/

section Defs

variable (memb : PermGrp × List ℕ → Option SLP) (pres : QuotGrp → ElemsOut × List QuotGrp.Word)
  (A : QTMTInst → TransOut) (I : QTMTSymInst S)

/-- The number of generators. -/
abbrev nG : ℕ := I.gensE.length

/-- The lifts of the presentation generators of `J`. -/
def liftsP : SLP := sanitize (nG I) (presO pres I).1.2

/-- The number of lifts. -/
def nL : ℕ := (presO pres I).1.2.outs.length

/-- A letter of a word in `n` generators. -/
def letterP (n : ℕ) (a : ℕ × Bool) : SLP :=
  if a.1 < n then (if a.2 then genP n a.1 else invP (genP n a.1)) else oneP

/-- A word in `n` generators. -/
def wordP (n : ℕ) (w : List (ℕ × Bool)) : SLP := prodP (w.map (letterP n))

/-- The relators evaluated on the lifts. -/
def relPs : List SLP :=
  (presO pres I).2.map fun r => composeP (liftsP pres I) (wordP (nL pres I) r)

/-- The element `w_σ(e)` over `σ ∈ J`. -/
def overP (σ : List ℕ) : SLP :=
  composeP (liftsP pres I) (headP (sanitize (nL pres I) (slpOf memb ⟨mX I, (presO pres I).1.1⟩ σ)))

/-- The corrections `s w_s(e)⁻¹` of the generators. -/
def corrPs : List SLP :=
  (List.range (nG I)).map fun j =>
    prodP [genP (nG I) j, invP (overP memb pres I ((lamGens I).getD j []))]

/-- The relators and the corrections. -/
def K0Ps : List SLP := relPs pres I ++ corrPs memb pres I

/-- The generators and their inverses. -/
def gsPMP (j : ℕ) : SLP := if j < nG I then genP (nG I) j else invP (genP (nG I) (j - nG I))

/-- The tagged kernel basis. -/
def tags : List (TC S) := kerBW (par I) I.a (gsPM I) (relC pres I ++ corrC memb pres I)

/-- The basis element `u k u⁻¹` with tag `(k, u)`. -/
def basisP (t : Tag) : SLP :=
  prodP (t.2.map (gsPMP I) ++ [(K0Ps memb pres I).getD t.1 oneP] ++
    t.2.reverse.map fun j => invP (gsPMP I j))

/-- The product `∏ b_i^{γ_i}` of the basis elements. -/
def combP (γ : FVec) : SLP :=
  prodP ((List.range (tags memb pres I).length).flatMap fun i =>
    List.replicate (expo (par I).2.1 γ i) (basisP memb pres I ((tags memb pres I).getD i default).2))

/-- The element over `σ ∈ J`. -/
def liftP (σ : List ℕ) : SLP := headP (sanitize (nG I) (slpOf memb (jGrp I) σ))

/-- The corrected element over `σ` (`fixE`). -/
def fixP (σ : List ℕ) (z w : FVec) : SLP :=
  match FpLA.solve I.B.field.p (dimD I) (corrN memb pres I) (corrM memb pres I)
      (vecNegP I.B.field.p (dimD I) (resid I (liftE memb I σ) z w)) with
  | some γ => prodP [combP memb pres I γ, liftP memb I σ]
  | none => liftP memb I σ

/-- The generators of `ker τ`. -/
def kerGensP : List SLP :=
  (FpLA.kernel I.B.field.p (dimD I) (corrN memb pres I) (corrM memb pres I)).map
    (combP memb pres I)

/-- **The programs of the answer**, in the order of `elemsOfS (symAlg memb pres A I)`. -/
def symSLP : List SLP :=
  match A (Jinst memb pres I) with
  | none => []
  | some (w, gs) => fixP memb pres I w I.B.x I.B.y ::
      (gs.map (fun σ => fixP memb pres I σ I.B.x I.B.x) ++ kerGensP memb pres I)

end Defs

/-! ### Correctness -/

section Sem

variable {memb : PermGrp × List ℕ → Option SLP} {pres : QuotGrp → ElemsOut × List QuotGrp.Word}
  {A : QTMTInst → TransOut} {I : QTMTSymInst S}

/-- The decoded generators `𝒮`. -/
abbrev gΓ (I : QTMTSymInst S) : List I.Γ := I.gensE.map I.de

/-- The carried element `c` encodes `g`. -/
def Rv (I : QTMTSymInst S) (c : Car S) (g : I.Γ) : Prop := I.de c.1 = g

theorem rv_one : Rv I (cOne (par I)) 1 := S.dec_one _

theorem rv_mul {a b : Car S} {g h : I.Γ} (ha : Rv I a g) (hb : Rv I b h) :
    Rv I (cMul (par I) a b) (g * h) := by
  unfold Rv at *
  show S.dec I.dsc (S.mul I.dsc a.1 b.1) = _
  rw [S.dec_mul]; exact congrArg₂ (· * ·) ha hb

theorem rv_inv {a : Car S} {g : I.Γ} (ha : Rv I a g) : Rv I (cInv (par I) a) g⁻¹ := by
  unfold Rv at *
  show S.dec I.dsc (S.inv I.dsc a.1) = _
  rw [S.dec_inv]; exact congrArg (·⁻¹) ha

theorem rv_cEval {gens : List (Car S)} {gs : List I.Γ} (hg : List.Forall₂ (Rv I) gens gs)
    (P : SLP) : List.Forall₂ (Rv I) (cEval (par I) gens P) (P.eval gs) :=
  slpEval_spec (R := Rv I) rv_one (fun _ _ _ _ ha hb => rv_mul ha hb) (fun _ _ ha => rv_inv ha)
    hg P

theorem rv_carGens : List.Forall₂ (Rv I) (carGens I) (gΓ I) := by
  unfold carGens gΓ
  conv_rhs => rw [← map_getD_range I.gensE (S.one I.dsc), List.map_map]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun j _ => rfl

theorem forall₂_headD {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {d₁ : α} {d₂ : β} (hd : R d₁ d₂) : R (l₁.headD d₁) (l₂.headD d₂) := by
  cases h with
  | nil => exact hd
  | cons h _ => exact h

theorem length_gΓ : (gΓ I).length = nG I := by simp [gΓ]

/-- The value of a letter. -/
def letterVal {G : Type*} [Group G] (ys : List G) (a : ℕ × Bool) : G :=
  if a.1 < ys.length then (if a.2 then ys.getD a.1 1 else (ys.getD a.1 1)⁻¹) else 1

theorem rv_cWord {gens : List (Car S)} {ys : List I.Γ} (hg : List.Forall₂ (Rv I) gens ys)
    (w : List (ℕ × Bool)) : Rv I (cWord (par I) gens w) ((w.map (letterVal ys)).prod) := by
  have hlen := hg.length_eq
  have key : ∀ (acc : Car S) (y : I.Γ), Rv I acc y →
      Rv I (w.foldl (fun acc a => cMul (par I) acc (cLetter (par I) gens a)) acc)
        (y * (w.map (letterVal ys)).prod) := by
    induction w with
    | nil => intro acc y h; simpa using h
    | cons a w ih =>
      intro acc y h
      rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
      refine ih _ _ (rv_mul h ?_)
      unfold cLetter letterVal
      have hx := forall₂_getD' hg (rv_one (I := I)) a.1
      by_cases ha : a.1 < gens.length
      · have ha' : a.1 < ys.length := hlen ▸ ha
        simp only [ha, ha', ite_true]
        cases a.2
        · exact rv_inv hx
        · simpa using rv_mul rv_one hx
      · have ha' : ¬ a.1 < ys.length := hlen ▸ ha
        simp only [ha, ha', ite_false]
        exact rv_one
  simpa [cWord] using key _ _ rv_one

theorem cmp_letterP {G : Type*} [Group G] (ys : List G) (a : ℕ × Bool) :
    Cmp ys (letterP ys.length a) [letterVal ys a] := by
  unfold letterP letterVal
  by_cases ha : a.1 < ys.length
  · simp only [ha, ite_true]
    cases a.2
    · exact cmp_invP (cmp_genP ys a.1)
    · exact cmp_genP ys a.1
  · simp only [ha, ite_false]
    exact cmp_oneP ys

theorem cmp_wordP {G : Type*} [Group G] (ys : List G) (w : List (ℕ × Bool)) :
    Cmp ys (wordP ys.length w) [(w.map (letterVal ys)).prod] := by
  unfold wordP
  refine cmp_prodP' ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun a _ => cmp_letterP ys a

/-- The lifts, as elements. -/
abbrev liftsVal (pres : QuotGrp → ElemsOut × List QuotGrp.Word) (I : QTMTSymInst S) : List I.Γ :=
  (presO pres I).1.2.eval (gΓ I)

theorem rv_lifts : List.Forall₂ (Rv I) (lifts pres I) (liftsVal pres I) :=
  rv_cEval rv_carGens _

theorem cmp_liftsP : Cmp (gΓ I) (liftsP pres I) (liftsVal pres I) := by
  have := cmp_sanitize (gΓ I) (presO pres I).1.2
  rwa [length_gΓ] at this

theorem nL_eq : nL pres I = (liftsVal pres I).length := by simp [nL, SLP.eval]

/-- A program `P` computes the element encoded by `c`. -/
abbrev CmpC (I : QTMTSymInst S) (c : Car S) (P : SLP) : Prop := Cmp (gΓ I) P [I.de c.1]

theorem cmpC_of {c : Car S} {P : SLP} {g : I.Γ} (hc : Rv I c g) (hP : Cmp (gΓ I) P [g]) :
    CmpC I c P := by
  unfold CmpC; rw [hc]; exact hP

theorem relPs_spec : List.Forall₂ (CmpC I) (relC pres I) (relPs pres I) := by
  unfold relC relPs
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun r _ => cmpC_of (rv_cWord rv_lifts r) ?_
  refine cmp_composeP cmp_liftsP ?_
  rw [nL_eq]
  exact cmp_wordP _ r

/-- The membership program over the presentation generators. -/
abbrev memP (memb : PermGrp × List ℕ → Option SLP) (pres : QuotGrp → ElemsOut × List QuotGrp.Word)
    (I : QTMTSymInst S) (σ : List ℕ) : SLP :=
  slpOf memb ⟨mX I, (presO pres I).1.1⟩ σ

theorem rv_overE (σ : List ℕ) :
    Rv I (overE memb pres I σ) (((memP memb pres I σ).eval (liftsVal pres I)).headD 1) :=
  forall₂_headD (rv_cEval rv_lifts _) rv_one

theorem cmp_overP (σ : List ℕ) :
    Cmp (gΓ I) (overP memb pres I σ) [((memP memb pres I σ).eval (liftsVal pres I)).headD 1] := by
  refine cmp_composeP cmp_liftsP ?_
  rw [nL_eq]
  exact cmp_headP (cmp_sanitize _ _)

theorem corrPs_spec : List.Forall₂ (CmpC I) (corrC memb pres I) (corrPs memb pres I) := by
  unfold corrC corrPs
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun j _ => ?_
  have hg : Rv I ((carGens I).getD j (cOne (par I))) ((gΓ I).getD j 1) :=
    forall₂_getD' rv_carGens rv_one j
  refine cmpC_of (rv_mul hg (rv_inv (rv_overE _))) ?_
  have h1 := cmp_genP (gΓ I) j
  rw [length_gΓ] at h1
  have := cmp_prodP' (List.Forall₂.cons h1 (List.Forall₂.cons (cmp_invP (cmp_overP
    (memb := memb) (pres := pres) (I := I) ((lamGens I).getD j []))) List.Forall₂.nil))
  simpa using this

theorem K0Ps_spec : List.Forall₂ (CmpC I) (relC pres I ++ corrC memb pres I) (K0Ps memb pres I) :=
  List.rel_append relPs_spec corrPs_spec

theorem cmp_K0P (k : ℕ) :
    CmpC I ((relC pres I ++ corrC memb pres I).getD k (cOne (par I))) ((K0Ps memb pres I).getD k oneP) :=
  forall₂_getD' K0Ps_spec (cmpC_of rv_one (cmp_oneP _)) k

/-- The generator or inverse generator with index `j`. -/
def gsVal (I : QTMTSymInst S) (j : ℕ) : I.Γ :=
  if j < nG I then (gΓ I).getD j 1 else ((gΓ I).getD (j - nG I) 1)⁻¹

theorem rv_gsPM (j : ℕ) : Rv I ((gsPM I).getD j (cOne (par I))) (gsVal I j) := by
  have hc := rv_carGens (I := I)
  have hlen : (carGens I).length = nG I := by rw [hc.length_eq, length_gΓ]
  unfold gsPM gsVal
  by_cases hj : j < nG I
  · simp only [hj, ite_true]
    rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hj)]
    exact forall₂_getD' hc rv_one j
  · simp only [hj, ite_false]
    rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
    have hm : List.Forall₂ (Rv I) ((carGens I).map (cInv (par I))) ((gΓ I).map (·⁻¹)) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hc.imp fun _ _ h => rv_inv h
    have := forall₂_getD' hm rv_one (j - nG I)
    have e : ((gΓ I).map (·⁻¹)).getD (j - nG I) 1 = ((gΓ I).getD (j - nG I) 1)⁻¹ := by
      by_cases hj2 : j - nG I < (gΓ I).length
      · rw [List.getD_eq_getElem _ _ (by simpa using hj2), List.getElem_map,
          List.getD_eq_getElem _ _ hj2]
      · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hj2),
          List.getD_eq_default _ _ (Nat.le_of_not_lt hj2), inv_one]
    rw [← e]; exact this

theorem cmp_gsPMP (j : ℕ) : Cmp (gΓ I) (gsPMP I j) [gsVal I j] := by
  unfold gsPMP gsVal
  have h := cmp_genP (gΓ I)
  rw [length_gΓ] at h
  by_cases hj : j < nG I
  · simp only [hj, ite_true]; exact h j
  · simp only [hj, ite_false]; exact cmp_invP (h _)

/-- The value of `u x u⁻¹`. -/
def conjVal (I : QTMTSymInst S) (u : List ℕ) (x : I.Γ) : I.Γ :=
  (u.map (gsVal I)).prod * x * (u.reverse.map fun j => (gsVal I j)⁻¹).prod

theorem rv_conjW (u : List ℕ) {c : Car S} {x : I.Γ} (hc : Rv I c x) :
    Rv I (conjW (par I) (gsPM I) u c) (conjVal I u x) := by
  induction u with
  | nil => simpa [conjW, conjVal] using hc
  | cons j u ih =>
    have h := rv_mul (rv_mul (rv_gsPM (I := I) j) ih) (rv_inv (rv_gsPM (I := I) j))
    have e : conjVal I (j :: u) x = gsVal I j * conjVal I u x * (gsVal I j)⁻¹ := by
      simp only [conjVal, List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, mul_one, mul_assoc]
    rw [e]; exact h

theorem cmp_basisP (t : Tag) :
    Cmp (gΓ I) (basisP memb pres I t)
      [conjVal I t.2 (I.de ((relC pres I ++ corrC memb pres I).getD t.1 (cOne (par I))).1)] := by
  unfold basisP conjVal
  have h := cmp_prodP' (gs := gΓ I) (Ps := t.2.map (gsPMP I) ++ [(K0Ps memb pres I).getD t.1 oneP] ++
      t.2.reverse.map fun j => invP (gsPMP I j))
    (xs := t.2.map (gsVal I) ++ [I.de ((relC pres I ++ corrC memb pres I).getD t.1 (cOne (par I))).1] ++
      t.2.reverse.map fun j => (gsVal I j)⁻¹) ?_
  · simpa [List.prod_append, mul_assoc] using h
  · refine List.rel_append (List.rel_append ?_ ?_) ?_
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun j _ => cmp_gsPMP j
    · exact List.Forall₂.cons (cmp_K0P (memb := memb) (pres := pres) (I := I) t.1) List.Forall₂.nil
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun j _ => cmp_invP (cmp_gsPMP j)

theorem cmp_basis_mem {x : TC S} (hx : x ∈ tags memb pres I) : CmpC I x.1 (basisP memb pres I x.2) := by
  refine cmpC_of ?_ (cmp_basisP x.2)
  rw [show x.1 = _ from kerBW_conj _ _ _ _ hx]
  exact rv_conjW _ rfl

theorem basis_eq_tags : basis memb pres I = (tags memb pres I).map Prod.fst :=
  (kerBW_fst _ _ _ _).symm

theorem rv_cPow {x : Car S} {g : I.Γ} (hx : Rv I x g) (n : ℕ) :
    Rv I (cPow (par I) x n) (g ^ n) := by
  unfold cPow
  induction n with
  | zero => simpa using rv_one (I := I)
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
    exact rv_mul ih hx

theorem rv_cComb (B : List (Car S)) (γ : FVec) :
    Rv I (cComb (par I) B γ) (((List.range B.length).map fun i =>
      (I.de (B.getD i (cOne (par I))).1) ^ (expo (par I).2.1 γ i)).prod) := by
  unfold cComb
  have key : ∀ (l : List ℕ) (acc : Car S) (y : I.Γ), Rv I acc y →
      Rv I (l.foldl (fun acc i => cMul (par I) acc
        (cPow (par I) (B.getD i (cOne (par I))) (expo (par I).2.1 γ i))) acc)
        (y * (l.map fun i => (I.de (B.getD i (cOne (par I))).1) ^ (expo (par I).2.1 γ i)).prod) := by
    intro l
    induction l with
    | nil => intro acc y h; simpa using h
    | cons i l ih =>
      intro acc y h
      rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
      exact ih _ _ (rv_mul h (rv_cPow rfl _))
  simpa using key _ _ _ rv_one

theorem forall₂_flatMap {α β γ : Type*} {R : β → γ → Prop} {f : α → List β} {g : α → List γ}
    (l : List α) (h : ∀ a ∈ l, List.Forall₂ R (f a) (g a)) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem forall₂_replicate {β γ : Type*} {R : β → γ → Prop} {b : β} {c : γ} (h : R b c) (n : ℕ) :
    List.Forall₂ R (List.replicate n b) (List.replicate n c) := by
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n ih => exact List.Forall₂.cons h ih

theorem prod_flatMap_replicate {G : Type*} [Monoid G] (l : List ℕ) (e : ℕ → ℕ) (v : ℕ → G) :
    (l.flatMap fun i => List.replicate (e i) (v i)).prod = (l.map fun i => v i ^ e i).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih, List.prod_replicate]

theorem cmp_combP (γ : FVec) : CmpC I (cComb (par I) (basis memb pres I) γ) (combP memb pres I γ) := by
  rw [basis_eq_tags]
  refine cmpC_of (rv_cComb _ γ) ?_
  unfold combP
  set T := tags memb pres I
  have h := cmp_prodP' (gs := gΓ I)
    (Ps := (List.range T.length).flatMap fun i =>
      List.replicate (expo (par I).2.1 γ i) (basisP memb pres I (T.getD i default).2))
    (xs := (List.range T.length).flatMap fun i =>
      List.replicate (expo (par I).2.1 γ i) (I.de ((T.map Prod.fst).getD i (cOne (par I))).1)) ?_
  · rw [prod_flatMap_replicate] at h
    simpa using h
  · refine forall₂_flatMap _ fun i hi => forall₂_replicate ?_ _
    have hi' : i < T.length := List.mem_range.1 hi
    have hmem : T.getD i default ∈ T := by
      rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
    have e : (T.map Prod.fst).getD i (cOne (par I)) = (T.getD i default).1 := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map,
        List.getD_eq_getElem _ _ hi']
    rw [e]; exact cmp_basis_mem hmem

theorem rv_liftE (σ : List ℕ) :
    Rv I (liftE memb I σ) (((slpOf memb (jGrp I) σ).eval (gΓ I)).headD 1) :=
  forall₂_headD (rv_cEval rv_carGens _) rv_one

theorem cmp_liftP (σ : List ℕ) :
    Cmp (gΓ I) (liftP memb I σ) [((slpOf memb (jGrp I) σ).eval (gΓ I)).headD 1] := by
  unfold liftP
  have := cmp_headP (cmp_sanitize (gΓ I) (slpOf memb (jGrp I) σ))
  rwa [length_gΓ] at this

theorem cmp_fixP (σ : List ℕ) (z w : FVec) :
    CmpC I (fixE memb pres I (liftE memb I σ) z w) (fixP memb pres I σ z w) := by
  unfold fixE fixP
  rcases FpLA.solve I.B.field.p (dimD I) (corrN memb pres I) (corrM memb pres I)
      (vecNegP I.B.field.p (dimD I) (resid I (liftE memb I σ) z w)) with _ | γ
  · exact cmpC_of (rv_liftE σ) (cmp_liftP σ)
  · refine cmpC_of (rv_mul rfl (rv_liftE σ)) ?_
    have := cmp_prodP' (List.Forall₂.cons (cmp_combP (memb := memb) (pres := pres) (I := I) γ)
      (List.Forall₂.cons (cmp_liftP (memb := memb) (I := I) σ) List.Forall₂.nil))
    simpa using this

theorem kerGensP_spec : List.Forall₂ (CmpC I) (kerGensC memb pres I) (kerGensP memb pres I) := by
  unfold kerGensC kerGensP
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun γ _ => cmp_combP γ

/-- **Every program of `symSLP` computes the corresponding listed element of `symAlg`**, for every
instance. -/
theorem symSLP_spec (memb : PermGrp × List ℕ → Option SLP)
    (pres : QuotGrp → ElemsOut × List QuotGrp.Word) (A : QTMTInst → TransOut)
    (I : QTMTSymInst S) : SymSLPSpec I (symAlg memb pres A I) (symSLP memb pres A I) := by
  unfold SymSLPSpec
  have hlen : (gΓ I).length = I.gensE.length := by simp [gΓ]
  suffices key : List.Forall₂ (fun e P => Cmp (gΓ I) P [I.de e]) (elemsOfS (symAlg memb pres A I))
      (symSLP memb pres A I) by
    exact key.imp fun e P h => ⟨by rw [← hlen]; exact h.1, h.2⟩
  unfold symAlg symSLP
  rcases hA : A (Jinst memb pres I) with _ | ⟨w, gs⟩
  · exact List.Forall₂.nil
  · simp only [Option.map_some, elemsOfS]
    refine List.Forall₂.cons (cmp_fixP w _ _) (List.rel_append ?_ ?_)
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun σ _ => cmp_fixP σ _ _
    · rw [List.forall₂_map_left_iff]
      exact kerGensP_spec

end Sem

end GroupIso.F3Enc
