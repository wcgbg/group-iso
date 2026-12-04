import GroupIso.MatrixGroup.AltDom.CosetMem
import GroupIso.Algo.Budget

/-!
# `thm:alternating-dominant-actions`: the coset enumeration of `N_blk/C`

`thm:alternating-dominant-actions`: "`[N_blk : C] ≤ p^{(c₀+1)d}` allows us to enumerate `N_blk/C` by coset
breadth-first search, using membership in `C`, and to give its regular action."

* `cosetReps`: breadth-first search from the identity along the listed generators of `N_blk`,
  keeping one representative per coset of `C` (`memJ`, the test of `memC_iff`); a loop with fuel
  `budget^{c₀+1} ≥ p^{(c₀+1)d}` (`loopFuel`).
* `regAlg`: the number of cosets and, for every listed generator, the permutation of the
  representatives it induces (`cosetIdx`).
* `regAlg_polyTime`: polynomial time (`loopFuelWith_spec`, with states of at most `fuel + 1`
  matrices in normal form).
-/

namespace GroupIso.MatrixGroup.W3AltDom

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MatrixGroup GroupIso.MatrixGroup.LCLinks
  GroupIso.GroupIsoSec.ModAlg

section Alg

variable (memb : PermGrp × List ℕ → Option SLP)

/-- Membership in `C` for the instance `J` (`memC`). -/
def memJ (J : AltDomInst) (M : FMat) : Bool :=
  memC memb J.base.base.p J.base.base.d J.base.base.budget J.base.flag J.comp.2.1 M

/-- The product of two listed matrices, in normal form. -/
def mulJ (J : AltDomInst) (A B : FMat) : FMat :=
  normF J.base.base.p J.base.base.d (matMulF J.base.base.p J.base.base.d A B)

/-- The inverse of a listed matrix, in normal form. -/
def invJ (J : AltDomInst) (A : FMat) : FMat :=
  normF J.base.base.p J.base.base.d (invL J.base.base.p J.base.base.d A)

/-- `x` lies in none of the cosets `r C` of the representatives `r ∈ R`. -/
def isNew (J : AltDomInst) (R : List FMat) (x : FMat) : Bool :=
  R.all fun r => !memJ memb J (mulJ J (invJ J r) x)

/-- The candidates `g r` for the listed generators `g` and the representatives `r`. -/
def cands (J : AltDomInst) (ls R : List FMat) : List FMat :=
  R.flatMap fun r => ls.map fun g => mulJ J g r

/-- The search is complete: every candidate lies in a known coset. -/
def bfsDone (q : AltDomInst × List FMat) (R : List FMat) : Bool :=
  !(cands q.1 q.2 R).any (isNew memb q.1 R)

/-- One step of the search: add the first candidate in a new coset. -/
def bfsStep (q : AltDomInst × List FMat) (R : List FMat) : List FMat :=
  R ++ [((cands q.1 q.2 R).find? (isNew memb q.1 R)).getD (idMatL q.1.base.base.d)]

/-- The initial representative: the identity. -/
def bfsInit (q : AltDomInst × List FMat) : List FMat :=
  [normF q.1.base.base.p q.1.base.base.d (idMatL q.1.base.base.d)]

/-- The fuel `budget^{c₀+1}`. -/
def bfsFuel (c₀ : ℕ) (q : AltDomInst × List FMat) : ℕ := q.1.base.base.budget ^ (c₀ + 1)

/-- **The coset representatives** of `C` in `N_blk`. -/
def cosetReps (c₀ : ℕ) (q : AltDomInst × List FMat) : List FMat :=
  loopFuel (bfsDone memb q) (bfsStep memb q) (bfsFuel c₀ q) (bfsInit q)

/-- The index of the representative of the coset of `x`. -/
def cosetIdx (J : AltDomInst) (R : List FMat) (x : FMat) : ℕ :=
  ((List.range R.length).find? fun j => memJ memb J (mulJ J (invJ J (R.getD j [])) x)).getD 0

/-- The regular action from listed representatives `R`. -/
def regOf (q : AltDomInst × List FMat) (R : List FMat) : ℕ × List (List ℕ) :=
  (R.length, q.2.map fun g => (List.range R.length).map fun i =>
    cosetIdx memb q.1 R (mulJ q.1 g (R.getD i [])))

/-- **The regular action of `N_blk/C`**: the number of cosets and the permutations of the listed
generators. -/
def regAlg (c₀ : ℕ) (q : AltDomInst × List FMat) : ℕ × List (List ℕ) :=
  regOf memb q (cosetReps memb c₀ q)

end Alg

/-! ### Polynomial time -/

section PolyTime

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
include hmemb

/-- The encoding of the parameter `(J, ls)`. -/
local notation "encQ" => encPair AltDomInst.enc (encList QTMTInst.encFMat)

variable {γ : Type} {enc : γ ↪ List Bool}

omit hmemb in
theorem jp_polyTime' {J : γ → AltDomInst} (hJ : ComputableInPolyTime J enc AltDomInst.enc) :
    ComputableInPolyTime (fun x => (J x).base.base.p) enc encUnary :=
  (LC.p_polyTime.comp base_polyTime).comp hJ

omit hmemb in
theorem jd_polyTime' {J : γ → AltDomInst} (hJ : ComputableInPolyTime J enc AltDomInst.enc) :
    ComputableInPolyTime (fun x => (J x).base.base.d) enc encUnary :=
  (LC.d_polyTime.comp base_polyTime).comp hJ

omit hmemb in
theorem jbd_polyTime' {J : γ → AltDomInst} (hJ : ComputableInPolyTime J enc AltDomInst.enc) :
    ComputableInPolyTime (fun x => (J x).base.base.budget) enc encUnary :=
  (LC.budget_polyTime.comp base_polyTime).comp hJ

omit hmemb in
theorem jo_polyTime' {J : γ → AltDomInst} (hJ : ComputableInPolyTime J enc AltDomInst.enc) :
    ComputableInPolyTime (fun x => (J x).base.flag) enc encFlagOut :=
  (LC.flag_polyTime.comp base_polyTime).comp hJ

theorem memJ_polyTime' {J : γ → AltDomInst} {M : γ → FMat}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc)
    (hM : ComputableInPolyTime M enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => memJ memb (J x) (M x)) enc encBool :=
  memC_polyTime' hmemb (jp_polyTime' hJ) (jd_polyTime' hJ) (jbd_polyTime' hJ) (jo_polyTime' hJ)
    (fac_polyTime.comp hJ) hM

omit hmemb in
theorem mulJ_polyTime' {J : γ → AltDomInst} {A B : γ → FMat}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc)
    (hA : ComputableInPolyTime A enc QTMTInst.encFMat)
    (hB : ComputableInPolyTime B enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => mulJ (J x) (A x) (B x)) enc QTMTInst.encFMat :=
  normF_polyTime' (jp_polyTime' hJ) (jd_polyTime' hJ)
    (matMulF_polyTime' (jp_polyTime' hJ) (jd_polyTime' hJ) hA hB)

omit hmemb in
theorem invJ_polyTime' {J : γ → AltDomInst} {A : γ → FMat}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc)
    (hA : ComputableInPolyTime A enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => invJ (J x) (A x)) enc QTMTInst.encFMat :=
  normF_polyTime' (jp_polyTime' hJ) (jd_polyTime' hJ)
    (GroupIso.GroupIsoSec.ModAlg.invL_polyTime' (jp_polyTime' hJ) (jd_polyTime' hJ) hA)

theorem isNew_polyTime' {J : γ → AltDomInst} {R : γ → List FMat} {M : γ → FMat}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc)
    (hR : ComputableInPolyTime R enc (encList QTMTInst.encFMat))
    (hM : ComputableInPolyTime M enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => isNew memb (J x) (R x) (M x)) enc encBool := by
  have ht : ComputableInPolyTime (fun r : (AltDomInst × FMat) × FMat =>
      !memJ memb r.1.1 (mulJ r.1.1 (invJ r.1.1 r.2) r.1.2))
      (encPair (encPair AltDomInst.enc QTMTInst.encFMat) QTMTInst.encFMat) encBool := by
    have hJ' : ComputableInPolyTime (fun r : (AltDomInst × FMat) × FMat => r.1.1)
        (encPair (encPair AltDomInst.enc QTMTInst.encFMat) QTMTInst.encFMat) AltDomInst.enc :=
      (fst _ _).comp (fst _ _)
    exact (by polytime : ComputableInPolyTime (fun b : Bool => !b) encBool encBool).comp
      (memJ_polyTime' hmemb hJ' (mulJ_polyTime' hJ' (invJ_polyTime' hJ' (snd _ _))
        ((snd _ _).comp (fst _ _))))
  unfold isNew
  exact allWith (encP := encPair AltDomInst.enc QTMTInst.encFMat) (encA := QTMTInst.encFMat)
    (test := fun r : (AltDomInst × FMat) × FMat =>
      !memJ memb r.1.1 (mulJ r.1.1 (invJ r.1.1 r.2) r.1.2))
    (par := fun x => (J x, M x)) (list := R) ht (hJ.prod hM) hR

omit hmemb in
theorem cands_polyTime' {J : γ → AltDomInst} {ls R : γ → List FMat}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc)
    (hls : ComputableInPolyTime ls enc (encList QTMTInst.encFMat))
    (hR : ComputableInPolyTime R enc (encList QTMTInst.encFMat)) :
    ComputableInPolyTime (fun x => cands (J x) (ls x) (R x)) enc (encList QTMTInst.encFMat) := by
  have hin : ComputableInPolyTime (fun q : γ × FMat => (ls q.1).map fun g => mulJ (J q.1) g q.2)
      (encPair enc QTMTInst.encFMat) (encList QTMTInst.encFMat) :=
    mapWithInput (f := fun (q : γ × FMat) g => mulJ (J q.1) g q.2) (hls.comp (fst _ _))
      (mulJ_polyTime' (hJ.comp ((fst _ _).comp (fst _ _))) (snd _ _)
        ((snd _ _).comp (fst _ _)))
  unfold cands
  exact flatMapWithInput (f := fun x r => (ls x).map fun g => mulJ (J x) g r) hR hin

theorem bfsDone_polyTime : ComputableInPolyTime
    (fun p : (AltDomInst × List FMat) × List FMat => bfsDone memb p.1 p.2)
    (encPair encQ (encList QTMTInst.encFMat)) encBool := by
  have hJ : ComputableInPolyTime (fun p : (AltDomInst × List FMat) × List FMat => p.1.1)
      (encPair encQ (encList QTMTInst.encFMat)) AltDomInst.enc := (fst _ _).comp (fst _ _)
  have hc := cands_polyTime' hJ ((snd _ _).comp (fst _ _)) (snd _ _)
  have ht : ComputableInPolyTime (fun r : ((AltDomInst × List FMat) × List FMat) × FMat =>
      isNew memb r.1.1.1 r.1.2 r.2)
      (encPair (encPair encQ (encList QTMTInst.encFMat)) QTMTInst.encFMat) encBool :=
    isNew_polyTime' hmemb (hJ.comp (fst _ _)) ((snd _ _).comp (fst _ _)) (snd _ _)
  have ha := anyWith (encP := encPair encQ (encList QTMTInst.encFMat)) (encA := QTMTInst.encFMat)
    (test := fun r : ((AltDomInst × List FMat) × List FMat) × FMat => isNew memb r.1.1.1 r.1.2 r.2)
    (par := fun p => p) (list := fun p => cands p.1.1 p.1.2 p.2) ht id' hc
  unfold bfsDone
  exact (by polytime : ComputableInPolyTime (fun b : Bool => !b) encBool encBool).comp ha

theorem bfsStep_polyTime : ComputableInPolyTime
    (fun p : (AltDomInst × List FMat) × List FMat => bfsStep memb p.1 p.2)
    (encPair encQ (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat) := by
  have hJ : ComputableInPolyTime (fun p : (AltDomInst × List FMat) × List FMat => p.1.1)
      (encPair encQ (encList QTMTInst.encFMat)) AltDomInst.enc := (fst _ _).comp (fst _ _)
  have hc := cands_polyTime' hJ ((snd _ _).comp (fst _ _)) (snd _ _)
  have ht : ComputableInPolyTime (fun r : ((AltDomInst × List FMat) × List FMat) × FMat =>
      isNew memb r.1.1.1 r.1.2 r.2)
      (encPair (encPair encQ (encList QTMTInst.encFMat)) QTMTInst.encFMat) encBool :=
    isNew_polyTime' hmemb (hJ.comp (fst _ _)) ((snd _ _).comp (fst _ _)) (snd _ _)
  have hf := findWith (encP := encPair encQ (encList QTMTInst.encFMat)) (encA := QTMTInst.encFMat)
    (test := fun r : ((AltDomInst × List FMat) × List FMat) × FMat => isNew memb r.1.1.1 r.1.2 r.2)
    (par := fun p => p) (list := fun p => cands p.1.1 p.1.2 p.2) ht id' hc
  have hx := optionGetDWithInput hf (idMatL_polyTime' (jd_polyTime' hJ))
  have hs : ComputableInPolyTime (fun p : (AltDomInst × List FMat) × List FMat =>
      [((cands p.1.1 p.1.2 p.2).find? (isNew memb p.1.1 p.2)).getD (idMatL p.1.1.base.base.d)])
      (encPair encQ (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat) :=
    (by polytime : ComputableInPolyTime (fun M : FMat => [M]) QTMTInst.encFMat
      (encList QTMTInst.encFMat)).comp hx
  unfold bfsStep
  exact (listAppend QTMTInst.encFMat).comp (g := fun p : (AltDomInst × List FMat) × List FMat =>
    (p.2, [((cands p.1.1 p.1.2 p.2).find? (isNew memb p.1.1 p.2)).getD
      (idMatL p.1.1.base.base.d)])) ((snd _ _).prod hs)

omit hmemb in
theorem bfsInit_polyTime : ComputableInPolyTime bfsInit encQ (encList QTMTInst.encFMat) := by
  have hJ : ComputableInPolyTime (fun q : AltDomInst × List FMat => q.1) encQ AltDomInst.enc :=
    fst _ _
  unfold bfsInit
  exact (by polytime : ComputableInPolyTime (fun M : FMat => [M]) QTMTInst.encFMat
      (encList QTMTInst.encFMat)).comp (normF_polyTime' (jp_polyTime' hJ) (jd_polyTime' hJ)
    (idMatL_polyTime' (jd_polyTime' hJ)))

omit hmemb in
theorem bfsFuel_polyTime (c₀ : ℕ) : ComputableInPolyTime (bfsFuel c₀) encQ encUnary := by
  have hb := jbd_polyTime' (fst _ _ : ComputableInPolyTime (fun q : AltDomInst × List FMat => q.1)
    encQ AltDomInst.enc)
  unfold bfsFuel
  exact (by polytime : ComputableInPolyTime (fun b : ℕ => b ^ (c₀ + 1)) encUnary encUnary).comp hb

/-- The states of the search: at most `i + 1` matrices in normal form after `i` steps. -/
def BfsSize (q : AltDomInst × List FMat) (i : ℕ) (R : List FMat) : Prop :=
  R.length ≤ i + 1 ∧ ∀ M ∈ R, ∃ X, M = normF q.1.base.base.p q.1.base.base.d X

omit hmemb in
theorem bfsStep_size {q : AltDomInst × List FMat} {i : ℕ} {R : List FMat}
    (hR : BfsSize q i R) (hd : bfsDone memb q R = false) :
    BfsSize q (i + 1) (bfsStep memb q R) := by
  have hany : (cands q.1 q.2 R).any (isNew memb q.1 R) = true := by
    simpa [bfsDone] using hd
  obtain ⟨x, hx, hxn⟩ := List.any_eq_true.1 hany
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, hxn⟩)
  have hym := List.mem_of_find?_eq_some hy
  refine ⟨by have := hR.1; simp only [bfsStep, List.length_append, List.length_singleton]; omega,
    fun M hM => ?_⟩
  rw [bfsStep, List.mem_append, hy, Option.getD_some, List.mem_singleton] at hM
  rcases hM with hM | rfl
  · exact hR.2 M hM
  · obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 hym
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hr
    exact ⟨_, rfl⟩

/-- **The search runs in polynomial time.** -/
theorem cosetReps_polyTime (c₀ : ℕ) :
    ComputableInPolyTime (cosetReps memb c₀) encQ (encList QTMTInst.encFMat) := by
  have hJ : ComputableInPolyTime (fun q : AltDomInst × List FMat => q.1) encQ AltDomInst.enc :=
    fst _ _
  have hp := jp_polyTime' hJ
  have hd := jd_polyTime' hJ
  have hf := bfsFuel_polyTime c₀
  have hspec := loopFuelWith_spec (encIn := encQ) (encState := encList QTMTInst.encFMat)
    (encPar := encQ) (par := fun q => q) (budget := bfsFuel c₀) (init := bfsInit)
    (done := bfsDone memb) (step := bfsStep memb) id' hf bfsInit_polyTime
    (bfsDone_polyTime hmemb) (bfsStep_polyTime hmemb) (fun _ => False) BfsSize (fun _ _ => 0)
    (fun q => ⟨by simp [bfsInit], fun M hM => by
      rw [bfsInit, List.mem_singleton] at hM; exact ⟨_, hM⟩⟩)
    (fun q i R _ hR hdn => bfsStep_size hR hdn) (fun _ h => h.elim) (fun _ _ _ h => h.elim)
    (size := fun q => (bfsFuel c₀ q + 1) *
      (2 * cleanMatSize q.1.base.base.p q.1.base.base.d + 1)) ?_ ?_
  · exact hspec.1
  · have hpB := hp.polyBounded_length
    have hdB := hd.polyBounded_length
    have hfB := hf.polyBounded_length
    simp only [encUnary_apply, List.length_replicate] at hpB hdB hfB
    unfold cleanMatSize
    exact (hfB.add (PolyBounded.const 1)).mul (((PolyBounded.const 2).mul
      (hdB.mul (((PolyBounded.const 2).mul (hdB.mul (((PolyBounded.const 2).mul
        (((PolyBounded.const 2).mul hpB).add (PolyBounded.const 1))).add
          (PolyBounded.const 1)))).add (PolyBounded.const 1)))).add (PolyBounded.const 1))
  · intro q i R hi hR
    refine (length_encList_le _ _ (b := cleanMatSize q.1.base.base.p q.1.base.base.d)
      fun M hM => ?_).trans (Nat.mul_le_mul_right _ (by have := hR.1; omega))
    obtain ⟨X, rfl⟩ := hR.2 M hM
    exact length_normF_le _ _ _

theorem cosetIdx_polyTime' {J : γ → AltDomInst} {R : γ → List FMat} {M : γ → FMat}
    (hJ : ComputableInPolyTime J enc AltDomInst.enc)
    (hR : ComputableInPolyTime R enc (encList QTMTInst.encFMat))
    (hM : ComputableInPolyTime M enc QTMTInst.encFMat) :
    ComputableInPolyTime (fun x => cosetIdx memb (J x) (R x) (M x)) enc encUnary := by
  have ht : ComputableInPolyTime (fun r : γ × ℕ =>
      memJ memb (J r.1) (mulJ (J r.1) (invJ (J r.1) ((R r.1).getD r.2 [])) (M r.1)))
      (encPair enc encUnary) encBool :=
    memJ_polyTime' hmemb (hJ.comp (fst _ _)) (mulJ_polyTime' (hJ.comp (fst _ _))
      (invJ_polyTime' (hJ.comp (fst _ _)) (listGetDWithInput (hR.comp (fst _ _)) (snd _ _) []))
      (hM.comp (fst _ _)))
  unfold cosetIdx
  exact optionGetDWithInput (findWith (test := fun r : γ × ℕ =>
      memJ memb (J r.1) (mulJ (J r.1) (invJ (J r.1) ((R r.1).getD r.2 [])) (M r.1))) ht id'
    (range.comp ((length_list _).comp hR))) (const 0)

/-- **The regular action runs in polynomial time.** -/
theorem regAlg_polyTime (c₀ : ℕ) :
    ComputableInPolyTime (regAlg memb c₀) encQ (encPair encUnary (encList (encList encUnary))) := by
  have hRp := cosetReps_polyTime hmemb c₀
  -- the regular action from the parameter and the representatives
  have hreg : ComputableInPolyTime
      (fun z : (AltDomInst × List FMat) × List FMat => regOf memb z.1 z.2)
      (encPair encQ (encList QTMTInst.encFMat))
      (encPair encUnary (encList (encList encUnary))) := by
    have hJ : ComputableInPolyTime (fun z : (AltDomInst × List FMat) × List FMat => z.1.1)
        (encPair encQ (encList QTMTInst.encFMat)) AltDomInst.enc := (fst _ _).comp (fst _ _)
    have hR : ComputableInPolyTime (fun z : (AltDomInst × List FMat) × List FMat => z.2)
        (encPair encQ (encList QTMTInst.encFMat)) (encList QTMTInst.encFMat) := snd _ _
    have hrow : ComputableInPolyTime (fun w : ((AltDomInst × List FMat) × List FMat) × FMat =>
        (List.range w.1.2.length).map fun i =>
          cosetIdx memb w.1.1.1 w.1.2 (mulJ w.1.1.1 w.2 (w.1.2.getD i [])))
        (encPair (encPair encQ (encList QTMTInst.encFMat)) QTMTInst.encFMat)
        (encList encUnary) := by
      have hJw : ComputableInPolyTime (fun w : ((AltDomInst × List FMat) × List FMat) × FMat =>
          w.1.1.1) (encPair (encPair encQ (encList QTMTInst.encFMat)) QTMTInst.encFMat)
          AltDomInst.enc := hJ.comp (fst _ _)
      have hRw : ComputableInPolyTime (fun w : ((AltDomInst × List FMat) × List FMat) × FMat =>
          w.1.2) (encPair (encPair encQ (encList QTMTInst.encFMat)) QTMTInst.encFMat)
          (encList QTMTInst.encFMat) := hR.comp (fst _ _)
      exact mapWithInput (f := fun (w : ((AltDomInst × List FMat) × List FMat) × FMat) i =>
          cosetIdx memb w.1.1.1 w.1.2 (mulJ w.1.1.1 w.2 (w.1.2.getD i [])))
        (range.comp ((length_list _).comp hRw))
        (cosetIdx_polyTime' hmemb (hJw.comp (fst _ _)) (hRw.comp (fst _ _))
          (mulJ_polyTime' (hJw.comp (fst _ _)) ((snd _ _).comp (fst _ _))
            (listGetDWithInput (hRw.comp (fst _ _)) (snd _ _) [])))
    unfold regOf
    exact ((length_list _).comp hR).prod (mapWithInput (f := fun
      (z : (AltDomInst × List FMat) × List FMat) g => (List.range z.2.length).map fun i =>
        cosetIdx memb z.1.1 z.2 (mulJ z.1.1 g (z.2.getD i [])))
      ((snd _ _).comp (fst _ _)) hrow)
  unfold regAlg
  exact hreg.comp (g := fun q => (q, cosetReps memb c₀ q)) (id'.prod hRp)

end PolyTime

end GroupIso.MatrixGroup.W3AltDom
