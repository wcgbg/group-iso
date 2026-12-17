import GroupIso.GroupIsoSec.ModuleTransport.Twist
import GroupIso.GroupIsoSec.ModuleTransport.AutGens
import GroupIso.GroupIsoSec.ModuleTransport.Semisimple
import GroupIso.Algo.Budget

/-!
# The multiplicity data of two sums of simple modules: the algorithm

`group:matching-sums-simple-modules`, in the proof of `group:module-transport`. A simple type is represented by a
module on `F_p^a`, given on the generators of `Q`, together with a projection onto a simple
summand (`TyL`). The algorithm:

1. decomposes both modules into simple summands (`summandTys`, from `decomp` and `projsL`);
2. lists representatives of their types, one per isomorphism class (`insertTy`; two simple
   summands are isomorphic exactly when the linear system `crossBasis` of maps between them has a
   nonzero solution, `isoTy`);
3. closes the list under the twists `g[S] = [S ∘ β_g⁻¹]` by the generators `g` of `Γ`
   (`twistTy`, `roundTy`, `closeTy`): `S ∘ β_g⁻¹` on the generators of `Q` is `S` evaluated on
   the elements `β_g⁻¹ q_r`, by straight-line programs (`thetaAt`). The list never has more than
   `|Q|` entries (`group:matching-sums-simple-modules`), so at most `|Q|` rounds are needed;
4. lets `Γ` act on `Λ = 𝒮 × {1, …, a}` on the first coordinate (`lamGensTy`), and encodes each
   module by the pairs `([S], m_S)` with `m_S > 0` (`subsetTy`), the multiplicity `m_S` being the
   number of summands isomorphic to `S` (`multTy`).

The point `([S_k], m)` of `Λ` is the number `k a + (m - 1)`. `subData` returns
`(|Λ|, images of the generators of Γ on Λ, subset of M, subset of M')`. Its correctness is in
`SubsetData.lean`; here it is shown to run in polynomial time.
-/

namespace GroupIso.GroupIsoSec.ModAlg2

open GroupIso.GroupIsoSec.ModAlg Matrix Turing.MultiTapeTM ComputableInPolyTime
  GroupIso.CayleyTable

/-! ### Definitions -/

/-- A simple type: a module on `F_p^a`, by its matrices on the generators of `Q`, and a
projection onto a simple summand. -/
abbrev TyL := List FMat × FMat

/-- The encoding of simple types. -/
abbrev encTy : TyL ↪ List Bool := encPair (encList encFMat) encFMat

/-- The normal form of an `a × a` matrix over `F_p`: the entries reduced modulo `p`. -/
def normM (p a : ℕ) (X : FMat) : FMat := matAddF p a X (zeroMatL a)

/-- The two simple types are isomorphic: there is a nonzero map between them. -/
def isoTy (p a : ℕ) (T₁ T₂ : TyL) : Bool := !(crossBasis p a T₁.1 T₂.1 T₁.2 T₂.2).isEmpty

section Alg

variable (memb : PermGrp × List ℕ → Option SLP)

/-- The twist `S ∘ β_g⁻¹` of a simple type by the `r`-th generator `g` of `Γ`: on the generator
`q_j` it is `S(β_g⁻¹ q_j)`. -/
def twistTy (p a : ℕ) (Q : CayleyTable) (qgens : List ℕ) (βgens : List (List ℕ)) (r : ℕ)
    (T : TyL) : TyL :=
  ((List.range qgens.length).map fun j => normM p a (thetaAt memb p a Q qgens T.1
    ((CohomAlg.permInv Q.length (βgens.getD r [])).getD (qgens.getD j 0) 0)), normM p a T.2)

/-- Add a type to the list of representatives, unless it is isomorphic to one of them or the list
has reached its maximal length `cap`. -/
def insertTy (p a cap : ℕ) (reps : List TyL) (T : TyL) : List TyL :=
  if reps.any (fun R => isoTy p a R T) || decide (cap ≤ reps.length) then reps else reps ++ [T]

/-- The twists of the listed types by all generators of `Γ`. -/
def twistsTy (p a : ℕ) (Q : CayleyTable) (qgens : List ℕ) (βgens : List (List ℕ))
    (reps : List TyL) : List TyL :=
  reps.flatMap fun T => (List.range βgens.length).map fun r => twistTy memb p a Q qgens βgens r T

/-- One round of the closure: insert the twists of all representatives. -/
def roundTy (p a : ℕ) (Q : CayleyTable) (qgens : List ℕ) (βgens : List (List ℕ))
    (reps : List TyL) : List TyL :=
  (twistsTy memb p a Q qgens βgens reps).foldl (insertTy p a Q.length) reps

/-- **The closure `𝒮` of the types under `Γ`** (`group:matching-sums-simple-modules`): rounds until nothing is
added, at most `|Q|` of them. -/
def closeTy (p a : ℕ) (Q : CayleyTable) (qgens : List ℕ) (βgens : List (List ℕ))
    (init : List TyL) : List TyL :=
  loopFuel (fun reps => (roundTy memb p a Q qgens βgens reps).length == reps.length)
    (roundTy memb p a Q qgens βgens) Q.length init

/-- The matrices of a module on the `qn` generators, in normal form. -/
def normGens (p a qn : ℕ) (gens : List FMat) : List FMat :=
  (List.range qn).map fun j => normM p a (gens.getD j [])

/-- The simple summands of a sum of simple modules, as simple types. -/
def summandTys (p a budget qn : ℕ) (gens : List FMat) : List TyL :=
  (projsL p a (decomp p a budget gens)).map fun E => (normGens p a qn gens, normM p a E)

/-- The multiplicity of the type `R` among the listed summands. -/
def multTy (p a : ℕ) (sums : List TyL) (R : TyL) : ℕ := (sums.filter (isoTy p a R)).length

/-- The index of the representative isomorphic to `T`. -/
def idxTy (p a : ℕ) (S : List TyL) (T : TyL) : ℕ :=
  ((List.range S.length).filter fun k => isoTy p a (S.getD k ([], [])) T).headD 0

/-- The index of the twist of the `k`-th representative by the `r`-th generator of `Γ`. -/
def imgAt (p a : ℕ) (Q : CayleyTable) (qgens : List ℕ) (βgens : List (List ℕ)) (S : List TyL)
    (r k : ℕ) : ℕ :=
  idxTy p a S (twistTy memb p a Q qgens βgens r (S.getD k ([], [])))

/-- The images of the points `k a + j` of `Λ` under the generators of `Γ`. -/
def lamGensTy (p a : ℕ) (Q : CayleyTable) (qgens : List ℕ) (βgens : List (List ℕ)) (gn : ℕ)
    (S : List TyL) : List (List ℕ) :=
  (List.range gn).map fun r => (List.range S.length).flatMap fun k =>
    (List.range a).map fun j => imgAt memb p a Q qgens βgens S r k * a + j

/-- The multiplicity of the `k`-th representative among the listed summands. -/
def multAt (p a : ℕ) (S sums : List TyL) (k : ℕ) : ℕ := multTy p a sums (S.getD k ([], []))

/-- The subset `{([S_k], m_k) : m_k > 0}` of `Λ` for the listed summands. -/
def subsetTy (p a : ℕ) (S sums : List TyL) : List ℕ :=
  ((List.range S.length).filter fun k => 0 < multAt p a S sums k).map fun k =>
    k * a + (multAt p a S sums k - 1)

/-- The initial representatives: the types of the summands of both modules. -/
def initTy (p a cap : ℕ) (s₁ s₂ : List TyL) : List TyL := (s₁ ++ s₂).foldl (insertTy p a cap) []

/-- **The multiplicity data** (`group:matching-sums-simple-modules`). -/
def subData (I : ModuleCompatInst) : SubsetData :=
  let s₁ := summandTys I.base.p I.a I.budget I.base.qgens.length I.θ
  let s₂ := summandTys I.base.p I.a I.budget I.base.qgens.length I.θ'
  let S := closeTy memb I.base.p I.a I.base.Q I.base.qgens I.base.βgens
    (initTy I.base.p I.a I.base.Q.length s₁ s₂)
  (S.length * I.a, lamGensTy memb I.base.p I.a I.base.Q I.base.qgens I.base.βgens
    I.base.Γgens.length S, subsetTy I.base.p I.a S s₁, subsetTy I.base.p I.a S s₂)

end Alg

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem normM_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => normM x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) encFMat := by
  unfold normM zeroMatL
  polytime

@[fun_prop]
theorem normM_polyTime' {p a : γ → ℕ} {X : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hX : ComputableInPolyTime X enc encFMat) :
    ComputableInPolyTime (fun x => normM (p x) (a x) (X x)) enc encFMat :=
  normM_polyTime.comp (g := fun x => (p x, a x, X x)) (hp.prod (ha.prod hX))

theorem isoTy_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × TyL × TyL => isoTy x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encTy encTy))) encBool := by
  unfold isoTy
  polytime

@[fun_prop]
theorem isoTy_polyTime' {p a : γ → ℕ} {T₁ T₂ : γ → TyL} (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (h₁ : ComputableInPolyTime T₁ enc encTy)
    (h₂ : ComputableInPolyTime T₂ enc encTy) :
    ComputableInPolyTime (fun x => isoTy (p x) (a x) (T₁ x) (T₂ x)) enc encBool :=
  isoTy_polyTime.comp (g := fun x => (p x, a x, T₁ x, T₂ x)) (hp.prod (ha.prod (h₁.prod h₂)))

theorem insertTy_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ × ℕ) × List TyL) × TyL => insertTy x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2)
    (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encTy)) encTy)
    (encList encTy) := by
  unfold insertTy
  polytime

/-! ### Sizes -/

/-- The size bound of a simple type in normal form. -/
def tyBound (p a qn : ℕ) : ℕ := 2 * (qn * (2 * cleanMatSize p a + 1)) + 1 + cleanMatSize p a

theorem length_normM_le (p a : ℕ) (X : FMat) : (encFMat (normM p a X)).length ≤ cleanMatSize p a :=
  length_matAddF_le _ _ _ _

theorem length_encTy_le {p a qn : ℕ} {T : TyL} (h1 : T.1.length = qn)
    (h2 : ∀ X ∈ T.1, (encFMat X).length ≤ cleanMatSize p a)
    (h3 : (encFMat T.2).length ≤ cleanMatSize p a) : (encTy T).length ≤ tyBound p a qn := by
  have := length_encList_le encFMat T.1 h2
  rw [h1] at this
  simp only [encTy, length_encPair, tyBound]
  omega

theorem length_twistTy_le (memb : PermGrp × List ℕ → Option SLP) (p a : ℕ) (Q : CayleyTable)
    (qgens : List ℕ) (βgens : List (List ℕ)) (r : ℕ) (T : TyL) :
    (encTy (twistTy memb p a Q qgens βgens r T)).length ≤ tyBound p a qgens.length := by
  refine length_encTy_le (by simp [twistTy]) (fun X hX => ?_) (length_normM_le _ _ _)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hX
  exact length_normM_le _ _ _

theorem length_of_mem_twistsTy {memb : PermGrp × List ℕ → Option SLP} {p a : ℕ} {Q : CayleyTable}
    {qgens : List ℕ} {βgens : List (List ℕ)} {reps : List TyL} {T : TyL}
    (hT : T ∈ twistsTy memb p a Q qgens βgens reps) : (encTy T).length ≤ tyBound p a qgens.length := by
  obtain ⟨R, -, hR⟩ := List.mem_flatMap.1 hT
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hR
  exact length_twistTy_le _ _ _ _ _ _ _ _

theorem insertTy_eq_append (p a cap : ℕ) (reps : List TyL) (T : TyL) :
    ∃ l, insertTy p a cap reps T = reps ++ l ∧ (l = [] ∨ (l = [T] ∧ reps.length < cap)) := by
  unfold insertTy
  split
  · exact ⟨[], by simp, Or.inl rfl⟩
  · next h =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at h
    exact ⟨[T], rfl, Or.inr ⟨rfl, h.2⟩⟩

/-- Inserting a list of types appends some of them, and never beyond `cap` once below it. -/
theorem foldl_insertTy (p a cap : ℕ) (L st : List TyL) :
    ∃ l, L.foldl (insertTy p a cap) st = st ++ l ∧ (∀ T ∈ l, T ∈ L) ∧
      (l = [] ∨ (st ++ l).length ≤ cap) := by
  induction L generalizing st with
  | nil => exact ⟨[], by simp, by simp, Or.inl rfl⟩
  | cons T L ih =>
    obtain ⟨l₁, h1, h1'⟩ := insertTy_eq_append p a cap st T
    obtain ⟨l₂, h2, h2m, h2c⟩ := ih (insertTy p a cap st T)
    refine ⟨l₁ ++ l₂, by rw [List.foldl_cons, h2, h1, List.append_assoc], fun T' hT' => ?_, ?_⟩
    · rcases List.mem_append.1 hT' with h | h
      · rcases h1' with rfl | ⟨rfl, -⟩
        · simp at h
        · simp [List.mem_singleton.1 h]
      · exact List.mem_cons_of_mem _ (h2m T' h)
    · rw [h1] at h2c
      rcases h2c with rfl | h2c
      · rcases h1' with rfl | ⟨rfl, hlt⟩
        · exact Or.inl rfl
        · right; simp only [List.append_nil, List.length_append, List.length_singleton]; omega
      · right; rwa [List.append_assoc] at h2c

theorem length_le_encList_of_mem {α : Type} (enc : α ↪ List Bool) {l : List α} {x : α}
    (h : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem normGens_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat => normGens x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))) (encList encFMat) := by
  unfold normGens
  exact mapWith (encA := encUnary) (encP := encPair encUnary (encPair encUnary (encPair encUnary
    (encList encFMat)))) (f := fun q : (ℕ × ℕ × ℕ × List FMat) × ℕ =>
      normM q.1.1 q.1.2.1 (q.1.2.2.2.getD q.2 []))
    (normM_polyTime' (by polytime) (by polytime) (listGetDWithInput (by polytime) (by polytime) []))
    ComputableInPolyTime.id' (by polytime)

theorem summandTys_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × ℕ × List FMat => summandTys x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))))
    (encList encTy) := by
  let E := encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    (encList encFMat))))
  have hd : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List FMat =>
      decomp x.1 x.2.1 x.2.2.1 x.2.2.2.2) E encDState :=
    decomp_polyTime.comp (g := fun x : ℕ × ℕ × ℕ × ℕ × List FMat =>
      ((x.1, x.2.1, x.2.2.1), x.2.2.2.2)) (by polytime)
  have hl : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List FMat =>
      projsL x.1 x.2.1 (decomp x.1 x.2.1 x.2.2.1 x.2.2.2.2)) E (encList encFMat) :=
    projsL_polyTime.comp (g := fun x : ℕ × ℕ × ℕ × ℕ × List FMat =>
      (x.1, x.2.1, decomp x.1 x.2.1 x.2.2.1 x.2.2.2.2))
      ((by polytime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List FMat => x.1) E
        encUnary).prod ((by polytime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List FMat =>
          x.2.1) E encUnary).prod hd))
  have hg : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List FMat =>
      normGens x.1 x.2.1 x.2.2.2.1 x.2.2.2.2) E (encList encFMat) :=
    normGens_polyTime.comp (g := fun x : ℕ × ℕ × ℕ × ℕ × List FMat =>
      (x.1, x.2.1, x.2.2.2.1, x.2.2.2.2)) (by polytime)
  unfold summandTys
  exact mapWith (encA := encFMat) (encP := encPair (encPair encUnary encUnary) (encList encFMat))
    (f := fun q : ((ℕ × ℕ) × List FMat) × FMat => (q.1.2, normM q.1.1.1 q.1.1.2 q.2))
    ((by polytime : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List FMat) × FMat => q.1.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encFMat)) encFMat)
      (encList encFMat)).prod (normM_polyTime' (by polytime) (by polytime) (by polytime)))
    ((by polytime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ × List FMat => (x.1, x.2.1)) E
      (encPair encUnary encUnary)).prod hg) hl

theorem initTy_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List TyL × List TyL => initTy x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encTy)
      (encList encTy))))) (encList encTy) := by
  let E := encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encTy)
      (encList encTy))))
  unfold initTy
  refine (foldlWith_spec (encA := encTy) (encL := encList encTy) (encB := encList encTy)
    (par := fun x : ℕ × ℕ × ℕ × List TyL × List TyL => (x.1, x.2.1, x.2.2.1))
    (list := fun x => x.2.2.2.1 ++ x.2.2.2.2) (init := fun _ => [])
    (step := fun q st T => insertTy q.1 q.2.1 q.2.2 st T) (by polytime) (by polytime)
    (by polytime) insertTy_polyTime
    (fun x _ st => st.length ≤ x.2.2.1 ∧ ∀ T ∈ st, T ∈ x.2.2.2.1 ++ x.2.2.2.2)
    (fun x => ⟨by simp, by simp⟩) ?_
    (size := fun x => x.2.2.1 * (2 * (encList encTy (x.2.2.2.1 ++ x.2.2.2.2)).length + 1)) ?_ ?_).1
  · rintro x consumed st T hpre ⟨hl, hm⟩
    have hT : T ∈ x.2.2.2.1 ++ x.2.2.2.2 := hpre.subset (by simp)
    obtain ⟨l', he, hl'⟩ := insertTy_eq_append x.1 x.2.1 x.2.2.1 st T
    rw [he]
    rcases hl' with rfl | ⟨rfl, hlt⟩
    · rw [List.append_nil]; exact ⟨hl, hm⟩
    · refine ⟨by simp; omega, fun T' hT' => ?_⟩
      rcases List.mem_append.1 hT' with h | h
      · exact hm T' h
      · rw [List.mem_singleton.1 h]; exact hT
  · have hc : PolyBounded (fun x => (E x).length) fun x : ℕ × ℕ × ℕ × List TyL × List TyL =>
        x.2.2.1 := PolyBounded.mono PolyBounded.self fun x => by
      simp only [E, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hL : PolyBounded (fun x => (E x).length) fun x : ℕ × ℕ × ℕ × List TyL × List TyL =>
        (encList encTy (x.2.2.2.1 ++ x.2.2.2.2)).length := PolyBounded.mono PolyBounded.self
      fun x => by
        simp only [E, length_encPair, encList_append, List.length_append]; omega
    exact hc.mul (((PolyBounded.const 2).mul hL).add (PolyBounded.const 1))
  · rintro x consumed st - ⟨hl, hm⟩
    refine (length_encList_le encTy st (b := (encList encTy (x.2.2.2.1 ++ x.2.2.2.2)).length)
      fun T hT => ?_).trans (Nat.mul_le_mul_right _ hl)
    exact length_le_encList_of_mem encTy (hm T hT)

theorem multTy_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List TyL × TyL => multTy x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encTy) encTy))) encUnary := by
  unfold multTy
  polytime

theorem idxTy_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List TyL × TyL => idxTy x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encTy) encTy))) encUnary := by
  unfold idxTy
  polytime

theorem multAt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List TyL × List TyL) × ℕ => multAt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair (encList encTy) (encList encTy))))
      encUnary) encUnary := by
  let E := encPair (encPair encUnary (encPair encUnary (encPair (encList encTy) (encList encTy))))
    encUnary
  have hg : ComputableInPolyTime (fun q : (ℕ × ℕ × List TyL × List TyL) × ℕ =>
      q.1.2.2.1.getD q.2 ([], [])) E encTy :=
    listGetDWithInput (by polytime) (by polytime) _
  have hp : ComputableInPolyTime (fun q : (ℕ × ℕ × List TyL × List TyL) × ℕ => q.1.1) E
      encUnary := by polytime
  have ha : ComputableInPolyTime (fun q : (ℕ × ℕ × List TyL × List TyL) × ℕ => q.1.2.1) E
      encUnary := by polytime
  have hs : ComputableInPolyTime (fun q : (ℕ × ℕ × List TyL × List TyL) × ℕ => q.1.2.2.2) E
      (encList encTy) := by polytime
  unfold multAt
  exact multTy_polyTime.comp (g := fun q : (ℕ × ℕ × List TyL × List TyL) × ℕ =>
    (q.1.1, q.1.2.1, q.1.2.2.2, q.1.2.2.1.getD q.2 ([], []))) (hp.prod (ha.prod (hs.prod hg)))

theorem subsetTy_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List TyL × List TyL => subsetTy x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encTy) (encList encTy))))
    (encList encUnary) := by
  have := multAt_polyTime
  unfold subsetTy
  polytime

/-- The group parameters `(p, a, Q, qgens, βgens)`. -/
abbrev GP : Type := ℕ × ℕ × CayleyTable × List ℕ × List (List ℕ)

/-- The encoding of the group parameters. -/
abbrev encGP : ℕ × ℕ × CayleyTable × List ℕ × List (List ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encTable (encPair (encList encUnary) encPermLs)))

section Memb

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
include hmemb

theorem twistTy_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ × CayleyTable × List ℕ × List (List ℕ)) × ℕ) × TyL =>
      twistTy memb x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2.1 x.1.1.2.2.2.2 x.1.2 x.2)
    (encPair (encPair encGP encUnary) encTy) encTy := by
  let E := encPair (encPair encGP encUnary) encTy
  have hth := thetaAt_polyTime hmemb
  have hf : ComputableInPolyTime (fun q : ((ℕ × ℕ × CayleyTable × List ℕ × List FMat) × List ℕ) × ℕ =>
      normM q.1.1.1 q.1.1.2.1 (thetaAt memb q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1
        q.1.1.2.2.2.2 (q.1.2.getD (q.1.1.2.2.2.1.getD q.2 0) 0)))
      (encPair (encPair encTP' encPermL) encUnary) encFMat := by
    have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ × CayleyTable × List ℕ × List FMat) ×
        List ℕ) × ℕ => q.1.2.getD (q.1.1.2.2.2.1.getD q.2 0) 0)
        (encPair (encPair encTP' encPermL) encUnary) encUnary :=
      listGetDWithInput (by polytime) (listGetDWithInput (by polytime) (by polytime) 0) 0
    have h2 := hth.comp (g := fun q : ((ℕ × ℕ × CayleyTable × List ℕ × List FMat) ×
      List ℕ) × ℕ => (q.1.1, q.1.2.getD (q.1.1.2.2.2.1.getD q.2 0) 0))
      ((by polytime : ComputableInPolyTime (fun q : ((ℕ × ℕ × CayleyTable × List ℕ × List FMat) ×
        List ℕ) × ℕ => q.1.1) (encPair (encPair encTP' encPermL) encUnary) encTP').prod hi)
    exact normM_polyTime' (by polytime) (by polytime) h2
  have hpar : ComputableInPolyTime (fun x : ((ℕ × ℕ × CayleyTable × List ℕ × List (List ℕ)) × ℕ) ×
      TyL => ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2.1, x.2.1),
        CohomAlg.permInv x.1.1.2.2.1.length (x.1.1.2.2.2.2.getD x.1.2 []))) E
      (encPair encTP' encPermL) := by
    have := CohomAlg.permInv_polyTime
    polytime
  have hlist : ComputableInPolyTime (fun x : ((ℕ × ℕ × CayleyTable × List ℕ × List (List ℕ)) × ℕ) ×
      TyL => List.range x.1.1.2.2.2.1.length) E (encList encUnary) := by
    polytime
  have hm := mapWith (encA := encUnary) (encB := encFMat) (encP := encPair encTP' encPermL)
    (f := fun q : ((ℕ × ℕ × CayleyTable × List ℕ × List FMat) × List ℕ) × ℕ =>
      normM q.1.1.1 q.1.1.2.1 (thetaAt memb q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1
        q.1.1.2.2.2.2 (q.1.2.getD (q.1.1.2.2.2.1.getD q.2 0) 0)))
    (par := fun x : ((ℕ × ℕ × CayleyTable × List ℕ × List (List ℕ)) × ℕ) × TyL =>
      ((x.1.1.1, x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2.1, x.2.1),
        CohomAlg.permInv x.1.1.2.2.1.length (x.1.1.2.2.2.2.getD x.1.2 [])))
    (list := fun x => List.range x.1.1.2.2.2.1.length) hf hpar hlist
  have h2 : ComputableInPolyTime (fun x : ((ℕ × ℕ × CayleyTable × List ℕ × List (List ℕ)) × ℕ) ×
      TyL => normM x.1.1.1 x.1.1.2.1 x.2.2) E encFMat :=
    normM_polyTime' (by polytime) (by polytime) (by polytime)
  exact hm.prod h2

theorem twistsTy_polyTime : ComputableInPolyTime
    (fun x : GP × List TyL => twistsTy memb x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encGP (encList encTy)) (encList encTy) := by
  have ht := twistTy_polyTime hmemb
  have hinner : ComputableInPolyTime (fun q : GP × TyL =>
      (List.range q.1.2.2.2.2.length).map fun r =>
        twistTy memb q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 r q.2)
      (encPair encGP encTy) (encList encTy) :=
    mapWith (encA := encUnary) (encP := encPair encGP encTy)
      (f := fun z : (GP × TyL) × ℕ =>
        twistTy memb z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2.1 z.1.1.2.2.2.2 z.2 z.1.2)
      (ht.comp (g := fun z : (GP × TyL) × ℕ => ((z.1.1, z.2), z.1.2)) (by polytime))
      ComputableInPolyTime.id' (by polytime)
  unfold twistsTy
  exact flatMapWith (encA := encTy) (encP := encGP)
    (f := fun q : GP × TyL => (List.range q.1.2.2.2.2.length).map fun r =>
        twistTy memb q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 r q.2)
    hinner (by polytime) (by polytime)

theorem roundTy_polyTime : ComputableInPolyTime
    (fun x : GP × List TyL => roundTy memb x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encGP (encList encTy)) (encList encTy) := by
  unfold roundTy
  refine (foldlWith_spec (encA := encTy) (encL := encList encTy) (encB := encList encTy)
    (par := fun x : GP × List TyL => (x.1.1, x.1.2.1, x.1.2.2.1.length))
    (list := fun x => twistsTy memb x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (init := fun x => x.2) (step := fun q st T => insertTy q.1 q.2.1 q.2.2 st T) (by polytime)
    (twistsTy_polyTime hmemb) (by polytime) insertTy_polyTime
    (fun x _ st => ∃ l, st = x.2 ++ l ∧ l.length ≤ x.1.2.2.1.length ∧
      ∀ T ∈ l, (encTy T).length ≤ tyBound x.1.1 x.1.2.1 x.1.2.2.2.1.length)
    (fun x => ⟨[], by simp, by simp, by simp⟩) ?_
    (size := fun x => (encList encTy x.2).length + x.1.2.2.1.length *
      (2 * tyBound x.1.1 x.1.2.1 x.1.2.2.2.1.length + 1)) ?_ ?_).1
  · rintro x consumed st T hpre ⟨l, rfl, hl, hlT⟩
    have hT : T ∈ twistsTy memb x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2 :=
      hpre.subset (by simp)
    obtain ⟨l', he, hl'⟩ := insertTy_eq_append x.1.1 x.1.2.1 x.1.2.2.1.length (x.2 ++ l) T
    refine ⟨l ++ l', by rw [he, List.append_assoc], ?_, fun T' hT' => ?_⟩
    · rcases hl' with rfl | ⟨rfl, hlt⟩
      · simpa using hl
      · simp only [List.length_append, List.length_singleton] at hlt ⊢
        omega
    · rcases List.mem_append.1 hT' with hT' | hT'
      · exact hlT T' hT'
      · rcases hl' with rfl | ⟨rfl, -⟩
        · simp at hT'
        · rw [List.mem_singleton.1 hT']
          exact length_of_mem_twistsTy hT
  · let N := fun x : GP × List TyL => (encPair encGP (encList encTy) x).length
    have hp : PolyBounded N fun x => x.1.1 := PolyBounded.mono PolyBounded.self fun x => by
      simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
    have ha : PolyBounded N fun x => x.1.2.1 := PolyBounded.mono PolyBounded.self fun x => by
      simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hQ : PolyBounded N fun x => x.1.2.2.1.length := PolyBounded.mono PolyBounded.self
      fun x => by
        have : x.1.2.2.1.length ≤ (encTable x.1.2.2.1).length := length_le_length_encList _ _
        simp only [N, length_encPair]; omega
    have hq : PolyBounded N fun x => x.1.2.2.2.1.length := PolyBounded.mono PolyBounded.self
      fun x => by
        have := length_le_length_encList (enc := encUnary) x.1.2.2.2.1
        simp only [N, length_encPair]; omega
    have hr : PolyBounded N fun x => (encList encTy x.2).length :=
      PolyBounded.mono PolyBounded.self fun x => by simp only [N, length_encPair]; omega
    have hM : PolyBounded N fun x => cleanMatSize x.1.1 x.1.2.1 := by
      unfold cleanMatSize
      exact ha.mul (((PolyBounded.const 2).mul (ha.mul (((PolyBounded.const 2).mul
        (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1))).add
          (PolyBounded.const 1)))).add (PolyBounded.const 1))
    have hT : PolyBounded N fun x => tyBound x.1.1 x.1.2.1 x.1.2.2.2.1.length := by
      unfold tyBound
      exact (((PolyBounded.const 2).mul (hq.mul (((PolyBounded.const 2).mul hM).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1)).add hM
    exact hr.add (hQ.mul (((PolyBounded.const 2).mul hT).add (PolyBounded.const 1)))
  · rintro x consumed st - ⟨l, rfl, hl, hlT⟩
    rw [encList_append, List.length_append]
    have := length_encList_le encTy l hlT
    have h2 : l.length * (2 * tyBound x.1.1 x.1.2.1 x.1.2.2.2.1.length + 1) ≤
        x.1.2.2.1.length * (2 * tyBound x.1.1 x.1.2.1 x.1.2.2.2.1.length + 1) :=
      Nat.mul_le_mul_right _ hl
    omega

omit hmemb in
theorem roundTy_eq_append (p a : ℕ) (Q : CayleyTable) (qgens : List ℕ) (βgens : List (List ℕ))
    (reps : List TyL) :
    ∃ l, roundTy memb p a Q qgens βgens reps = reps ++ l ∧
      (∀ T ∈ l, T ∈ twistsTy memb p a Q qgens βgens reps) ∧
      (l = [] ∨ (reps ++ l).length ≤ Q.length) :=
  foldl_insertTy p a Q.length _ reps

theorem closeTy_polyTime : ComputableInPolyTime
    (fun x : GP × List TyL => closeTy memb x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encGP (encList encTy)) (encList encTy) := by
  have hr := roundTy_polyTime hmemb
  have hdone : ComputableInPolyTime (fun q : GP × List TyL =>
      (roundTy memb q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2).length == q.2.length)
      (encPair encGP (encList encTy)) encBool := by
    polytime
  unfold closeTy
  refine (loopFuelWith_spec (encState := encList encTy) (encPar := encGP)
    (par := fun x : GP × List TyL => x.1) (budget := fun x => x.1.2.2.1.length)
    (init := fun x => x.2)
    (done := fun gp reps => (roundTy memb gp.1 gp.2.1 gp.2.2.1 gp.2.2.2.1 gp.2.2.2.2 reps).length
      == reps.length)
    (step := fun gp reps => roundTy memb gp.1 gp.2.1 gp.2.2.1 gp.2.2.2.1 gp.2.2.2.2 reps)
    (by polytime) (by polytime) (by polytime) hdone hr (fun _ => True)
    (fun x _ st => ∃ l, st = x.2 ++ l ∧ l.length ≤ x.1.2.2.1.length ∧
      ∀ T ∈ l, (encTy T).length ≤ tyBound x.1.1 x.1.2.1 x.1.2.2.2.1.length)
    (fun x st => x.1.2.2.1.length - st.length)
    (fun x => ⟨[], by simp, by simp, by simp⟩) ?_ (fun x _ => Nat.sub_le _ _) ?_
    (size := fun x => (encList encTy x.2).length + x.1.2.2.1.length *
      (2 * tyBound x.1.1 x.1.2.1 x.1.2.2.2.1.length + 1)) ?_ ?_).1
  · rintro x i st - ⟨l, rfl, hl, hlT⟩ -
    obtain ⟨l', he, hl'm, hl'⟩ := roundTy_eq_append x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1
      x.1.2.2.2.2 (memb := memb) (x.2 ++ l)
    refine ⟨l ++ l', by rw [he, List.append_assoc], ?_, fun T hT => ?_⟩
    · rcases hl' with rfl | hl'
      · simpa using hl
      · simp only [List.length_append] at hl' ⊢; omega
    · rcases List.mem_append.1 hT with hT | hT
      · exact hlT T hT
      · exact length_of_mem_twistsTy (hl'm T hT)
  · rintro x i st - ⟨l, rfl, -, -⟩ hnd
    obtain ⟨l', he, -, hl'⟩ := roundTy_eq_append x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1
      x.1.2.2.2.2 (memb := memb) (x.2 ++ l)
    simp only [beq_eq_false_iff_ne, ne_eq] at hnd
    rw [he] at hnd ⊢
    rcases hl' with rfl | hl'
    · simp at hnd
    · have : 0 < l'.length := List.length_pos_iff.2 (by rintro rfl; simp at hnd)
      simp only [List.length_append] at hl' ⊢
      omega
  · let N := fun x : GP × List TyL => (encPair encGP (encList encTy) x).length
    have hp : PolyBounded N fun x => x.1.1 := PolyBounded.mono PolyBounded.self fun x => by
      simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
    have ha : PolyBounded N fun x => x.1.2.1 := PolyBounded.mono PolyBounded.self fun x => by
      simp only [N, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hQ : PolyBounded N fun x => x.1.2.2.1.length := PolyBounded.mono PolyBounded.self
      fun x => by
        have : x.1.2.2.1.length ≤ (encTable x.1.2.2.1).length := length_le_length_encList _ _
        simp only [N, length_encPair]; omega
    have hq : PolyBounded N fun x => x.1.2.2.2.1.length := PolyBounded.mono PolyBounded.self
      fun x => by
        have := length_le_length_encList (enc := encUnary) x.1.2.2.2.1
        simp only [N, length_encPair]; omega
    have hr : PolyBounded N fun x => (encList encTy x.2).length :=
      PolyBounded.mono PolyBounded.self fun x => by simp only [N, length_encPair]; omega
    have hM : PolyBounded N fun x => cleanMatSize x.1.1 x.1.2.1 := by
      unfold cleanMatSize
      exact ha.mul (((PolyBounded.const 2).mul (ha.mul (((PolyBounded.const 2).mul
        (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1))).add
          (PolyBounded.const 1)))).add (PolyBounded.const 1))
    have hT : PolyBounded N fun x => tyBound x.1.1 x.1.2.1 x.1.2.2.2.1.length := by
      unfold tyBound
      exact (((PolyBounded.const 2).mul (hq.mul (((PolyBounded.const 2).mul hM).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1)).add hM
    exact hr.add (hQ.mul (((PolyBounded.const 2).mul hT).add (PolyBounded.const 1)))
  · rintro x i st - ⟨l, rfl, hl, hlT⟩
    rw [encList_append, List.length_append]
    have := length_encList_le encTy l hlT
    have h2 : l.length * (2 * tyBound x.1.1 x.1.2.1 x.1.2.2.2.1.length + 1) ≤
        x.1.2.2.1.length * (2 * tyBound x.1.1 x.1.2.1 x.1.2.2.2.1.length + 1) :=
      Nat.mul_le_mul_right _ hl
    omega

theorem imgAt_polyTime : ComputableInPolyTime
    (fun x : ((GP × List TyL) × ℕ) × ℕ =>
      imgAt memb x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2.1 x.1.1.1.2.2.2.1 x.1.1.1.2.2.2.2 x.1.1.2 x.1.2 x.2)
    (encPair (encPair (encPair encGP (encList encTy)) encUnary) encUnary) encUnary := by
  let E := encPair (encPair (encPair encGP (encList encTy)) encUnary) encUnary
  have hg : ComputableInPolyTime (fun x : ((GP × List TyL) × ℕ) × ℕ =>
      x.1.1.2.getD x.2 ([], [])) E encTy :=
    listGetDWithInput (by polytime) (by polytime) _
  have ht : ComputableInPolyTime (fun x : ((GP × List TyL) × ℕ) × ℕ =>
      twistTy memb x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2.1 x.1.1.1.2.2.2.1 x.1.1.1.2.2.2.2 x.1.2
        (x.1.1.2.getD x.2 ([], []))) E encTy :=
    (twistTy_polyTime hmemb).comp (g := fun x : ((GP × List TyL) × ℕ) × ℕ =>
      ((x.1.1.1, x.1.2), x.1.1.2.getD x.2 ([], [])))
      (((by polytime : ComputableInPolyTime (fun x : ((GP × List TyL) × ℕ) × ℕ => (x.1.1.1, x.1.2))
        E (encPair encGP encUnary))).prod hg)
  have hp : ComputableInPolyTime (fun x : ((GP × List TyL) × ℕ) × ℕ => x.1.1.1.1) E
      encUnary := by polytime
  have ha : ComputableInPolyTime (fun x : ((GP × List TyL) × ℕ) × ℕ => x.1.1.1.2.1) E
      encUnary := by polytime
  have hs : ComputableInPolyTime (fun x : ((GP × List TyL) × ℕ) × ℕ => x.1.1.2) E
      (encList encTy) := by polytime
  unfold imgAt
  exact idxTy_polyTime.comp (g := fun x : ((GP × List TyL) × ℕ) × ℕ =>
    (x.1.1.1.1, x.1.1.1.2.1, x.1.1.2, twistTy memb x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2.1
      x.1.1.1.2.2.2.1 x.1.1.1.2.2.2.2 x.1.2 (x.1.1.2.getD x.2 ([], []))))
    (hp.prod (ha.prod (hs.prod ht)))

theorem lamGensTy_polyTime : ComputableInPolyTime
    (fun x : (GP × List TyL) × ℕ =>
      lamGensTy memb x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2.1 x.1.1.2.2.2.2 x.2 x.1.2)
    (encPair (encPair encGP (encList encTy)) encUnary) encPermLs := by
  have hi := imgAt_polyTime hmemb
  let E3 := encPair (encPair (encPair encGP (encList encTy)) encUnary) encUnary
  have hF : ComputableInPolyTime (fun q : (((GP × List TyL) × ℕ) × ℕ) × ℕ =>
      imgAt memb q.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.1.2.2.1 q.1.1.1.1.2.2.2.1 q.1.1.1.1.2.2.2.2
        q.1.1.1.2 q.1.1.2 q.1.2 * q.1.1.1.1.2.1 + q.2) (encPair E3 encUnary) encUnary := by
    have h1 : ComputableInPolyTime (fun q : (((GP × List TyL) × ℕ) × ℕ) × ℕ =>
        imgAt memb q.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.1.2.2.1 q.1.1.1.1.2.2.2.1 q.1.1.1.1.2.2.2.2
          q.1.1.1.2 q.1.1.2 q.1.2) (encPair E3 encUnary) encUnary :=
      hi.comp (ComputableInPolyTime.fst E3 encUnary)
    polytime
  have hblock : ComputableInPolyTime (fun z : ((GP × List TyL) × ℕ) × ℕ =>
      (List.range z.1.1.1.2.1).map fun j => imgAt memb z.1.1.1.1 z.1.1.1.2.1 z.1.1.1.2.2.1
        z.1.1.1.2.2.2.1 z.1.1.1.2.2.2.2 z.1.1.2 z.1.2 z.2 * z.1.1.1.2.1 + j) E3 (encList encUnary) :=
    mapWith (encA := encUnary) (encP := E3) hF ComputableInPolyTime.id' (by polytime)
  have hrow : ComputableInPolyTime (fun y : (GP × List TyL) × ℕ =>
      (List.range y.1.2.length).flatMap fun k => (List.range y.1.1.2.1).map fun j =>
        imgAt memb y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2.1 y.1.1.2.2.2.2 y.1.2 y.2 k *
          y.1.1.2.1 + j) (encPair (encPair encGP (encList encTy)) encUnary) (encList encUnary) :=
    flatMapWith (encA := encUnary) (encP := encPair (encPair encGP (encList encTy)) encUnary)
      hblock ComputableInPolyTime.id' (by polytime)
  unfold lamGensTy
  exact mapWith (encA := encUnary) (encP := encPair encGP (encList encTy)) hrow (by polytime)
    (by polytime)

theorem subData_polyTime : ComputableInPolyTime (subData memb) ModuleCompatInst.enc
    encSubsetData := by
  let E := ModuleCompatInst.enc
  have hT : ∀ {β : Type} {encB : β ↪ List Bool} {f : ModuleCompatInst.Tuple → β},
      ComputableInPolyTime f encMCT encB →
        ComputableInPolyTime (fun I => f (ModuleCompatInst.equivTuple I)) E encB :=
    fun hf => hf.comp mc_equivTuple_polyTime
  have hgp : ComputableInPolyTime (fun I : ModuleCompatInst =>
      ((I.base.p, I.a, I.base.Q, I.base.qgens, I.base.βgens) : GP)) E encGP :=
    hT (f := fun t => ((t.1.1, t.2.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.2.2) : GP)) (by polytime)
  have hs₁ : ComputableInPolyTime (fun I : ModuleCompatInst =>
      summandTys I.base.p I.a I.budget I.base.qgens.length I.θ) E (encList encTy) :=
    summandTys_polyTime.comp (g := fun I : ModuleCompatInst =>
      (I.base.p, I.a, I.budget, I.base.qgens.length, I.θ))
      (hT (f := fun t => (t.1.1, t.2.1, t.2.2.2.2, t.1.2.2.1.length, t.2.2.1)) (by polytime))
  have hs₂ : ComputableInPolyTime (fun I : ModuleCompatInst =>
      summandTys I.base.p I.a I.budget I.base.qgens.length I.θ') E (encList encTy) :=
    summandTys_polyTime.comp (g := fun I : ModuleCompatInst =>
      (I.base.p, I.a, I.budget, I.base.qgens.length, I.θ'))
      (hT (f := fun t => (t.1.1, t.2.1, t.2.2.2.2, t.1.2.2.1.length, t.2.2.2.1)) (by polytime))
  have hcap : ComputableInPolyTime (fun I : ModuleCompatInst =>
      ((I.base.p, I.a, I.base.Q.length) : ℕ × ℕ × ℕ)) E
      (encPair encUnary (encPair encUnary encUnary)) :=
    hT (f := fun t => (t.1.1, t.2.1, t.1.2.1.length)) (by polytime)
  have hinit : ComputableInPolyTime (fun I : ModuleCompatInst =>
      initTy I.base.p I.a I.base.Q.length
        (summandTys I.base.p I.a I.budget I.base.qgens.length I.θ)
        (summandTys I.base.p I.a I.budget I.base.qgens.length I.θ')) E (encList encTy) :=
    initTy_polyTime.comp (g := fun I : ModuleCompatInst => (I.base.p, I.a, I.base.Q.length,
      summandTys I.base.p I.a I.budget I.base.qgens.length I.θ,
      summandTys I.base.p I.a I.budget I.base.qgens.length I.θ'))
      (((ComputableInPolyTime.fst _ _).comp hcap).prod
        (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hcap)).prod
          (((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hcap)).prod
            (hs₁.prod hs₂))))
  have hS := (closeTy_polyTime hmemb).comp (hgp.prod hinit)
  have hpa : ComputableInPolyTime (fun I : ModuleCompatInst => ((I.base.p, I.a) : ℕ × ℕ)) E
      (encPair encUnary encUnary) :=
    hT (f := fun t => (t.1.1, t.2.1)) (by polytime)
  have hp := (ComputableInPolyTime.fst _ _).comp hpa
  have ha := (ComputableInPolyTime.snd _ _).comp hpa
  have hgn : ComputableInPolyTime (fun I : ModuleCompatInst => I.base.Γgens.length) E encUnary :=
    hT (f := fun t => t.1.2.2.2.2.1.length) (by polytime)
  have h1 : ComputableInPolyTime (fun q : List TyL × ℕ => q.1.length * q.2)
      (encPair (encList encTy) encUnary) encUnary := by polytime
  have hlam := (lamGensTy_polyTime hmemb).comp (hgp.prod hS |>.prod hgn)
  have hA := subsetTy_polyTime.comp (hp.prod (ha.prod (hS.prod hs₁)))
  have hB := subsetTy_polyTime.comp (hp.prod (ha.prod (hS.prod hs₂)))
  have hfin : ComputableInPolyTime (fun I : ModuleCompatInst =>
      ((closeTy memb I.base.p I.a I.base.Q I.base.qgens I.base.βgens
        (initTy I.base.p I.a I.base.Q.length
          (summandTys I.base.p I.a I.budget I.base.qgens.length I.θ)
          (summandTys I.base.p I.a I.budget I.base.qgens.length I.θ'))).length * I.a,
      lamGensTy memb I.base.p I.a I.base.Q I.base.qgens I.base.βgens I.base.Γgens.length
        (closeTy memb I.base.p I.a I.base.Q I.base.qgens I.base.βgens
          (initTy I.base.p I.a I.base.Q.length
            (summandTys I.base.p I.a I.budget I.base.qgens.length I.θ)
            (summandTys I.base.p I.a I.budget I.base.qgens.length I.θ'))),
      subsetTy I.base.p I.a (closeTy memb I.base.p I.a I.base.Q I.base.qgens I.base.βgens
          (initTy I.base.p I.a I.base.Q.length
            (summandTys I.base.p I.a I.budget I.base.qgens.length I.θ)
            (summandTys I.base.p I.a I.budget I.base.qgens.length I.θ')))
        (summandTys I.base.p I.a I.budget I.base.qgens.length I.θ),
      subsetTy I.base.p I.a (closeTy memb I.base.p I.a I.base.Q I.base.qgens I.base.βgens
          (initTy I.base.p I.a I.base.Q.length
            (summandTys I.base.p I.a I.budget I.base.qgens.length I.θ)
            (summandTys I.base.p I.a I.budget I.base.qgens.length I.θ')))
        (summandTys I.base.p I.a I.budget I.base.qgens.length I.θ')))
      E encSubsetData :=
    (h1.comp (hS.prod ha)).prod (hlam.prod (hA.prod hB))
  exact hfin

end Memb

end PolyTime

end GroupIso.GroupIsoSec.ModAlg2
