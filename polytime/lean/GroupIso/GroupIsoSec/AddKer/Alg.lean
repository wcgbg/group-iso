import GroupIso.GroupIsoSec.AddKer.Inst
import GroupIso.GroupIsoSec.SmallSubset.PolyTime
import GroupIso.Algo.FqLinAlg.PolyTime

/-!
# `struct:additive-kernel`: the algorithm

`prelim:homomorphism-kernels`. For `H = ⟨S⟩ ≤ Sym(m)` and the values `η(s) ∈ F_p^{mB}`:

1. keep the generators `s_k` whose value is not in the span of the later values (`selIdx`):
   their values `b_i` form a basis of `η(H)` (`basisOf`), and the `s_k` are lifts (`liftsOf`);
2. for every generator `u = s_k`, solve `η(u) = Σ_i c_i b_i` over `F_p` (`coefK`);
3. the kernel is the normal closure of the relators `h_i^p`, the commutators `[h_i, h_j]` and
   the elements `u w_u⁻¹` with `w_u = Π_i h_i^{c_i}` (`relators`, [Luks92, Lemma 4.2],
   `prelim:homomorphism-kernels`), computed by the normal closure of `struct:permutation-operations`
   (a parameter `nc` here; `GroupIso.Cited.sims71_normalClosure`).

Products are normalized (`normL`), which changes nothing on permutations but bounds the size of
every intermediate list.
-/

namespace GroupIso.GroupIsoSec.AddKer

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.SmallSubsetAlg

/-! ### Definitions -/

/-- The product of listed permutations, normalized. -/
def mulN (n : ℕ) (p q : List ℕ) : List ℕ := normL n (mulL n p q)

/-- The inverse of a listed permutation, normalized. -/
def invN (n : ℕ) (p : List ℕ) : List ℕ := normL n (invL n p)

/-- The power `l^k`. -/
def powN (n : ℕ) (l : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).foldl (fun acc _ => mulN n acc l) (List.range n)

/-- The product of a list of listed permutations, from the left. -/
def prodN (n : ℕ) (ls : List (List ℕ)) : List ℕ :=
  ls.foldl (fun acc q => mulN n acc q) (List.range n)

/-- The commutator `h h' h⁻¹ h'⁻¹ = (h h') (h' h)⁻¹`. -/
def commN (n : ℕ) (h h' : List ℕ) : List ℕ := mulN n (mulN n h h') (invN n (mulN n h' h))

/-- The word `Π_i hs[i]^{cs[i]}`. -/
def wordN (n : ℕ) (hs : List (List ℕ)) (cs : List ℕ) : List ℕ :=
  prodN n ((List.range hs.length).map fun i => powN n (hs.getD i []) (cs.getD i 0))

/-- The indices `k` with `vs[k]` outside the span of the later vectors. -/
def selIdx (p n : ℕ) (vs : List FVec) : List ℕ :=
  (List.range vs.length).filter fun k => !FpLA.memSpan p n (vs.drop (k + 1)) (vs.getD k [])

/-- The `n × |cols|` matrix with the given columns. -/
def colMat (n : ℕ) (cols : List FVec) : FMat :=
  (List.range n).map fun r => cols.map fun v => v.getD r []

/-- The coefficients of `v` in the vectors `B`, when it is in their span. -/
def coefK (p n : ℕ) (B : List FVec) (v : FVec) : List ℕ :=
  ((FpLA.solve p n B.length (colMat n B) v).getD []).map fun e => e.headD 0

/-- The basis `b_i` of `η(H)`. -/
def basisOf (I : AddKerInst) : List FVec := (selIdx I.p I.mB I.eta).map fun k => I.eta.getD k []

/-- The lifts `h_i` of the basis. -/
def liftsOf (I : AddKerInst) : List (List ℕ) :=
  (selIdx I.p I.mB I.eta).map fun k => I.gens.getD k []

/-- The relators `h_i^p`, `[h_i, h_j]` and `u w_u⁻¹`, whose normal closure is `ker η`. -/
def relators (I : AddKerInst) : List (List ℕ) :=
  (liftsOf I).map (fun h => powN I.m h I.p) ++
    (liftsOf I).flatMap (fun h => (liftsOf I).map fun h' => commN I.m h h') ++
    (List.range I.gens.length).map fun k => mulN I.m (I.gens.getD k [])
      (invN I.m (wordN I.m (liftsOf I) (coefK I.p I.mB (basisOf I) (I.eta.getD k []))))

/-- **The algorithm of `struct:additive-kernel`**, given a normal closure algorithm `nc`. -/
def addKerAlg (nc : PermGrp × List (List ℕ) → ElemsOut) (I : AddKerInst) : AddKerInst.Out :=
  (basisOf I, liftsOf I, (nc (⟨I.m, I.gens⟩, relators I)).1)

/-! ### Sizes -/

/-- A list of length `n` with entries at most `n`. -/
def Small (n : ℕ) (l : List ℕ) : Prop := l.length = n ∧ ∀ a ∈ l, a ≤ n

theorem small_range (n : ℕ) : Small n (List.range n) :=
  ⟨List.length_range, fun _ ha => (List.mem_range.1 ha).le⟩

theorem small_normL (n : ℕ) (l : List ℕ) : Small n (normL n l) := by
  refine ⟨by simp [normL], fun a ha => ?_⟩
  simp only [normL, List.mem_map] at ha
  obtain ⟨i, -, rfl⟩ := ha
  exact min_le_right _ _

theorem small_foldl {α : Type*} (n : ℕ) (step : List ℕ → α → List ℕ)
    (hstep : ∀ acc x, Small n (step acc x)) (L : List α) (init : List ℕ) (hinit : Small n init) :
    Small n (L.foldl step init) := by
  induction L generalizing init with
  | nil => exact hinit
  | cons x L ih => exact ih _ (hstep _ _)

theorem length_encList_small {n : ℕ} {l : List ℕ} (h : Small n l) :
    (encList encUnary l).length ≤ n * (2 * n + 1) := by
  have := FqLA.length_encList_unary_le h.2
  rwa [h.1] at this

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem mulN_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => mulN x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encPermL encPermL)) encPermL := by
  unfold mulN
  fun_prop

@[fun_prop]
theorem mulN_polyTime' {n : γ → ℕ} {p q : γ → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hp : ComputableInPolyTime p enc encPermL)
    (hq : ComputableInPolyTime q enc encPermL) :
    ComputableInPolyTime (fun x => mulN (n x) (p x) (q x)) enc encPermL :=
  mulN_polyTime.comp (g := fun x => (n x, p x, q x)) (hn.prod (hp.prod hq))

theorem invN_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => invN x.1 x.2)
    (encPair encUnary encPermL) encPermL := by
  unfold invN
  fun_prop

@[fun_prop]
theorem invN_polyTime' {n : γ → ℕ} {p : γ → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hp : ComputableInPolyTime p enc encPermL) :
    ComputableInPolyTime (fun x => invN (n x) (p x)) enc encPermL :=
  invN_polyTime.comp (g := fun x => (n x, p x)) (hn.prod hp)

theorem powN_polyTime : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ => powN x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encPermL) encUnary) encPermL := by
  unfold powN
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : (ℕ × List ℕ) × ℕ => x.1) (list := fun x => List.range x.2)
    (init := fun x => List.range x.1.1)
    (step := fun q acc _ => mulN q.1 acc q.2)
    (fst _ _) (range.comp' (snd _ _)) (range.comp' (fst _ _).fst')
    (mulN_polyTime' (fst _ _).fst'.fst' (fst _ _).snd' (fst _ _).fst'.snd')
    (B := fun x => x.1.1 * (2 * x.1.1 + 1)) ?_ ?_
  · have h : ∀ x : (ℕ × List ℕ) × ℕ,
        x.1.1 ≤ (encPair (encPair encUnary encPermL) encUnary x).length := fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have P := PolyBounded.mono PolyBounded.self h
    exact P.mul (((PolyBounded.const 2).mul P).add (PolyBounded.const 1))
  · intro x i _
    exact length_encList_small (small_foldl _ _ (fun _ _ => small_normL _ _) _ _
      (small_range _))

@[fun_prop]
theorem powN_polyTime' {n k : γ → ℕ} {l : γ → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hl : ComputableInPolyTime l enc encPermL)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => powN (n x) (l x) (k x)) enc encPermL :=
  powN_polyTime.comp (g := fun x => ((n x, l x), k x)) ((hn.prod hl).prod hk)

theorem prodN_polyTime : ComputableInPolyTime (fun x : ℕ × List (List ℕ) => prodN x.1 x.2)
    (encPair encUnary encPermLs) encPermL := by
  unfold prodN
  refine ComputableInPolyTime.foldlWith (encA := encPermL) (encL := encPermLs)
    (par := fun x : ℕ × List (List ℕ) => x.1) (list := fun x => x.2)
    (init := fun x => List.range x.1)
    (step := fun n acc q => mulN n acc q)
    (fst _ _) (snd _ _) (range.comp' (fst _ _))
    (mulN_polyTime' (fst _ _).fst' (fst _ _).snd' (snd _ _))
    (B := fun x => x.1 * (2 * x.1 + 1)) ?_ ?_
  · have h : ∀ x : ℕ × List (List ℕ), x.1 ≤ (encPair encUnary encPermLs x).length := fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have P := PolyBounded.mono PolyBounded.self h
    exact P.mul (((PolyBounded.const 2).mul P).add (PolyBounded.const 1))
  · intro x i _
    exact length_encList_small (small_foldl _ _ (fun _ _ => small_normL _ _) _ _
      (small_range _))

@[fun_prop]
theorem prodN_polyTime' {n : γ → ℕ} {ls : γ → List (List ℕ)}
    (hn : ComputableInPolyTime n enc encUnary) (hl : ComputableInPolyTime ls enc encPermLs) :
    ComputableInPolyTime (fun x => prodN (n x) (ls x)) enc encPermL :=
  prodN_polyTime.comp (g := fun x => (n x, ls x)) (hn.prod hl)

theorem commN_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List ℕ => commN x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encPermL encPermL)) encPermL := by
  unfold commN
  fun_prop

@[fun_prop]
theorem commN_polyTime' {n : γ → ℕ} {p q : γ → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hp : ComputableInPolyTime p enc encPermL)
    (hq : ComputableInPolyTime q enc encPermL) :
    ComputableInPolyTime (fun x => commN (n x) (p x) (q x)) enc encPermL :=
  commN_polyTime.comp (g := fun x => (n x, p x, q x)) (hn.prod (hp.prod hq))

theorem wordN_polyTime : ComputableInPolyTime
    (fun x : ℕ × List (List ℕ) × List ℕ => wordN x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encPermLs (encList encUnary))) encPermL := by
  unfold wordN
  fun_prop

@[fun_prop]
theorem wordN_polyTime' {n : γ → ℕ} {hs : γ → List (List ℕ)} {cs : γ → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hh : ComputableInPolyTime hs enc encPermLs)
    (hc : ComputableInPolyTime cs enc (encList encUnary)) :
    ComputableInPolyTime (fun x => wordN (n x) (hs x) (cs x)) enc encPermL :=
  wordN_polyTime.comp (g := fun x => (n x, hs x, cs x)) (hn.prod (hh.prod hc))

theorem selIdx_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec => selIdx x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) (encList encUnary) := by
  have h := FpLA.memSpan_polyTime
  unfold selIdx
  polytime

@[fun_prop]
theorem selIdx_polyTime' {p n : γ → ℕ} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hv : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun x => selIdx (p x) (n x) (vs x)) enc (encList encUnary) :=
  selIdx_polyTime.comp (g := fun x => (p x, n x, vs x)) (hp.prod (hn.prod hv))

theorem colMat_polyTime : ComputableInPolyTime (fun x : ℕ × List FVec => colMat x.1 x.2)
    (encPair encUnary (encList encFVec)) encFMat := by
  unfold colMat
  fun_prop

theorem coefK_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × FVec => coefK x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) encFVec)))
    (encList encUnary) := by
  have hs := FpLA.solve_polyTime.comp (g := fun x : ℕ × ℕ × List FVec × FVec =>
    ((x.1, x.2.1, x.2.2.1.length, colMat x.2.1 x.2.2.1), x.2.2.2))
    (((fst _ _).prod ((snd _ _).fst'.prod (((length_list _).comp' (snd _ _).snd'.fst').prod
      (colMat_polyTime.comp (g := fun x : ℕ × ℕ × List FVec × FVec => (x.2.1, x.2.2.1))
        ((snd _ _).fst'.prod (snd _ _).snd'.fst'))))).prod (snd _ _).snd'.snd')
  have hg : ComputableInPolyTime (fun o : Option FVec => o.getD []) (encOption encFVec)
      encFVec := by
    polytime
  have hm : ComputableInPolyTime (fun l : FVec => l.map fun e => e.headD 0) encFVec
      (encList encUnary) := by
    fun_prop
  exact hm.comp (hg.comp hs)

@[fun_prop]
theorem coefK_polyTime' {p n : γ → ℕ} {B : γ → List FVec} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hB : ComputableInPolyTime B enc (encList encFVec)) (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun x => coefK (p x) (n x) (B x) (v x)) enc (encList encUnary) :=
  coefK_polyTime.comp (g := fun x => (p x, n x, B x, v x)) (hp.prod (hn.prod (hB.prod hv)))

/-- The encoding of instances as tuples `(m, gens, p, mB, eta)`. -/
abbrev encT : ℕ × List (List ℕ) × ℕ × ℕ × List FVec ↪ List Bool :=
  encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
    (encPair encUnary (encList QTMTInst.encFVec))))

theorem tupleParts_polyTime : ComputableInPolyTime
    (fun t : ℕ × List (List ℕ) × ℕ × ℕ × List FVec =>
      (((selIdx t.2.2.1 t.2.2.2.1 t.2.2.2.2).map fun k => t.2.2.2.2.getD k [],
        (selIdx t.2.2.1 t.2.2.2.1 t.2.2.2.2).map fun k => t.2.1.getD k []),
      ((t.1, t.2.1),
        ((selIdx t.2.2.1 t.2.2.2.1 t.2.2.2.2).map fun k => t.2.1.getD k []).map
            (fun h => powN t.1 h t.2.2.1) ++
          ((selIdx t.2.2.1 t.2.2.2.1 t.2.2.2.2).map fun k => t.2.1.getD k []).flatMap
            (fun h => ((selIdx t.2.2.1 t.2.2.2.1 t.2.2.2.2).map fun k => t.2.1.getD k []).map
              fun h' => commN t.1 h h') ++
          (List.range t.2.1.length).map fun k => mulN t.1 (t.2.1.getD k [])
            (invN t.1 (wordN t.1 ((selIdx t.2.2.1 t.2.2.2.1 t.2.2.2.2).map fun k => t.2.1.getD k [])
              (coefK t.2.2.1 t.2.2.2.1
                ((selIdx t.2.2.1 t.2.2.2.1 t.2.2.2.2).map fun k => t.2.2.2.2.getD k [])
                (t.2.2.2.2.getD k [])))))))
    encT (encPair (encPair (encList encFVec) encPermLs)
      (encPair (encPair encUnary encPermLs) encPermLs)) := by
  fun_prop

end PolyTime

/-- **The algorithm is polynomial-time**, for a polynomial-time normal closure algorithm. -/
theorem addKerAlg_polyTime {nc : PermGrp × List (List ℕ) → ElemsOut}
    (hnc : ComputableInPolyTime nc (encPair PermGrp.enc encPermLs) encElemsOut) :
    ComputableInPolyTime (addKerAlg nc) AddKerInst.enc AddKerInst.encOut := by
  have ht : ComputableInPolyTime AddKerInst.equivTuple AddKerInst.enc encT :=
    ComputableInPolyTime.of_eq fun _ => by rw [AddKerInst.enc, encOfEquiv_apply]
  have hg : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
      PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hparts := tupleParts_polyTime.comp ht
  let encP := encPair (encPair (encList encFVec) encPermLs)
    (encPair (encPair encUnary encPermLs) encPermLs)
  have hq1 : ComputableInPolyTime
      (fun q : (List FVec × List (List ℕ)) × ((ℕ × List (List ℕ)) × List (List ℕ)) =>
        (PermGrp.equivTuple.symm q.2.1, q.2.2)) encP (encPair PermGrp.enc encPermLs) :=
    (hg.comp (g := fun q : (List FVec × List (List ℕ)) × ((ℕ × List (List ℕ)) × List (List ℕ)) =>
      q.2.1) (snd _ _).fst').prod (snd _ _).snd'
  have h1 := hnc.comp hq1
  have hnc' : ComputableInPolyTime
      (fun q : (List FVec × List (List ℕ)) × ((ℕ × List (List ℕ)) × List (List ℕ)) =>
        (q.1.1, q.1.2, (nc (PermGrp.equivTuple.symm q.2.1, q.2.2)).1)) encP
      AddKerInst.encOut :=
    (fst _ _).fst'.prod ((fst _ _).snd'.prod ((ComputableInPolyTime.fst _ _).comp h1))
  exact hnc'.comp hparts

end GroupIso.GroupIsoSec.AddKer
