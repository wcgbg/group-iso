import GroupIso.Algo.FqLinAlg.Defs
import GroupIso.Algo.FpLinAlg.PolyTime

/-!
# Linear algebra over `F_q`: polynomial-time certificates

The algorithms of `Defs.lean` run in time polynomial in the encoded input. The field is encoded
as the pair `(p, poly)` (`encPair encUnary (encList encUnary)`, as in `QTMTInst`), and the
dimensions and the entries are unary, as in `FpLinAlg/PolyTime.lean`.

The certificates are compositional: each auxiliary function of `Defs.lean` is polynomial-time in
its arguments, given as polynomial-time functions of an arbitrary input, and the operations
compose them with the certificates of `FpLinAlg/PolyTime.lean`. The only loop with a state is
Horner's rule in `red`, whose state has `f` entries bounded by `p` plus the largest coefficient.
-/

namespace GroupIso

open Turing.MultiTapeTM

namespace FqLA

/-- Encoding of a field presentation `(p, poly)`. -/
abbrev encField : ℕ × List ℕ ↪ List Bool := encPair encUnary (encList encUnary)

/-- Encoding of `((p, poly), n, m, A)`. -/
abbrev encMatIn : (ℕ × List ℕ) × ℕ × ℕ × FMat ↪ List Bool :=
  encPair encField (encPair encUnary (encPair encUnary encFMat))

/-- Encoding of `((p, poly), n, vs, w)`. -/
abbrev encSpanIn : (ℕ × List ℕ) × ℕ × List FVec × FVec ↪ List Bool :=
  encPair encField (encPair encUnary (encPair (encList encFVec) encFVec))

/-! ### Sizes -/

theorem length_encList_unary_le {l : List ℕ} {B : ℕ} (h : ∀ a ∈ l, a ≤ B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  calc (l.map fun a => 2 * (encUnary a).length + 1).sum
      ≤ (l.map fun a => 2 * (encUnary a).length + 1).length • (2 * B + 1) :=
        List.sum_le_length_nsmul _ _ fun n hn => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
          rw [encUnary_apply, List.length_replicate]
          have := h a ha
          omega
    _ = l.length * (2 * B + 1) := by rw [List.length_map, smul_eq_mul]

theorem le_length_encList_unary {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    a ≤ (encList encUnary l).length := by
  simpa [encUnary_apply] using length_le_encList_of_mem encUnary ha

/-- Every coordinate of a Horner state stays below `p + M`, when the coefficients are at most
`M`. -/
theorem le_of_mem_hornerStep {F : FieldPres} {M c : ℕ} {r : List ℕ} (hc : c ≤ M)
    (hr : ∀ a ∈ r, a ≤ F.p + M) : ∀ a ∈ hornerStep F r c, a ≤ F.p + M := by
  intro a ha
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
  rcases Nat.eq_zero_or_pos F.p with hp | hp
  · rw [hp, Nat.zero_sub, zero_mul, add_zero, Nat.mod_zero, zero_add]
    split_ifs
    · exact hc
    · by_cases hk : k - 1 < r.length
      · rw [List.getD_eq_getElem _ _ hk]
        simpa [hp] using hr _ (List.getElem_mem hk)
      · rw [List.getD_eq_default _ _ (not_lt.mp hk)]; exact Nat.zero_le _
  · exact (Nat.mod_lt _ hp).le.trans (Nat.le_add_right _ _)

theorem foldl_hornerStep_bound (F : FieldPres) {M : ℕ} (l : List ℕ) (hl : ∀ c ∈ l, c ≤ M)
    (r : List ℕ) (hr : r.length = F.deg ∧ ∀ a ∈ r, a ≤ F.p + M) :
    (l.foldl (hornerStep F) r).length = F.deg ∧
      ∀ a ∈ l.foldl (hornerStep F) r, a ≤ F.p + M := by
  induction l generalizing r with
  | nil => exact hr
  | cons c l ih =>
    exact ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')) _
      ⟨by simp [hornerStep], le_of_mem_hornerStep (hl c List.mem_cons_self) hr.2⟩

/-! ### Field elements -/

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

open ComputableInPolyTime

/-- Horner's step is polynomial-time. -/
theorem hornerStep_polyTime {p : α → ℕ} {poly r : α → List ℕ} {c : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hr : ComputableInPolyTime r encIn (encList encUnary))
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => hornerStep ⟨p x, poly x⟩ (r x) (c x)) encIn
      (encList encUnary) := by
  have h1 := fst encIn encUnary
  have hk := snd encIn encUnary
  have hdeg : ComputableInPolyTime (fun x => (poly x).length - 1) encIn encUnary :=
    unary_sub' ((length_list _).comp' hpoly) (const 1)
  have hite := ComputableInPolyTime.ite (beq hk (const 0)) (hc.comp' h1)
    (listGetDWithInput (hr.comp' h1) (unary_sub' hk (const 1)) 0)
  have htop := listGetDWithInput (hr.comp' h1) (unary_sub' (hdeg.comp' h1) (const 1)) 0
  have hterm := unary_mul' (unary_sub' (hp.comp' h1) (unary_mod' htop (hp.comp' h1)))
    (listGetDWithInput (hpoly.comp' h1) hk 0)
  refine (mapWithInput (range.comp' hdeg) (f := fun x k =>
      ((if (k == 0) = true then c x else (r x).getD (k - 1) 0) +
        (p x - (r x).getD ((poly x).length - 1 - 1) 0 % p x) * (poly x).getD k 0) % p x)
    (unary_mod' (unary_add' hite hterm) (hp.comp' h1))).of_enc_eq fun x => ?_
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [beq_iff_eq]
  rfl

/-- **Reduction is polynomial-time.** -/
theorem red_polyTime {p : α → ℕ} {poly e : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (he : ComputableInPolyTime e encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => red ⟨p x, poly x⟩ (e x)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ =>
        hornerStep ⟨q.1.1.1, q.1.1.2⟩ q.1.2 q.2)
      (encPair (encPair encField (encList encUnary)) encUnary) (encList encUnary) :=
    hornerStep_polyTime (fst _ _).fst'.fst' (fst _ _).fst'.snd' (fst _ _).snd' (snd _ _)
  have hdeg : ComputableInPolyTime (fun x => (poly x).length - 1) encIn encUnary :=
    unary_sub' ((length_list _).comp' hpoly) (const 1)
  let B : α → ℕ := fun x =>
    ((poly x).length - 1) * (2 * (p x + (encList encUnary (e x)).length) + 1)
  have hB : PolyBounded (fun x => (encIn x).length) B :=
    hdeg.polyBounded.mul (((PolyBounded.const 2).mul
      (hp.polyBounded.add he.polyBounded_length)).add (PolyBounded.const 1))
  refine foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encField)
    (par := fun x => (p x, poly x)) (list := fun x => (e x).reverse)
    (init := fun x => List.replicate ((poly x).length - 1) 0)
    (step := fun F r c => hornerStep ⟨F.1, F.2⟩ r c) (hp.prod hpoly) (listReverseWithInput he)
    (replicate hdeg (const 0)) hstep hB fun x i _ => ?_
  have hbound := foldl_hornerStep_bound ⟨p x, poly x⟩ (M := (encList encUnary (e x)).length)
    ((e x).reverse.take i)
    (fun c hc => le_length_encList_unary (List.mem_reverse.mp (List.mem_of_mem_take hc)))
    (List.replicate ((poly x).length - 1) 0)
    ⟨List.length_replicate .., fun a ha => by
      rw [(List.mem_replicate.mp ha).2]; exact Nat.zero_le _⟩
  refine (length_encList_unary_le hbound.2).trans ?_
  rw [hbound.1]
  exact le_rfl

theorem deg_polyTime {poly : α → List ℕ}
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => (poly x).length - 1) encIn encUnary :=
  unary_sub' ((length_list _).comp' hpoly) (const 1)

/-! ### Vectors -/

theorem shiftVec_polyTime {k : α → ℕ} {v : α → FVec}
    (hk : ComputableInPolyTime k encIn encUnary) (hv : ComputableInPolyTime v encIn encFVec) :
    ComputableInPolyTime (fun x => shiftVec (k x) (v x)) encIn encFVec :=
  mapWithInput (f := fun x e => List.replicate (k x) 0 ++ e) hv
    (listAppend' (replicate (hk.comp' (fst _ _)) (const 0)) (snd _ _))

theorem normVec_polyTime {p : α → ℕ} {poly : α → List ℕ}
    {n : α → ℕ} {v : α → FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary) (hv : ComputableInPolyTime v encIn encFVec) :
    ComputableInPolyTime (fun x => normVec ⟨p x, poly x⟩ (n x) (v x)) encIn encFVec :=
  mapWithInput (f := fun x i => red ⟨p x, poly x⟩ ((v x).getD i [])) (range.comp' hn)
    (red_polyTime (hp.comp' (fst _ _)) (hpoly.comp' (fst _ _))
      (listGetDWithInput (hv.comp' (fst _ _)) (snd _ _) []))

theorem expandVec_polyTime {p : α → ℕ} {poly : α → List ℕ}
    {n : α → ℕ} {v : α → FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary) (hv : ComputableInPolyTime v encIn encFVec) :
    ComputableInPolyTime (fun x => expandVec ⟨p x, poly x⟩ (n x) (v x)) encIn encFVec := by
  have h1 := fst encIn encUnary
  have hs := snd encIn encUnary
  have hdeg := deg_polyTime (hpoly.comp' h1)
  exact mapWithInput (f := fun x s => [(red ⟨p x, poly x⟩
      ((v x).getD (s / ((poly x).length - 1)) [])).getD (s % ((poly x).length - 1)) 0])
    (range.comp' (unary_mul' hn (deg_polyTime hpoly)))
    (cons' (listGetDWithInput (red_polyTime (hp.comp' h1) (hpoly.comp' h1)
      (listGetDWithInput (hv.comp' h1) (unary_div' hs hdeg) [])) (unary_mod' hs hdeg) 0)
      (const []))

theorem collapse_polyTime {p : α → ℕ} {poly : α → List ℕ}
    {m : α → ℕ} {u : α → FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hm : ComputableInPolyTime m encIn encUnary) (hu : ComputableInPolyTime u encIn encFVec) :
    ComputableInPolyTime (fun x => collapse ⟨p x, poly x⟩ (m x) (u x)) encIn encFVec := by
  have h1 := fst encIn encUnary
  have g1 := fst (encPair encIn encUnary) encUnary
  have hk := snd (encPair encIn encUnary) encUnary
  have hx := h1.comp' g1
  have hj := (snd encIn encUnary).comp' g1
  have hdeg := deg_polyTime (hpoly.comp' hx)
  have hinner : ComputableInPolyTime (fun q : (α × ℕ) × ℕ =>
      ((u q.1.1).getD (q.1.2 * ((poly q.1.1).length - 1) + q.2) []).headD 0 % p q.1.1)
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    unary_mod' (listHeadDWithInput (listGetDWithInput (hu.comp' hx)
      (unary_add' (unary_mul' hj hdeg) hk) []) (const 0)) (hp.comp' hx)
  exact mapWithInput (f := fun x j => (List.range ((poly x).length - 1)).map fun k =>
      ((u x).getD (j * ((poly x).length - 1) + k) []).headD 0 % p x) (range.comp' hm)
    (mapWithInput (f := fun (z : α × ℕ) k =>
        ((u z.1).getD (z.2 * ((poly z.1).length - 1) + k) []).headD 0 % p z.1)
      (range.comp' (deg_polyTime (hpoly.comp' h1))) hinner)

theorem spanGens_polyTime {p : α → ℕ} {poly : α → List ℕ}
    {n : α → ℕ} {vs : α → List FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary)
    (hvs : ComputableInPolyTime vs encIn (encList encFVec)) :
    ComputableInPolyTime (fun x => spanGens ⟨p x, poly x⟩ (n x) (vs x)) encIn
      (encList encFVec) := by
  have h1 := fst encIn encFVec
  have g1 := fst (encPair encIn encFVec) encUnary
  have hk := snd (encPair encIn encFVec) encUnary
  have hx := h1.comp' g1
  exact flatMapWithInput (f := fun x v => (List.range ((poly x).length - 1)).map fun k =>
      expandVec ⟨p x, poly x⟩ (n x) (shiftVec k v)) hvs
    (mapWithInput (f := fun (z : α × FVec) k =>
        expandVec ⟨p z.1, poly z.1⟩ (n z.1) (shiftVec k z.2))
      (range.comp' (deg_polyTime (hpoly.comp' h1)))
      (expandVec_polyTime (hp.comp' hx) (hpoly.comp' hx) (hn.comp' hx)
        (shiftVec_polyTime hk ((snd encIn encFVec).comp' g1))))

theorem expandMat_polyTime {p : α → ℕ} {poly : α → List ℕ}
    {n m : α → ℕ} {A : α → FMat}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn encFMat) :
    ComputableInPolyTime (fun x => expandMat ⟨p x, poly x⟩ (n x) (m x) (A x)) encIn
      encFMat := by
  have h1 := fst encIn encUnary
  have g1 := fst (encPair encIn encUnary) encUnary
  have ht := snd (encPair encIn encUnary) encUnary
  have hx := h1.comp' g1
  have hs := (snd encIn encUnary).comp' g1
  have hdeg := deg_polyTime (hpoly.comp' hx)
  have hentry := red_polyTime (hp.comp' hx) (hpoly.comp' hx)
    (listAppend' (replicate (unary_mod' ht hdeg) (const 0))
      (listGetDWithInput (listGetDWithInput (hA.comp' hx) (unary_div' hs hdeg) [])
        (unary_div' ht hdeg) []))
  exact mapWithInput (f := fun x s => (List.range (m x * ((poly x).length - 1))).map fun t =>
      [(red ⟨p x, poly x⟩ (List.replicate (t % ((poly x).length - 1)) 0 ++
        ((A x).getD (s / ((poly x).length - 1)) []).getD (t / ((poly x).length - 1)) [])).getD
          (s % ((poly x).length - 1)) 0])
    (range.comp' (unary_mul' hn (deg_polyTime hpoly)))
    (mapWithInput (f := fun (z : α × ℕ) t =>
        [(red ⟨p z.1, poly z.1⟩ (List.replicate (t % ((poly z.1).length - 1)) 0 ++
          ((A z.1).getD (z.2 / ((poly z.1).length - 1)) []).getD
            (t / ((poly z.1).length - 1)) [])).getD (z.2 % ((poly z.1).length - 1)) 0])
      (range.comp' (unary_mul' (hm.comp' h1) (deg_polyTime (hpoly.comp' h1))))
      (cons' (listGetDWithInput hentry (unary_mod' hs hdeg) 0) (const [])))

theorem cols_polyTime {n m : α → ℕ} {A : α → FMat}
    (hn : ComputableInPolyTime n encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn encFMat) :
    ComputableInPolyTime (fun x => cols (n x) (m x) (A x)) encIn (encList encFVec) := by
  have h1 := fst encIn encUnary
  have g1 := fst (encPair encIn encUnary) encUnary
  exact mapWithInput (f := fun x j => (List.range (n x)).map fun i => ((A x).getD i []).getD j [])
    (range.comp' hm)
    (mapWithInput (f := fun (z : α × ℕ) i => ((A z.1).getD i []).getD z.2 [])
      (range.comp' (hn.comp' h1))
      (listGetDWithInput (listGetDWithInput (hA.comp' (h1.comp' g1)) (snd _ _) [])
        ((snd encIn encUnary).comp' g1) []))

/-! ### The operations -/

theorem memSpan_polyTime' {p : α → ℕ} {poly : α → List ℕ}
    {n : α → ℕ} {vs : α → List FVec}
    {w : α → FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary)
    (hvs : ComputableInPolyTime vs encIn (encList encFVec))
    (hw : ComputableInPolyTime w encIn encFVec) :
    ComputableInPolyTime (fun x => memSpan ⟨p x, poly x⟩ (n x) (vs x) (w x)) encIn encBool :=
  FpLA.memSpan_polyTime.comp' (hp.prod ((unary_mul' hn (deg_polyTime hpoly)).prod
    ((spanGens_polyTime hp hpoly hn hvs).prod (expandVec_polyTime hp hpoly hn hw))))

theorem spanBasis_polyTime' {p : α → ℕ} {poly : α → List ℕ}
    {n : α → ℕ} {vs : α → List FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary)
    (hvs : ComputableInPolyTime vs encIn (encList encFVec)) :
    ComputableInPolyTime (fun x => spanBasis ⟨p x, poly x⟩ (n x) (vs x)) encIn
      (encList encFVec) := by
  have h1 := fst encIn encUnary
  have hi := snd encIn encUnary
  have htest : ComputableInPolyTime (fun z : α × ℕ =>
      !memSpan ⟨p z.1, poly z.1⟩ (n z.1) ((vs z.1).drop (z.2 + 1)) ((vs z.1).getD z.2 []))
      (encPair encIn encUnary) encBool :=
    bool_not.comp' (memSpan_polyTime' (hp.comp' h1) (hpoly.comp' h1) (hn.comp' h1)
      (listDropWithInput (hvs.comp' h1) (unary_add' hi (const 1)))
      (listGetDWithInput (hvs.comp' h1) hi []))
  exact mapWithInput (f := fun x i => normVec ⟨p x, poly x⟩ (n x) ((vs x).getD i []))
    (filterWithInput (test := fun x i =>
        !memSpan ⟨p x, poly x⟩ (n x) ((vs x).drop (i + 1)) ((vs x).getD i []))
      (range.comp' ((length_list _).comp' hvs)) htest)
    (normVec_polyTime (hp.comp' h1) (hpoly.comp' h1) (hn.comp' h1)
      (listGetDWithInput (hvs.comp' h1) hi []))

theorem rank_polyTime' {p : α → ℕ} {poly : α → List ℕ}
    {n m : α → ℕ} {A : α → FMat}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn encFMat) :
    ComputableInPolyTime (fun x => rank ⟨p x, poly x⟩ (n x) (m x) (A x)) encIn encUnary :=
  (length_list _).comp' (spanBasis_polyTime' hp hpoly hn (cols_polyTime hn hm hA))

theorem solve_polyTime' {p : α → ℕ} {poly : α → List ℕ}
    {n m : α → ℕ} {A : α → FMat}
    {b : α → FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn encFMat) (hb : ComputableInPolyTime b encIn encFVec) :
    ComputableInPolyTime (fun x => solve ⟨p x, poly x⟩ (n x) (m x) (A x) (b x)) encIn
      (encOption encFVec) := by
  have hdeg := deg_polyTime hpoly
  have hval := FpLA.solve_polyTime.comp'
    ((hp.prod ((unary_mul' hn hdeg).prod ((unary_mul' hm hdeg).prod
      (expandMat_polyTime hp hpoly hn hm hA)))).prod (expandVec_polyTime hp hpoly hn hb))
  exact optionMapWithInput (f := fun x u => collapse ⟨p x, poly x⟩ (m x) u) hval
    (collapse_polyTime (hp.comp' (fst _ _)) (hpoly.comp' (fst _ _)) (hm.comp' (fst _ _))
      (snd _ _))

theorem kernel_polyTime' {p : α → ℕ} {poly : α → List ℕ}
    {n m : α → ℕ} {A : α → FMat}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (hn : ComputableInPolyTime n encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn encFMat) :
    ComputableInPolyTime (fun x => kernel ⟨p x, poly x⟩ (n x) (m x) (A x)) encIn
      (encList encFVec) := by
  have hdeg := deg_polyTime hpoly
  have hker := FpLA.kernel_polyTime.comp'
    (hp.prod ((unary_mul' hn hdeg).prod ((unary_mul' hm hdeg).prod
      (expandMat_polyTime hp hpoly hn hm hA))))
  exact spanBasis_polyTime' hp hpoly hm
    (mapWithInput (f := fun x u => collapse ⟨p x, poly x⟩ (m x) u) hker
      (collapse_polyTime (hp.comp' (fst _ _)) (hpoly.comp' (fst _ _)) (hm.comp' (fst _ _))
        (snd _ _)))

end Compositional

open ComputableInPolyTime

/-! ### The certificates -/

/-- **`rank` is polynomial-time.** -/
theorem rank_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ × FMat =>
      rank ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    encMatIn encUnary :=
  rank_polyTime' (fst _ _).fst' (fst _ _).snd' (snd _ _).fst' (snd _ _).snd'.fst'
    (snd _ _).snd'.snd'

/-- **`kernel` is polynomial-time.** -/
theorem kernel_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × ℕ × FMat =>
      kernel ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    encMatIn (encList encFVec) :=
  kernel_polyTime' (fst _ _).fst' (fst _ _).snd' (snd _ _).fst' (snd _ _).snd'.fst'
    (snd _ _).snd'.snd'

/-- **`solve` is polynomial-time.** -/
theorem solve_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × List ℕ) × ℕ × ℕ × FMat) × FVec =>
      solve ⟨x.1.1.1, x.1.1.2⟩ x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair encMatIn encFVec) (encOption encFVec) :=
  have h := fst encMatIn encFVec
  solve_polyTime' h.fst'.fst' h.fst'.snd' h.snd'.fst' h.snd'.snd'.fst' h.snd'.snd'.snd' (snd _ _)

/-- **`memSpan` is polynomial-time.** -/
theorem memSpan_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × List FVec × FVec =>
      memSpan ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2.1 x.2.2.2)
    encSpanIn encBool :=
  memSpan_polyTime' (fst _ _).fst' (fst _ _).snd' (snd _ _).fst' (snd _ _).snd'.fst'
    (snd _ _).snd'.snd'

/-- **`spanBasis` is polynomial-time.** -/
theorem spanBasis_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ) × ℕ × List FVec => spanBasis ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
    (encPair encField (encPair encUnary (encList encFVec))) (encList encFVec) :=
  spanBasis_polyTime' (fst _ _).fst' (fst _ _).snd' (snd _ _).fst' (snd _ _).snd'

end FqLA

end GroupIso
