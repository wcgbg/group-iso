import GroupIso.ThreeTensor.TTI2.Deep.Run

/-!
# Parts (i) and (iii) of `tensor:recursive-call-bounds`: the prunings of a segment

`tensor:recursive-call-bounds-proof` (the proof of parts (i) and (iii)), with `tensor:group-local-bounds`(i)
(proof of `tensor:group-local-bounds`). In a segment of calls with fixed reference dimensions `a_i`, a pruning has
polynomially many calls (`segWork`), from the shapes of the steps:

* a call meeting `(tensor:smaller-call)` only splits along invariant subspaces (Step G1) before it
  is completed or makes a call at Step G3; the weights `∏_i dim A_i` of the two layers of a split
  add up (`tensor:group-local-bounds`), where the paper bounds the split comparisons by `2m - 1`. Counting the calls in the Lean pruning gives at most `4 ∏_i dim A_i - 1` calls (`seg_S`);
* of the two layers of a split, at most one fails `(tensor:smaller-call)` (`tensor:flag-layer-inputs`);
  the children of Step G4 meet it (`tensor:balanced-subspace`); a child of Steps G5–G7, T0–T4
  meets it, or keeps the dimensions and at most halves the image of the group on the original
  spaces (`G5Shape`). So the calls failing the test form one chain, along which
  `∏_i dim A_i + log₂ |H|` decreases (`tensor:recursive-call-bounds-proof`), and a pruning has at most
  `(8 W + 3)(∏_i dim A_i + log₂ |H| + 1)` calls, `W = ∏_i a_i` (`seg_C`);
* `W ≤ (2 log₂ L + 2)³` and `log₂ |H| ≤ (2 log₂ L + 2)²` since `p^d ≤ L⁴` and `p^S ≤ L²` for the
  dimension sum `S` of the original spaces (`origCard_le`).
-/

namespace GroupIso.ThreeTensor.W3Deep

open GroupIso.Deg2.Alg (CallSt Book grp tr origDim pOf idL)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ plR IsRoot CallOK)
open GroupIso.ThreeTensor.TTI2

variable {R : TRoot} {κ β C Cb : ℕ} {A : Algs}

/-- The weight `∏_i dim A_i` of a call (`tensor:group-local-bounds`). -/
def wt (f : CallSt) : ℕ := f.1.d 0 * f.1.d 1 * f.1.d 2

/-- `log₂` of the order of the image of the group of a call on the original spaces. -/
noncomputable def lg (R : TRoot) (f : CallSt) : ℕ := Nat.log 2 (origCard R f)

theorem segPrune_mono {loc : CallSt → TLoc} {fib : FibIn → CallSt} {b : Book} {f : CallSt}
    {M M' : ℕ} (h : SegPrune R loc fib b f M) (hM : M ≤ M') : SegPrune R loc fib b f M' := by
  cases h with
  | out hne h1 => exact .out hne (h1.trans hM)
  | leaf hl h1 => exact .leaf hl (h1.trans hM)
  | node pl Mq Mf hb hpl hq hf hle => exact .node pl Mq Mf hb hpl hq hf (hle.trans hM)

/-! ### Arithmetic of the dimensions -/

theorem smallerNow_of_le {g g' : CallSt} (h : SmallerNow g) (hb : g'.2 = g.2)
    (hle : ∀ i < 3, g'.1.d i ≤ g.1.d i) : SmallerNow g' := by
  obtain ⟨hall, j, hj, hlt⟩ := h
  have hr : ∀ i, refDim g' i = refDim g i := fun i => by simp [refDim, hb]
  refine ⟨fun i => ?_, j, by simpa [hr] using hj, ?_⟩
  · simp only [hr]; exact (hle i i.2).trans (hall i)
  · simp only [hr]; exact (Nat.mul_le_mul_left 128 (hle j j.2)).trans hlt

theorem not_smallerNow_of_eq {g : CallSt} (h : ∀ i < 3, refDim g i = g.1.d i) :
    ¬ SmallerNow g := by
  rintro ⟨-, j, hj, hlt⟩
  have := h j j.2
  simp only [this] at hj hlt
  omega

theorem one_le_mul3 {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : 1 ≤ x * y * z :=
  calc 1 = 1 * 1 * 1 := by norm_num
    _ ≤ x * y * z := Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz

theorem wt_pos {g : CallSt} (hg : TInv R g) (hz : ¬ ZeroN g) : 1 ≤ wt g := by
  have h0 := dims_pos hg hz 0 (by norm_num)
  have h1 := dims_pos hg hz 1 (by norm_num)
  have h2 := dims_pos hg hz 2 (by norm_num)
  calc 1 = 1 * 1 * 1 := by norm_num
    _ ≤ wt g := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2

theorem wt_mono {g g' : CallSt} (h : ∀ i < 3, g'.1.d i ≤ g.1.d i) : wt g' ≤ wt g :=
  Nat.mul_le_mul (Nat.mul_le_mul (h 0 (by norm_num)) (h 1 (by norm_num))) (h 2 (by norm_num))

theorem wt_le_refProd {g : CallSt} (hg : TInv R g) (hi : Initialized g) :
    wt g ≤ refDim g 0 * refDim g 1 * refDim g 2 := by
  have hb := bookOK_of_init hg hi
  exact Nat.mul_le_mul (Nat.mul_le_mul (hb.dim_le 0 (by norm_num)) (hb.dim_le 1 (by norm_num)))
    (hb.dim_le 2 (by norm_num))

/-- The weights of the two layers of a split add up (`tensor:group-local-bounds`), and both are
positive. -/
theorem wt_split {g q φ : CallSt} {k : ℕ} (hg : TInv R g) (hz : ¬ ZeroN g) (hq : QLayer g q k)
    (hφ : FLayer g q φ k) : wt q + wt φ = wt g ∧ 1 ≤ wt q ∧ 1 ≤ wt φ := by
  have hk := hq.k_lt
  have hqk := hq.lt
  have hφk := hφ.1.lt
  have hsum := hφ.2
  have hd := fun i (hi : i < 3) => dims_pos hg hz i hi
  have hqo := hq.other
  have hφo := hφ.1.other
  interval_cases k
  · have e1 := hqo 1 (by norm_num) (by norm_num)
    have e2 := hqo 2 (by norm_num) (by norm_num)
    have f1 := hφo 1 (by norm_num) (by norm_num)
    have f2 := hφo 2 (by norm_num) (by norm_num)
    have a1 := hd 1 (by norm_num)
    have a2 := hd 2 (by norm_num)
    simp only [wt, e1, e2, f1, f2]
    refine ⟨by rw [← hsum]; ring, ?_, ?_⟩
    · exact one_le_mul3 (by omega) a1 a2
    · exact one_le_mul3 (by omega) a1 a2
  · have e1 := hqo 0 (by norm_num) (by norm_num)
    have e2 := hqo 2 (by norm_num) (by norm_num)
    have f1 := hφo 0 (by norm_num) (by norm_num)
    have f2 := hφo 2 (by norm_num) (by norm_num)
    have a1 := hd 0 (by norm_num)
    have a2 := hd 2 (by norm_num)
    simp only [wt, e1, e2, f1, f2]
    refine ⟨by rw [← hsum]; ring, ?_, ?_⟩
    · exact one_le_mul3 a1 (by omega) a2
    · exact one_le_mul3 a1 (by omega) a2
  · have e1 := hqo 0 (by norm_num) (by norm_num)
    have e2 := hqo 1 (by norm_num) (by norm_num)
    have f1 := hφo 0 (by norm_num) (by norm_num)
    have f2 := hφo 1 (by norm_num) (by norm_num)
    have a1 := hd 0 (by norm_num)
    have a2 := hd 1 (by norm_num)
    simp only [wt, e1, e2, f1, f2]
    refine ⟨by rw [← hsum]; ring, ?_, ?_⟩
    · exact one_le_mul3 a1 a2 (by omega)
    · exact one_le_mul3 a1 a2 (by omega)

theorem layer_le {g q : CallSt} {k : ℕ} (hq : QLayer g q k) : ∀ i < 3, q.1.d i ≤ g.1.d i := by
  intro i hi
  by_cases h : i = k
  · subst h; exact hq.lt.le
  · exact (hq.other i hi h).le

theorem wt_lt_of_layer {g q : CallSt} {k : ℕ} (hg : TInv R g) (hz : ¬ ZeroN g)
    (hq : QLayer g q k) : wt q < wt g := by
  have hk := hq.k_lt
  have hlt := hq.lt
  have hd := fun i (hi : i < 3) => dims_pos hg hz i hi
  have hqo := hq.other
  have a0 := hd 0 (by norm_num)
  have a1 := hd 1 (by norm_num)
  have a2 := hd 2 (by norm_num)
  interval_cases k
  · rw [wt, wt, hqo 1 (by norm_num) (by norm_num), hqo 2 (by norm_num) (by norm_num)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hlt a1) a2
  · rw [wt, wt, hqo 0 (by norm_num) (by norm_num), hqo 2 (by norm_num) (by norm_num)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hlt a0) a2
  · rw [wt, wt, hqo 0 (by norm_num) (by norm_num), hqo 1 (by norm_num) (by norm_num)]
    exact Nat.mul_lt_mul_of_pos_left hlt (one_le_mul3 a0 a1 (le_refl 1) |>.trans_eq (by ring))

/-- **At most one layer of a split fails `(tensor:smaller-call)`** (`tensor:flag-layer-inputs`). -/
theorem not_both_continue {g q φ : CallSt} {k : ℕ} (hg : TInv R g) (hi : Initialized g)
    (hq : QLayer g q k) (hφ : FLayer g q φ k) (hsq : ¬ SmallerNow q) (hsφ : ¬ SmallerNow φ) :
    False := by
  have hb := bookOK_of_init hg hi
  have hk := hq.k_lt
  have hgk := hb.dim_le k hk
  have hrq : ∀ i, refDim q i = refDim g i := fun i => by simp [refDim, hq.book]
  have hrφ : ∀ i, refDim φ i = refDim g i := fun i => by simp [refDim, hφ.1.book]
  have hq1 := hq.lt
  have hφ1 := hφ.1.lt
  have hsum := hφ.2
  have hpos : 0 < refDim g k := by omega
  apply hsq
  refine ⟨fun i => ?_, ⟨k, hk⟩, by simpa [hrq] using hpos, ?_⟩
  · simp only [hrq]; exact (layer_le hq i i.2).trans (hb.dim_le i i.2)
  · simp only [hrq]
    by_contra hcon
    apply hsφ
    refine ⟨fun i => ?_, ⟨k, hk⟩, by simpa [hrφ] using hpos, ?_⟩
    · simp only [hrφ]; exact (layer_le hφ.1 i i.2).trans (hb.dim_le i i.2)
    · simp only [hrφ]
      omega

/-- A call with `N = 0` is answered at once (`tensor:the-tensor-reductions`). -/
theorem loc_of_zero {g : CallSt} (hg : TInv R g) (hi : Initialized g) (hz : ZeroN g) :
    (A.loc g).1 = none := by
  have hib : initB g = true := initB_iff.2 hi
  have hzb : zeroB g = true := (zeroB_iff hg).2 hz
  simp [Algs.loc, hib, hzb, zeroLoc]

theorem lg_le_of_carries {g q : CallSt} (hg : CallOK R g) (hq : CallOK R q)
    (hc : CarriesOrig R g q) : lg R q ≤ lg R g :=
  Nat.log_mono_right ((origCard_le_of_carries hg hq hc).trans
    (imgCard_le_origCard hg.1.1 _))

theorem lg_lt_of_half {g q : CallSt} (hg : CallOK R g) (hq : CallOK R q)
    (hc : CarriesOrig R g q) (h2 : 2 * imgCard R g (grp q R.m) ≤ origCard R g) :
    lg R q + 1 ≤ lg R g := by
  have h1 := origCard_pos hq
  have hle := origCard_le_of_carries hg hq hc
  unfold lg
  rw [← Nat.log_mul_base (by norm_num) (by omega)]
  exact Nat.log_mono_right (by omega)

/-- The product `∏_i a_i` of the reference dimensions of a call. -/
def refProd (f : CallSt) : ℕ := refDim f 0 * refDim f 1 * refDim f 2

/-- A layer of at most two thirds of an argument meets `(tensor:smaller-call)`
(`tensor:balanced-subspace`). -/
theorem smallerNow_of_third {g q : CallSt} {k : ℕ} (hg : TInv R g) (hi : Initialized g)
    (hq : QLayer g q k) (h3 : 3 * q.1.d k ≤ 2 * g.1.d k) (hpos : 1 ≤ g.1.d k) :
    SmallerNow q := by
  have hb := bookOK_of_init hg hi
  have hk := hq.k_lt
  have hr : ∀ i, refDim q i = refDim g i := fun i => by simp [refDim, hq.book]
  have hgk := hb.dim_le k hk
  refine ⟨fun i => ?_, ⟨k, hk⟩, by simp only [hr]; omega, ?_⟩
  · simp only [hr]; exact (layer_le hq i i.2).trans (hb.dim_le i i.2)
  · simp only [hr]; omega

/-! ### The steps -/

section Run

variable (h1 : G1Spec A.g1 A.fib1) (h4 : G4Spec A.g4 A.fib4) (h2s : G2SolveSpec κ β C A.g2s)
  (hd : DeepOK R κ β C A Cb)
include h1 h4 h2s hd

omit h2s hd in
/-- **The plan of an initialized call of a run**, by the step that made it: a split of Step G1, a
reset at Step G3, a split of Step G4, or a plan of Steps G5–G7 and T0–T4. -/
theorem node_cases {g : CallSt} (hg : TInv R g) (hi : Initialized g) {pl : TPlan}
    (hpl : (A.loc g).1 = some pl) :
    (¬ ZeroN g ∧ pl.1.length = 1 ∧ ∃ k, QLayer g (plQ g pl 0) k ∧ CarriesOrig R g (plQ g pl 0) ∧
      ∀ a gs, PostT R (plQ g pl 0) (some (a, gs)) →
        FLayer g (plQ g pl 0) (A.fib (g, 0, (a, gs))) k ∧ CarriesOrig R g (A.fib (g, 0, (a, gs))))
    ∨ (SmallerNow g ∧ ¬ ZeroN g ∧ pl = ([idL g.1.m], [resetChild g]) ∧
      ∀ j a gs, A.fib (g, j, (a, gs)) = trivFib (g, j, (a, gs)))
    ∨ (¬ SmallerNow g ∧ ¬ ZeroN g ∧ ∃ k s, 2 ≤ s ∧ s ≤ g.1.d k ∧ ∀ j < pl.1.length,
      (QLayer g (plQ g pl j) k ∧ 3 * (plQ g pl j).1.d k ≤ 2 * g.1.d k) ∧
      ∀ a gs, PostT R (plQ g pl j) (some (a, gs)) →
        FLayer g (plQ g pl j) (A.fib (g, j, (a, gs))) k ∧
          3 * (A.fib (g, j, (a, gs))).1.d k ≤ 2 * g.1.d k)
    ∨ (G5Stage A g ∧ (A.g5 g).1 = some pl ∧
      ∀ j a gs, A.fib (g, j, (a, gs)) = A.fib5 (g, j, (a, gs))) := by
  have hib : initB g = true := initB_iff.2 hi
  have hz : zeroB g = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    simp [Algs.loc, hib, h, zeroLoc] at hpl
  have hnz : ¬ ZeroN g := fun h => by rw [(zeroB_iff hg).2 h] at hz; cases hz
  have hloc : A.loc g = A.afterZero g := by simp [Algs.loc, hib, hz]
  have hfib : ∀ x : FibIn, x.1 = g → A.fib x = A.fibZero x := fun x hx => by
    subst hx; simp [Algs.fib, hib, hz]
  obtain ⟨-, -, h1f⟩ := h1
  obtain ⟨h1n, h1s⟩ := h1f R g hg hi hnz
  rw [hloc] at hpl
  unfold Algs.afterZero at hpl
  rcases hg1 : A.g1 g with _ | o
  · rw [hg1] at hpl
    simp only [Option.elim_none] at hpl
    have hirr := h1n.1 hg1
    unfold Algs.afterG1 at hpl
    rcases hg2 : A.g2p g with _ | J
    · rw [hg2] at hpl
      simp only [Option.elim_none] at hpl
      unfold Algs.afterG2 at hpl
      by_cases hs : smallerB g = true
      · simp only [hs, ↓reduceIte] at hpl
        refine Or.inr (Or.inl ⟨smallerB_iff.1 hs, hnz, ?_, fun j a gs => ?_⟩)
        · simp [resetLoc, oneLoc] at hpl; exact hpl.symm
        · rw [hfib _ rfl]
          simp [Algs.fibZero, hg1, Algs.fibG1, hg2, Algs.fibG2, hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hpl
        have hns : ¬ SmallerNow g := fun h => hs (smallerB_iff.2 h)
        obtain ⟨-, -, h4f⟩ := h4
        obtain ⟨h4n, h4s⟩ := h4f R g hg hi hnz hirr
        rcases hg4 : A.g4 g with _ | o
        · rw [hg4] at hpl
          simp only [Option.elim_none] at hpl
          refine Or.inr (Or.inr (Or.inr ⟨⟨hi, hnz, hirr, hg2, hns, h4n.1 hg4⟩, hpl,
            fun j a gs => ?_⟩))
          rw [hfib _ rfl]
          simp [Algs.fibZero, hg1, Algs.fibG1, hg2, Algs.fibG2, hs, hg4]
        · rw [hg4] at hpl
          simp only [Option.elim_some, id] at hpl
          obtain ⟨k, s, hs2, hsk, -, hsh⟩ := (h4s o hg4).2 pl hpl
          refine Or.inr (Or.inr (Or.inl ⟨hns, hnz, k, s, hs2, hsk, fun j hj =>
            ⟨⟨(hsh j hj).1.1, (hsh j hj).1.2.1⟩, fun a gs hpost => ?_⟩⟩))
          have e : A.fib (g, j, (a, gs)) = A.fib4 (g, j, (a, gs)) := by
            rw [hfib _ rfl]
            simp [Algs.fibZero, hg1, Algs.fibG1, hg2, Algs.fibG2, hs, hg4]
          rw [e]
          exact ⟨((hsh j hj).2 a gs hpost).1, ((hsh j hj).2 a gs hpost).2.1⟩
    · rw [hg2] at hpl
      simp at hpl
  · rw [hg1] at hpl
    simp only [Option.elim_some, id] at hpl
    obtain ⟨hlen, -, -, k, ⟨hql, hqc⟩, hsh⟩ := (h1s o hg1).2 pl hpl
    refine Or.inl ⟨hnz, hlen, k, hql, hqc, fun a gs hpost => ?_⟩
    have e : A.fib (g, 0, (a, gs)) = A.fib1 (g, 0, (a, gs)) := by
      rw [hfib _ rfl]
      simp [Algs.fibZero, hg1]
    rw [e]
    exact hsh a gs hpost

/-- **A call meeting `(tensor:smaller-call)`** (`tensor:group-local-bounds`): below it, a pruning of
the segment has at most `4 ∏_i dim A_i - 1` calls. -/
theorem seg_S {b : Book} (hb : b.1.length = 3) (n : ℕ) :
    ∀ g, wt g = n → Reach R A.loc A.fib g → g.2 = b → SmallerNow g →
      SegPrune R A.loc A.fib b g (max 1 (4 * wt g - 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hwn hrg hgb hsm
  have hg := reach_tinv h1 h4 h2s hd hrg
  have hi : Initialized g := by unfold Initialized; rw [hgb]; exact hb
  rcases hpl : (A.loc g).1 with _ | pl
  · exact .leaf hpl (le_max_left _ _)
  rcases node_cases h1 h4 hg hi hpl with
    ⟨hnz, hlen, k, hql, -, hsh⟩ | ⟨-, hnz, hpl', hfibr⟩ | ⟨hns, -⟩ | ⟨hst, -⟩
  · -- Step G1: both layers meet the test
    have hw := wt_pos hg hnz
    have hwq := wt_lt_of_layer hg hnz hql
    have hq := ih _ (hwn ▸ hwq) _ rfl (.quot hrg hpl (show 0 < pl.1.length by omega))
      (hql.book.trans hgb) (smallerNow_of_le hsm hql.book (layer_le hql))
    by_cases hq0 : wt (plQ g pl 0) = 0
    · refine .node pl (max 1 (4 * wt (plQ g pl 0) - 1)) 0 hgb hpl (fun j hj => ?_)
        (fun j hj a gs hpost => ?_) ?_
      · have hj0 : j = 0 := by omega
        subst hj0; exact hq
      · have hj0 : j = 0 := by omega
        subst hj0
        exact absurd (wt_split hg hnz hql (hsh a gs hpost).1).2.1 (by omega)
      · rw [hq0]; exact le_max_of_le_right (by omega)
    refine .node pl (max 1 (4 * wt (plQ g pl 0) - 1))
      (max 1 (4 * (wt g - wt (plQ g pl 0)) - 1)) hgb hpl (fun j hj => ?_)
      (fun j hj a gs hpost => ?_) ?_
    · have hj0 : j = 0 := by omega
      subst hj0; exact hq
    · have hj0 : j = 0 := by omega
      subst hj0
      obtain ⟨hfl, -⟩ := hsh a gs hpost
      obtain ⟨hs, hq1, hf1⟩ := wt_split hg hnz hql hfl
      have := ih _ (by omega) _ rfl (.fibre hrg hpl (by omega) hpost) (hfl.1.book.trans hgb)
        (smallerNow_of_le hsm hfl.1.book (layer_le hfl.1))
      rwa [show wt (A.fib (g, 0, (a, gs))) = wt g - wt (plQ g pl 0) by omega] at this
    · have e1 : max 1 (4 * wt (plQ g pl 0) - 1) = 4 * wt (plQ g pl 0) - 1 :=
        max_eq_right (by omega)
      have e2 : max 1 (4 * (wt g - wt (plQ g pl 0)) - 1) = 4 * (wt g - wt (plQ g pl 0)) - 1 :=
        max_eq_right (by omega)
      rw [e1, e2]
      exact le_max_of_le_right (by omega)
  · -- Step G3: the reset call and the trivial fibre count once
    have hw := wt_pos hg hnz
    subst hpl'
    refine .node _ 1 1 hgb hpl (fun j hj => ?_) (fun j hj a gs _ => ?_) ?_
    · have hj0 : j = 0 := by simpa using hj
      subst hj0
      refine .out ?_ le_rfl
      intro he
      apply not_smallerNow_of_eq (g := g) _ hsm
      intro i hi'
      have he' : (resetChild g).2 = g.2 := (he.trans hgb.symm : _)
      have : refDim (resetChild g) i = refDim g i := by unfold refDim; rw [he']
      rw [← this]
      interval_cases i <;> rfl
    · rw [hfibr]; exact .leaf (loc_trivFib _) le_rfl
    · exact le_max_of_le_right (by omega)
  · exact absurd hsm hns
  · exact absurd hsm hst.2.2.2.2.1

/-- **A call failing `(tensor:smaller-call)`** (`tensor:recursive-call-bounds-proof`): below it, a pruning of the
segment has at most `(8 W + 3)(∏_i dim A_i + log₂ |H| + 1)` calls, `W = ∏_i a_i`. -/
theorem seg_C {g₀ : CallSt} (hb : g₀.2.1.length = 3) (n : ℕ) :
    ∀ g, wt g + lg R g = n → Reach R A.loc A.fib g → g.2 = g₀.2 → ¬ SmallerNow g →
      SegPrune R A.loc A.fib g₀.2 g ((8 * refProd g₀ + 3) * (wt g + lg R g + 1)) := by
  set W := refProd g₀ with hW
  have hSb : ∀ c, Reach R A.loc A.fib c → c.2 = g₀.2 → SmallerNow c →
      SegPrune R A.loc A.fib g₀.2 c (4 * W + 1) := fun c hrc hcb hsc => by
    have hc := reach_tinv h1 h4 h2s hd hrc
    have hci : Initialized c := by unfold Initialized; rw [hcb]; exact hb
    have hw : wt c ≤ W := by
      have := wt_le_refProd hc hci
      simpa [hW, refProd, refDim, hcb] using this
    exact segPrune_mono (seg_S h1 h4 h2s hd hb _ c rfl hrc hcb hsc)
      (max_le (by omega) (by omega))
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn hrg hgb hns
  have hg := reach_tinv h1 h4 h2s hd hrg
  have hi : Initialized g := by unfold Initialized; rw [hgb]; exact hb
  have hK : 4 * W + 1 + 1 ≤ 8 * W + 3 := by omega
  rcases hpl : (A.loc g).1 with _ | pl
  · exact .leaf hpl (Nat.one_le_iff_ne_zero.2 (by positivity))
  rcases node_cases h1 h4 hg hi hpl with
    ⟨hnz, hlen, k, hql, hqc, hsh⟩ | ⟨hsm, -⟩ | ⟨-, hnz, k, s, hs2, hsk, hsh⟩ | ⟨hst, hg5, hfib5⟩
  · -- Step G1: at most one layer continues
    have hw := wt_pos hg hnz
    have hr0 : Reach R A.loc A.fib (plQ g pl 0) := .quot hrg hpl (by omega)
    have hq0 := reach_tinv h1 h4 h2s hd hr0
    have hX : 4 * W + 1 ≤ (8 * W + 3) * (wt g + lg R g) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    by_cases hsq : SmallerNow (plQ g pl 0)
    · refine .node pl (4 * W + 1) ((8 * W + 3) * (wt g + lg R g)) hgb hpl (fun j hj => ?_)
        (fun j hj a gs hpost => ?_) ?_
      · have hj0 : j = 0 := by omega
        subst hj0
        exact hSb _ hr0 (hql.book.trans hgb) hsq
      · have hj0 : j = 0 := by omega
        subst hj0
        obtain ⟨hfl, hfc⟩ := hsh a gs hpost
        have hrf : Reach R A.loc A.fib (A.fib (g, 0, (a, gs))) := .fibre hrg hpl (by omega) hpost
        by_cases hsf : SmallerNow (A.fib (g, 0, (a, gs)))
        · exact segPrune_mono (hSb _ hrf (hfl.1.book.trans hgb) hsf) hX
        · obtain ⟨-, -, hf1⟩ := wt_split hg hnz hql hfl
          have hwf := wt_lt_of_layer hg hnz hfl.1
          have hlf := lg_le_of_carries hg.ok (reach_tinv h1 h4 h2s hd hrf).ok hfc
          refine segPrune_mono (ih _ (by omega) _ rfl hrf (hfl.1.book.trans hgb) hsf) ?_
          exact Nat.mul_le_mul_left _ (by omega)
      · rw [Nat.mul_add_one]; omega
    · refine .node pl ((8 * W + 3) * (wt g + lg R g)) (4 * W + 1) hgb hpl (fun j hj => ?_)
        (fun j hj a gs hpost => ?_) ?_
      · have hj0 : j = 0 := by omega
        subst hj0
        have hwq := wt_lt_of_layer hg hnz hql
        have hlq := lg_le_of_carries hg.ok hq0.ok hqc
        refine segPrune_mono (ih _ (by omega) _ rfl hr0 (hql.book.trans hgb) hsq) ?_
        exact Nat.mul_le_mul_left _ (by omega)
      · have hj0 : j = 0 := by omega
        subst hj0
        obtain ⟨hfl, -⟩ := hsh a gs hpost
        have hrf : Reach R A.loc A.fib (A.fib (g, 0, (a, gs))) := .fibre hrg hpl (by omega) hpost
        by_cases hsf : SmallerNow (A.fib (g, 0, (a, gs)))
        · exact hSb _ hrf (hfl.1.book.trans hgb) hsf
        · exact (not_both_continue hg hi hql hfl hsq hsf).elim
      · rw [Nat.mul_add_one]; omega
  · exact absurd hsm hns
  · -- Step G4: every layer meets the test
    have hpos : 1 ≤ g.1.d k := by omega
    refine .node pl (4 * W + 1) (4 * W + 1) hgb hpl (fun j hj => ?_)
      (fun j hj a gs hpost => ?_) ?_
    · obtain ⟨⟨hql, h3⟩, -⟩ := hsh j hj
      exact hSb _ (.quot hrg hpl hj) (hql.book.trans hgb) (smallerNow_of_third hg hi hql h3 hpos)
    · obtain ⟨hfl, h3⟩ := (hsh j hj).2 a gs hpost
      exact hSb _ (.fibre hrg hpl hj hpost) (hfl.1.book.trans hgb)
        (smallerNow_of_third hg hi hfl.1 h3 hpos)
    · calc 4 * W + 1 + (4 * W + 1) + 1 = (8 * W + 3) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · -- Steps G5–G7 and T0–T4: the continuing children halve the image of the group
    have hnz := hst.2.1
    have hw := wt_pos hg hnz
    have hX : 4 * W + 1 ≤ (8 * W + 3) * (wt g + lg R g) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨hsq, hsf⟩ := hd.shape g hg hrg hst pl hg5
    obtain ⟨hkq, hkf⟩ := hd.keep g hg hrg hst pl hg5
    refine .node pl ((8 * W + 3) * (wt g + lg R g)) (4 * W + 1) hgb hpl (fun j hj => ?_)
      (fun j hj a gs hpost => ?_) ?_
    · have hrq : Reach R A.loc A.fib (plQ g pl j) := .quot hrg hpl hj
      have hqb : (plQ g pl j).2 = g₀.2 := (hkq j hj).1.trans hgb
      by_cases hs' : SmallerNow (plQ g pl j)
      · exact segPrune_mono (hSb _ hrq hqb hs') hX
      · obtain ⟨hdle, hcar, hhalf⟩ := (hsq j hj).resolve_left hs'
        have hwq := wt_mono hdle
        have hlq := lg_lt_of_half hg.ok (reach_tinv h1 h4 h2s hd hrq).ok hcar hhalf
        refine segPrune_mono (ih _ (by omega) _ rfl hrq hqb hs') ?_
        exact Nat.mul_le_mul_left _ (by omega)
    · have hrf : Reach R A.loc A.fib (A.fib (g, j, (a, gs))) := .fibre hrg hpl hj hpost
      rw [hfib5] at hrf ⊢
      have hfb : (A.fib5 (g, j, (a, gs))).2 = g₀.2 := (hkf j hj a gs hpost).1.trans hgb
      rcases hsf j hj a gs hpost with hs' | hz'
      · exact hSb _ hrf hfb hs'
      · have hfi : Initialized (A.fib5 (g, j, (a, gs))) := by
          unfold Initialized; rw [hfb]; exact hb
        exact .leaf (loc_of_zero (reach_tinv h1 h4 h2s hd hrf) hfi hz') (by omega)
    · rw [Nat.mul_add_one]; omega

/-- **Parts (i) and (iii) of `tensor:recursive-call-bounds`** (proof of `tensor:recursive-call-bounds-proof`): below a call of a run whose reference dimensions are its current dimensions (the
start of a segment), a pruning of the segment has at most `1000 (log₂ L + 1)^6` calls. With
`ℓ = log₂ L`: `Σ_i a_i ≤ 2ℓ + 1` since `p^d ≤ L⁴`, and the original spaces have dimension sum
`S ≤ 2ℓ + 1` and `|H| ≤ p^{S²}` since `p^S ≤ budget ≤ L²`. -/
theorem segWork {g₀ : CallSt} (hr : Reach R A.loc A.fib g₀) (hi : Initialized g₀)
    (hst : ∀ i < 3, refDim g₀ i = g₀.1.d i) : SegWork R A 1000 6 g₀ := by
  have hg := reach_tinv h1 h4 h2s hd hr
  have hS := seg_C h1 h4 h2s hd hi _ g₀ rfl hr rfl (not_smallerNow_of_eq hst)
  refine segPrune_mono hS ?_
  set ℓ := Nat.log 2 R.L
  set W := refProd g₀
  have hp : (pOf g₀).Prime := hg.ok.1.1
  have hp2 : 2 ≤ pOf g₀ := hp.two_le
  have hL : R.L < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hbk := bookOK_of_init hg hi
  -- the reference dimensions
  have hsum : refDim g₀ 0 + refDim g₀ 1 + refDim g₀ 2 ≤ 2 * ℓ + 1 := by
    have e1 : 2 ^ (2 * (refDim g₀ 0 + refDim g₀ 1 + refDim g₀ 2)) ≤ pOf g₀ ^ origDim g₀ :=
      (Nat.pow_le_pow_left hp2 _).trans (Nat.pow_le_pow_right hp.pos hbk.ref_le)
    have e2 : pOf g₀ ^ origDim g₀ < 2 ^ (4 * (ℓ + 1)) := by
      calc pOf g₀ ^ origDim g₀ ≤ R.L * R.L * (R.L * R.L) := hbk.pd_le
        _ = R.L ^ 4 := by ring
        _ < (2 ^ (ℓ + 1)) ^ 4 := Nat.pow_lt_pow_left hL (by norm_num)
        _ = 2 ^ (4 * (ℓ + 1)) := by rw [← pow_mul, mul_comm]
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (e1.trans_lt e2)
    omega
  have hW : W ≤ (2 * ℓ + 1) ^ 3 := by
    have e0 : refDim g₀ 0 ≤ 2 * ℓ + 1 := by omega
    have e1 : refDim g₀ 1 ≤ 2 * ℓ + 1 := by omega
    have e2 : refDim g₀ 2 ≤ 2 * ℓ + 1 := by omega
    calc W ≤ (2 * ℓ + 1) * (2 * ℓ + 1) * (2 * ℓ + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul e0 e1) e2
      _ = (2 * ℓ + 1) ^ 3 := by ring
  have hwt : wt g₀ = W := by
    simp only [wt, W, refProd, hst 0 (by norm_num), hst 1 (by norm_num), hst 2 (by norm_num)]
  -- the image of the group on the original spaces
  have hlg : lg R g₀ ≤ (2 * ℓ + 2) * (2 * ℓ + 1) := by
    set S := g₀.1.d (origIdx g₀ 0) + g₀.1.d (origIdx g₀ 1) + g₀.1.d (origIdx g₀ 2)
    have hlen : g₀.1.dims.length = 3 ∨ g₀.1.dims.length = 6 := by
      rcases hg.mods with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
    have hbud : g₀.1.budget ≤ R.L * R.L := by
      rcases hg.mods with ⟨-, h⟩ | ⟨-, h⟩
      · exact h.trans (Nat.le_mul_self _)
      · exact h
    have hpS : pOf g₀ ^ S ≤ R.L * R.L := by
      obtain ⟨-, hfield, hv⟩ := hg.ok.1
      have hdeg : g₀.1.field.deg = 1 := by rw [hfield]; rfl
      have hb := hv.budget
      rw [hdeg, one_mul] at hb
      exact (Nat.pow_le_pow_right hp.pos (sum_origIdx_le g₀ hlen)).trans (hb.trans hbud)
    have hLL : R.L * R.L < 2 ^ (2 * ℓ + 2) := by
      calc R.L * R.L < 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1) := Nat.mul_lt_mul'' hL hL
        _ = 2 ^ (2 * ℓ + 2) := by rw [← pow_add]; ring_nf
    have hSle : S ≤ 2 * ℓ + 1 := by
      have := (Nat.pow_lt_pow_iff_right (by norm_num)).1
        (((Nat.pow_le_pow_left hp2 S).trans hpS).trans_lt hLL)
      omega
    have hcard : origCard R g₀ ≤ 2 ^ ((2 * ℓ + 2) * S) := by
      calc origCard R g₀ ≤ (pOf g₀ ^ S) ^ S := origCard_le hp
        _ ≤ (2 ^ (2 * ℓ + 2)) ^ S := Nat.pow_le_pow_left (hpS.trans hLL.le) S
        _ = 2 ^ ((2 * ℓ + 2) * S) := by rw [← pow_mul]
    calc lg R g₀ ≤ Nat.log 2 (2 ^ ((2 * ℓ + 2) * S)) := Nat.log_mono_right hcard
      _ = (2 * ℓ + 2) * S := Nat.log_pow (by norm_num) _
      _ ≤ (2 * ℓ + 2) * (2 * ℓ + 1) := Nat.mul_le_mul_left _ hSle
  -- the arithmetic
  rw [hwt]
  set x := ℓ + 1 with hx
  have hx1 : 1 ≤ x := by omega
  have hx3 : x ^ 2 ≤ x ^ 3 := Nat.pow_le_pow_right hx1 (by norm_num)
  have h13 : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ hx1
  have hW' : W ≤ 8 * x ^ 3 := by
    calc W ≤ (2 * ℓ + 1) ^ 3 := hW
      _ ≤ (2 * x) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * x ^ 3 := by ring
  have hlg' : lg R g₀ ≤ 4 * x ^ 2 := by
    calc lg R g₀ ≤ (2 * ℓ + 2) * (2 * ℓ + 1) := hlg
      _ ≤ (2 * x) * (2 * x) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * x ^ 2 := by ring
  calc (8 * W + 3) * (W + lg R g₀ + 1) ≤ (67 * x ^ 3) * (13 * x ^ 3) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = 871 * x ^ 6 := by ring
    _ ≤ 1000 * x ^ 6 := Nat.mul_le_mul_right _ (by norm_num)

end Run

end GroupIso.ThreeTensor.W3Deep
