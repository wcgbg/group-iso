import GroupIso.Cited.Algorithmic.BCQ12
import GroupIso.GroupIsoSec.Transport
import GroupIso.GroupIsoSec.Layer.Lift

/-!
# `group:main`: the isomorphism coset in polynomial time

`group:main` (statement) and `group:main` (proof).

The proof follows the characteristic-extension strategy of Cannon and Holt, down to the solvable
radical:

* Descent: while the solvable radical is nontrivial, pass to `G / E(G)`. Each step at least halves
  the order, so at most `log₂ |G|` steps occur.
* Terminal case: groups with trivial solvable radical are handled by Babai–Codenotti–Qiao
  (`Cited.bcq12_isoCoset`). Such a group is one with no nontrivial abelian normal subgroup.
* Lifting: the isomorphism coset of the quotients is lifted back up, one layer at a time.

`group_main_layer` packages the three operations of one layer (`group:main`), defined in
`GroupIsoSec/Layer/`:

* the radical test `Layer.hasRad` and the descent `Layer.desc` to `G / E(G)` (`group:characteristic-selection`), computed from the table and proved correct against `GroupIsoSec.srad` and
  `GroupIsoSec.eachar`;
* the lifting step `Layer.lift`: `Layer.lift0_exists`, followed by succinct generators
  (`Layer.shrinkCos`). `Layer.lift0_exists` is proved from three sub-steps: one
  isomorphism (`Layer.liftIso_exists`: `group:module-transport` with `Γ = Aut(Q)`,
  `group:h2-transport` on the coset of compatible pairs, [GQ17, Lemma 2.3] in the coordinates of
  `group:extension`, and `group:lift-equation`), lifts of generators of the group of pairs
  (`Layer.liftImage_exists`), and the shears by `Z^1(Q, A)` (`Layer.liftKer_exists`, `group:main`). The coordinates on `E(G)` are computed and proved correct (`Layer.coords_spec`);
  the shears are the concrete polynomial-time algorithm `Layer.shearGens`, with correctness
  `Layer.shearGens_spec`. The first two sub-steps consume `GroupIsoSec.group_module_transport` and
  `GroupIsoSec.group_h2_transport`.

`group_main` is proved here from `group_main_layer` and `Cited.bcq12_isoCoset`: the two iterations
are polynomial-time, and their result is the complete isomorphism coset.
-/

namespace GroupIso

open Turing.MultiTapeTM CayleyTable

/-- The group of a valid table has no nontrivial abelian normal subgroup; for finite groups this
is a trivial solvable radical. -/
def NoAbelianNormal {T : CayleyTable} (hT : IsGroupTable T) : Prop :=
  letI := hT.group
  ∀ N : Subgroup (TableGroup T), N.Normal → IsMulCommutative N → N = ⊥

/-- The operations of one layer of the recursion. -/
structure LayerOps where
  /-- Whether the solvable radical is nontrivial. -/
  hasRad : CayleyTable → Bool
  /-- The table of `G / E(G)`. -/
  desc : CayleyTable → CayleyTable
  /-- Lift the coset `Iso(G/E(G), H/E(H))` to `Iso(G, H)`. -/
  lift : (CayleyTable × CayleyTable) × IsoCosetOut → IsoCosetOut

/-- The specification of the layer operations. -/
structure LayerOps.Spec (L : LayerOps) : Prop where
  hasRad_poly : ComputableInPolyTime L.hasRad encTable encBool
  desc_poly : ComputableInPolyTime L.desc encTable encTable
  lift_poly : ComputableInPolyTime L.lift (encPair encTablePair encIsoCosetOut) encIsoCosetOut
  /-- The quotient table is never longer to encode. -/
  desc_size : ∀ T, (encTable (L.desc T)).length ≤ (encTable T).length
  /-- Lifted cosets are succinct: polynomial in the size of the tables. -/
  lift_size : ∃ c d, ∀ x, (encIsoCosetOut (L.lift x)).length ≤ c * ((encTablePair x.1).length + 1) ^ d
  hasRad_iff : ∀ T (hT : IsGroupTable T), L.hasRad T = false ↔ NoAbelianNormal hT
  hasRad_iso : ∀ T S (hT : IsGroupTable T) (hS : IsGroupTable S), Nonempty (TableIso hT hS) →
    L.hasRad T = L.hasRad S
  /-- `G / E(G)` is a group of at most half the order. -/
  desc_valid : ∀ T, IsGroupTable T → L.hasRad T = true →
    IsGroupTable (L.desc T) ∧ 2 * (L.desc T).length ≤ T.length
  /-- `E` is preserved by isomorphisms. -/
  desc_iso : ∀ T S (hT : IsGroupTable T) (hS : IsGroupTable S) (hT' : IsGroupTable (L.desc T))
    (hS' : IsGroupTable (L.desc S)), L.hasRad T = true → L.hasRad S = true →
    Nonempty (TableIso hT hS) → Nonempty (TableIso hT' hS')
  /-- Lifting a complete coset gives a complete coset. -/
  lift_spec : ∀ T S (hT : IsGroupTable T) (hS : IsGroupTable S) (hT' : IsGroupTable (L.desc T))
    (hS' : IsGroupTable (L.desc S)), L.hasRad T = true → L.hasRad S = true →
    ∀ cos, IsoCosetSpec hT' hS' cos → IsoCosetSpec hT hS (L.lift ((T, S), cos))

/-- **One layer of `group:main`**: the radical test, the selection of `E(G)`,
the quotient table, and the lifting step through `group:module-transport`, `group:h2-transport`,
[GQ17, Lemma 2.3] and `group:lift-equation`.

Proved from `Layer.lift_exists`; the radical test and the descent are fully proved. -/
theorem group_main_layer : ∃ L : LayerOps, L.Spec := by
  obtain ⟨lift, hpoly, hsize, hspec⟩ := Layer.lift_exists
  exact ⟨⟨Layer.hasRad, Layer.desc, lift⟩,
    { hasRad_poly := Layer.hasRad_polyTime
      desc_poly := Layer.desc_polyTime
      lift_poly := hpoly
      desc_size := Layer.desc_size
      lift_size := hsize
      hasRad_iff := fun _ hT => Layer.hasRad_iff hT
      hasRad_iso := fun _ _ hT hS h => Layer.hasRad_iso hT hS h
      desc_valid := fun _ hT hr => Layer.desc_valid hT hr
      desc_iso := fun _ _ hT hS hT' hS' hrT hrS h => Layer.desc_iso hT hS hT' hS' hrT hrS h
      lift_spec := hspec }⟩

namespace LayerOps

variable (L : LayerOps)

/-- One descent step on `(table, depth)`. -/
def descStep (st : CayleyTable × ℕ) : CayleyTable × ℕ :=
  if L.hasRad st.1 then (L.desc st.1, st.2 + 1) else st

/-- The bottom of the descent and its depth, after `|T|` steps (enough, as orders halve). -/
def bottom (T : CayleyTable) : CayleyTable × ℕ := L.descStep^[T.length] (T, 0)

/-- The `k`-th quotient table. -/
def descIter (x : ℕ × CayleyTable) : CayleyTable := L.desc^[x.1] x.2

/-- One lifting step, from depth `k` to depth `k - 1`. -/
def liftStep (par : CayleyTable × CayleyTable) (st : ℕ × IsoCosetOut) : ℕ × IsoCosetOut :=
  (st.1 - 1, L.lift ((L.descIter (st.1 - 1, par.1), L.descIter (st.1 - 1, par.2)), st.2))

/-- The initial lifting state: the depth and the terminal coset. -/
def liftInit (bcq : CayleyTable × CayleyTable → IsoCosetOut) (p : CayleyTable × CayleyTable) :
    ℕ × IsoCosetOut :=
  ((L.bottom p.1).2, bcq ((L.bottom p.1).1, (L.bottom p.2).1))

/-- The lifted coset. -/
def liftAll (bcq : CayleyTable × CayleyTable → IsoCosetOut) (p : CayleyTable × CayleyTable) :
    ℕ × IsoCosetOut :=
  (L.liftStep p)^[(L.bottom p.1).2] (L.liftInit bcq p)

/-- The algorithm of `group:main`. -/
def mainAlg (bcq : CayleyTable × CayleyTable → IsoCosetOut) (p : CayleyTable × CayleyTable) :
    IsoCosetOut :=
  if isGroupTableB p.1 && isGroupTableB p.2 && decide ((L.bottom p.1).2 = (L.bottom p.2).2)
  then (L.liftAll bcq p).2 else none

/-! ### Polynomial time -/

section PolyTime

variable {L}
variable (hL : L.Spec)
include hL

omit hL in
theorem length_le_encTable' (T : CayleyTable) : T.length ≤ (encTable T).length := by
  rw [length_encList]
  induction T with
  | nil => simp
  | cons a T ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem descStep_polyTime : ComputableInPolyTime L.descStep
    (encPair encTable encUnary) (encPair encTable encUnary) := by
  have := hL.hasRad_poly
  have := hL.desc_poly
  polytime [descStep]

theorem descIter_size (n : ℕ) (T : CayleyTable) :
    (encTable (L.desc^[n] T)).length ≤ (encTable T).length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (hL.desc_size _).trans ih

theorem descIter_polyTime : ComputableInPolyTime L.descIter
    (encPair encUnary encTable) encTable := by
  have hcount : ComputableInPolyTime (fun x : ℕ × CayleyTable => x.1)
      (encPair encUnary encTable) encUnary := ComputableInPolyTime.fst encUnary encTable
  have hinit : ComputableInPolyTime (fun x : ℕ × CayleyTable => x.2)
      (encPair encUnary encTable) encTable := ComputableInPolyTime.snd encUnary encTable
  exact ComputableInPolyTime.iterate (bound := fun x => (encTable x.2).length) hcount hinit
    hL.desc_poly
    (PolyBounded.of_forall_le 1 1 fun x => by simp only [length_encPair, pow_one]; omega)
    (fun x i _ => descIter_size hL i x.2)

theorem descStep_iter_bound (T : CayleyTable) (i : ℕ) :
    (encTable (L.descStep^[i] (T, 0)).1).length ≤ (encTable T).length ∧
      (L.descStep^[i] (T, 0)).2 ≤ i := by
  have key : ∀ st : CayleyTable × ℕ, (encTable (L.descStep st).1).length ≤
      (encTable st.1).length ∧ (L.descStep st).2 ≤ st.2 + 1 := fun st => by
    unfold descStep
    split
    · exact ⟨hL.desc_size _, le_rfl⟩
    · exact ⟨le_rfl, Nat.le_succ _⟩
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := key (L.descStep^[i] (T, 0))
    exact ⟨this.1.trans ih.1, by omega⟩

theorem bottom_polyTime : ComputableInPolyTime L.bottom encTable (encPair encTable encUnary) := by
  have hcount : ComputableInPolyTime (fun T : CayleyTable => T.length) encTable encUnary := by
    polytime
  have hinit : ComputableInPolyTime (fun T : CayleyTable => (T, 0)) encTable
      (encPair encTable encUnary) := by polytime
  exact ComputableInPolyTime.iterate (bound := fun T => 3 * (encTable T).length + 1) hcount hinit
    (descStep_polyTime hL)
    (PolyBounded.of_forall_le 3 1 fun T => by simp only [pow_one]; omega)
    (fun T i hi => by
      have h := descStep_iter_bound hL T i
      have := length_le_encTable' T
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega)

theorem bottom_size (T : CayleyTable) :
    (encTable (L.bottom T).1).length ≤ (encTable T).length ∧ (L.bottom T).2 ≤ T.length :=
  descStep_iter_bound hL T T.length

theorem liftStep_polyTime : ComputableInPolyTime
    (fun x : (CayleyTable × CayleyTable) × (ℕ × IsoCosetOut) => L.liftStep x.1 x.2)
    (encPair encTablePair (encPair encUnary encIsoCosetOut))
    (encPair encUnary encIsoCosetOut) := by
  have := descIter_polyTime hL
  have := hL.lift_poly
  polytime [liftStep]

theorem encTablePair_descIter (k : ℕ) (p : CayleyTable × CayleyTable) :
    (encTablePair (L.descIter (k, p.1), L.descIter (k, p.2))).length ≤
      (encTablePair p).length := by
  have h1 := descIter_size hL k p.1
  have h2 := descIter_size hL k p.2
  simp only [length_encPair, descIter] at h1 h2 ⊢
  omega

theorem liftAll_polyTime {bcq : CayleyTable × CayleyTable → IsoCosetOut}
    (hbcq : ComputableInPolyTime bcq encTablePair encIsoCosetOut) :
    ComputableInPolyTime (L.liftAll bcq) encTablePair (encPair encUnary encIsoCosetOut) := by
  obtain ⟨cB, dB, hB⟩ := hbcq.polyBounded_length.exists_le
  obtain ⟨cL, dL, hLs⟩ := hL.lift_size
  have hbot := bottom_polyTime hL
  have hcount : ComputableInPolyTime (fun p : CayleyTable × CayleyTable => (L.bottom p.1).2)
      encTablePair encUnary := by polytime
  have hinit : ComputableInPolyTime (L.liftInit bcq) encTablePair
      (encPair encUnary encIsoCosetOut) := by polytime [liftInit]
  have hpar : ComputableInPolyTime (fun p : CayleyTable × CayleyTable => p) encTablePair
      encTablePair := by polytime
  let P : ℕ → ℕ := fun n => 2 * n + 1 + cB * (n + 1) ^ dB + cL * (n + 1) ^ dL
  have hP : Cslib.PolynomiallyBounded P := by dsimp [P]; fun_prop
  have mono : ∀ (c d a b : ℕ), a ≤ b → c * (a + 1) ^ d ≤ c * (b + 1) ^ d := fun c d a b h =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  refine ComputableInPolyTime.iterateWith (bound := fun p => P (encTablePair p).length) hpar hcount
    hinit (liftStep_polyTime hL) (PolyBounded.of_polynomiallyBounded _ hP) ?_
  intro p i hi
  have hb1 := bottom_size hL p.1
  have hb2 := bottom_size hL p.2
  have hlen := length_le_encTable' p.1
  have hpair : (encTablePair ((L.bottom p.1).1, (L.bottom p.2).1)).length ≤
      (encTablePair p).length := by
    simp only [length_encPair] at hb1 hb2 ⊢; omega
  have hp1 : (encTable p.1).length ≤ (encTablePair p).length := by
    simp only [length_encPair]; omega
  -- The invariant along the iteration.
  have inv : ∀ t, ((L.liftStep p)^[t] (L.liftInit bcq p)).1 ≤ (L.bottom p.1).2 ∧
      (encIsoCosetOut ((L.liftStep p)^[t] (L.liftInit bcq p)).2).length ≤
        cB * ((encTablePair p).length + 1) ^ dB + cL * ((encTablePair p).length + 1) ^ dL := by
    intro t
    induction t with
    | zero =>
      refine ⟨le_rfl, ?_⟩
      have := (hB _).trans (mono cB dB _ _ hpair)
      simp only [Function.iterate_zero, id, liftInit]
      omega
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      set st := (L.liftStep p)^[t] (L.liftInit bcq p)
      have := (hLs ((L.descIter (st.1 - 1, p.1), L.descIter (st.1 - 1, p.2)), st.2)).trans
        (mono cL dL _ _ (encTablePair_descIter hL (st.1 - 1) p))
      refine ⟨by simp only [liftStep]; omega, ?_⟩
      simp only [liftStep]
      omega
  obtain ⟨h1, h2⟩ := inv i
  rw [length_encPair, encUnary_apply, List.length_replicate]
  show _ ≤ 2 * (encTablePair p).length + 1 + cB * ((encTablePair p).length + 1) ^ dB +
    cL * ((encTablePair p).length + 1) ^ dL
  omega

theorem mainAlg_polyTime {bcq : CayleyTable × CayleyTable → IsoCosetOut}
    (hbcq : ComputableInPolyTime bcq encTablePair encIsoCosetOut) :
    ComputableInPolyTime (L.mainAlg bcq) encTablePair encIsoCosetOut := by
  have := isGroupTableB_polyTime
  have := bottom_polyTime hL
  have := liftAll_polyTime hL hbcq
  polytime [mainAlg]

end PolyTime

/-! ### Correctness -/

section Correctness

variable {L}
variable (hL : L.Spec)
include hL

omit hL in
theorem _root_.GroupIso.CayleyTable.IsoCosetSpec.congr {T T' S S' : CayleyTable}
    (hT : IsGroupTable T) (hS : IsGroupTable S) (hT' : IsGroupTable T') (hS' : IsGroupTable S')
    (eT : T = T') (eS : S = S') {out : IsoCosetOut} :
    IsoCosetSpec hT hS out ↔ IsoCosetSpec hT' hS' out := by
  subst eT; subst eS; rfl

omit hL in
theorem length_pos_of_isGroupTable {T : CayleyTable} (hT : IsGroupTable T) : 0 < T.length := by
  obtain ⟨e, he, -⟩ := hT.identity_inverse
  omega

/-- The descent reaches depth `k` through valid tables with nontrivial radicals. -/
structure Descent (T : CayleyTable) (k : ℕ) : Prop where
  valid : ∀ i ≤ k, IsGroupTable (L.desc^[i] T)
  rad : ∀ i < k, L.hasRad (L.desc^[i] T) = true
  halve : 2 ^ k * (L.desc^[k] T).length ≤ T.length

theorem descStep_iter_spec {T : CayleyTable} (hT : IsGroupTable T) (n : ℕ) :
    (L.descStep^[n] (T, 0)).1 = L.desc^[(L.descStep^[n] (T, 0)).2] T ∧
      Descent (L := L) T (L.descStep^[n] (T, 0)).2 ∧
      ((L.descStep^[n] (T, 0)).2 < n →
        L.hasRad (L.desc^[(L.descStep^[n] (T, 0)).2] T) = false) := by
  induction n with
  | zero =>
    refine ⟨rfl, ⟨fun i hi => ?_, fun i hi => ?_, by simp⟩, by simp⟩
    · simp only [Function.iterate_zero, id] at hi
      rw [show i = 0 by omega]; exact hT
    · simp only [Function.iterate_zero, id] at hi; omega
  | succ n ih =>
    obtain ⟨heq, hd, hlt⟩ := ih
    rw [Function.iterate_succ_apply']
    generalize hst : L.descStep^[n] (T, 0) = st at heq hd hlt
    obtain ⟨cur, k⟩ := st
    simp only at heq hd hlt
    subst heq
    by_cases hr : L.hasRad (L.desc^[k] T) = true
    · have hk : ¬ k < n := fun h => by simp [hlt h] at hr
      have hv := hL.desc_valid _ (hd.valid k le_rfl) hr
      rw [show L.descStep (L.desc^[k] T, k) = (L.desc^[k + 1] T, k + 1) by
        simp [descStep, hr, Function.iterate_succ_apply']]
      refine ⟨rfl, ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩, fun h => by omega⟩
      · rcases Nat.lt_or_ge i (k + 1) with h | h
        · exact hd.valid i (by omega)
        · rw [show i = k + 1 by omega, Function.iterate_succ_apply']; exact hv.1
      · rcases Nat.lt_or_ge i k with h | h
        · exact hd.rad i h
        · rw [show i = k by omega]; exact hr
      · rw [Function.iterate_succ_apply', pow_succ]
        calc 2 ^ k * 2 * (L.desc (L.desc^[k] T)).length
            = 2 ^ k * (2 * (L.desc (L.desc^[k] T)).length) := by ring
          _ ≤ 2 ^ k * (L.desc^[k] T).length := Nat.mul_le_mul_left _ hv.2
          _ ≤ T.length := hd.halve
    · simp only [Bool.not_eq_true] at hr
      rw [show L.descStep (L.desc^[k] T, k) = (L.desc^[k] T, k) by simp [descStep, hr]]
      exact ⟨rfl, hd, fun _ => hr⟩

theorem bottom_spec {T : CayleyTable} (hT : IsGroupTable T) :
    (L.bottom T).1 = L.desc^[(L.bottom T).2] T ∧ Descent (L := L) T (L.bottom T).2 ∧
      L.hasRad (L.desc^[(L.bottom T).2] T) = false := by
  obtain ⟨heq, hd, hlt⟩ := descStep_iter_spec hL hT T.length
  refine ⟨heq, hd, hlt ?_⟩
  have h1 := length_pos_of_isGroupTable (hd.valid _ le_rfl)
  have h2 := hd.halve
  have h3 : (L.descStep^[T.length] (T, 0)).2 < 2 ^ (L.descStep^[T.length] (T, 0)).2 :=
    Nat.lt_two_pow_self
  have : 2 ^ (L.descStep^[T.length] (T, 0)).2 ≤ T.length :=
    le_trans (Nat.le_mul_of_pos_right _ h1) h2
  exact lt_of_lt_of_le h3 this

/-- Isomorphic groups stay isomorphic along the descent. -/
theorem descent_iso {T S : CayleyTable} {kT kS : ℕ} (hdT : Descent (L := L) T kT)
    (hdS : Descent (L := L) S kS) (hT : IsGroupTable T) (hS : IsGroupTable S)
    (hiso : Nonempty (TableIso hT hS)) :
    ∀ i (hiT : i ≤ kT) (hiS : i ≤ kS), Nonempty (TableIso (hdT.valid i hiT) (hdS.valid i hiS)) := by
  intro i
  induction i with
  | zero => intro _ _; exact hiso
  | succ i ih =>
    intro hiT hiS
    have := ih (by omega) (by omega)
    have h := hL.desc_iso _ _ (hdT.valid i (by omega)) (hdS.valid i (by omega))
      (by rw [← Function.iterate_succ_apply' L.desc]; exact hdT.valid (i + 1) hiT)
      (by rw [← Function.iterate_succ_apply' L.desc]; exact hdS.valid (i + 1) hiS)
      (hdT.rad i (by omega)) (hdS.rad i (by omega)) this
    obtain ⟨φ⟩ := h
    have eT : L.desc (L.desc^[i] T) = L.desc^[i + 1] T := (Function.iterate_succ_apply' _ _ _).symm
    have eS : L.desc (L.desc^[i] S) = L.desc^[i + 1] S := (Function.iterate_succ_apply' _ _ _).symm
    revert φ
    generalize_proofs a b c d
    revert a b c d
    rw [eT, eS]
    intro a b c d φ
    exact ⟨φ⟩

/-- Isomorphic groups have the same descent depth. -/
theorem bottom_depth_eq {T S : CayleyTable} (hT : IsGroupTable T) (hS : IsGroupTable S)
    (hiso : Nonempty (TableIso hT hS)) : (L.bottom T).2 = (L.bottom S).2 := by
  obtain ⟨-, hdT, hfT⟩ := bottom_spec hL hT
  obtain ⟨-, hdS, hfS⟩ := bottom_spec hL hS
  have key : ∀ i (hiT : i ≤ (L.bottom T).2) (hiS : i ≤ (L.bottom S).2),
      L.hasRad (L.desc^[i] T) = L.hasRad (L.desc^[i] S) := fun i hiT hiS =>
    hL.hasRad_iso _ _ _ _ (descent_iso hL hdT hdS hT hS hiso i hiT hiS)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := key _ le_rfl h.le
    rw [hfT, hdS.rad _ h] at this
    simp at this
  · have := key _ h.le le_rfl
    rw [hfS, hdT.rad _ h] at this
    simp at this

variable {bcq : CayleyTable × CayleyTable → IsoCosetOut}
  (hbcq : ∀ (T S : CayleyTable) (hT : IsGroupTable T) (hS : IsGroupTable S),
    NoAbelianNormal hT → NoAbelianNormal hS → IsoCosetSpec hT hS (bcq (T, S)))
include hbcq

/-- The lifting invariant: after `t` steps, the state is the coset at depth `k - t`. -/
theorem liftAll_invariant {T S : CayleyTable} (hT : IsGroupTable T) (hS : IsGroupTable S)
    (hk : (L.bottom T).2 = (L.bottom S).2) (hdT : Descent (L := L) T (L.bottom T).2)
    (hdS : Descent (L := L) S (L.bottom T).2) :
    ∀ t, t ≤ (L.bottom T).2 →
      ((L.liftStep (T, S))^[t] (L.liftInit bcq (T, S))).1 = (L.bottom T).2 - t ∧
      IsoCosetSpec (hdT.valid ((L.bottom T).2 - t) (Nat.sub_le _ _))
        (hdS.valid ((L.bottom T).2 - t) (Nat.sub_le _ _))
        ((L.liftStep (T, S))^[t] (L.liftInit bcq (T, S))).2 := by
  obtain ⟨eT, -, hfT⟩ := bottom_spec hL hT
  obtain ⟨eS, -, hfS⟩ := bottom_spec hL hS
  rw [← hk] at eS hfS
  set k := (L.bottom T).2 with hkdef
  intro t
  induction t with
  | zero =>
    intro _
    have vT : IsGroupTable (L.bottom T).1 := eT ▸ hdT.valid k le_rfl
    have vS : IsGroupTable (L.bottom S).1 := eS ▸ hdS.valid k le_rfl
    have nT : NoAbelianNormal vT := (hL.hasRad_iff _ vT).1 (by rw [eT]; exact hfT)
    have nS : NoAbelianNormal vS := (hL.hasRad_iff _ vS).1 (by rw [eS]; exact hfS)
    refine ⟨by simp [liftInit], ?_⟩
    simp only [Function.iterate_zero, id, liftInit]
    exact (IsoCosetSpec.congr vT vS _ _ (by rw [eT, ← hkdef, Nat.sub_zero])
      (by rw [eS, ← hkdef, Nat.sub_zero])).1 (hbcq _ _ vT vS nT nS)
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    generalize hst : (L.liftStep (T, S))^[t] (L.liftInit bcq (T, S)) = st at h1 h2
    obtain ⟨n, cos⟩ := st
    simp only at h1 h2
    subst h1
    have hrT := hdT.rad (k - t - 1) (by omega)
    have hrS := hdS.rad (k - t - 1) (by omega)
    have e1 : L.desc (L.desc^[k - t - 1] T) = L.desc^[k - t] T := by
      rw [← Function.iterate_succ_apply' L.desc]; congr 1; omega
    have e2 : L.desc (L.desc^[k - t - 1] S) = L.desc^[k - t] S := by
      rw [← Function.iterate_succ_apply' L.desc]; congr 1; omega
    have vT' : IsGroupTable (L.desc (L.desc^[k - t - 1] T)) := e1 ▸ hdT.valid (k - t) (by omega)
    have vS' : IsGroupTable (L.desc (L.desc^[k - t - 1] S)) := e2 ▸ hdS.valid (k - t) (by omega)
    have hcos := (IsoCosetSpec.congr _ _ vT' vS' e1.symm e2.symm).1 h2
    have := hL.lift_spec _ _ (hdT.valid (k - t - 1) (by omega)) (hdS.valid (k - t - 1) (by omega))
      vT' vS' hrT hrS cos hcos
    refine ⟨by simp only [liftStep]; omega, ?_⟩
    simp only [liftStep, descIter]
    exact (IsoCosetSpec.congr _ _ _ _ (by congr 1) (by congr 1)).1 this

/-- **Correctness of the algorithm of `group:main`.** -/
theorem mainAlg_spec (T S : CayleyTable) (hT : IsGroupTable T) (hS : IsGroupTable S) :
    IsoCosetSpec hT hS (L.mainAlg bcq (T, S)) := by
  have bT := (isGroupTableB_iff T).2 hT
  have bS := (isGroupTableB_iff S).2 hS
  by_cases hk : (L.bottom T).2 = (L.bottom S).2
  · simp only [mainAlg, bT, bS, hk, decide_true, Bool.and_self, ite_true]
    obtain ⟨-, hdT, -⟩ := bottom_spec hL hT
    obtain ⟨-, hdS, -⟩ := bottom_spec hL hS
    rw [← hk] at hdS
    have := (liftAll_invariant hL hbcq hT hS hk hdT hdS _ le_rfl).2
    exact (IsoCosetSpec.congr _ _ hT hS (by simp) (by simp)).1 this
  · simp only [mainAlg, bT, bS, hk, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
    exact ⟨fun φ => hk (bottom_depth_eq hL hT hS ⟨φ⟩)⟩

end Correctness

end LayerOps

/-- **`group:main`**. For finite groups given by Cayley tables, the coset
`Iso(G, H)` can be computed in time polynomial in the group order.

Proved from one layer of the recursion (`group_main_layer`) and the terminal case
`Cited.bcq12_isoCoset`. -/
theorem group_main : ∃ alg : CayleyTable × CayleyTable → IsoCosetOut,
    ComputableInPolyTime alg encTablePair encIsoCosetOut ∧
      ∀ (T S : CayleyTable) (hT : IsGroupTable T) (hS : IsGroupTable S),
        IsoCosetSpec hT hS (alg (T, S)) := by
  obtain ⟨L, hL⟩ := group_main_layer
  obtain ⟨bcq, hpoly, hspec⟩ := Cited.bcq12_isoCoset
  exact ⟨L.mainAlg bcq, LayerOps.mainAlg_polyTime hL hpoly,
    LayerOps.mainAlg_spec hL (fun T S hT hS nT nS => hspec T S hT hS nT nS)⟩

end GroupIso
