import GroupIso.MTC.Leaves.CornerAlg
import GroupIso.MTC.Leaves.CornerMath

/-!
# `struct:corner-isomorphism`: correctness of the algorithm

`prelim:algebra-structures`. `cornerAlg_spec`: on a valid instance, `cornerAlg` (`CornerAlg.lean`)
returns a pair `(u, v)` with `u ∈ e E e'`, `v ∈ e' E e`, `u v = e`, `v u = e'`, or `none` when
there is no such pair.

* A returned pair is correct by construction: `u = e u₀ (1 - e)` and `v` solves the linear
  equations `(1 - e) v e = v`, `u v = e`, `v u = 1 - e` in `E`.
* When a pair exists, the images of `e` and `1 - e` have equal ranks in every factor
  (`rank_eq_of_pair`, `struct:corner-isomorphism`), so the matrices `U_j` built from bases of the two images
  complete to pairs (`exists_pair_of_basis`, `struct:corner-isomorphism`); the lift `u₀` of `U` then has a
  partner `v` (`exists_pair_of_lift`, `struct:corner-isomorphism`), and the equations for `v` are
  solvable.
-/

namespace GroupIso.MTC.Leaves

open Matrix GroupIso.FqLA

/-! ### Generic facts -/

theorem natCast_pred_eq_neg_one {p : ℕ} [Fact p.Prime] : ((p - 1 : ℕ) : ZMod p) = -1 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [Nat.cast_sub hp, Nat.cast_one, ZMod.natCast_self, zero_sub]

theorem sum_fin_eq_sum_range {M : Type*} [AddCommMonoid M] {n N : ℕ} (h : n = N) (f : ℕ → M) :
    ∑ i : Fin n, f i = ∑ i : Fin N, f i := by
  subst h; rfl

section Fp

variable {p : ℕ} [Fact p.Prime]

local notation "M[" m "] " A => decMat (decFp p) m m A

/-- `oneSub` computes `1 - A`. -/
theorem decMat_oneSub (m : ℕ) (A : FMat) : (M[m] oneSub p m A) = 1 - M[m] A := by
  rw [oneSub, decMat_lcMat_fp le_rfl]
  show ∑ i : Fin 2, (((([1, p - 1] : List ℕ).getD i 0 : ℕ) : ZMod p) •
      decMat (decFp p) m m (([idF m, A] : List FMat).getD i [])) = _
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, List.getD_cons_zero,
    List.getD_cons_succ, Nat.cast_one, one_smul, natCast_pred_eq_neg_one, neg_one_smul,
    decMat_idF_fp]
  abel

/-- A linear combination with the coefficients of a well-formed vector. -/
theorem decMat_lcMat_coeffs {m L : ℕ} (g : FVec) (hg : g.length = L) (Bs : List FMat) :
    (M[m] lcMat p 1 m m (coeffs g) Bs) =
      ∑ b : Fin L, decVec (decFp p) L g b • (M[m] (Bs.getD b [])) := by
  rw [decMat_lcMat_fp le_rfl]
  have hl : (coeffs g).length = L := by simp [coeffs, hg]
  rw [sum_fin_eq_sum_range hl (fun i => (((coeffs g).getD i 0 : ℕ) : ZMod p) •
    (M[m] (Bs.getD i [])))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeffs, getD_map_eq g _ [] 0 rfl]
  rfl

/-- The equations `spanEqs m Cs X` say `Σ_b y_b Cs[b] = X`. -/
theorem spanEqs_iff (m : ℕ) {L : ℕ} (Cs : List FMat) (X : FMat) (y : Fin L → ZMod p) :
    (∀ eq ∈ spanEqs m Cs X, ∑ b : Fin L, decFp p (eq.1.getD b []) * y b = decFp p eq.2) ↔
      ∑ b : Fin L, y b • (M[m] (Cs.getD b [])) = M[m] X := by
  have key : ∀ r c : ℕ, ∑ b : Fin L, decFp p
      ((Cs.map fun C => (C.getD r []).getD c []).getD b []) * y b =
      ∑ b : Fin L, y b * decFp p (((Cs.getD b []).getD r []).getD c []) := fun r c =>
    Finset.sum_congr rfl fun b _ => by rw [getD_map_eq Cs _ [] [] rfl, mul_comm]
  constructor
  · intro h
    ext r c
    have := h _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 r.isLt,
      List.mem_map.2 ⟨c, List.mem_range.2 c.isLt, rfl⟩⟩)
    dsimp only at this
    rw [key] at this
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact this
  · intro h eq heq
    obtain ⟨r, hr, heq⟩ := List.mem_flatMap.1 heq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 heq
    have := congrFun (congrFun h ⟨r, List.mem_range.1 hr⟩) ⟨c, List.mem_range.1 hc⟩
    rw [Matrix.sum_apply] at this
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    dsimp only
    rw [key]
    exact this

end Fp

/-! ### One matrix factor -/

section Factor

variable {p : ℕ} {poly : List ℕ} (hG : (FieldPres.mk p poly).Valid)

local notation "G" => FieldPres.mk p poly

include hG in
/-- `oneSubK` computes `1 - A`, for entries with at most `f` coefficients. -/
theorem decMat_oneSubK (a : ℕ) (A : FMat) (hA : ∀ row ∈ A, ∀ e ∈ row, e.length ≤ (G).deg) :
    decMat (G).dec a a (oneSubK p poly a A) = 1 - decMat (G).dec a a A := by
  have := Fact.mk hG.prime
  have hd : 1 ≤ (G).deg := hG.deg_pos
  rw [oneSubK]
  show decMat (G).dec a a (lcMat (G).p (G).deg a a [1, p - 1] [idF a, A]) = _
  rw [decMat_lcMat hG]
  · show ∑ i : Fin 2, (((([1, p - 1] : List ℕ).getD i 0 : ℕ) : ZMod (G).p) •
        decMat (G).dec a a (([idF a, A] : List FMat).getD i [])) = _
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, List.getD_cons_zero,
      List.getD_cons_succ, Nat.cast_one, one_smul, decMat_idF]
    rw [show (((p - 1 : ℕ) : ZMod (G).p)) = -1 from natCast_pred_eq_neg_one, neg_one_smul]
    abel
  · intro M hM row hrow e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl
    · simp only [idF, List.mem_map, List.mem_range] at hrow
      obtain ⟨r, -, rfl⟩ := hrow
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨c, -, rfl⟩ := he
      split_ifs <;> simpa using hd
    · exact hA row hrow e he

theorem decMat_rows_mulVec {K : Type*} [CommRing K] (dec : FElt → K) {a : ℕ} (A : List FVec)
    (z : Fin a → K) (k : Fin A.length) :
    (decMat dec A.length a A *ᵥ z) k = decVec dec a A[(k : ℕ)] ⬝ᵥ z := by
  simp only [Matrix.mulVec, dotProduct, decMat, decVec, List.getD_eq_getElem _ _ k.isLt]

include hG in
/-- **The matrix `U` of one factor** (`struct:corner-isomorphism`). If `P` is idempotent with
`rank P = rank (1 - P)`, then `U = cornerU p poly a P` completes to a pair for `P`. -/
theorem cornerU_spec (a : ℕ) (Pl : FMat) (hPl : ∀ row ∈ Pl, ∀ e ∈ row, e.length ≤ (G).deg)
    (hP : IsIdempotentElem (decMat (G).dec a a Pl))
    (hrank : (decMat (G).dec a a Pl).rank = (1 - decMat (G).dec a a Pl).rank) :
    ∃ W : Matrix (Fin a) (Fin a) (G).K,
      decMat (G).dec a a Pl * decMat (G).dec a a (cornerU p poly a Pl) * (1 - decMat (G).dec a a Pl) =
        decMat (G).dec a a (cornerU p poly a Pl) ∧
      (1 - decMat (G).dec a a Pl) * W * decMat (G).dec a a Pl = W ∧
      decMat (G).dec a a (cornerU p poly a Pl) * W = decMat (G).dec a a Pl ∧
      W * decMat (G).dec a a (cornerU p poly a Pl) = 1 - decMat (G).dec a a Pl := by
  have := Fact.mk hG.prime
  have := Fact.mk hG.irreducible
  set P := decMat (G).dec a a Pl with hPdef
  set X := spanBasis G a (cols a a Pl) with hXdef
  set Y := spanBasis G a (cols a a (oneSubK p poly a Pl)) with hYdef
  have hQ : decMat (G).dec a a (oneSubK p poly a Pl) = 1 - P := decMat_oneSubK hG a Pl hPl
  have hXlen : X.length = P.rank := rank_eq hG a a Pl
  have hYlen : Y.length = (1 - P).rank := by rw [← hQ]; exact rank_eq hG a a _
  have hXY : X.length = Y.length := by rw [hXlen, hYlen, hrank]
  have hspan : ∀ Al : FMat, Submodule.span (G).K (Set.range fun i : Fin (spanBasis G a
      (cols a a Al)).length => decVec (G).dec a (spanBasis G a (cols a a Al))[i]) =
      LinearMap.range (decMat (G).dec a a Al).mulVecLin := fun Al => by
    rw [span_range_eq_spanVecs, spanBasis_span hG, ← span_cols, Matrix.range_mulVecLin]
  let x : Fin X.length → (Fin a → (G).K) := fun i => decVec (G).dec a X[i]
  let y : Fin X.length → (Fin a → (G).K) := fun i => decVec (G).dec a (Y[(i : ℕ)]'(hXY ▸ i.isLt))
  have hx : LinearIndependent (G).K x := spanBasis_linearIndependent hG a _
  have hy : LinearIndependent (G).K y :=
    (spanBasis_linearIndependent hG a (cols a a (oneSubK p poly a Pl))).comp (Fin.cast hXY)
      (Fin.cast_injective hXY)
  have hxs : Submodule.span (G).K (Set.range x) = LinearMap.range P.mulVecLin := hspan Pl
  have hys : Submodule.span (G).K (Set.range y) = LinearMap.range (1 - P).mulVecLin := by
    rw [← hQ, ← hspan]
    congr 1
    ext v
    simp only [Set.mem_range, y]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hXY i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hXY.symm i, rfl⟩
  obtain ⟨Ut, hUt0, hUt1⟩ := exists_matrix_of_sum hP hx hy hxs hys 0 x
  -- the rows of `U` exist
  have hsolve : ∀ r : Fin a, ∃ u, solve G (X ++ Y).length a (X ++ Y) (cornerRhs X r) = some u := by
    intro r
    cases h : solve G (X ++ Y).length a (X ++ Y) (cornerRhs X r) with
    | some u => exact ⟨u, rfl⟩
    | none =>
      refine absurd ⟨fun c => Ut r c, ?_⟩ ((solve_eq_none_iff hG _ _ _ _).1 h)
      funext k
      rw [decMat_rows_mulVec]
      by_cases hk : (k : ℕ) < X.length
      · rw [List.getElem_append_left hk]
        have h1 := congrFun (hUt0 ⟨k, hk⟩) r
        simp only [Matrix.mulVec, Pi.zero_apply] at h1
        rw [dotProduct_comm]
        refine h1.trans ?_
        simp only [decVec, cornerRhs]
        rw [getD_append_map_left _ _ _ _ _ hk, dec_nil]
      · have h2 : (k : ℕ) < X.length + Y.length := by simpa using k.isLt
        have hk' : (k : ℕ) - X.length < X.length := by omega
        rw [List.getElem_append_right (by omega)]
        have h1 := congrFun (hUt1 ⟨(k : ℕ) - X.length, hk'⟩) r
        simp only [Matrix.mulVec] at h1
        rw [dotProduct_comm]
        refine h1.trans ?_
        have e : (cornerRhs X r).getD k [] = X[(k : ℕ) - X.length].getD r [] := by
          have := getD_append_map_right X X (fun _ => ([] : FElt)) (fun v => v.getD r []) [] hk'
          rwa [Nat.add_sub_cancel' (by omega)] at this
        simp only [decVec]
        rw [e]
        rfl
  choose u hu using hsolve
  have hU : ∀ r c : Fin a, decMat (G).dec a a (cornerU p poly a Pl) r c = decVec (G).dec a (u r) c := by
    intro r c
    simp only [decMat, cornerU, getD_range_map _ _ _ r.isLt]
    rw [← hXdef, ← hYdef, hu r]
    rfl
  have hrow : ∀ r : Fin a, decMat (G).dec (X ++ Y).length a (X ++ Y) *ᵥ decVec (G).dec a (u r) =
      decVec (G).dec (X ++ Y).length (cornerRhs X r) := fun r => (solve_some hG (hu r)).1
  have hU0 : ∀ i, decMat (G).dec a a (cornerU p poly a Pl) *ᵥ x i = 0 := by
    intro i
    funext r
    have h1 := congrFun (hrow r) ⟨i, by simp; omega⟩
    rw [decMat_rows_mulVec, List.getElem_append_left i.isLt] at h1
    simp only [Matrix.mulVec, dotProduct, hU, Pi.zero_apply]
    rw [dotProduct_comm] at h1
    refine h1.trans ?_
    simp only [decVec, cornerRhs]
    rw [getD_append_map_left _ _ _ _ _ i.isLt, dec_nil]
  have hU1 : ∀ i, decMat (G).dec a a (cornerU p poly a Pl) *ᵥ y i = x i := by
    intro i
    funext r
    have hi : X.length + (i : ℕ) < (X ++ Y).length := by
      have := i.isLt; rw [List.length_append]; omega
    have h1 := congrFun (hrow r) ⟨X.length + i, hi⟩
    rw [decMat_rows_mulVec, List.getElem_append_right (Nat.le_add_right _ _)] at h1
    simp only [Matrix.mulVec, dotProduct, hU]
    rw [dotProduct_comm] at h1
    simp only [Nat.add_sub_cancel_left] at h1
    refine h1.trans ?_
    simp only [decVec, cornerRhs]
    rw [getD_append_map_right _ _ _ _ _ i.isLt]
    rfl
  exact exists_pair_of_basis hP hx hy hxs hys hU0 hU1

end Factor

/-! ### The algebra and its quotient map -/

/-- The elements of `E` are the linear combinations of the basis. -/
theorem algE_mem_iff (A : AlgInst) (x : Matrix (Fin A.m) (Fin A.m) (ZMod A.p)) :
    x ∈ A.E ↔ ∃ y : Fin A.basis.length → ZMod A.p,
      ∑ b, y b • A.dec (A.basis.getD b []) = x := by
  have hset : {x | ∃ B ∈ A.basis, A.dec B = x} =
      Set.range fun b : Fin A.basis.length => A.dec (A.basis.getD b []) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range, List.mem_iff_getElem]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨⟨b, hb⟩, by rw [List.getD_eq_getElem _ _ hb]⟩
    · rintro ⟨b, rfl⟩
      exact ⟨_, ⟨b, b.isLt, rfl⟩, by rw [List.getD_eq_getElem _ _ b.isLt]⟩
  rw [AlgInst.E, hset, Submodule.mem_span_range_iff_exists_fun]

namespace CI

variable (I : CornerInst)

/-- A list of matrices read as an element of `∏_j Mat(a_j, K_j)`. -/
noncomputable def decT (Z : List FMat) : I.Target := fun j =>
  decMat (I.field j).dec (I.a j) (I.a j) (Z.getD j [])

variable {I} (hI : I.Valid)
include hI

theorem prime : I.alg.p.Prime := hI.1.1

theorem field_valid (j : Fin I.t) : (I.field j).Valid := hI.2.2.1 j

theorem images_length : I.images.length = I.alg.basis.length := hI.2.2.2.1

theorem one_mem : (1 : Matrix (Fin I.alg.m) (Fin I.alg.m) (ZMod I.alg.p)) ∈ I.alg.E := hI.1.2.2.1

theorem mul_mem {x y : Matrix (Fin I.alg.m) (Fin I.alg.m) (ZMod I.alg.p)} (hx : x ∈ I.alg.E)
    (hy : y ∈ I.alg.E) : x * y ∈ I.alg.E := hI.1.2.2.2.1 x hx y hy

theorem e_mem : I.eM ∈ I.alg.E := hI.2.2.2.2.2.2.1

theorem e_idem : IsIdempotentElem I.eM := hI.2.2.2.2.2.2.2.1

theorem one_sub_e_mem : 1 - I.eM ∈ I.alg.E := sub_mem (one_mem hI) (e_mem hI)

/-- The entries of the listed images have `deg K_j` coefficients. -/
theorem image_entry_length {img : List FMat} (himg : img ∈ I.images) (j : Fin I.t) {row : FVec}
    (hrow : row ∈ img.getD j []) {x : FElt} (hx : x ∈ row) : x.length ≤ (I.field j).deg := by
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem himg
  have hwf := hI.2.2.2.2.1 b hb j
  rw [List.getD_eq_getElem _ _ hb] at hwf
  exact ((hwf.2 row hrow).2 x hx).1.le

omit hI in
/-- `π` is additive: `π(Σ_b c_b B_b) = Σ_b c_b π(B_b)`. -/
theorem pi_sum (π : Matrix (Fin I.alg.m) (Fin I.alg.m) (ZMod I.alg.p) →+ I.Target)
    (himg : ∀ b < I.alg.basis.length, π (I.alg.dec (I.alg.basis.getD b [])) = I.image b)
    (c : Fin I.alg.basis.length → ℕ) :
    π (∑ b, c b • I.alg.dec (I.alg.basis.getD b [])) = ∑ b, c b • I.image b := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_nsmul, himg b b.isLt]

/-- The equations of `liftEqs` for the entry `(r, s)` of the factor `j`. -/
theorem liftEqs_entry_iff (Z : List FMat) (c : Fin I.alg.basis.length → ℕ) (j : Fin I.t)
    (r s : Fin (I.a j)) :
    (∀ k : Fin (I.field j).deg, ∑ b : Fin I.alg.basis.length,
      (((red (I.field j) (((I.images.getD b []).getD j []).getD r [] |>.getD s [])).getD k 0 : ℕ) :
        ZMod (I.field j).p) * (c b : ZMod (I.field j).p) =
      (((red (I.field j) (((Z.getD j []).getD r []).getD s [])).getD k 0 : ℕ) :
        ZMod (I.field j).p)) ↔
      (∑ b, c b • I.image b) j r s = decT I Z j r s := by
  rw [Finset.sum_apply, Matrix.sum_apply]
  exact coordEq_iff (field_valid hI j)
    (fun b => (((I.images.getD b []).getD j []).getD r []).getD s [])
    (((Z.getD j []).getD r []).getD s []) c

theorem liftEqs_row (c : Fin I.alg.basis.length → ℕ) (j r s k : ℕ) :
    ∑ b : Fin I.alg.basis.length, decFp I.alg.p ((I.images.map fun img =>
      [(red ⟨I.alg.p, I.fields.getD j []⟩ (((img.getD j []).getD r []).getD s [])).getD k 0]).getD
        b []) * (c b : ZMod I.alg.p) =
    ∑ b : Fin I.alg.basis.length,
      (((red ⟨I.alg.p, I.fields.getD j []⟩ (((I.images.getD b []).getD j []).getD r [] |>.getD s
        [])).getD k 0 : ℕ) : ZMod I.alg.p) * (c b : ZMod I.alg.p) := by
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : (b : ℕ) < I.images.length := by rw [images_length hI]; exact b.isLt
  rw [getD_map_of_lt _ _ _ hb, ← List.getD_eq_getElem _ [] hb]
  rfl

/-- **The equations `liftEqs` say `Σ_b c_b π(B_b) = Z`**, in the coordinates of the factors. -/
theorem liftEqs_iff (Z : List FMat) (c : Fin I.alg.basis.length → ℕ) :
    (∀ eq ∈ liftEqs I.alg.p I.sizes I.fields I.images Z,
      ∑ b : Fin I.alg.basis.length, decFp I.alg.p (eq.1.getD b []) * (c b : ZMod I.alg.p) =
        decFp I.alg.p eq.2) ↔
      ∑ b, c b • I.image b = decT I Z := by
  constructor
  · intro h
    funext j
    ext r s
    refine (liftEqs_entry_iff hI Z c j r s).1 fun k => ?_
    have := h _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 j.isLt, List.mem_flatMap.2 ⟨r,
      List.mem_range.2 r.isLt, List.mem_flatMap.2 ⟨s, List.mem_range.2 s.isLt,
        List.mem_map.2 ⟨k, List.mem_range.2 k.isLt, rfl⟩⟩⟩⟩)
    dsimp only at this
    rw [liftEqs_row hI] at this
    exact this
  · intro h eq heq
    obtain ⟨j, hj, heq⟩ := List.mem_flatMap.1 heq
    obtain ⟨r, hr, heq⟩ := List.mem_flatMap.1 heq
    obtain ⟨s, hs, heq⟩ := List.mem_flatMap.1 heq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 heq
    have := (liftEqs_entry_iff hI Z c ⟨j, List.mem_range.1 hj⟩ ⟨r, List.mem_range.1 hr⟩
      ⟨s, List.mem_range.1 hs⟩).2 (by rw [h]) ⟨k, List.mem_range.1 hk⟩
    dsimp only
    rw [liftEqs_row hI]
    exact this

/-- `cornerP` computes the component `Σ_b c_b π(B_b)_j`. -/
theorem decMat_cornerP (g : FVec) (hg : g.length = I.alg.basis.length) (j : Fin I.t) :
    decMat (I.field j).dec (I.a j) (I.a j)
        (cornerP I.alg.p I.sizes I.fields I.images (coeffs g) j) =
      ∑ b : Fin I.alg.basis.length, (g.getD b []).headD 0 • I.image b j := by
  have hG := field_valid hI j
  show decMat (I.field j).dec (I.a j) (I.a j) (lcMat (I.field j).p (I.field j).deg (I.a j) (I.a j)
    (coeffs g) (I.images.map fun img => img.getD j [])) = _
  rw [decMat_lcMat hG]
  · have hl : (coeffs g).length = I.alg.basis.length := by simp [coeffs, hg]
    rw [sum_fin_eq_sum_range hl (fun i => (((coeffs g).getD i 0 : ℕ) : ZMod (I.field j).p) •
      decMat (I.field j).dec (I.a j) (I.a j) ((I.images.map fun img => img.getD j []).getD i []))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coeffs, getD_map_eq g _ [] 0 rfl, getD_map_eq I.images _ [] [] rfl, Nat.cast_smul_eq_nsmul]
    rfl
  · intro M hM row hrow x hx
    obtain ⟨img, himg, rfl⟩ := List.mem_map.1 hM
    exact image_entry_length hI himg j hrow hx

end CI

/-! ### Elements of `E` computed by the algorithm -/

section Elements

variable (A : AlgInst) [Fact A.p.Prime]

/-- Every linear combination of the basis computed by `lcMat` lies in `E`. -/
theorem lcMat_mem_E (cs : List ℕ) : A.dec (lcMat A.p 1 A.m A.m cs A.basis) ∈ A.E := by
  rw [AlgInst.dec, decMat_lcMat_fp le_rfl]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  by_cases hi : (i : ℕ) < A.basis.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact Submodule.subset_span ⟨_, List.getElem_mem hi, rfl⟩
  · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
    have : decMat (decFp A.p) A.m A.m ([] : FMat) = 0 := by
      ext r c; simp [decMat, decFp]
    rw [this]
    exact Submodule.zero_mem _

/-- The equations `pairEqs` for `v = Σ_b y_b B_b`: `(1 - e) v e - v = 0`, `u v = e`,
`v u = 1 - e`. -/
theorem pairEqs_iff (e u : FMat) (y : Fin A.basis.length → ZMod A.p) :
    (∀ eq ∈ pairEqs A.p A.m A.basis e u,
      ∑ b : Fin A.basis.length, decFp A.p (eq.1.getD b []) * y b = decFp A.p eq.2) ↔
      ((1 - A.dec e) * (∑ b, y b • A.dec (A.basis.getD b [])) * A.dec e -
          ∑ b, y b • A.dec (A.basis.getD b []) = 0 ∧
        A.dec u * (∑ b, y b • A.dec (A.basis.getD b [])) = A.dec e ∧
        (∑ b, y b • A.dec (A.basis.getD b [])) * A.dec u = 1 - A.dec e) := by
  have hmap : ∀ (f : FMat → FMat) (b : Fin A.basis.length),
      (A.basis.map f).getD b [] = f (A.basis.getD b []) := fun f b => by
    rw [getD_map_of_lt _ _ _ b.isLt, List.getD_eq_getElem _ _ b.isLt]
  simp only [pairEqs, List.mem_append, or_imp, forall_and]
  rw [spanEqs_iff, spanEqs_iff, spanEqs_iff]
  simp only [hmap]
  have h0 : decMat (decFp A.p) A.m A.m ([] : FMat) = 0 := by ext r c; simp [decMat, decFp]
  have hC : ∀ B : FMat, decMat (decFp A.p) A.m A.m (lcMat A.p 1 A.m A.m [1, A.p - 1]
      [mulF A.p A.m (mulF A.p A.m (oneSub A.p A.m e) B) e, B]) =
      (1 - A.dec e) * A.dec B * A.dec e - A.dec B := fun B => by
    rw [decMat_lcMat_fp le_rfl]
    show ∑ i : Fin 2, (((([1, A.p - 1] : List ℕ).getD i 0 : ℕ) : ZMod A.p) •
        decMat (decFp A.p) A.m A.m (([mulF A.p A.m (mulF A.p A.m (oneSub A.p A.m e) B) e, B] :
          List FMat).getD i [])) = _
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, List.getD_cons_zero,
      List.getD_cons_succ, Nat.cast_one, one_smul, natCast_pred_eq_neg_one, neg_one_smul,
      decMat_mulF, decMat_oneSub, AlgInst.dec]
    abel
  simp only [hC, h0, decMat_mulF, decMat_oneSub]
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  rw [and_assoc]
  exact Iff.rfl

/-- The algebra `E` as a subalgebra, for a valid instance. -/
def subE (h1 : (1 : Matrix (Fin A.m) (Fin A.m) (ZMod A.p)) ∈ A.E)
    (hmul : ∀ x ∈ A.E, ∀ y ∈ A.E, x * y ∈ A.E) :
    Subalgebra (ZMod A.p) (Matrix (Fin A.m) (Fin A.m) (ZMod A.p)) where
  carrier := A.E
  mul_mem' hx hy := hmul _ hx _ hy
  one_mem' := h1
  add_mem' := A.E.add_mem
  zero_mem' := A.E.zero_mem
  algebraMap_mem' r := by rw [Algebra.algebraMap_eq_smul_one]; exact A.E.smul_mem r h1

theorem lcMat_entry_length {p d a b : ℕ} {cs : List ℕ} {Ms : List FMat} {row : FVec}
    (hrow : row ∈ lcMat p d a b cs Ms) {x : FElt} (hx : x ∈ row) : x.length = d := by
  simp only [lcMat, List.mem_map, List.mem_range] at hrow
  obtain ⟨r, -, rfl⟩ := hrow
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨c, -, rfl⟩ := hx
  simp [lcElt]

end Elements

/-! ### Correctness -/

namespace CI

variable {I : CornerInst} (hI : I.Valid)
include hI

/-- **Correctness of the algorithm of `struct:corner-isomorphism`** (`prelim:algebra-structures`). -/
theorem cornerAlg_spec : I.Spec (cornerAlg I) := by
  have hp := prime hI
  have := Fact.mk hp
  have hI' := hI
  obtain ⟨-, -, -, -, -, -, heE, heid, π, himg, hπ1, hπmul, hπsurj, hπker⟩ := hI'
  -- the objects computed by the algorithm
  set L := I.alg.basis.length with hL
  set ce := (eqSolve I.alg.p L (spanEqs I.alg.m I.alg.basis I.e)).getD [] with hce
  set Us := cornerUs I.alg.p I.sizes I.fields I.images (coeffs ce) with hUs
  set d := (eqSolve I.alg.p L (liftEqs I.alg.p I.sizes I.fields I.images Us)).getD [] with hd
  set u0 := lcMat I.alg.p 1 I.alg.m I.alg.m (coeffs d) I.alg.basis with hu0
  set uu := mulF I.alg.p I.alg.m (mulF I.alg.p I.alg.m I.e u0) (oneSub I.alg.p I.alg.m I.e)
    with huu
  have halg : cornerAlg I = (eqSolve I.alg.p L (pairEqs I.alg.p I.alg.m I.alg.basis I.e uu)).map
      fun g => (uu, lcMat I.alg.p 1 I.alg.m I.alg.m (coeffs g) I.alg.basis) := rfl
  set E := I.eM with hEdef
  have hu0E : I.alg.dec u0 ∈ I.alg.E := lcMat_mem_E I.alg _
  have huu : I.alg.dec uu = E * I.alg.dec u0 * (1 - E) := by
    rw [AlgInst.dec, huu, decMat_mulF, decMat_mulF, decMat_oneSub]
    rfl
  have huuE : I.alg.dec uu ∈ I.alg.E := by
    rw [huu]
    exact mul_mem hI (mul_mem hI heE hu0E) (one_sub_e_mem hI)
  cases hg : eqSolve I.alg.p L (pairEqs I.alg.p I.alg.m I.alg.basis I.e uu) with
  | some g =>
    -- a returned pair is correct
    rw [halg, hg]
    obtain ⟨heqs, hgwf⟩ := eqSolve_some hg
    obtain ⟨h1, h2, h3⟩ := (pairEqs_iff I.alg I.e uu _).1 heqs
    have hv : I.alg.dec (lcMat I.alg.p 1 I.alg.m I.alg.m (coeffs g) I.alg.basis) =
        ∑ b, decVec (decFp I.alg.p) L g b • I.alg.dec (I.alg.basis.getD b []) :=
      decMat_lcMat_coeffs g hgwf.1 I.alg.basis
    refine ⟨huuE, lcMat_mem_E I.alg _, ?_, ?_, ?_, ?_⟩
    · rw [huu]
      have he' : IsIdempotentElem (1 - E) := (e_idem hI).one_sub
      calc E * (E * I.alg.dec u0 * (1 - E)) * (1 - E)
          = (E * E) * I.alg.dec u0 * ((1 - E) * (1 - E)) := by noncomm_ring
        _ = E * I.alg.dec u0 * (1 - E) := by rw [(e_idem hI).eq, he'.eq]
    · rw [hv]; exact (sub_eq_zero.1 h1)
    · rw [hv]; exact h2
    · rw [hv]; exact h3
  | none =>
    rw [halg, hg]
    rintro ⟨u', v', hu'E, hv'E, hu', hv', huv', hvu'⟩
    -- step 1: the coefficients of `e`
    obtain ⟨y, hy⟩ := (algE_mem_iff I.alg E).1 heE
    obtain ⟨ce', hce'⟩ := eqSolve_isSome y ((spanEqs_iff I.alg.m I.alg.basis I.e y).2 hy)
    have hceq : ce = ce' := by rw [hce, hce']; rfl
    obtain ⟨hce_eqs, hce_wf⟩ := eqSolve_some hce'
    rw [← hceq] at hce_eqs hce_wf
    have hEsum := (spanEqs_iff I.alg.m I.alg.basis I.e _).1 hce_eqs
    have hEsum' : ∑ b : Fin L, (ce.getD b []).headD 0 • I.alg.dec (I.alg.basis.getD b []) = E := by
      refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) hEsum
      rw [← Nat.cast_smul_eq_nsmul (ZMod I.alg.p)]
      rfl
    have hπE : π E = ∑ b : Fin L, (ce.getD b []).headD 0 • I.image b := by
      rw [← hEsum', pi_sum π himg]
    -- step 2: the images of `e` in the factors
    have hP : ∀ j : Fin I.t, decMat (I.field j).dec (I.a j) (I.a j)
        (cornerP I.alg.p I.sizes I.fields I.images (coeffs ce) j) = π E j := by
      intro j
      rw [decMat_cornerP hI ce hce_wf.1 j, hπE, Finset.sum_apply]
      rfl
    have hπ1E : π (1 - E) = 1 - π E := by rw [map_sub, hπ1]
    have hπEi : π E * π E = π E := by rw [← hπmul _ heE _ heE, (e_idem hI).eq]
    -- step 3: a pair forces equal ranks
    have hp1 : π E * π u' * (1 - π E) = π u' := by
      rw [← hπ1E, ← hπmul _ heE _ hu'E, ← hπmul _ (mul_mem hI heE hu'E) _ (one_sub_e_mem hI), hu']
    have hp2 : (1 - π E) * π v' * π E = π v' := by
      rw [← hπ1E, ← hπmul _ (one_sub_e_mem hI) _ hv'E,
        ← hπmul _ (mul_mem hI (one_sub_e_mem hI) hv'E) _ heE, hv']
    have hp3 : π u' * π v' = π E := by rw [← hπmul _ hu'E _ hv'E, huv']
    have hp4 : π v' * π u' = 1 - π E := by rw [← hπmul _ hv'E _ hu'E, hvu', hπ1E]
    have hrank : ∀ j, (π E j).rank = (1 - π E j).rank := fun j => by
      have := Fact.mk (field_valid hI j).prime
      have := Fact.mk (field_valid hI j).irreducible
      exact rank_eq_of_pair (U := π u' j) (W := π v' j) (congrFun hp1 j) (congrFun hp2 j)
        (congrFun hp3 j) (congrFun hp4 j)
    -- step 4: the matrices `U_j` complete to pairs
    have hfac : ∀ j : Fin I.t, ∃ W, π E j * decT I Us j * (1 - π E j) = decT I Us j ∧
        (1 - π E j) * W * π E j = W ∧ decT I Us j * W = π E j ∧
        W * decT I Us j = 1 - π E j := by
      intro j
      have hUj : decT I Us j = decMat (I.field j).dec (I.a j) (I.a j) (cornerU I.alg.p
          (I.fields.getD j []) (I.sizes.getD j 0)
          (cornerP I.alg.p I.sizes I.fields I.images (coeffs ce) j)) := by
        simp only [decT, hUs, cornerUs]
        rw [getD_range_map _ _ _ (show (j : ℕ) < I.sizes.length from j.isLt)]
      rw [hUj, ← hP j]
      exact cornerU_spec (field_valid hI j) (I.a j) _
        (fun row hrow x hx => (lcMat_entry_length hrow hx).le)
        (by have := congrFun hπEi j; rw [Pi.mul_apply, ← hP j] at this; exact this)
        (by have := hrank j; rw [← hP j] at this; exact this)
    choose W hW using hfac
    -- step 5: the lift `u₀` of `U`
    obtain ⟨z, hzE, hz⟩ := hπsurj (decT I Us)
    obtain ⟨yz, hyz⟩ := (algE_mem_iff I.alg z).1 hzE
    have hyz' : ∑ b, (yz b).val • I.alg.dec (I.alg.basis.getD b []) = z := by
      rw [← hyz]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Nat.cast_smul_eq_nsmul (ZMod I.alg.p), ZMod.natCast_zmod_val]
    have hsys := (liftEqs_iff hI Us (fun b => (yz b).val)).2 (by rw [← pi_sum π himg, hyz', hz])
    obtain ⟨d', hd'⟩ := eqSolve_isSome _ hsys
    have hdeq : d = d' := by rw [hd, hd']; rfl
    obtain ⟨hd_eqs, hd_wf⟩ := eqSolve_some hd'
    rw [← hdeq] at hd_eqs hd_wf
    have hdsum : ∑ b : Fin L, (d.getD b []).headD 0 • I.image b = decT I Us :=
      (liftEqs_iff hI Us (fun b => (d.getD b []).headD 0)).1 hd_eqs
    have hu0sum : I.alg.dec u0 =
        ∑ b : Fin L, (d.getD b []).headD 0 • I.alg.dec (I.alg.basis.getD b []) := by
      rw [AlgInst.dec, hu0, decMat_lcMat_coeffs d hd_wf.1]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Nat.cast_smul_eq_nsmul (ZMod I.alg.p)]
      rfl
    have hπu0 : π (I.alg.dec u0) = decT I Us := by rw [hu0sum, pi_sum π himg, hdsum]
    -- step 6: lift the pair
    obtain ⟨w0, hw0E, hw0⟩ := hπsurj (fun j => W j)
    let S := subE I.alg (one_mem hI) (fun x hx y hy => mul_mem hI hx hy)
    let f : S →+* I.Target :=
      { toFun := fun x => π x.1
        map_one' := hπ1
        map_mul' := fun x y => hπmul _ x.2 _ y.2
        map_zero' := π.map_zero
        map_add' := fun x y => π.map_add _ _ }
    have hnil : ∀ x : S, f x = 0 → IsNilpotent x := by
      intro x hx
      obtain ⟨n, hn⟩ := ((hπker x.1 x.2).1 hx).2 1 (one_mem hI)
      exact ⟨n, Subtype.ext (by simpa using hn)⟩
    have heS : IsIdempotentElem (⟨E, heE⟩ : S) := Subtype.ext (e_idem hI).eq
    have hf1 : f ⟨E, heE⟩ * f ⟨_, hu0E⟩ * (1 - f ⟨E, heE⟩) = f ⟨_, hu0E⟩ := by
      show π E * π (I.alg.dec u0) * (1 - π E) = π (I.alg.dec u0)
      rw [hπu0]
      funext j
      exact (hW j).1
    have hf2 : (1 - f ⟨E, heE⟩) * f ⟨w0, hw0E⟩ * f ⟨E, heE⟩ = f ⟨w0, hw0E⟩ := by
      show (1 - π E) * π w0 * π E = π w0
      rw [hw0]
      funext j
      exact (hW j).2.1
    have hf3 : f ⟨_, hu0E⟩ * f ⟨w0, hw0E⟩ = f ⟨E, heE⟩ := by
      show π (I.alg.dec u0) * π w0 = π E
      rw [hπu0, hw0]
      funext j
      exact (hW j).2.2.1
    have hf4 : f ⟨w0, hw0E⟩ * f ⟨_, hu0E⟩ = 1 - f ⟨E, heE⟩ := by
      show π w0 * π (I.alg.dec u0) = 1 - π E
      rw [hπu0, hw0]
      funext j
      exact (hW j).2.2.2
    obtain ⟨v, hv1, hv2, hv3⟩ := exists_pair_of_lift f hnil heS hf1 hf2 hf3 hf4
    have hv1' : (1 - E) * v.1 * E = v.1 := congrArg Subtype.val hv1
    have hv2' : I.alg.dec uu * v.1 = E := by rw [huu]; exact congrArg Subtype.val hv2
    have hv3' : v.1 * I.alg.dec uu = 1 - E := by rw [huu]; exact congrArg Subtype.val hv3
    -- step 7: the equations for `v` are solvable
    obtain ⟨yv, hyv⟩ := (algE_mem_iff I.alg v.1).1 v.2
    obtain ⟨g, hg'⟩ := eqSolve_isSome yv ((pairEqs_iff I.alg I.e uu yv).2
      ⟨by rw [hyv]; exact sub_eq_zero.2 hv1', by rw [hyv]; exact hv2',
        by rw [hyv]; exact hv3'⟩)
    rw [hg] at hg'
    simp at hg'

end CI

end GroupIso.MTC.Leaves
