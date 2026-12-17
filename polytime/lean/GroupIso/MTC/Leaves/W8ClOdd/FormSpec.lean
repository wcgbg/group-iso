import GroupIso.MTC.Leaves.W8ClOdd.FormAlg

/-!
# Isometries of `ε`-Hermitian forms by enumeration: correctness

For `GroupIso.W8ClOdd.starq_fixed_odd` (`linear:represented-algebra-outputs`). `formL_spec`: over a presented field
`K` of odd characteristic, with `σ` given by its values on the power basis, an invertible `B`
with `B^{σt} = c B`, an invertible target `G` and a budget `N ≥ |K|^n`, `formL` returns an
isometry from `B` to `G` (`P^{σt} B P = G`) or `none` when there is none, and generators of the
isometry group of `B`.

* Decoding: `decVec_sgV`, `dec_sfL`, `eqE_iff`, `okL_iff` (the test is the candidate condition
  `Cand`), `mem_vecsL` (every vector is enumerated), `decMat_matOfCols`.
* The search (`searchL_sound`, `searchL_complete`): the chosen columns always have the required
  Gram matrix, and the search succeeds when its prefix extends (Witt, `ext_snoc`).
-/

namespace GroupIso.W8ClOdd

open GroupIso.MTC.Alg GroupIso.FqLA GroupIso.MTC.Leaves GroupIso.W7MTC Matrix

section Spec

variable {F : FieldPres} (hF : F.Valid) [Fact F.p.Prime] [Fact (Irreducible F.toPoly)]

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

/-- `σ` is an involutive ring endomorphism of `K` with the listed values `σ(θ^l)`. -/
def SigOK (F : FieldPres) [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] (sig : FVec)
    (σ : F.K →+* F.K) : Prop :=
  (∀ a, σ (σ a) = a) ∧
    ∀ l < F.deg, F.dec (sig.getD l []) = σ (AdjoinRoot.root F.toPoly ^ l)

/-- The decoded family of columns. -/
noncomputable def fam (F : FieldPres) (n : ℕ) (cols : List FVec) : ℕ → Fin n → F.K :=
  fun i => decVec F.dec n (cols.getD i [])

/-- The decoded entries of a matrix. -/
noncomputable def ent (F : FieldPres) (G : FMat) : ℕ → ℕ → F.K := fun i j => F.dec (entry G i j)

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem decMat_eq_gMat (n : ℕ) (G : FMat) : decMat F.dec n n G = gMat n (ent F G) := by
  ext r c; rfl

include hF in
theorem decVec_sgV {sig : FVec} {σ : F.K →+* F.K} (hσ : SigOK F sig σ)
    (hsl : ∀ e ∈ sig, e.length ≤ F.deg) (n : ℕ) (v : FVec) :
    decVec F.dec n (sgV F n sig v) = fun i => σ (decVec F.dec n v i) := by
  funext i
  simp only [decVec, sgV, getD_map_range _ _ _ i.isLt]
  rw [dec_lcElt hF _ _ hsl, ← dec_rd hF (v.getD i []),
    dec_eq_sum_range (rd F _) (le_of_eq (length_rd _)), map_sum]
  have hl : (rd F (v.getD i [])).length = F.deg := length_rd _
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (finCongr hl) _ _ fun t => ?_
  have ht : ((finCongr hl t : Fin F.deg) : ℕ) = t := rfl
  rw [ht, map_mul, map_natCast, smul_K, natCast_K, hσ.2 t (hl ▸ t.isLt)]

include hF in
theorem dec_sfL {sig : FVec} {σ : F.K →+* F.K} (hσ : SigOK F sig σ)
    (hsl : ∀ e ∈ sig, e.length ≤ F.deg) (n : ℕ) (B : FMat) (u v : FVec) :
    F.dec (sfL F n sig B u v) =
      sf σ (decMat F.dec n n B) (decVec F.dec n u) (decVec F.dec n v) := by
  rw [sfL, dec_dotE hF, decVec_sgV hF hσ hsl, decVec_mulVecR hF]
  rfl

include hF in
theorem eqE_iff (a b : FElt) : eqE F a b = true ↔ F.dec a = F.dec b := by
  have hp1 : 1 ≤ F.p := hF.prime.one_lt.le
  have hm : ((F.p - 1 : ℕ) : F.K) = -1 := by
    rw [Nat.cast_sub hp1, natCast_p, Nat.cast_one, zero_sub]
  rw [eqE, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, nzE_iff hF, not_not, dec_addE,
    dec_scaleE, hm, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero]

theorem spanVecs_eq (n : ℕ) (cols : List FVec) :
    spanVecs F.dec n cols = Submodule.span F.K (fam F n cols '' Set.Iio cols.length) := by
  unfold spanVecs
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio, fam, List.mem_iff_getElem]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by rw [List.getD_eq_getElem _ _ hi]⟩

include hF in
/-- **`okL` is the candidate condition.** -/
theorem okL_iff {sig : FVec} {σ : F.K →+* F.K} (hσ : SigOK F sig σ)
    (hsl : ∀ e ∈ sig, e.length ≤ F.deg) (n : ℕ) (B G : FMat) (cols : List FVec) (v : FVec) :
    okL F n sig B G cols v = true ↔
      Cand σ (decMat F.dec n n B) (ent F G) (fam F n cols) cols.length (decVec F.dec n v) := by
  simp only [okL, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
    eqE_iff hF, dec_sfL hF hσ hsl, Cand]
  rw [Bool.eq_false_iff, ne_eq, memSpan_iff hF, spanVecs_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun i hi => h2 i hi, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun i hi => h2 i hi⟩, h3⟩

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem getD_vecsL {n N i : ℕ} (hi : i < N) : (vecsL F n N).getD i [] = ptL F n i := by
  rw [vecsL, getD_map_range _ _ _ hi]

include hF in
omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
/-- **Every vector is enumerated**, when `|K|^n ≤ N`. -/
theorem mem_vecsL {n N : ℕ} (hN : F.p ^ (n * F.deg) ≤ N) (y : Fin n → F.K) :
    ∃ i < N, decVec F.dec n ((vecsL F n N).getD i []) = y := by
  set i := (theta hF n).symm y
  refine ⟨i, i.2.trans_le hN, ?_⟩
  rw [getD_vecsL (i.2.trans_le hN), decVec_ptL hF n i, Equiv.apply_symm_apply]

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem length_vecsL (n N : ℕ) : (vecsL F n N).length = N := by simp [vecsL]

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem decMat_matOfCols (n : ℕ) (cols : List FVec) :
    decMat F.dec n n (matOfCols n cols) = Matrix.of fun r c : Fin n => fam F n cols c r := by
  ext r c
  simp only [decMat, matOfCols, getD_getD_map_range _ _ _ _ r.isLt c.isLt, Matrix.of_apply, fam,
    decVec, entry]

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem fam_append (n : ℕ) (cols : List FVec) (v : FVec) :
    fam F n (cols ++ [v]) = snocF (fam F n cols) cols.length (decVec F.dec n v) := by
  funext i
  simp only [fam, snocF]
  rcases lt_trichotomy i cols.length with h | rfl | h
  · rw [ite_eq_right h.ne, List.getD_append _ _ _ _ h]
  · rw [ite_eq_left rfl, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl
  · rw [ite_eq_right h.ne', List.getD_append_right _ _ _ _ h.le,
      List.getD_eq_default _ _ (Nat.le_of_lt h)]
    rw [List.getD_eq_default]
    simp only [List.length_singleton]
    omega

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem fam_append_lt (n : ℕ) (cols cols' : List FVec) {i : ℕ} (hi : i < cols.length) :
    fam F n (cols ++ cols') i = fam F n cols i := by
  simp only [fam, List.getD_append _ _ _ _ hi]

theorem colsOf_snoc (vs pre : List FVec) (idx : List ℕ) (i : ℕ) :
    colsOf vs pre (idx ++ [i]) = colsOf vs pre idx ++ [vs.getD i []] := by
  simp [colsOf]

theorem length_colsOf (vs pre : List FVec) (idx : List ℕ) :
    (colsOf vs pre idx).length = pre.length + idx.length := by
  simp [colsOf]

/-! ### The search -/

variable {n : ℕ} {sig : FVec} {B G : FMat} {vs pre : List FVec}

/-- The parameters of a search. -/
def mkPar (F : FieldPres) (n : ℕ) (sig : FVec) (B G : FMat) (vs pre : List FVec) : SPar :=
  ((F.p, F.poly), n, sig, B, G, vs, pre)

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem stepL_some (idx : List ℕ) (a : ℕ) :
    stepL (mkPar F n sig B G vs pre) (some idx) a =
      ((List.range vs.length).find? fun i =>
        okL F n sig B G (colsOf vs pre idx) (vs.getD i [])).map fun i => idx ++ [i] := rfl

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem stepL_none (a : ℕ) : stepL (mkPar F n sig B G vs pre) none a = none := rfl

include hF in
/-- **Soundness of the search**: after `m` steps the columns have the required Gram matrix. -/
theorem fold_sound {σ : F.K →+* F.K} (hσ : SigOK F sig σ) (hsl : ∀ e ∈ sig, e.length ≤ F.deg)
    (hpre : GramOK σ (decMat F.dec n n B) (ent F G) (fam F n pre) pre.length) (m : ℕ) :
    ∀ idx, (List.range m).foldl (stepL (mkPar F n sig B G vs pre)) (some []) = some idx →
      idx.length = m ∧
        GramOK σ (decMat F.dec n n B) (ent F G) (fam F n (colsOf vs pre idx)) (pre.length + m) := by
  induction m with
  | zero =>
    intro idx h
    simp only [List.range_zero, List.foldl_nil, Option.some.injEq] at h
    subst h
    simpa [colsOf] using hpre
  | succ m ih =>
    intro idx h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    cases hst : (List.range m).foldl (stepL (mkPar F n sig B G vs pre)) (some []) with
    | none => rw [hst, stepL_none] at h; cases h
    | some idx0 =>
      rw [hst, stepL_some] at h
      obtain ⟨hl, hg⟩ := ih idx0 hst
      obtain ⟨i, hfind, rfl⟩ := Option.map_eq_some_iff.1 h
      have hok := List.find?_some hfind
      rw [okL_iff hF hσ hsl] at hok
      refine ⟨by simp [hl], ?_⟩
      rw [colsOf_snoc, fam_append, length_colsOf, hl, ← Nat.add_assoc]
      rw [length_colsOf, hl] at hok
      exact gramOK_snoc hg hok

include hF in
/-- **Completeness of the search** (Witt): if the prefix extends, every step finds a candidate. -/
theorem fold_complete [Fintype F.K] (h2 : (2 : F.K) ≠ 0) {σ : F.K →+* F.K}
    (hσ : SigOK F sig σ) (hsl : ∀ e ∈ sig, e.length ≤ F.deg)
    (hB : IsUnit (decMat F.dec n n B)) {c : F.K}
    (hc : conjT σ (decMat F.dec n n B) = c • decMat F.dec n n B)
    (hG : IsUnit (decMat F.dec n n G))
    (hvs : ∀ y : Fin n → F.K, ∃ i < vs.length, decVec F.dec n (vs.getD i []) = y)
    (hpre : Ext σ (decMat F.dec n n B) (ent F G) (fam F n pre) pre.length) (m : ℕ)
    (hm : pre.length + m ≤ n) :
    ∃ idx, (List.range m).foldl (stepL (mkPar F n sig B G vs pre)) (some []) = some idx ∧
      idx.length = m ∧
      Ext σ (decMat F.dec n n B) (ent F G) (fam F n (colsOf vs pre idx)) (pre.length + m) := by
  rw [decMat_eq_gMat] at hG
  induction m with
  | zero => exact ⟨[], rfl, rfl, by simpa [colsOf] using hpre⟩
  | succ m ih =>
    obtain ⟨idx0, hst, hl, hext⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hst, stepL_some]
    have hlen : (colsOf vs pre idx0).length = pre.length + m := by rw [length_colsOf, hl]
    obtain ⟨P, hP, hcol⟩ := hext
    have hk : pre.length + m < n := by omega
    have hcand := cand_of_ext hG hP hk hcol
    obtain ⟨i0, hi0, hv0⟩ := hvs (P.col ⟨pre.length + m, hk⟩)
    have hfind : ((List.range vs.length).find? fun i =>
        okL F n sig B G (colsOf vs pre idx0) (vs.getD i [])).isSome := by
      rw [List.find?_isSome]
      refine ⟨i0, List.mem_range.2 hi0, ?_⟩
      rw [okL_iff hF hσ hsl, hv0, hlen]
      exact hcand
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hfind
    refine ⟨idx0 ++ [i], by rw [hi]; rfl, by simp [hl], ?_⟩
    have hok := List.find?_some hi
    rw [okL_iff hF hσ hsl, hlen] at hok
    rw [colsOf_snoc, fam_append, hlen, ← Nat.add_assoc]
    exact ext_snoc h2 hσ.1 hB hc hG ⟨P, hP, hcol⟩ hk hok

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem chosenL_mkPar : chosenL (mkPar F n sig B G vs pre) =
    (List.range (n - pre.length)).foldl (stepL (mkPar F n sig B G vs pre)) (some []) := rfl

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem searchL_mkPar : searchL (mkPar F n sig B G vs pre) =
    (chosenL (mkPar F n sig B G vs pre)).map (colsOf vs pre) := rfl

include hF in
/-- **The search is sound**: its columns have the Gram matrix `G` and begin with the prefix. -/
theorem searchL_sound {σ : F.K →+* F.K} (hσ : SigOK F sig σ) (hsl : ∀ e ∈ sig, e.length ≤ F.deg)
    (hpre : GramOK σ (decMat F.dec n n B) (ent F G) (fam F n pre) pre.length)
    (hlen : pre.length ≤ n) {cols : List FVec}
    (h : searchL (mkPar F n sig B G vs pre) = some cols) :
    cols.length = n ∧ GramOK σ (decMat F.dec n n B) (ent F G) (fam F n cols) n ∧
      ∀ i < pre.length, fam F n cols i = fam F n pre i := by
  rw [searchL_mkPar] at h
  obtain ⟨idx, hidx, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [chosenL_mkPar] at hidx
  obtain ⟨hl, hg⟩ := fold_sound hF hσ hsl hpre _ idx hidx
  have hm : pre.length + (n - pre.length) = n := by omega
  rw [hm] at hg
  refine ⟨by rw [length_colsOf, hl, hm], hg, fun i hi => ?_⟩
  exact fam_append_lt n pre _ hi

include hF in
/-- **The search is complete** (Witt): it succeeds when its prefix extends. -/
theorem searchL_complete [Fintype F.K] (h2 : (2 : F.K) ≠ 0) {σ : F.K →+* F.K}
    (hσ : SigOK F sig σ) (hsl : ∀ e ∈ sig, e.length ≤ F.deg)
    (hB : IsUnit (decMat F.dec n n B)) {c : F.K}
    (hc : conjT σ (decMat F.dec n n B) = c • decMat F.dec n n B)
    (hG : IsUnit (decMat F.dec n n G))
    (hvs : ∀ y : Fin n → F.K, ∃ i < vs.length, decVec F.dec n (vs.getD i []) = y)
    (hpre : Ext σ (decMat F.dec n n B) (ent F G) (fam F n pre) pre.length) (hlen : pre.length ≤ n) :
    ∃ cols, searchL (mkPar F n sig B G vs pre) = some cols := by
  obtain ⟨idx, hidx, -, -⟩ := fold_complete hF h2 hσ hsl hB hc hG hvs hpre (n - pre.length)
    (by omega)
  exact ⟨_, by rw [searchL_mkPar, chosenL_mkPar, hidx]; rfl⟩

theorem fam_unitsL {k i : ℕ} (hk : k ≤ n) (hi : i < k) :
    fam F n (unitsL n k) i = Pi.single ⟨i, hi.trans_le hk⟩ 1 := by
  rw [fam, unitsL, getD_map_range _ _ _ hi, decVec_unitV]

theorem length_unitsL (n k : ℕ) : (unitsL n k).length = k := by simp [unitsL]

theorem sf_single (σ : F.K →+* F.K) (Bm : Matrix (Fin n) (Fin n) F.K) (i j : Fin n) :
    sf σ Bm (Pi.single i 1) (Pi.single j 1) = Bm i j := by
  have : (fun r => σ ((Pi.single i (1 : F.K) : Fin n → F.K) r)) = Pi.single i 1 := by
    funext r
    by_cases h : r = i
    · subst h; simp
    · simp [h]
  rw [sf, this, single_one_dotProduct, mulVec_single_one]
  rfl

theorem gramOK_unitsL (σ : F.K →+* F.K) {k : ℕ} (hk : k ≤ n) :
    GramOK σ (decMat F.dec n n B) (ent F B) (fam F n (unitsL n k)) k := by
  intro i hi j hj
  rw [fam_unitsL hk hi, fam_unitsL hk hj, sf_single]
  rfl

variable {N : ℕ}

include hF in
/-- **The isometry**: `isoL` returns `P` with `P^{σt} B P = G`, or `none` when there is none. -/
theorem isoL_spec [Fintype F.K] (h2 : (2 : F.K) ≠ 0) {σ : F.K →+* F.K}
    (hσ : SigOK F sig σ) (hsl : ∀ e ∈ sig, e.length ≤ F.deg) (hN : F.p ^ (n * F.deg) ≤ N)
    (hB : IsUnit (decMat F.dec n n B)) {c : F.K}
    (hc : conjT σ (decMat F.dec n n B) = c • decMat F.dec n n B)
    (hG : IsUnit (decMat F.dec n n G)) :
    match isoL F n N sig B G with
    | none => ¬∃ P : Matrix (Fin n) (Fin n) F.K,
        conjT σ P * decMat F.dec n n B * P = decMat F.dec n n G
    | some P => conjT σ (decMat F.dec n n P) * decMat F.dec n n B * decMat F.dec n n P =
        decMat F.dec n n G := by
  have hvs : ∀ y : Fin n → F.K, ∃ i < (vecsL F n N).length,
      decVec F.dec n ((vecsL F n N).getD i []) = y := fun y => by
    obtain ⟨i, hi, h⟩ := mem_vecsL hF hN y
    exact ⟨i, by rw [length_vecsL]; exact hi, h⟩
  have hiso : isoL F n N sig B G =
      (searchL (mkPar F n sig B G (vecsL F n N) [])).map (matOfCols n) := rfl
  rw [hiso]
  cases hs : searchL (mkPar F n sig B G (vecsL F n N) []) with
  | none =>
    rintro ⟨P, hP⟩
    rw [decMat_eq_gMat] at hP
    obtain ⟨cols, hcols⟩ := searchL_complete (pre := []) hF h2 hσ hsl hB hc hG hvs
      ⟨P, hP, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩ (Nat.zero_le n)
    rw [hs] at hcols
    cases hcols
  | some cols =>
    obtain ⟨-, hg, -⟩ := searchL_sound (pre := []) hF hσ hsl
      (fun i hi => absurd hi (Nat.not_lt_zero _)) (Nat.zero_le n) hs
    show conjT σ (decMat F.dec n n (matOfCols n cols)) * _ * decMat F.dec n n (matOfCols n cols) = _
    rw [decMat_matOfCols, sound hg, decMat_eq_gMat]


omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem mem_gensL {A : FMat} : A ∈ gensL F n N sig B ↔
    ∃ k < n, ∃ v ∈ vecsL F n N, candL F n sig B (vecsL F n N) k v = some A := by
  simp only [gensL, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨o, ⟨⟨k, hk, v, hv, rfl⟩, hsome⟩, rfl⟩
    obtain ⟨A', hA'⟩ := Option.isSome_iff_exists.1 hsome
    exact ⟨k, hk, v, hv, by rw [hA']; rfl⟩
  · rintro ⟨k, hk, v, hv, h⟩
    exact ⟨_, ⟨⟨k, hk, v, hv, rfl⟩, by rw [h]; rfl⟩, by rw [h]; rfl⟩

include hF in
/-- Every generator found is an invertible isometry of `B`; it fixes `e_0, …, e_{k-1}` and has
the column `k` it was found from. -/
theorem candL_spec {σ : F.K →+* F.K} (hσ : SigOK F sig σ) (hsl : ∀ e ∈ sig, e.length ≤ F.deg)
    (hB : IsUnit (decMat F.dec n n B)) {k : ℕ} (hk : k < n) {v : FVec} {A : FMat}
    (h : candL F n sig B (vecsL F n N) k v = some A) :
    IsUnit (decMat F.dec n n A) ∧
      conjT σ (decMat F.dec n n A) * decMat F.dec n n B * decMat F.dec n n A =
        decMat F.dec n n B ∧
      (∀ i (hi : i < n), i < k → (decMat F.dec n n A).col ⟨i, hi⟩ = Pi.single ⟨i, hi⟩ 1) ∧
      (decMat F.dec n n A).col ⟨k, hk⟩ = decVec F.dec n v := by
  unfold candL at h
  split_ifs at h with hok
  obtain ⟨cols, hcols, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [okL_iff hF hσ hsl, length_unitsL] at hok
  have hpre : GramOK σ (decMat F.dec n n B) (ent F B) (fam F n (unitsL n k ++ [v]))
      (unitsL n k ++ [v]).length := by
    rw [fam_append, length_unitsL, List.length_append, length_unitsL, List.length_singleton]
    exact gramOK_snoc (gramOK_unitsL σ hk.le) hok
  have hlen : (unitsL n k ++ [v]).length = k + 1 := by
    rw [List.length_append, length_unitsL, List.length_singleton]
  obtain ⟨-, hg, hpref⟩ := searchL_sound hF hσ hsl hpre (by rw [hlen]; exact hk) hcols
  have hiso := sound hg
  rw [← decMat_eq_gMat] at hiso
  rw [decMat_matOfCols]
  refine ⟨isUnit_of_gram (Gf := ent F B) (by rw [hiso, decMat_eq_gMat])
      (by rw [← decMat_eq_gMat]; exact hB), hiso, fun i hi hik => ?_, ?_⟩
  · funext r
    change fam F n cols i r = _
    rw [hpref i (by rw [hlen]; omega), fam_append_lt n _ _ (by rw [length_unitsL]; exact hik),
      fam_unitsL hk.le hik]
  · funext r
    change fam F n cols k r = _
    rw [hpref k (by rw [hlen]; omega), fam_append, length_unitsL, snocF, ite_eq_left rfl]

include hF in
/-- **The generators**: `gensL` lists invertible isometries of `B` that generate the isometry
group of `B`. -/
theorem gensL_spec [Fintype F.K] (h2 : (2 : F.K) ≠ 0) {σ : F.K →+* F.K}
    (hσ : SigOK F sig σ) (hsl : ∀ e ∈ sig, e.length ≤ F.deg) (hN : F.p ^ (n * F.deg) ≤ N)
    (hB : IsUnit (decMat F.dec n n B)) {c : F.K}
    (hc : conjT σ (decMat F.dec n n B) = c • decMat F.dec n n B) :
    ∃ gs : List (Matrix (Fin n) (Fin n) F.K)ˣ,
      List.Forall₂ (fun (A : FMat) (g : (Matrix (Fin n) (Fin n) F.K)ˣ) => decMat F.dec n n A = g)
        (gensL F n N sig B) gs ∧
      (∀ g ∈ gs, conjT σ (g : Matrix (Fin n) (Fin n) F.K) * decMat F.dec n n B *
        (g : Matrix (Fin n) (Fin n) F.K) = decMat F.dec n n B) ∧
      ∀ g : (Matrix (Fin n) (Fin n) F.K)ˣ,
        conjT σ (g : Matrix (Fin n) (Fin n) F.K) * decMat F.dec n n B *
          (g : Matrix (Fin n) (Fin n) F.K) = decMat F.dec n n B →
        g ∈ Subgroup.closure {v | v ∈ gs} := by
  classical
  have hgen : ∀ A ∈ gensL F n N sig B, IsUnit (decMat F.dec n n A) ∧
      conjT σ (decMat F.dec n n A) * decMat F.dec n n B * decMat F.dec n n A =
        decMat F.dec n n B := fun A hA => by
    obtain ⟨k, hk, v, -, h⟩ := mem_gensL.1 hA
    obtain ⟨h1, h2, -⟩ := candL_spec hF hσ hsl hB hk h
    exact ⟨h1, h2⟩
  let toU : FMat → (Matrix (Fin n) (Fin n) F.K)ˣ := fun A =>
    if h : IsUnit (decMat F.dec n n A) then h.unit else 1
  have htoU : ∀ A ∈ gensL F n N sig B, ((toU A : (Matrix (Fin n) (Fin n) F.K)ˣ) :
      Matrix (Fin n) (Fin n) F.K) = decMat F.dec n n A := fun A hA => by
    simp only [toU, dite_eq_left (hgen A hA).1, IsUnit.unit_spec]
  refine ⟨(gensL F n N sig B).map toU, ?_, ?_, ?_⟩
  · rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun A hA => (htoU A hA).symm
  · intro g hg
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hg
    rw [htoU A hA]
    exact (hgen A hA).2
  · intro g hg
    have hBg : IsUnit (gMat n (ent F B)) := by rw [← decMat_eq_gMat]; exact hB
    refine closure_of_chain _ (fun t ht => ?_) (fun k hk g hg hfix => ?_) g hg
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 ht
      rw [htoU A hA]
      exact (hgen A hA).2
    · set vb := (g : Matrix (Fin n) (Fin n) F.K).col ⟨k, hk⟩
      obtain ⟨iv, hiv, hvv⟩ := mem_vecsL hF hN vb
      set v := (vecsL F n N).getD iv []
      have hgG : conjT σ (g : Matrix (Fin n) (Fin n) F.K) * decMat F.dec n n B *
          (g : Matrix (Fin n) (Fin n) F.K) = gMat n (ent F B) := by rw [hg, decMat_eq_gMat]
      have hcolu : ∀ i (hi : i < n), i < k →
          (g : Matrix (Fin n) (Fin n) F.K).col ⟨i, hi⟩ = fam F n (unitsL n k) i :=
        fun i hi hik => by rw [hfix i hi hik, fam_unitsL hk.le hik]
      have hcand := cand_of_ext hBg hgG hk hcolu
      have hok : okL F n sig B B (unitsL n k) v = true := by
        rw [okL_iff hF hσ hsl, length_unitsL, hvv]
        exact hcand
      have hvs : ∀ y : Fin n → F.K, ∃ i < (vecsL F n N).length,
          decVec F.dec n ((vecsL F n N).getD i []) = y := fun y => by
        obtain ⟨i, hi, h⟩ := mem_vecsL hF hN y
        exact ⟨i, by rw [length_vecsL]; exact hi, h⟩
      have hlen : (unitsL n k ++ [v]).length = k + 1 := by
        rw [List.length_append, length_unitsL, List.length_singleton]
      have hext : Ext σ (decMat F.dec n n B) (ent F B) (fam F n (unitsL n k ++ [v]))
          (unitsL n k ++ [v]).length := by
        refine ⟨g, hgG, fun i hi hik => ?_⟩
        rw [hlen] at hik
        rw [fam_append, length_unitsL, snocF]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hik with hik' | rfl
        · rw [ite_eq_right hik'.ne]; exact hcolu i hi hik'
        · rw [ite_eq_left rfl, hvv]
      obtain ⟨cols, hcols⟩ := searchL_complete hF h2 hσ hsl hB hc hB hvs hext
        (by rw [hlen]; exact hk)
      have hcandL : candL F n sig B (vecsL F n N) k v = some (matOfCols n cols) := by
        unfold candL
        rw [ite_eq_left hok]
        exact congrArg (Option.map (matOfCols n)) hcols
      have hvmem : v ∈ vecsL F n N := by
        have : iv < (vecsL F n N).length := by rw [length_vecsL]; exact hiv
        rw [show v = (vecsL F n N)[iv] from List.getD_eq_getElem _ _ this]
        exact List.getElem_mem this
      have hmem : matOfCols n cols ∈ gensL F n N sig B := mem_gensL.2 ⟨k, hk, v, hvmem, hcandL⟩
      obtain ⟨-, -, hfixA, hkA⟩ := candL_spec hF hσ hsl hB hk hcandL
      refine ⟨toU (matOfCols n cols), List.mem_map_of_mem hmem, fun i hi hik => ?_, ?_⟩
      · rw [htoU _ hmem]; exact hfixA i hi hik
      · rw [htoU _ hmem, hkA, hvv]

include hF in
/-- **The isometry problem is solved by `formL`** (`linear:represented-algebra-outputs`). -/
theorem formL_spec [Fintype F.K] (h2 : (2 : F.K) ≠ 0) {σ : F.K →+* F.K}
    (hσ : SigOK F sig σ) (hsl : ∀ e ∈ sig, e.length ≤ F.deg) (hN : F.p ^ (n * F.deg) ≤ N)
    (hB : IsUnit (decMat F.dec n n B)) {c : F.K}
    (hc : conjT σ (decMat F.dec n n B) = c • decMat F.dec n n B)
    (hG : IsUnit (decMat F.dec n n G)) :
    (match (formL F n N sig B G).1 with
      | none => ¬∃ P : Matrix (Fin n) (Fin n) F.K,
          conjT σ P * decMat F.dec n n B * P = decMat F.dec n n G
      | some P => conjT σ (decMat F.dec n n P) * decMat F.dec n n B * decMat F.dec n n P =
          decMat F.dec n n G) ∧
    ∃ gs : List (Matrix (Fin n) (Fin n) F.K)ˣ,
      List.Forall₂ (fun (A : FMat) (g : (Matrix (Fin n) (Fin n) F.K)ˣ) => decMat F.dec n n A = g)
        (formL F n N sig B G).2 gs ∧
      (∀ g ∈ gs, conjT σ (g : Matrix (Fin n) (Fin n) F.K) * decMat F.dec n n B *
        (g : Matrix (Fin n) (Fin n) F.K) = decMat F.dec n n B) ∧
      ∀ g : (Matrix (Fin n) (Fin n) F.K)ˣ,
        conjT σ (g : Matrix (Fin n) (Fin n) F.K) * decMat F.dec n n B *
          (g : Matrix (Fin n) (Fin n) F.K) = decMat F.dec n n B →
        g ∈ Subgroup.closure {v | v ∈ gs} :=
  ⟨isoL_spec hF h2 hσ hsl hN hB hc hG, gensL_spec hF h2 hσ hsl hN hB hc⟩


end Spec

end GroupIso.W8ClOdd
