import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Defs
import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Pen

/-!
# The unbalanced one-pair pattern: decoding the lists

The lists of `TTI2/Deep/W17Unbal/Defs.lean` decode to the pencil of
`TTI2/Deep/W17Unbal/Pen.lean` (`tensor:g7-unbalanced-pairing`):

* `decMat_conM`, `decMat_qM`, `decMat_penM`: the listed matrices of `T(v, -)`, of `Q(v, -)` and of
  `D̃_v`;
* `matS_penMs`, `wB_spec`: the padded pencil members span `ι 𝓑_T π`, so `wB` is the canonical
  subspace `W` of `𝓑_T` (`tensor:g7-canonical-boundary`);
* `eL_spec`: `eL` spans `E = 𝓑_T(W)`; `e0B_spec`: `e0B` spans `E_0 = E ∩ (C ⊕ 0)` (`tensor:g7-unbalanced-pairing`), computed as `(E^⊥)^⊥` restricted to `C`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Unbal

open Matrix Module
open GroupIso.ThreeTensor (img bnum IsSmallestMin)
open GroupIso.ThreeTensor.TTI (rootShape foldl_mod_cast list_sum_range)
open GroupIso.W4Deep (Tri eG eG_val)
open GroupIso.W9Deep (othJ othL)
open GroupIso.GroupIsoSec.ModAlg (velt getD_map_range)
open GroupIso.W12T (padM xPerp mvR matS decSet postS compS πL ιL perp mem_perp xPerp_spec)

section Entries

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
theorem decFp_getD' (v : FVec) (i : ℕ) : decFp p (v.getD i []) = (velt v i : ZMod p) := rfl

theorem conEnt_dec (d : ℕ → ℕ) {i : ℕ} (hi : i < 3) (v T : FVec) (r : Fin (d i))
    (c : Fin (d (othL i))) :
    (conEnt p (d (othJ i)) (d 1) (d 2) i v T r c : ZMod p) =
      con d hi (decVec (decFp p) (d (othJ i)) v) (decVec (decFp p) (shapeDim d rootShape) T) r c := by
  rw [conEnt, show max p 1 = p from max_eq_left (Nat.one_le_iff_ne_zero.2 (NeZero.ne p)),
    foldl_mod_cast, Nat.cast_zero, zero_add, list_sum_range]
  simp only [Nat.cast_mul, con, decVec]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [decFp_getD', decFp_getD', eG_val]
  rfl

theorem qEnt_dec (dj dl : ℕ) (v η : FVec) (c : Fin dl) :
    (qEnt p dj dl v η c : ZMod p) =
      ∑ s : Fin dj, decVec (decFp p) dj v s * decVec (decFp p) (dj * dl) η (finProdFinEquiv (s, c)) := by
  rw [qEnt, show max p 1 = p from max_eq_left (Nat.one_le_iff_ne_zero.2 (NeZero.ne p)),
    foldl_mod_cast, Nat.cast_zero, zero_add, list_sum_range]
  simp only [Nat.cast_mul, decVec]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [decFp_getD', decFp_getD', finProdFinEquiv_apply_val]

end Entries

section Eta

variable {p : ℕ}

/-- The decoded pairings of a list. -/
noncomputable def etaF (I : QTMTInst) (i : ℕ) (ηs : List FVec) :
    Fin ηs.length → Fin (I.d (othJ i) * I.d (othL i)) → ZMod p :=
  fun k => decVec (decFp p) (I.d (othJ i) * I.d (othL i)) (ηs.getD k [])

theorem etaF_eq (I : QTMTInst) (i : ℕ) (ηs : List FVec) (k : Fin ηs.length) :
    etaF (p := p) I i ηs k = decVec (decFp p) (I.d (othJ i) * I.d (othL i)) ηs[(k : ℕ)] := by
  rw [etaF, List.getD_eq_getElem _ _ k.2]

end Eta

section Dec

variable {p : ℕ} [Fact p.Prime] {I : QTMTInst} (hp : I.field.p = p)
include hp

theorem decMat_conM {i : ℕ} (hi : i < 3) (v T : FVec) :
    decMat (decFp p) (I.d i) (I.d (othL i)) (conM I i v T) =
      con I.d hi (decVec (decFp p) (I.d (othJ i)) v)
        (decVec (decFp p) (shapeDim I.d rootShape) T) := by
  subst hp
  ext r c
  simp only [decMat, conM]
  rw [getD_map_range _ _ _ r.2, getD_map_range _ _ _ c.2]
  exact conEnt_dec I.d hi v T r c

theorem decMat_qM {i : ℕ} (ηs : List FVec) (v : FVec) :
    decMat (decFp p) ηs.length (I.d (othL i)) (qM I i ηs v) =
      qmat (etaF I i ηs) (decVec (decFp p) (I.d (othJ i)) v) := by
  subst hp
  ext k c
  have hrow : (qM I i ηs v).getD k [] = (List.range (I.d (othL i))).map fun c =>
      [qEnt I.field.p (I.d (othJ i)) (I.d (othL i)) v (ηs.getD k []) c] := by
    simp [qM, List.getD_eq_getElem?_getD, k.2]
  simp only [decMat, qmat, qrow, etaF]
  rw [hrow, getD_map_range _ _ _ c.2]
  exact qEnt_dec _ _ v _ c

/-- **The listed pencil member decodes to `D̃_v`.** -/
theorem decMat_penM {i : ℕ} (hi : i < 3) (ηs : List FVec) (v T : FVec) :
    decMat (decFp p) (I.d i + ηs.length) (I.d (othL i)) (penM I i ηs v T) =
      pen hi (decVec (decFp p) (shapeDim I.d rootShape) T) (etaF I i ηs)
        (decVec (decFp p) (I.d (othJ i)) v) := by
  have hc := decMat_conM hp hi v T
  have hq := decMat_qM hp (i := i) ηs v
  have hlen : (conM I i v T).length = I.d i := by simp [conM]
  ext r c
  refine Fin.addCases (fun a => ?_) (fun k => ?_) r
  · rw [pen_castAdd, ← hc]
    simp only [decMat, penM, Fin.val_castAdd]
    rw [List.getD_append _ _ _ _ (by rw [hlen]; exact a.2)]
  · rw [pen_natAdd, ← hq]
    simp only [decMat, penM, Fin.val_natAdd]
    rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

end Dec

/-! ### The canonical pair -/

section Canon

open GroupIso.W16Jz (bB)

variable {p : ℕ} [Fact p.Prime] {C : ℕ} {I : QTMTInst} (hp : I.field.p = p) (hi : uIdx C I < 3)
include hp hi

/-- The pencil members at the unit vectors decode to `D̃_{e_s}`. -/
theorem decMat_penMs (T : FVec) :
    {M | ∃ B ∈ penMs C I T, decMat (decFp p) (nR C I) (I.d (othL (uIdx C I))) B = M} =
      Set.range fun s : Fin (I.d (othJ (uIdx C I))) =>
        pen hi (decVec (decFp p) (shapeDim I.d rootShape) T) (etaF I (uIdx C I) (bB C I (uIdx C I)))
          (Pi.single s 1) := by
  ext M
  simp only [penMs, List.mem_map, List.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨⟨s, hs⟩, ?_⟩
    rw [decMat_penM hp hi, GroupIso.Deg2.Alg2.FpA.decVec_unitV _ _ hs]
  · rintro ⟨s, rfl⟩
    refine ⟨_, ⟨s, s.2, rfl⟩, ?_⟩
    rw [decMat_penM hp hi, GroupIso.Deg2.Alg2.FpA.decVec_unitV _ _ s.2]

/-- **The padded pencil space is `ι 𝓑_T π`.** -/
theorem matS_penMs (T : FVec) :
    matS (decSet p (nP C I) ((penMs C I T).map (padM (nP C I) (nR C I) (I.d (othL (uIdx C I)))))) =
      postS (compS (penS hi (decVec (decFp p) (shapeDim I.d rootShape) T)
          (etaF I (uIdx C I) (bB C I (uIdx C I)))) (πL (I.d (othL (uIdx C I))) (nR C I)))
        (ιL (I.d (othL (uIdx C I))) (nR C I)) := by
  set L := penS hi (decVec (decFp p) (shapeDim I.d rootShape) T) (etaF I (uIdx C I) (bB C I (uIdx C I)))
    with hLdef
  set F := (LinearMap.llcomp (ZMod p) (Fin (I.d (othL (uIdx C I)) + nR C I) → ZMod p)
    (Fin (nR C I) → ZMod p) _ (ιL (I.d (othL (uIdx C I))) (nR C I))).comp
      (LinearMap.lcomp (ZMod p) (Fin (nR C I) → ZMod p) (πL (I.d (othL (uIdx C I))) (nR C I)))
  have hpost : postS (compS L (πL (I.d (othL (uIdx C I))) (nR C I)))
      (ιL (I.d (othL (uIdx C I))) (nR C I)) = L.map F := by
    rw [postS, compS, Submodule.map_comp]
  rw [hpost, hLdef, penS_eq_span, Submodule.map_span, matS]
  congr 1
  ext A
  simp only [Set.mem_image, decSet, Set.mem_ofPred_eq, List.mem_map, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, rfl⟩
    have hB' : decMat (decFp p) (nR C I) (I.d (othL (uIdx C I))) B ∈
        {M | ∃ B ∈ penMs C I T, decMat (decFp p) (nR C I) (I.d (othL (uIdx C I))) B = M} :=
      ⟨B, hB, rfl⟩
    rw [decMat_penMs hp hi] at hB'
    obtain ⟨s, hs⟩ := hB'
    refine ⟨_, ⟨s, rfl⟩, ?_⟩
    rw [GroupIso.W12T.toLin'_padM, ← hs]
    rfl
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    have hs : pen hi (decVec (decFp p) (shapeDim I.d rootShape) T)
        (etaF I (uIdx C I) (bB C I (uIdx C I))) (Pi.single s 1) ∈
        {M | ∃ B ∈ penMs C I T, decMat (decFp p) (nR C I) (I.d (othL (uIdx C I))) B = M} := by
      rw [decMat_penMs hp hi]; exact ⟨s, rfl⟩
    obtain ⟨B, hB, hBe⟩ := hs
    refine ⟨_, ⟨_, ⟨B, hB, rfl⟩, rfl⟩, ?_⟩
    rw [GroupIso.W12T.toLin'_padM, hBe]
    rfl

/-- **`W` is the canonical subspace of `𝓑_T`** (`tensor:g7-canonical-boundary`),
for an algorithm `can` of the canonical subspace and `p^{d_l + d_i + n} ≤ budget`. -/
theorem wB_spec {can : ℕ × ℕ × ℕ × List FMat → List FVec}
    (hcan : ∀ (q n budget : ℕ) (Ms : List FMat) [Fact q.Prime], q ^ n ≤ budget →
      IsSmallestMin (matS (decSet q n Ms)) (spanVecs (decFp q) n (can (q, n, budget, Ms))))
    (hb : p ^ nP C I ≤ I.budget) (T : FVec) :
    IsSmallestMin (penS hi (decVec (decFp p) (shapeDim I.d rootShape) T)
        (etaF I (uIdx C I) (bB C I (uIdx C I))))
      (spanVecs (decFp p) (I.d (othL (uIdx C I))) (wB can C I T)) := by
  have h := hcan p (nP C I) I.budget
    ((penMs C I T).map (padM (nP C I) (nR C I) (I.d (othL (uIdx C I))))) hb
  rw [matS_penMs hp hi, GroupIso.W12T.isSmallestMin_post (GroupIso.W12T.ιL_injective _ _)] at h
  have h2 := GroupIso.W12T.isSmallestMin_comp_surj (GroupIso.W12T.πL_surjective _ _) h
  rw [wB, hp, GroupIso.W12T.spanVecs_take (I.d (othL (uIdx C I))) (nR C I)]
  exact h2

/-- **`E = 𝓑_T(W)`.** -/
theorem eL_spec (T : FVec) (W : List FVec) :
    spanVecs (decFp p) (nR C I) (eL C I T W) =
      img (penS hi (decVec (decFp p) (shapeDim I.d rootShape) T)
        (etaF I (uIdx C I) (bB C I (uIdx C I))))
        (spanVecs (decFp p) (I.d (othL (uIdx C I))) W) := by
  have hL : penS hi (decVec (decFp p) (shapeDim I.d rootShape) T)
      (etaF I (uIdx C I) (bB C I (uIdx C I))) =
      matS {M | ∃ B ∈ penMs C I T, decMat (decFp p) (nR C I) (I.d (othL (uIdx C I))) B = M} := by
    rw [penS_eq_span, decMat_penMs hp hi, matS, ← Set.range_comp]
    rfl
  rw [hL, spanVecs, spanVecs, GroupIso.W12T.img_matS]
  congr 1
  ext w
  simp only [eL, List.mem_flatMap, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨B, hB, x, hx, rfl⟩, rfl⟩
    refine ⟨_, ⟨B, hB, rfl⟩, _, ⟨x, hx, rfl⟩, ?_⟩
    rw [hp]
    exact (GroupIso.W12T.decVec_mvR _ _ B x).symm
  · rintro ⟨_, ⟨B, hB, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨_, ⟨B, hB, x, hx, rfl⟩, ?_⟩
    rw [hp]
    exact GroupIso.W12T.decVec_mvR _ _ B x

omit hp hi in
/-- Dot products with a padded vector. -/
theorem dot_ι₁ {a b : ℕ} (w : Fin (a + b) → ZMod p) (e : Fin a → ZMod p) :
    w ⬝ᵥ ι₁ e = (fun x => w (Fin.castAdd b x)) ⬝ᵥ e := by
  simp [dotProduct, Fin.sum_univ_add]

omit [Fact p.Prime] hp hi in
theorem decVec_take' {a b : ℕ} (v : FVec) :
    decVec (decFp p) a (v.take a) = fun x => decVec (decFp p) (a + b) v (Fin.castAdd b x) := by
  funext x
  simp only [decVec, List.getD_eq_getElem?_getD, List.getElem?_take, x.2, ite_true, Fin.val_castAdd]

omit hp hi in
/-- **`(E^⊥)^⊥` restricted to the first block is `E ∩ (C ⊕ 0)`.** -/
theorem perp_take_perp {a b : ℕ} (ws : List FVec)
    (E : Submodule (ZMod p) (Fin (a + b) → ZMod p))
    (hws : spanVecs (decFp p) (a + b) ws = perp E) :
    perp (spanVecs (decFp p) a (ws.map (List.take a))) = E.comap ι₁ := by
  ext e
  rw [mem_perp, Submodule.mem_comap, GroupIso.W12T.mem_iff_dot E (ι₁ e)]
  constructor
  · intro h w hw
    have hw' : w ∈ spanVecs (decFp p) (a + b) ws := by
      rw [hws]; exact fun u hu => by rw [dotProduct_comm]; exact hw u hu
    rw [dot_ι₁]
    have hlin : ∀ w ∈ spanVecs (decFp p) (a + b) ws,
        (fun x => w (Fin.castAdd b x)) ∈ spanVecs (decFp p) a (ws.map (List.take a)) := by
      intro w hw
      have hmap : spanVecs (decFp p) a (ws.map (List.take a)) =
          (spanVecs (decFp p) (a + b) ws).map
            (LinearMap.funLeft (ZMod p) (ZMod p) (Fin.castAdd b)) := by
        rw [spanVecs, spanVecs, Submodule.map_span]
        congr 1
        ext u
        simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨_, ⟨v, hv, rfl⟩, by rw [decVec_take']; rfl⟩
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨_, ⟨v, hv, rfl⟩, by rw [decVec_take']; rfl⟩
      rw [hmap]
      exact ⟨w, hw, rfl⟩
    exact h _ (hlin w hw')
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v, hv, rfl⟩ := hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      have hwE : decVec (decFp p) (a + b) w ∈ perp E := by
        rw [← hws]; exact Submodule.subset_span ⟨w, hw, rfl⟩
      rw [decVec_take', ← dot_ι₁]
      refine h _ fun x hx => ?_
      rw [dotProduct_comm]
      exact hwE x hx
    | zero => exact zero_dotProduct _
    | add x z _ _ hx hz => rw [add_dotProduct, hx, hz, add_zero]
    | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- **`e0B` spans `E_0 = E ∩ (C ⊕ 0)`** (`tensor:g7-unbalanced-pairing`). -/
theorem e0B_spec (T : FVec) (W : List FVec) :
    spanVecs (decFp p) (I.d (uIdx C I)) (e0B C I T W) =
      (img (penS hi (decVec (decFp p) (shapeDim I.d rootShape) T)
        (etaF I (uIdx C I) (bB C I (uIdx C I))))
        (spanVecs (decFp p) (I.d (othL (uIdx C I))) W)).comap ι₁ := by
  rw [e0B, hp, xPerp_spec]
  refine perp_take_perp _ _ ?_
  rw [← eL_spec hp hi T W]
  exact xPerp_spec _ _

end Canon

end GroupIso.W17Unbal
