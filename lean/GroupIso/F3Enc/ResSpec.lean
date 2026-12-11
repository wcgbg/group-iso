import GroupIso.F3Enc.ResDefs
import GroupIso.F3Enc.ResMath
import GroupIso.MTC.Alg.W4.Apply

/-!
# Restriction of scalars of a degree-one instance: decoding

Supporting lemmas for `thm:deg1` (`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`) over `F_q` in the original group encoding
(`prelim:group-encoding`). The list-level construction of `ResDefs.lean` decodes to the mathematics of
`ResMath.lean`:

* `phiL_eq`, `kindsT_getD`, `decVec_resVec`: `resVec` decodes to the `F_p`-linear map `PhiL`;
* `PhiL_injective`: `PhiL` is injective;
* `PhiL_mulVec`: `PhiL` intertwines the actions on `Z` and on its restriction;
* `spanVecs_resSpan`: `resSpan` spans the image of the `F_q`-span.
-/

namespace GroupIso.F3Enc

open GroupIso.FqLA GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.W3Eval Matrix Finset
open scoped Pointwise

variable {F : FieldPres}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

/-! ### Shapes and kinds -/

theorem ofShT_resShapeT (f : ℕ) (Z : TensorShape) :
    ofShT (resShapeT f (toShT Z)) = resShape f Z := by
  induction Z with
  | nil => rfl
  | cons c Z ih =>
    simp only [toShT, ofShT, resShapeT, resShape, List.map_cons, List.flatMap_cons,
      List.map_append] at ih ⊢
    rw [ih]
    congr 1
    cases c with
    | nil => simp [rc]
    | cons t c => simp [rc, ofT, toT]

theorem cdimT_eq (dims : List ℕ) {c : Component} (hc : c.length ≤ 1) :
    cdimT dims (c.map toT) = compDim (fun i => dims.getD i 0) c := by
  match c, hc with
  | [], _ => simp [cdimT, compDim]
  | [t], _ => simp [cdimT, compDim, toT]

theorem headD_toT (c : Component) :
    (c.map toT).headD ft0 = toT (c.headD ⟨0, false, 0⟩) := by
  cases c <;> rfl

theorem kindsT_getD (dims : List ℕ) (Z : TensorShape) (hZ : ∀ c ∈ Z, c.length ≤ 1) {s : ℕ}
    (hs : s < shapeDim (fun i => dims.getD i 0) Z) :
    (kindsT dims (toShT Z)).getD s ft0 = toT (kindAt (fun i => dims.getD i 0) Z s) := by
  induction Z generalizing s with
  | nil => simp [shapeDim] at hs
  | cons c Z ih =>
    have hc := hZ c (List.mem_cons_self ..)
    have e : kindsT dims (toShT (c :: Z)) =
        List.replicate (compDim (fun i => dims.getD i 0) c) (toT (c.headD ⟨0, false, 0⟩)) ++
          kindsT dims (toShT Z) := by
      simp only [kindsT, toShT, List.map_cons, List.flatMap_cons, cdimT_eq dims hc, headD_toT]
    rw [e, kindAt]
    rw [Deg2.W3Eval.shapeDim_cons] at hs
    by_cases h : s < compDim (fun i => dims.getD i 0) c
    · rw [ite_eq_left h, List.getD_eq_getElem _ _ (by simpa using Nat.lt_of_lt_of_le h (by simp)),
        List.getElem_append_left (by simpa using h), List.getElem_replicate]
    · rw [ite_eq_right h, List.getD_append_right _ _ _ _ (by simpa using not_lt.mp h), List.length_replicate,
        ih (fun c' hc' => hZ c' (List.mem_cons_of_mem _ hc')) (by omega)]

/-! ### Entries -/

theorem phiL_eq (hF : F.Valid) (t : Factor) (e : FElt) {k : ℕ} (hk : k < F.deg) :
    ((phiL F (toT t) e k : ℕ) : ZMod F.p) = phi hF t (F.dec e) k := by
  have hd := hF.deg_pos
  have hs : sinv t.twist (F.dec e) = F.dec (MTC.Alg.frobE F e ((F.deg - 1) * t.twist)) := by
    rw [W4MTC.dec_frobE hF]; rfl
  unfold phiL phi toT
  cases t.dual
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [crd_apply hF hk, hs, coord_dec hF]
  · simp only [↓reduceIte]
    rw [crd_apply hF hd, hs, ← dec_replicate_append, coord_dec hF]
    cases red F (List.replicate k 0 ++ MTC.Alg.frobE F e ((F.deg - 1) * t.twist)) <;> rfl

/-! ### The coordinate map -/

theorem vv_add {R : Type*} [AddCommMonoid R] {n : ℕ} (v w : Fin n → R) (s : ℕ) :
    vv (v + w) s = vv v s + vv w s := by
  unfold vv; split <;> simp

theorem vv_smul' {n : ℕ} (c : ZMod F.p) (v : Fin n → F.K) (s : ℕ) :
    vv (c • v) s = c • vv v s := by
  unfold vv; split <;> simp

/-- **The coordinate map** `F_q^D → F_p^N` (`N = D f`), as an `F_p`-linear map. -/
noncomputable def PhiL (hF : F.Valid) (d : ℕ → ℕ) (Z : TensorShape) (D N : ℕ) :
    (Fin D → F.K) →ₗ[ZMod F.p] (Fin N → ZMod F.p) where
  toFun v u := PhiN hF d Z (vv v) u
  map_add' v w := funext fun u => by simp only [PhiN, vv_add, phi_add hF, Pi.add_apply]
  map_smul' c v := funext fun u => by
    simp only [PhiN, vv_smul', phi_smul hF, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

variable (hF : F.Valid) {d : ℕ → ℕ} {Z : TensorShape} {D N : ℕ}
include hF

theorem PhiL_apply (v : Fin D → F.K) (u : Fin N) : PhiL hF d Z D N v u = PhiN hF d Z (vv v) u :=
  rfl

theorem vv_PhiL (hN : N = D * F.deg) (v : Fin D → F.K) (u : ℕ) :
    vv (PhiL hF d Z D N v) u = PhiN hF d Z (vv v) u := by
  have hdeg := hF.deg_pos
  by_cases hu : u < N
  · rw [vv, dite_eq_left hu]; rfl
  · rw [vv, dite_eq_right hu, PhiN, vv, dite_eq_right (by
      intro h; exact hu (by have := (Nat.div_lt_iff_lt_mul hdeg).1 h; omega)), phi_zero hF]

theorem PhiL_injective (hN : N = D * F.deg) : Function.Injective (PhiL hF d Z D N) := by
  have hdeg := hF.deg_pos
  refine (injective_iff_map_eq_zero _).2 fun v hv => funext fun s => ?_
  refine phi_inj hF (kindAt d Z s) fun k hk => ?_
  have hlt : (s : ℕ) * F.deg + k < N := by
    rw [hN]
    calc (s : ℕ) * F.deg + k < (s + 1) * F.deg := by rw [Nat.succ_mul]; omega
      _ ≤ D * F.deg := Nat.mul_le_mul_right _ s.isLt
  have := congrFun hv ⟨_, hlt⟩
  rw [PhiL_apply, PhiN] at this
  have e1 : ((s : ℕ) * F.deg + k) / F.deg = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hdeg, Nat.div_eq_of_lt hk, zero_add]
  have e2 : ((s : ℕ) * F.deg + k) % F.deg = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  simp only [e1, e2, vv_fin] at this
  exact this

/-- **The coordinate map intertwines** the actions on `Z` over `F_q` and on its restriction. -/
theorem PhiL_mulVec {d' : ℕ → ℕ} (hd : ∀ i, d i * F.deg = d' i)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) F.K) (hM : ∀ i, IsUnit (M i))
    (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) (ZMod F.p))
    (hM' : ∀ i, M' i = reindex (finCongr (hd i)) (finCongr (hd i)) (Rm hF (M i)))
    (hZ : ∀ c ∈ Z, c.length ≤ 1) {Z' : TensorShape} (hZ' : Z' = resShape F.deg Z)
    (v : Fin (shapeDim d Z) → F.K) :
    PhiL hF d Z (shapeDim d Z) (shapeDim d' Z') (shapeMat F.p d M Z *ᵥ v) =
      shapeMat F.p d' M' Z' *ᵥ PhiL hF d Z (shapeDim d Z) (shapeDim d' Z') v := by
  subst hZ'
  have hN : shapeDim d' (resShape F.deg Z) = shapeDim d Z * F.deg :=
    shapeDim_resShape (fun i => (hd i).symm) hZ
  have hL : actN (shapeMat F.p d M Z) (vv v) = vv (shapeMat F.p d M Z *ᵥ v) :=
    funext fun s => (vv_mulVec' _ v s).symm
  have key : ∀ k : ℕ, vv (PhiL hF d Z (shapeDim d Z) (shapeDim d' (resShape F.deg Z))
      (shapeMat F.p d M Z *ᵥ v)) k =
      vv (shapeMat F.p d' M' (resShape F.deg Z) *ᵥ
        PhiL hF d Z (shapeDim d Z) (shapeDim d' (resShape F.deg Z)) v) k := by
    intro k
    rw [vv_mulVec', vv_PhiL hF hN, show vv (PhiL hF d Z (shapeDim d Z)
      (shapeDim d' (resShape F.deg Z)) v) = PhiN hF d Z (vv v) from funext (vv_PhiL hF hN v),
      actN_shape hF hd M M' hM hM' Z hZ, hL]
  funext u
  simpa using key u

/-! ### Vectors and spans -/

variable {ks : List FT}

theorem decFp_resVec (hks : ∀ s < D, ks.getD s ft0 = toT (kindAt d Z s)) {u : ℕ}
    (hu : u < D * F.deg) (v : FVec) :
    decFp F.p ((resVec F ks v).getD u []) = PhiN hF d Z (vv (decVec F.dec D v)) u := by
  have hdeg := hF.deg_pos
  have hs : u / F.deg < D := (Nat.div_lt_iff_lt_mul hdeg).2 hu
  rw [PhiN, vv, dite_eq_left hs]
  simp only [decVec]
  by_cases hv : u < v.length * F.deg
  · rw [resVec, getD_map_range _ _ _ hv, decFp_singleton, hks _ hs,
      phiL_eq hF _ _ (Nat.mod_lt _ hdeg)]
  · have hl : v.length ≤ u / F.deg := (Nat.le_div_iff_mul_le hdeg).2 (not_lt.mp hv)
    rw [List.getD_eq_default _ _ (by simpa [resVec] using not_lt.mp hv),
      List.getD_eq_default _ _ hl, dec_nil, phi_zero hF]
    simp [decFp]

theorem decVec_resVec (hks : ∀ s < D, ks.getD s ft0 = toT (kindAt d Z s)) (hN : N = D * F.deg)
    (v : FVec) : decVec (decFp F.p) N (resVec F ks v) = PhiL hF d Z D N (decVec F.dec D v) := by
  funext u
  rw [PhiL_apply, ← decFp_resVec hF hks (hN ▸ u.isLt) v]
  rfl

theorem spanVecs_resSpan (hks : ∀ s < D, ks.getD s ft0 = toT (kindAt d Z s)) (hN : N = D * F.deg)
    (vs : List FVec) :
    spanVecs (decFp F.p) N (resSpan F ks vs) =
      ((spanVecs F.dec D vs).restrictScalars (ZMod F.p)).map (PhiL hF d Z D N) := by
  have hset : {w | ∃ g ∈ resSpan F ks vs, decVec (decFp F.p) N g = w} =
      (PhiL hF d Z D N) '' (Set.range (powBasis hF) • {w | ∃ v ∈ vs, decVec F.dec D v = w}) := by
    ext w
    simp only [resSpan, List.mem_flatMap, List.mem_map, List.mem_range, Set.mem_ofPred_eq,
      Set.mem_image, Set.mem_smul, Set.mem_range]
    constructor
    · rintro ⟨g, ⟨v, hv, k, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨⟨k, hk⟩, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩,
        by rw [decVec_resVec hF hks hN, decVec_shiftVec, powBasis_apply]⟩
    · rintro ⟨x, ⟨a, ⟨k, rfl⟩, b, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, k, k.isLt, rfl⟩,
        by rw [decVec_resVec hF hks hN, decVec_shiftVec, powBasis_apply]⟩
  rw [spanVecs, hset, Submodule.span_image, spanVecs,
    Submodule.span_smul_of_span_eq_top (powBasis hF).span_eq]

theorem mem_map_PhiL_iff (hN : N = D * F.deg) (P : Submodule F.K (Fin D → F.K))
    (v : Fin D → F.K) :
    PhiL hF d Z D N v ∈ (P.restrictScalars (ZMod F.p)).map (PhiL hF d Z D N) ↔ v ∈ P := by
  constructor
  · rintro ⟨w, hw, he⟩
    rwa [← PhiL_injective hF hN he]
  · intro h
    exact Submodule.mem_map_of_mem (p := P.restrictScalars (ZMod F.p)) h

end GroupIso.F3Enc
