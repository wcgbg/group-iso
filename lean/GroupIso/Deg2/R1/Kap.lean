import GroupIso.Deg2.R1.Spec

/-!
# Grade labels of the coordinates of a tensor module

`transport:the-induced-flag` (the induced flag of `Z`, filtering one factor at a time, ordered first by the
summand, then lexicographically by the levels). A coordinate `s` of a summand `c = V_1 ⊗ ⋯ ⊗ V_t`
is a tuple of coordinates `(a_1, …, a_t)` (first factor most significant). Given a label
`lf f a < d_f` for every coordinate `a` of every factor `f`, the *grade label* `κ(s)` is the
coordinate of the same summand with the tuple `(lf f_1 a_1, …, lf f_t a_t)` (`kapC`, `kapS`).

* `kapC_lt`, `kapS_lt`: `κ` maps the coordinates of a summand into the same summand;
* `kapC_le_of_mv`, `kapS_le_of_mv`: if every factor matrix has entries only from labels to larger
  labels, the matrix of the tensor module has entries only from `κ` to larger `κ` (so every
  `span{e_s : κ(s) < θ}` is invariant);
* `kapOf_eq`: the computed labels `kapOf` (`Deg2/R1/Defs.lean`) are `κ` on valid calls.
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg

section Abstract

variable (d : ℕ → ℕ) (lf : Factor → ℕ → ℕ)

/-- The grade label of the coordinate `k` of a summand. -/
def kapC : Component → ℕ → ℕ
  | [], _ => 0
  | f :: c, k => lf f (k / compDim d c) * compDim d c + kapC c (k % compDim d c)

/-- The grade label of the coordinate `s` of a tensor module. -/
def kapS : TensorShape → ℕ → ℕ
  | [], _ => 0
  | c :: Z, s => if s < compDim d c then kapC d lf c s else compDim d c + kapS Z (s - compDim d c)

/-- The labels of the coordinates of a factor are coordinates of the factor. -/
def LfLt : Prop := ∀ f a, a < d f.idx → lf f a < d f.idx

variable {d lf}

theorem kapC_lt (h : LfLt d lf) {c : Component} {k : ℕ} (hk : k < compDim d c) :
    kapC d lf c k < compDim d c := by
  induction c generalizing k with
  | nil => simp [kapC, compDim] at hk ⊢
  | cons f c ih =>
    rw [compDim_cons] at hk ⊢
    have hB : 0 < compDim d c := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk; simp at hk
    have hq : k / compDim d c < d f.idx := (Nat.div_lt_iff_lt_mul hB).2 hk
    have h1 := h f _ hq
    have h2 := ih (Nat.mod_lt k hB)
    simp only [kapC]
    calc lf f (k / compDim d c) * compDim d c + kapC d lf c (k % compDim d c)
        < (lf f (k / compDim d c) + 1) * compDim d c := by rw [Nat.succ_mul]; omega
      _ ≤ d f.idx * compDim d c := Nat.mul_le_mul_right _ h1

theorem kapS_lt (h : LfLt d lf) {Z : TensorShape} {s : ℕ} (hs : s < shapeDim d Z) :
    kapS d lf Z s < shapeDim d Z := by
  induction Z generalizing s with
  | nil => simp [shapeDim] at hs
  | cons c Z ih =>
    simp only [shapeDim, List.map_cons, List.sum_cons] at hs ⊢
    simp only [kapS]
    split_ifs with h1
    · exact lt_of_lt_of_le (kapC_lt h h1) (Nat.le_add_right _ _)
    · have := ih (s := s - compDim d c) (by unfold shapeDim; omega)
      unfold shapeDim at this
      omega

/-- `κ` stays in the summand: the coordinates of the summand `c` of `c :: Z` keep their label in
`c`, the others are shifted. -/
theorem kapS_cons (c : Component) (Z : TensorShape) (s : ℕ) :
    kapS d lf (c :: Z) s =
      if s < compDim d c then kapC d lf c s else compDim d c + kapS d lf Z (s - compDim d c) := rfl

variable {p : ℕ} {K : Type*} [CommRing K] {M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K}

/-- **Support of a component matrix**: entries go from a label to a larger label. -/
theorem kapC_le_of_mv (hM : ∀ f a b, mv (factorMat p d M f) a b ≠ 0 → lf f a ≤ lf f b)
    {c : Component} {a b : ℕ} (h : mv (compMat p d M c) a b ≠ 0) :
    kapC d lf c a ≤ kapC d lf c b := by
  induction c generalizing a b with
  | nil => simp [kapC]
  | cons f c ih =>
    have h' : mv (kron (factorMat p d M f) (compMat p d M c)) a b ≠ 0 := h
    rw [mv_kron] at h'
    have h1 := hM f _ _ (left_ne_zero_of_mul h')
    have h2 := ih (right_ne_zero_of_mul h')
    simp only [kapC]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2

/-- **Support of a tensor-module matrix**: entries go from a label to a larger label. -/
theorem kapS_le_of_mv (hM : ∀ f a b, mv (factorMat p d M f) a b ≠ 0 → lf f a ≤ lf f b)
    {Z : TensorShape} {a b : ℕ} (h : mv (shapeMat p d M Z) a b ≠ 0) :
    kapS d lf Z a ≤ kapS d lf Z b := by
  induction Z generalizing a b with
  | nil =>
    exact absurd (mv_of_le_left (1 : Matrix (Fin 0) (Fin 0) K) b (Nat.zero_le a)) h
  | cons c Z ih =>
    have h' : mv (blockSum (compMat p d M c) (shapeMat p d M Z)) a b ≠ 0 := h
    rw [mv_blockSum] at h'
    rw [kapS_cons, kapS_cons]
    by_cases ha : a < compDim d c <;> by_cases hb : b < compDim d c
    · rw [ite_eq_left ha, ite_eq_left hb] at h'
      rw [ite_eq_left ha, ite_eq_left hb]
      exact kapC_le_of_mv hM h'
    · rw [ite_eq_left ha, ite_eq_right hb] at h'
      exact absurd rfl h'
    · rw [ite_eq_right ha, ite_eq_left hb] at h'
      exact absurd rfl h'
    · rw [ite_eq_right ha, ite_eq_right hb] at h'
      rw [ite_eq_right ha, ite_eq_right hb]
      exact Nat.add_le_add_left (ih h') _

end Abstract

/-! ### The computed labels -/

section Computed

variable (dims : List ℕ) (lv : List (List ℕ))

/-- The labels of the factors of a call, as a function on factors. -/
def lfOf (f : Factor) (a : ℕ) : ℕ := lvF dims lv (FpA.toT f) a

/-- The label fold of a summand computes the label within the summand (`srcCL` with the data
`kapD`). -/
theorem srcCL_kapD {c : Component} {k : ℕ} (hk : k < compDim (fun i => dims.getD i 0) c) :
    srcCL ((c.map FpA.toT).map (kapD dims lv)) k =
      kapC (fun i => dims.getD i 0) (lfOf dims lv) c k := by
  induction c generalizing k with
  | nil => rfl
  | cons f c ih =>
    rw [compDim_cons] at hk
    have hB : 0 < compDim (fun i => dims.getD i 0) c :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk; simp at hk
    have hq : k / compDim (fun i => dims.getD i 0) c < dims.getD f.idx 0 :=
      (Nat.div_lt_iff_lt_mul hB).2 hk
    have hpdn : pdn ((c.map FpA.toT).map (kapD dims lv)) = compDim (fun i => dims.getD i 0) c := by
      simp only [pdn, List.map_map]
      rfl
    have hpdo : pdo ((c.map FpA.toT).map (kapD dims lv)) = compDim (fun i => dims.getD i 0) c := by
      simp only [pdo, List.map_map]
      rfl
    simp only [List.map_cons, srcCL, kapC]
    rw [hpdn, hpdo, ih (Nat.mod_lt k hB)]
    congr 2
    simp only [kapD, FpA.toT]
    rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_map, List.getElem_range]
    rfl

theorem dataOK_kapD {c : Component} (hc : 0 < compDim (fun i => dims.getD i 0) c)
    (hlt : ∀ f ∈ c, ∀ a < dims.getD f.idx 0, lvF dims lv (FpA.toT f) a < dims.getD f.idx 0) :
    DataOK ((c.map FpA.toT).map (kapD dims lv)) := by
  intro y hy
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hy
  obtain ⟨f, hf, rfl⟩ := hy
  have hpos : 0 < dims.getD f.idx 0 := by
    by_contra h0
    have h0' : dims.getD f.idx 0 = 0 := by omega
    have : compDim (fun i => dims.getD i 0) c = 0 := by
      unfold compDim
      exact List.prod_eq_zero (List.mem_map.2 ⟨f, hf, h0'⟩)
    omega
  refine ⟨hpos, hpos, fun a ha => ?_⟩
  simp only [kapD, FpA.toT] at ha ⊢
  rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_range]
  exact hlt f hf a ha

theorem kapLoc_eq {c : Component} {D k : ℕ} (hcD : compDim (fun i => dims.getD i 0) c ≤ D)
    (hk : k < compDim (fun i => dims.getD i 0) c)
    (hlt : ∀ f ∈ c, ∀ a < dims.getD f.idx 0, lvF dims lv (FpA.toT f) a < dims.getD f.idx 0) :
    kapLoc (D + 1) dims lv (c.map FpA.toT) k = kapC (fun i => dims.getD i 0) (lfOf dims lv) c k := by
  have hc : 0 < compDim (fun i => dims.getD i 0) c := lt_of_le_of_lt (Nat.zero_le _) hk
  have hd := dataOK_kapD dims lv hc hlt
  have hpdo : pdo ((c.map FpA.toT).map (kapD dims lv)) = compDim (fun i => dims.getD i 0) c := by
    simp only [pdo, List.map_map]
    rfl
  have hpdn : pdn ((c.map FpA.toT).map (kapD dims lv)) = compDim (fun i => dims.getD i 0) c := by
    simp only [pdn, List.map_map]
    rfl
  unfold kapLoc
  rw [srcFold_spec hd (by rw [hpdo]; omega), hpdn, Nat.mod_eq_of_lt hk, zero_add, mul_one,
    srcCL_kapD dims lv hk]

theorem kapFold_left (D s : ℕ) (Z : List (List (ℕ × Bool × ℕ))) :
    ∀ o v, s < o → (Z.foldl (kapStep D dims lv s) (o, v)).2 = v := by
  induction Z with
  | nil => intro o v _; rfl
  | cons c Z ih =>
    intro o v h
    rw [List.foldl_cons, kapStep, ih _ _ (by omega), ite_eq_right (by omega)]

theorem kapFold_spec (D : ℕ) (Z : TensorShape)
    (hD : ∀ c ∈ Z, compDim (fun i => dims.getD i 0) c ≤ D)
    (hlt : ∀ c ∈ Z, ∀ f ∈ c, ∀ a < dims.getD f.idx 0, lvF dims lv (FpA.toT f) a < dims.getD f.idx 0)
    (s : ℕ) : ∀ o, o ≤ s → s < o + shapeDim (fun i => dims.getD i 0) Z →
      ((FpA.shapeT Z).foldl (kapStep D dims lv s) (o, 0)).2 =
        o + kapS (fun i => dims.getD i 0) (lfOf dims lv) Z (s - o) := by
  induction Z with
  | nil => intro o h1 h2; simp [shapeDim] at h2; omega
  | cons c Z ih =>
    intro o hos hs
    have hcap : FpA.capDim D dims (c.map FpA.toT) = compDim (fun i => dims.getD i 0) c := by
      rw [FpA.capDim_eq, min_eq_left ((hD c (List.mem_cons_self ..)).trans (Nat.le_succ D))]
    simp only [FpA.shapeT, List.map_cons, List.foldl_cons] at ih ⊢
    rw [kapStep, hcap, kapS_cons]
    simp only [shapeDim, List.map_cons, List.sum_cons] at hs
    by_cases h1 : s - o < compDim (fun i => dims.getD i 0) c
    · rw [ite_eq_left (by omega), kapFold_left dims lv D s _ _ _ (by omega), ite_eq_left h1,
        kapLoc_eq dims lv (hD c (List.mem_cons_self ..)) h1
          (hlt c (List.mem_cons_self ..))]
    · rw [ite_eq_right (by omega), ite_eq_right h1,
        ih (fun c' hc' => hD c' (List.mem_cons_of_mem _ hc'))
          (fun c' hc' => hlt c' (List.mem_cons_of_mem _ hc')) _ (by omega)
          (by unfold shapeDim; omega)]
      dsimp only
      rw [Nat.sub_sub]
      omega

/-- **The computed labels are `κ`** on a call whose summands fit in `x`. -/
theorem kapOf_eq {g : CallSt} (hx : g.1.x.length = g.1.D)
    (hlt : ∀ c ∈ g.1.shape, ∀ f ∈ c, ∀ a < g.1.d f.idx, lvF g.1.dims lv (FpA.toT f) a < g.1.d f.idx)
    {s : ℕ} (hs : s < g.1.D) :
    kapOf g lv s = kapS g.1.d (lfOf g.1.dims lv) g.1.shape s := by
  unfold kapOf
  rw [kapFold_spec g.1.dims lv _ g.1.shape (fun c hc => hx ▸ FpA.compDim_le_shapeDim _ _ c hc) hlt s
    0 (Nat.zero_le _) (by rw [zero_add]; exact hs), zero_add, Nat.sub_zero]
  rfl

end Computed

end GroupIso.Deg2.R1
