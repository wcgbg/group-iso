import GroupIso.MatrixGroup.LC.Block

/-!
# `thm:large-component`, item 4: block and natural coordinates of a local component

`thm:large-component` (item 4) and `thm:large-component`. Facts about the coordinates of one block `W_s = U/L`
used by the diagonal links (`GroupIso.MatrixGroup.LC.diagonal_link`):

* `allCoord_basOK`, `copy0_indep`: the multiplicity coordinates `W_s ≅ X_s^{⊕ m}` (`CoordsOK`)
  form a basis of `U` modulo `L`, so the vectors of the first copy are independent modulo `L`.
* `coordRep_unique`, `coordRep_eq`: the matrix of an element on `X_s` (`CoordRep`) is unique, so
  any two homomorphisms satisfying `CoordRep` agree.
* `coordRep_eq_one_iff`: an element of the local component acts trivially on `X_s` exactly when
  it lies in the block kernel.
* `mat_eq_of_mulVec_surj`, `natRep`: natural coordinates `E : X_s ≅ K^a` turn the matrices on
  `X_s` into a homomorphism to `GL(a, K)` (`natRep`), with range the classical group of
  `CoordSpec` (`natRep_range`) and kernel the elements acting trivially (`natRep_eq_one_iff`).

All proved.
-/

namespace GroupIso.MatrixGroup.LCLink

open Matrix GroupIso.MatrixGroup.LC

/-! ### The multiplicity coordinates -/

section Copy0

variable {p d : ℕ} {L U : Submodule (ZMod p) (Vec p d)} {ds : ℕ} {w : List (List FVec)}

/-- All multiplicity coordinate vectors `w a k`, indexed by `Fin (m n)`. -/
noncomputable def allCoord (w : List (List FVec)) : Fin (coordM w * coordN w) → Vec p d :=
  fun i => coordVec (p := p) (d := d) w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- The multiplicity coordinates are a basis of `U` modulo `L`. -/
theorem allCoord_basOK [Fact p.Prime] (hw : CoordsOK L U ds w) (hLU : L ≤ U)
    (hds : ds = Module.finrank (ZMod p) U - Module.finrank (ZMod p) L) :
    BasOK L U (allCoord (p := p) (d := d) w) := by
  refine basOK_of_card hLU ?_ (by rw [hw.card]; exact hds)
  rw [← hw.span]
  congr 2
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, (finProdFinEquiv.symm i).1.2, _, (finProdFinEquiv.symm i).2.2, rfl⟩
  · rintro ⟨a, ha, k, hk, rfl⟩
    exact ⟨finProdFinEquiv (⟨a, ha⟩, ⟨k, hk⟩), by simp [allCoord]⟩

/-- The vectors of the first copy are independent modulo `L`. -/
theorem copy0_indep (hb : BasOK L U (allCoord (p := p) (d := d) w)) (hM : 0 < coordM w)
    (y : Fin (coordN w) → ZMod p) (hy : ∑ k, y k • coordVec (p := p) (d := d) w 0 k ∈ L) : y = 0 := by
  classical
  let z : Fin (coordM w * coordN w) → ZMod p := fun i =>
    if (finProdFinEquiv.symm i).1 = ⟨0, hM⟩ then y (finProdFinEquiv.symm i).2 else 0
  have hz : liftL (allCoord (p := p) (d := d) w) z = ∑ k, y k • coordVec (p := p) (d := d) w 0 k := by
    rw [liftL_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [z, allCoord, Equiv.symm_apply_apply, ite_smul, zero_smul]
    rw [Finset.sum_eq_single (⟨0, hM⟩ : Fin (coordM w))]
    · simp
    · intro b _ hb0
      simp [hb0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h0 := hb.indep z (hz ▸ hy)
  funext k
  have := congrFun h0 (finProdFinEquiv (⟨0, hM⟩, k))
  simp only [z, Equiv.symm_apply_apply, ite_true, Pi.zero_apply] at this
  exact this

/-- **The matrix on the first copy is unique.** -/
theorem coordRep_unique (hb : BasOK L U (allCoord (p := p) (d := d) w)) (hM : 0 < coordM w)
    {u : Vec p d →ₗ[ZMod p] Vec p d} {X Y : Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)}
    (hX : ∀ k : Fin (coordN w), u (coordVec (p := p) (d := d) w 0 k) -
      ∑ l, X l k • coordVec (p := p) (d := d) w 0 l ∈ L)
    (hY : ∀ k : Fin (coordN w), u (coordVec (p := p) (d := d) w 0 k) -
      ∑ l, Y l k • coordVec (p := p) (d := d) w 0 l ∈ L) :
    X = Y := by
  ext l k
  have h := L.sub_mem (hY k) (hX k)
  rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib] at h
  simp_rw [← sub_smul] at h
  have := congrFun (copy0_indep hb hM _ h) l
  simp only [Pi.zero_apply] at this
  exact (sub_eq_zero.1 this)

/-- Two homomorphisms with `CoordRep` agree. -/
theorem coordRep_eq (hb : BasOK L U (allCoord (p := p) (d := d) w)) (hM : 0 < coordM w)
    {A : Subgroup (GLin (ZMod p) (Vec p d))}
    {x x' : A →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)}
    (hx : CoordRep L A w x) (hx' : CoordRep L A w x') : x = x' :=
  MonoidHom.ext fun q => coordRep_unique hb hM (hx q 0 hM) (hx' q 0 hM)

/-- An element acts trivially on `X` exactly when it lies in the block kernel. -/
theorem coordRep_eq_one_iff (hw : CoordsOK L U ds w) (hb : BasOK L U (allCoord (p := p) (d := d) w))
    (hM : 0 < coordM w) {H A : Subgroup (GLin (ZMod p) (Vec p d))}
    {x : A →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)} (hx : CoordRep L A w x)
    (hA : A ≤ stabSub H U) (hLH : ∀ h ∈ H, L.map (h : Vec p d →ₗ[ZMod p] Vec p d) = L) (q : A) :
    x q = 1 ↔ (q : GLin (ZMod p) (Vec p d)) ∈ blockKer H L U := by
  have hq := hA q.2
  constructor
  · intro h1
    refine ⟨hq.1, hq.2, hLH _ hq.1, fun u hu => ?_⟩
    set g := ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)
    have hgL : ∀ l ∈ L, g l ∈ L := stab_mapsL hLH hq
    rw [← hb.span, Submodule.mem_sup] at hu
    obtain ⟨l, hl, v, hv, rfl⟩ := hu
    rw [map_add, add_sub_add_comm]
    refine L.add_mem (L.sub_mem (hgL l hl) hl) ?_
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      have := hx q (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).1.2
        (finProdFinEquiv.symm i).2
      rw [h1] at this
      simpa [Matrix.one_apply, ite_smul, allCoord] using this
    | zero => simp
    | add v v' _ _ h h' =>
      rw [map_add, add_sub_add_comm]; exact L.add_mem h h'
    | smul c v _ h =>
      rw [map_smul, ← smul_sub]; exact L.smul_mem c h
  · intro hk
    refine coordRep_unique hb hM (u := ((q : GLin (ZMod p) (Vec p d)) :
      Vec p d →ₗ[ZMod p] Vec p d)) (hx q 0 hM) fun k => ?_
    simpa [Matrix.one_apply, ite_smul] using hk.2.2.2 _ (hw.mem 0 hM k k.2)

end Copy0

/-! ### Natural coordinates -/

section Natural

variable {K : Type*} [CommRing K] {a n : ℕ}

/-- A matrix is determined by its values on the range of a surjective map. -/
theorem mat_eq_of_mulVec_surj {X : Type*} {E : X → Fin a → K} (hE : Function.Surjective E)
    {g g' : Matrix (Fin a) (Fin a) K} (h : ∀ y, g *ᵥ E y = g' *ᵥ E y) : g = g' := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  obtain ⟨y, rfl⟩ := hE v
  simpa using h y

variable {p : ℕ} {A : Type*} [Group A] {E : (Fin n → ZMod p) → Fin a → K}
  {x : A →* Matrix (Fin n) (Fin n) (ZMod p)} {T : Subgroup (GL (Fin a) K)}

/-- **The natural representation**: the matrix of `x q` in natural coordinates `E`, an element of
the classical group `T`, as a homomorphism to `GL(a, K)`. -/
noncomputable def natRep (hE : Function.Surjective E)
    (hT : ∀ q, ∃ g ∈ T, ∀ y, E (x q *ᵥ y) = (g : Matrix (Fin a) (Fin a) K) *ᵥ E y) :
    A →* GL (Fin a) K where
  toFun q := Classical.choose (hT q)
  map_one' := by
    apply Units.ext
    refine mat_eq_of_mulVec_surj hE fun y => ?_
    rw [← (Classical.choose_spec (hT 1)).2 y, map_one, Matrix.one_mulVec, Units.val_one,
      Matrix.one_mulVec]
  map_mul' q r := by
    apply Units.ext
    refine mat_eq_of_mulVec_surj hE fun y => ?_
    rw [← (Classical.choose_spec (hT (q * r))).2 y, Units.val_mul, ← Matrix.mulVec_mulVec,
      ← (Classical.choose_spec (hT r)).2 y, ← (Classical.choose_spec (hT q)).2, map_mul,
      Matrix.mulVec_mulVec]

variable (hE : Function.Surjective E)
  (hT : ∀ q, ∃ g ∈ T, ∀ y, E (x q *ᵥ y) = (g : Matrix (Fin a) (Fin a) K) *ᵥ E y)

theorem natRep_spec (q : A) (y : Fin n → ZMod p) :
    E (x q *ᵥ y) = ((natRep hE hT q : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ E y :=
  (Classical.choose_spec (hT q)).2 y

theorem natRep_mem (q : A) : natRep hE hT q ∈ T := (Classical.choose_spec (hT q)).1

/-- Any matrix representing `x q` in natural coordinates is `natRep q`. -/
theorem natRep_eq {q : A} {g : Matrix (Fin a) (Fin a) K}
    (hg : ∀ y, E (x q *ᵥ y) = g *ᵥ E y) :
    ((natRep hE hT q : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) = g :=
  mat_eq_of_mulVec_surj hE fun y => by rw [← natRep_spec hE hT, hg]

theorem natRep_range
    (hT' : ∀ g ∈ T, ∃ q, ∀ y, E (x q *ᵥ y) = (g : Matrix (Fin a) (Fin a) K) *ᵥ E y) :
    (natRep hE hT).range = T := by
  ext g
  constructor
  · rintro ⟨q, rfl⟩; exact natRep_mem hE hT q
  · intro hg
    obtain ⟨q, hq⟩ := hT' g hg
    exact ⟨q, Units.ext (natRep_eq hE hT hq)⟩

theorem natRep_eq_one_iff (hEi : Function.Injective E) (q : A) : natRep hE hT q = 1 ↔ x q = 1 := by
  constructor
  · intro h
    refine Matrix.toLin'.injective (LinearMap.ext fun y => hEi ?_)
    have := natRep_spec hE hT q y
    rw [h, Units.val_one, Matrix.one_mulVec] at this
    simpa using this
  · intro h
    apply Units.ext
    exact natRep_eq hE hT fun y => by rw [h, Matrix.one_mulVec, Units.val_one, Matrix.one_mulVec]

end Natural

end GroupIso.MatrixGroup.LCLink
