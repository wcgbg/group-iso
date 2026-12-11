import GroupIso.Deg2.R2.ConvSubstDef

/-!
# The substitution: the identities of one converted module

`transport:transport-quotient-its-affine-equation`. For one presentation satisfying `PresOK` (`Deg2/R2/ConvPres.lean`), the
factor maps of the substitution satisfy, for the representations `ρ_B` of the converted module
`B` and `φ` of its auxiliary module `R` (read at any sizes equal to `dim B` and `dim R`):

* `modQS`, `modSQ`: `q s = 1`, and `sᵀ qᵀ = 1` for dual factors;
* `modS_range`, `modQT_range`: the sections map into `Y` and into `K^⊥` (the column spaces of
  the matrices `ι` of `Y` and of `K^⊥`);
* `modEquivN`, `modEquivD`: `η` intertwines the actions on `Y` and, for dual factors, on `K^⊥`;
* `modInvN`, `modInvD`: `Y` and `K^⊥` are invariant;
* `modBlocks`, `modStab`: the summands are permuted, with bounded stabilizer images.

The identities are stated as matrix identities `A = B X` for "the columns of `A` lie in the
column space of `B`" (with some `X`), so that they pass to tensor products (`shapeMatR_mul`).
-/

namespace GroupIso.Deg2.W3Convert

open Matrix GroupIso.Deg2.Alg2.FpA GroupIso.Deg2.Alg

variable {p : ℕ} [Fact p.Prime]

/-! ### Homomorphisms with given values on the generators -/

section Hom

variable {m : ℕ} {gens : List (List ℕ)} {M : Type*} [Monoid M]

/-- Homomorphisms with the same values on the generators are equal. -/
theorem homOnGens_unique {vals : List M} {φ ψ : genGroup m gens →* M}
    (hφ : HomOnGens gens vals φ) (hψ : HomOnGens gens vals ψ) : φ = ψ := by
  ext1 ⟨σ, hσ⟩
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    exact (hφ j hj x hxl).trans (hψ j hj x hxl).symm
  | one => exact (map_one φ).trans (map_one ψ).symm
  | mul x y hx hy ihx ihy =>
    have e := map_mul φ ⟨x, hx⟩ ⟨y, hy⟩
    have e' := map_mul ψ ⟨x, hx⟩ ⟨y, hy⟩
    exact e.trans (ihx ▸ ihy ▸ e'.symm)
  | inv x hx ih =>
    have h1 : φ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ * φ ⟨x, hx⟩ = 1 := by
      rw [← map_mul, ← map_one φ]; congr 1; ext1; simp
    have h2 : ψ ⟨x, hx⟩ * ψ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ = 1 := by
      rw [← map_mul, ← map_one ψ]; congr 1; ext1; simp
    calc φ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩
        = φ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ *
            (ψ ⟨x, hx⟩ * ψ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩) := by rw [h2, mul_one]
      _ = (φ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ * φ ⟨x, hx⟩) *
            ψ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ := by rw [ih, mul_assoc]
      _ = ψ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ := by rw [h1, one_mul]

/-- `HomOnGens` only reads the values of the generators. -/
theorem homOnGens_congr {vals vals' : List M} {φ : genGroup m gens →* M}
    (h : ∀ j < gens.length, vals.getD j 1 = vals'.getD j 1) (hφ : HomOnGens gens vals φ) :
    HomOnGens gens vals' φ := fun j hj s hs => (hφ j hj s hs).trans (h j hj)

end Hom

/-! ### Decoding -/

omit [Fact p.Prime] in
theorem decMat_transL {r c a b : ℕ} (ha : a = c) (hb : b = r) (A : FMat) :
    decMat (decFp p) a b (transL r c A) = (decMat (decFp p) b a A)ᵀ := by
  subst ha hb
  ext i j
  simp only [decMat, transL, Matrix.transpose_apply]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2]
  rfl

/-- The span of `N` listed vectors is the column space of the matrix whose columns they are. -/
theorem spanVecs_eq_range {N n : ℕ} {vs : List FVec} (hlen : vs.length = N) :
    spanVecs (decFp p) n vs = LinearMap.range (Matrix.toLin' (decMat (decFp p) N n vs)ᵀ) := by
  rw [Matrix.range_toLin', spanVecs]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Matrix.col, Matrix.transpose_transpose]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
    refine ⟨⟨j, hlen ▸ hj⟩, ?_⟩
    funext i
    simp only [decMat, decVec, List.getD_eq_getElem _ _ hj]
  · rintro ⟨j, rfl⟩
    have hj : (j : ℕ) < vs.length := hlen ▸ j.2
    refine ⟨vs.getD j [], by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj, ?_⟩
    funext i
    rfl

/-- Columns in a column space: `A = B X` for some `X`. -/
theorem exists_mul_of_cols {a b c : ℕ} {A : Matrix (Fin a) (Fin c) (ZMod p)}
    {B : Matrix (Fin a) (Fin b) (ZMod p)}
    (h : ∀ j, (fun i => A i j) ∈ LinearMap.range (Matrix.toLin' B)) : ∃ X, A = B * X := by
  choose u hu using fun j => h j
  refine ⟨Matrix.of fun k j => u j k, ?_⟩
  ext i j
  have := congrFun (hu j) i
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at this
  rw [Matrix.mul_apply, ← this]
  rfl

theorem col_mulVec {a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod p)) (j : Fin b) :
    (fun i => A i j) = A *ᵥ Pi.single j 1 := by
  funext i
  simp [Matrix.mulVec_single]

/-! ### One presentation -/

section Pres

variable {m : ℕ} {gens : List (List ℕ)} {e : ℕ} {Bm : List FMat} {bnd : ℕ} {pr : AuxPres}

local notation "Y" => Ysp p pr
local notation "Q" => Qm p e pr
local notation "S" => Sm p e pr

/-- The representation of the auxiliary module, at any size equal to `n`. -/
theorem presRep (hP : PresOK p m gens e Bm bnd pr)
    {ρB : genGroup m gens →* Matrix (Fin e) (Fin e) (ZMod p)}
    (hρB : HomOnGens gens (Bm.map (decMat (decFp p) e e)) ρB)
    {φ : genGroup m gens →* Matrix (Fin pr.n) (Fin pr.n) (ZMod p)}
    (hφ : HomOnGens gens (pr.mats.map (decMat (decFp p) pr.n pr.n)) φ) :
    (∀ h, (Y).map (Matrix.toLin' (φ h)) ≤ Y) ∧
      (∀ h, ∀ y ∈ Y, Q *ᵥ (φ h *ᵥ y) = ρB h *ᵥ (Q *ᵥ y)) ∧
      (∀ h, ∀ α < pr.bs.length, ∃ β < pr.bs.length,
        (blockSub p pr.n pr.bs α).map (Matrix.toLin' (φ h)) = blockSub p pr.n pr.bs β) ∧
      ∀ α < pr.bs.length,
        Nat.card {M | ∃ h, (blockSub p pr.n pr.bs α).map (Matrix.toLin' (φ h)) =
          blockSub p pr.n pr.bs α ∧ M = blockPart pr.bs α (φ h)} ≤ bnd := by
  obtain ⟨ρR, hR, h1, h2, h3, h4⟩ := hP.rep ρB hρB
  obtain rfl := homOnGens_unique hφ hR
  exact ⟨h1, h2, h3, h4⟩

theorem hom_inv_mul {G : Type*} [Group G] {n : ℕ}
    (φ : G →* Matrix (Fin n) (Fin n) (ZMod p)) (h : G) : φ h⁻¹ * φ h = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem hom_inv_eq {G : Type*} [Group G] {n : ℕ}
    (φ : G →* Matrix (Fin n) (Fin n) (ZMod p)) (h : G) : (φ h)⁻¹ = φ h⁻¹ :=
  Matrix.inv_eq_left_inv (hom_inv_mul φ h)

theorem Y_mulVec_mem (hP : PresOK p m gens e Bm bnd pr)
    {ρB : genGroup m gens →* Matrix (Fin e) (Fin e) (ZMod p)}
    (hρB : HomOnGens gens (Bm.map (decMat (decFp p) e e)) ρB)
    {φ : genGroup m gens →* Matrix (Fin pr.n) (Fin pr.n) (ZMod p)}
    (hφ : HomOnGens gens (pr.mats.map (decMat (decFp p) pr.n pr.n)) φ) (h : genGroup m gens)
    {y : Fin pr.n → ZMod p} (hy : y ∈ Y) : φ h *ᵥ y ∈ Y :=
  (presRep hP hρB hφ).1 h ⟨y, hy, by rw [Matrix.toLin'_apply]⟩

/-- `K = Y ∩ ker q` is invariant. -/
theorem K_mulVec (hP : PresOK p m gens e Bm bnd pr)
    {ρB : genGroup m gens →* Matrix (Fin e) (Fin e) (ZMod p)}
    (hρB : HomOnGens gens (Bm.map (decMat (decFp p) e e)) ρB)
    {φ : genGroup m gens →* Matrix (Fin pr.n) (Fin pr.n) (ZMod p)}
    (hφ : HomOnGens gens (pr.mats.map (decMat (decFp p) pr.n pr.n)) φ) (h : genGroup m gens)
    {y : Fin pr.n → ZMod p} (hy : y ∈ Y) (hq : Q *ᵥ y = 0) :
    φ h *ᵥ y ∈ Y ∧ Q *ᵥ (φ h *ᵥ y) = 0 := by
  refine ⟨Y_mulVec_mem hP hρB hφ h hy, ?_⟩
  rw [(presRep hP hρB hφ).2.1 h y hy, hq, Matrix.mulVec_zero]

/-- `K^⊥` is invariant under the contragredient action. -/
theorem W_mulVec (hP : PresOK p m gens e Bm bnd pr)
    {ρB : genGroup m gens →* Matrix (Fin e) (Fin e) (ZMod p)}
    (hρB : HomOnGens gens (Bm.map (decMat (decFp p) e e)) ρB)
    {φ : genGroup m gens →* Matrix (Fin pr.n) (Fin pr.n) (ZMod p)}
    (hφ : HomOnGens gens (pr.mats.map (decMat (decFp p) pr.n pr.n)) φ) (h : genGroup m gens)
    {w : Fin pr.n → ZMod p} (hw : w ∈ Wsp p pr) : ((φ h)⁻¹)ᵀ *ᵥ w ∈ Wsp p pr := by
  refine hP.le_W _ fun y hy hq => ?_
  rw [hom_inv_eq φ h, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  obtain ⟨hy', hq'⟩ := K_mulVec hP hρB hφ h⁻¹ hy hq
  exact hP.W_le w hw _ hy' hq'

omit [Fact p.Prime] in
/-- The rows of `q` annihilate `K`. -/
theorem QT_mem (hP : PresOK p m gens e Bm bnd pr) (v : Fin e → ZMod p) : Qᵀ *ᵥ v ∈ Wsp p pr := by
  refine hP.le_W _ fun y _ hq => ?_
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hq]
  simp

end Pres

/-! ### The factor maps of one converted module -/

theorem col_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod p)) (B : Matrix (Fin b) (Fin c) (ZMod p))
    (j : Fin c) : (fun i => (A * B) i j) = A *ᵥ (fun k => B k j) := by
  funext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

omit [Fact p.Prime] in
theorem ext_cols {a b : ℕ} {A B : Matrix (Fin a) (Fin b) (ZMod p)}
    (h : ∀ j, (fun i => A i j) = (fun i => B i j)) : A = B :=
  Matrix.ext fun i j => congrFun (h j) i

theorem mem_range_col {a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod p)) (j : Fin b) :
    (fun i => A i j) ∈ LinearMap.range (Matrix.toLin' A) :=
  ⟨Pi.single j 1, by rw [Matrix.toLin'_apply, col_mulVec]⟩

section Fac

variable {m : ℕ} {gens : List (List ℕ)} {e : ℕ} {Bm : List FMat} {bnd : ℕ} {pr : AuxPres}

/-- The matrix whose columns span `Y`. -/
noncomputable abbrev Yc (b : ℕ) (pr : AuxPres) : Matrix (Fin b) (Fin b) (ZMod p) :=
  decMat (decFp p) b b (transL pr.n pr.n pr.Yb)

/-- The matrix whose columns span `K^⊥`. -/
noncomputable abbrev Wc (b : ℕ) (pr : AuxPres) : Matrix (Fin b) (Fin b) (ZMod p) :=
  decMat (decFp p) b b (transL pr.n pr.n pr.Wb)

theorem Yc_range (hP : PresOK p m gens e Bm bnd pr) :
    LinearMap.range (Matrix.toLin' (Yc (p := p) pr.n pr)) = Ysp p pr := by
  rw [Ysp, spanVecs_eq_range hP.Y_len,
    show Yc (p := p) pr.n pr = (decMat (decFp p) pr.n pr.n pr.Yb)ᵀ from decMat_transL rfl rfl _]

theorem Wc_range (hP : PresOK p m gens e Bm bnd pr) :
    LinearMap.range (Matrix.toLin' (Wc (p := p) pr.n pr)) = Wsp p pr := by
  rw [Wsp, spanVecs_eq_range hP.W_len,
    show Wc (p := p) pr.n pr = (decMat (decFp p) pr.n pr.n pr.Wb)ᵀ from decMat_transL rfl rfl _]

theorem pres_QS (hP : PresOK p m gens e Bm bnd pr) :
    decMat (decFp p) e pr.n pr.Q * decMat (decFp p) pr.n e pr.S = 1 := hP.QS

theorem modQS (hP : PresOK p m gens e Bm bnd pr) {a b : ℕ} (ha : a = e) (hb : b = pr.n) :
    decMat (decFp p) a b pr.Q * decMat (decFp p) b a pr.S = 1 := by
  subst ha hb; exact hP.QS

theorem modSQ (hP : PresOK p m gens e Bm bnd pr) {a b : ℕ} (ha : a = e) (hb : b = pr.n) :
    decMat (decFp p) a b (transL pr.n e pr.S) * decMat (decFp p) b a (transL e pr.n pr.Q) = 1 := by
  subst ha hb
  rw [decMat_transL rfl rfl, decMat_transL rfl rfl, ← Matrix.transpose_mul, pres_QS hP,
    Matrix.transpose_one]

theorem modS_range (hP : PresOK p m gens e Bm bnd pr) {a b : ℕ} (ha : a = e) (hb : b = pr.n) :
    ∃ X, decMat (decFp p) b a pr.S = Yc b pr * X := by
  subst ha hb
  refine exists_mul_of_cols fun j => ?_
  rw [Yc_range hP, col_mulVec]
  exact hP.S_mem _

theorem modQT_range (hP : PresOK p m gens e Bm bnd pr) {a b : ℕ} (ha : a = e) (hb : b = pr.n) :
    ∃ X, decMat (decFp p) b a (transL e pr.n pr.Q) = Wc b pr * X := by
  subst ha hb
  refine exists_mul_of_cols fun j => ?_
  rw [Wc_range hP, decMat_transL rfl rfl, col_mulVec]
  exact QT_mem hP _

/-- **`η` intertwines the actions on `Y`.** -/
theorem modEquivN (hP : PresOK p m gens e Bm bnd pr) {a b : ℕ} (ha : a = e) (hb : b = pr.n)
    {ρB : genGroup m gens →* Matrix (Fin a) (Fin a) (ZMod p)}
    (hρB : HomOnGens gens (Bm.map (decMat (decFp p) a a)) ρB)
    {φ : genGroup m gens →* Matrix (Fin b) (Fin b) (ZMod p)}
    (hφ : HomOnGens gens (pr.mats.map (decMat (decFp p) b b)) φ) (h : genGroup m gens) :
    decMat (decFp p) a b pr.Q * φ h * Yc b pr = ρB h * decMat (decFp p) a b pr.Q * Yc b pr := by
  subst ha hb
  refine ext_cols fun j => ?_
  have hy : (fun i => Yc (p := p) pr.n pr i j) ∈ Ysp p pr := by
    rw [← Yc_range hP]; exact mem_range_col _ j
  rw [col_mul, col_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (presRep hP hρB hφ).2.1 h _ hy

/-- **`η` intertwines the contragredient actions on `K^⊥`.** -/
theorem modEquivD (hP : PresOK p m gens e Bm bnd pr) {a b : ℕ} (ha : a = e) (hb : b = pr.n)
    {ρB : genGroup m gens →* Matrix (Fin a) (Fin a) (ZMod p)}
    (hρB : HomOnGens gens (Bm.map (decMat (decFp p) a a)) ρB)
    {φ : genGroup m gens →* Matrix (Fin b) (Fin b) (ZMod p)}
    (hφ : HomOnGens gens (pr.mats.map (decMat (decFp p) b b)) φ) (h : genGroup m gens) :
    decMat (decFp p) a b (transL pr.n e pr.S) * ((φ h)⁻¹)ᵀ * Wc b pr =
      ((ρB h)⁻¹)ᵀ * decMat (decFp p) a b (transL pr.n e pr.S) * Wc b pr := by
  subst ha hb
  rw [decMat_transL rfl rfl]
  apply Matrix.transpose_injective
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hom_inv_eq φ h, hom_inv_eq ρB h]
  refine ext_cols fun t => ?_
  rw [col_mul, col_mul, col_mul, col_mul]
  set s := (fun k => decMat (decFp p) pr.n a pr.S k t)
  have hs_eq : s = Sm p a pr *ᵥ Pi.single t 1 := col_mulVec _ t
  have hs : s ∈ Ysp p pr := by
    rw [hs_eq]; exact hP.S_mem _
  have hrow : ∀ (y : Fin pr.n → ZMod p), y ∈ Ysp p pr → Qm p a pr *ᵥ y = 0 →
      (Wc (p := p) pr.n pr)ᵀ *ᵥ y = 0 := by
    intro y hy hq
    funext j
    have hw : (fun i => Wc (p := p) pr.n pr i j) ∈ Wsp p pr := by
      rw [← Wc_range hP]; exact mem_range_col _ j
    have := hP.W_le _ hw y hy hq
    simpa [Matrix.mulVec, dotProduct] using this
  rw [← sub_eq_zero, ← Matrix.mulVec_sub]
  refine hrow _ ((Ysp p pr).sub_mem (Y_mulVec_mem hP hρB hφ h⁻¹ hs) (hP.S_mem _)) ?_
  have hst : Qm p a pr *ᵥ s = Pi.single t 1 := by
    rw [hs_eq, Matrix.mulVec_mulVec, show Qm p a pr * Sm p a pr = 1 from hP.QS, Matrix.one_mulVec]
  rw [Matrix.mulVec_sub, (presRep hP hρB hφ).2.1 h⁻¹ s hs, hst]
  have hqs : Qm p a pr *ᵥ (decMat (decFp p) pr.n a pr.S *ᵥ fun k => ρB h⁻¹ k t) =
      fun k => ρB h⁻¹ k t := by
    rw [Matrix.mulVec_mulVec, show Qm p a pr * decMat (decFp p) pr.n a pr.S = 1 from hP.QS,
      Matrix.one_mulVec]
  rw [hqs, ← col_mulVec, sub_self]

/-- **`Y` is invariant.** -/
theorem modInvN (hP : PresOK p m gens e Bm bnd pr) {a b : ℕ} (ha : a = e) (hb : b = pr.n)
    {ρB : genGroup m gens →* Matrix (Fin a) (Fin a) (ZMod p)}
    (hρB : HomOnGens gens (Bm.map (decMat (decFp p) a a)) ρB)
    {φ : genGroup m gens →* Matrix (Fin b) (Fin b) (ZMod p)}
    (hφ : HomOnGens gens (pr.mats.map (decMat (decFp p) b b)) φ) (h : genGroup m gens) :
    ∃ X, φ h * Yc b pr = Yc b pr * X := by
  subst ha hb
  refine exists_mul_of_cols fun j => ?_
  rw [Yc_range hP, col_mul]
  refine Y_mulVec_mem hP hρB hφ h ?_
  rw [← Yc_range hP]; exact mem_range_col _ j

/-- **`K^⊥` is invariant** under the contragredient action. -/
theorem modInvD (hP : PresOK p m gens e Bm bnd pr) {a b : ℕ} (ha : a = e) (hb : b = pr.n)
    {ρB : genGroup m gens →* Matrix (Fin a) (Fin a) (ZMod p)}
    (hρB : HomOnGens gens (Bm.map (decMat (decFp p) a a)) ρB)
    {φ : genGroup m gens →* Matrix (Fin b) (Fin b) (ZMod p)}
    (hφ : HomOnGens gens (pr.mats.map (decMat (decFp p) b b)) φ) (h : genGroup m gens) :
    ∃ X, ((φ h)⁻¹)ᵀ * Wc b pr = Wc b pr * X := by
  subst ha hb
  refine exists_mul_of_cols fun j => ?_
  rw [Wc_range hP, col_mul]
  refine W_mulVec hP hρB hφ h ?_
  rw [← Wc_range hP]; exact mem_range_col _ j

end Fac

end GroupIso.Deg2.W3Convert
