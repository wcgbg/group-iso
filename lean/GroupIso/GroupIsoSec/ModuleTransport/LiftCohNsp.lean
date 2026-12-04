import GroupIso.GroupIsoSec.ModuleTransport.LiftCohCochain

/-!
# The numerator of the instance of `group:h1-transport` on `Hom(V, U)`

`group:lifting-the-triples`, and the cochain conventions of `group:cohomology-problem` (`group:problem-and-main-results`). The numerator `N` of the instance `ModAlg4.liftInst` is a listed basis of the kernel
of `d1Mat`, cut into the values of 1-cochains (`z1Basis`). Here:

* `d1Mat_mulVec`: the row `(q₁ n + q₂) D + i` of `d1Mat` applied to the coordinates `W` of a
  1-cochain `f` (`f(q)_j` at `q D + j`) is coordinate `i` of `L(q₁) f(q₂) - f(q₁ q₂) + f(q₁)`,
  where `L(q)` decodes `lqs[q]`; so the kernel of `d1Mat` is the space of 1-cocycles
  (`mem_ker_d1Mat_iff`);
* `mem_Nsp_iff`: when `lqs[q]` decodes to the matrix of `q` on `Z_B` (in the coordinates
  `Fin (s (a - s))`), the numerator of the instance is the space of all 1-cocycles `Z^1(Q, Z_B)`.
-/

namespace GroupIso.GroupIsoSec.ModAlg5

open GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.ModAlg2 GroupIso.GroupIsoSec.ModAlg3
  GroupIso.GroupIsoSec.ModAlg4 GroupIso.CayleyTable Matrix

/-! ### The matrix of `δ : C¹(Q, Z) → C²(Q, Z)` -/

section D1Mat

variable {p : ℕ} [Fact p.Prime]

/-- The blocks of a vector of length `n D`: the value at `q` is the block `q`. -/
def blk1 {R : Type*} {n D : ℕ} (W : Fin (n * D) → R) (q : Fin n) (j : Fin D) : R :=
  W ⟨q.1 * D + j.1, idx1_lt q.2 j.2⟩

/-- **The matrix of `δ`** (`d1Mat`): the row `(q₁ n + q₂) D + i` of `d1Mat` applied to `W` is
coordinate `i` of `L(q₁) W_{q₂} - W_{q₁ q₂} + W_{q₁}`. -/
theorem d1Mat_mulVec {Q : CayleyTable} {D : ℕ} [Group (TableGroup Q)]
    (hmul : ∀ x y : TableGroup Q, (x * y).1 = Q.mulD x.1 y.1) (lqs : List FMat)
    (W : Fin (Q.length * D) → ZMod p) (q₁ q₂ : TableGroup Q) (i : Fin D) :
    (decMat (decFp p) (Q.length * Q.length * D) (Q.length * D) (d1Mat p Q.length D Q lqs) *ᵥ W)
        ⟨(q₁.1 * Q.length + q₂.1) * D + i.1, idx2_lt q₁.2 q₂.2 i.2⟩ =
      (decMat (decFp p) D D (lqs.getD q₁.1 []) *ᵥ blk1 W q₂ - blk1 W (q₁ * q₂) + blk1 W q₁) i := by
  obtain ⟨d1, d2, d3⟩ := decode2 (n := Q.length) (q := q₁.1) q₂.2 i.2
  have hent : ∀ c : Fin (Q.length * D),
      decMat (decFp p) (Q.length * Q.length * D) (Q.length * D) (d1Mat p Q.length D Q lqs)
        ⟨(q₁.1 * Q.length + q₂.1) * D + i.1, idx2_lt q₁.2 q₂.2 i.2⟩ c =
      (if (c : ℕ) / D = q₂.1 then
          (velt ((lqs.getD q₁.1 []).getD i []) ((c : ℕ) % D) : ZMod p) else 0) +
        (if (c : ℕ) = (q₁ * q₂).1 * D + i.1 then -1 else 0) +
        (if (c : ℕ) = q₁.1 * D + i.1 then 1 else 0) := by
    intro c
    have hrow : (d1Mat p Q.length D Q lqs).getD ((q₁.1 * Q.length + q₂.1) * D + i.1) [] =
        (List.range (Q.length * D)).map fun c =>
          [d1Entry p Q.length D Q lqs ((q₁.1 * Q.length + q₂.1) * D + i.1) c] := by
      rw [d1Mat, getD_map_range _ _ _ (idx2_lt q₁.2 q₂.2 i.2)]
    simp only [decMat, hrow]
    rw [getD_map_range _ _ _ c.2]
    show ((d1Entry p Q.length D Q lqs ((q₁.1 * Q.length + q₂.1) * D + i.1) c : ℕ) : ZMod p) = _
    rw [d1Entry, ZMod.natCast_mod]
    simp only [d1A, d1B, d1C, d1, d2, d3, ← hmul]
    push_cast [natCast_pred_self]
    simp only [beq_iff_eq]
  have s1 := sum_blk_eq (M := Q.length) (D := D) (s := q₂.1) q₂.2
    (fun j => (velt ((lqs.getD q₁.1 []).getD i []) j : ZMod p)) W
  have s2 := sum_ite_val_eq _ (idx1_lt (q₁ * q₂).2 i.2) (-1 : ZMod p) W
  have s3 := sum_ite_val_eq _ (idx1_lt q₁.2 i.2) (1 : ZMod p) W
  rw [Matrix.mulVec, dotProduct]
  simp only [hent]
  rw [sum_add3_mul, s1, s2, s3]
  simp only [Pi.sub_apply, Pi.add_apply, blk1, Matrix.mulVec, dotProduct]
  rw [neg_one_mul, one_mul, ← sub_eq_add_neg]
  rfl

/-- **The kernel of `d1Mat`** consists of the coordinates of the 1-cocycles. -/
theorem mem_ker_d1Mat_iff {Q : CayleyTable} {D : ℕ} [Group (TableGroup Q)]
    (hmul : ∀ x y : TableGroup Q, (x * y).1 = Q.mulD x.1 y.1) (lqs : List FMat)
    (W : Fin (Q.length * D) → ZMod p) :
    W ∈ LinearMap.ker (decMat (decFp p) (Q.length * Q.length * D) (Q.length * D)
        (d1Mat p Q.length D Q lqs)).mulVecLin ↔
      ∀ q₁ q₂ : TableGroup Q,
        decMat (decFp p) D D (lqs.getD q₁.1 []) *ᵥ blk1 W q₂ - blk1 W (q₁ * q₂) + blk1 W q₁ =
          0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hW q₁ q₂
    funext i
    have := d1Mat_mulVec hmul lqs W q₁ q₂ i
    rw [hW] at this
    exact this.symm
  · intro h
    funext rr
    obtain ⟨h1, h2, h3, he⟩ := encode2 rr.2
    have := d1Mat_mulVec hmul lqs W ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
    rw [h ⟨_, h1⟩ ⟨_, h2⟩] at this
    refine Eq.trans ?_ this
    congr 1
    exact Fin.ext he.symm

end D1Mat

/-! ### The numerator of the instance -/

section Inst

variable {memb : PermGrp × List ℕ → Option SLP} {I : ModuleCompatInst} {d : SocleOut × SocleOut}
  {w : TripleL} {ks : List TripleL} {hQ : IsGroupTable I.base.Q}

/-- The listed dimension `s (a - s)` and the dimension `D` of `Z_B`. -/
def eD (memb : PermGrp × List ℕ → Option SLP) (I : ModuleCompatInst) (d : SocleOut × SocleOut)
    (w : TripleL) (ks : List TripleL) :
    Fin (d.1.s * (I.a - d.1.s)) ≃ Fin (liftInst memb I d w ks).D :=
  finCongr liftInst_D.symm

@[simp] theorem eD_val (i : Fin (d.1.s * (I.a - d.1.s))) : ((eD memb I d w ks i : Fin _) : ℕ) = i :=
  rfl

@[simp] theorem eD_symm_val (i : Fin (liftInst memb I d w ks).D) :
    (((eD memb I d w ks).symm i : Fin _) : ℕ) = i := rfl

/-- The 1-cochain with coordinates `W` (the value at `q` is the block `q`). -/
def ofW (W : Fin (I.base.Q.length * (d.1.s * (I.a - d.1.s))) → ZMod I.base.p) :
    (Fin (liftInst memb I d w ks).j → TableGroup I.base.Q) → (liftInst memb I d w ks).Vec :=
  fun g c => blk1 W (g 0) ((eD memb I d w ks).symm c)

/-- `ofW` as a linear map. -/
def ofWL : (Fin (I.base.Q.length * (d.1.s * (I.a - d.1.s))) → ZMod I.base.p) →ₗ[ZMod I.base.p]
    ((Fin (liftInst memb I d w ks).j → TableGroup I.base.Q) → (liftInst memb I d w ks).Vec) where
  toFun := ofW
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinates of a 1-cochain. -/
def toW (f : (liftInst memb I d w ks).Cochain hQ) :
    Fin (I.base.Q.length * (d.1.s * (I.a - d.1.s))) → ZMod I.base.p :=
  fun c => f ![⟨c / (d.1.s * (I.a - d.1.s)), (encode1 c.2).1⟩]
    (eD memb I d w ks ⟨c % (d.1.s * (I.a - d.1.s)), (encode1 c.2).2.1⟩)

theorem ofW_toW (f : (liftInst memb I d w ks).Cochain hQ) : ofW (toW f) = f := by
  funext g c
  rw [fin_one_eta g]
  obtain ⟨h1, h2⟩ := div_mod_mul_add (D := d.1.s * (I.a - d.1.s)) (x := (g 0).1)
    ((eD memb I d w ks).symm c).2
  simp only [ofW, blk1, toW, Matrix.cons_val_zero]
  congr 2
  · exact Fin.ext h1
  · exact Fin.ext h2

theorem cochainIndex_one (n : ℕ) (g : Fin 1 → Fin n) : cochainIndex n g = (g 0).1 := by
  simp [cochainIndex]

/-- **The listed basis cochains** decode to the cochains of their coordinates. -/
theorem decCochain_chunk [Fact I.base.p.Prime] (v : FVec) :
    (liftInst memb I d w ks).decCochain hQ ((List.range I.base.Q.length).map
        (chunkL I.base.p (d.1.s * (I.a - d.1.s)) v)) =
      ofW (decVec (decFp I.base.p) (I.base.Q.length * (d.1.s * (I.a - d.1.s))) v) := by
  funext g c
  have hg : (g 0).1 < I.base.Q.length := (g 0).2
  have hc : (c : ℕ) < d.1.s * (I.a - d.1.s) := lt_of_lt_of_eq c.2 liftInst_D
  have key : ∀ k, k = (g 0).1 → decFp I.base.p ((((List.range I.base.Q.length).map
      (chunkL I.base.p (d.1.s * (I.a - d.1.s)) v)).getD k []).getD c []) =
      ofW (memb := memb) (w := w) (ks := ks)
        (decVec (decFp I.base.p) (I.base.Q.length * (d.1.s * (I.a - d.1.s))) v) g c := by
    rintro k rfl
    rw [getD_map_range _ _ _ hg, chunkL, getD_map_range _ _ _ hc]
    simp only [ofW, blk1, decVec, decFp, List.headD_cons, ZMod.natCast_mod]
    rfl
  exact key _ (cochainIndex_one _ g)

variable (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin ((liftInst memb I d w ks).d k)) (Fin ((liftInst memb I d w ks).d k))
        (ZMod I.base.p)))

/-- **The coboundary in the coordinates of `d1Mat`**, when `lqs[q]` decodes to the matrix of `q`
on `Z_B`. -/
theorem δ_ofW (hLq : ∀ q : TableGroup I.base.Q,
      decMat (decFp I.base.p) (d.1.s * (I.a - d.1.s)) (d.1.s * (I.a - d.1.s))
        ((lqList memb I d).getD q.1 []) =
      ((liftInst memb I d w ks).LQ hQ ρ q).submatrix (eD memb I d w ks) (eD memb I d w ks))
    (W : Fin (I.base.Q.length * (d.1.s * (I.a - d.1.s))) → ZMod I.base.p)
    (q₁ q₂ : TableGroup I.base.Q) :
    letI := hQ.group
    (liftInst memb I d w ks).δ hQ ρ (ofW W) ![q₁, q₂] =
      (decMat (decFp I.base.p) (d.1.s * (I.a - d.1.s)) (d.1.s * (I.a - d.1.s))
          ((lqList memb I d).getD q₁.1 []) *ᵥ blk1 W q₂ - blk1 W (q₁ * q₂) + blk1 W q₁) ∘
        (eD memb I d w ks).symm := by
  let _ := hQ.group
  have h := cobdry_one_apply
    (fun q => (Matrix.toLin' ((liftInst memb I d w ks).LQ hQ ρ q)).toAddMonoidHom) (ofW W) ![q₁, q₂]
  show cobdry _ (ofW W) ![q₁, q₂] = _
  rw [h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.toAddMonoidHom_coe,
    Matrix.toLin'_apply]
  have hv : ∀ q : TableGroup I.base.Q,
      (ofW (memb := memb) (w := w) (ks := ks) W ![q] : (liftInst memb I d w ks).Vec) =
      blk1 W q ∘ (eD memb I d w ks).symm := fun q => rfl
  rw [hv, hv, hv, hLq, Matrix.submatrix_mulVec_equiv]
  funext c
  simp

/-- **The numerator of the instance is `Z^1(Q, Z_B)`**: the span of the listed basis of the
kernel of `d1Mat`, together with the coboundaries, is the space of all 1-cocycles, when `lqs[q]`
decodes to the matrix of `q` on `Z_B`. -/
theorem mem_Nsp_iff [Fact I.base.p.Prime]
    (θU : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin d.1.s) (Fin d.1.s) (ZMod I.base.p))
    (θV : letI := hQ.group;
      TableGroup I.base.Q →* Matrix (Fin (I.a - d.1.s)) (Fin (I.a - d.1.s)) (ZMod I.base.p))
    (hA : ∀ q, ρ 0 q = θU q) (hB : ∀ q, ρ 1 q = θV q)
    (hLq : ∀ q : TableGroup I.base.Q,
      decMat (decFp I.base.p) (d.1.s * (I.a - d.1.s)) (d.1.s * (I.a - d.1.s))
        ((lqList memb I d).getD q.1 []) =
      ((liftInst memb I d w ks).LQ hQ ρ q).submatrix (eD memb I d w ks) (eD memb I d w ks))
    (f : (liftInst memb I d w ks).Cochain hQ) :
    f ∈ (liftInst memb I d w ks).Nsp hQ ρ ↔ (liftInst memb I d w ks).IsCocycle hQ ρ f := by
  let _ := hQ.group
  have hmul : ∀ x y : TableGroup I.base.Q, (x * y).1 = I.base.Q.mulD x.1 y.1 := fun _ _ => rfl
  have hinv : (fun q => (θV q)⁻¹) = fun q => θV q⁻¹ := funext fun q => hom_nonsing_inv θV q
  -- cocycles in coordinates
  have hcoc : ∀ W, (∀ q₁ q₂ : TableGroup I.base.Q,
      decMat (decFp I.base.p) (d.1.s * (I.a - d.1.s)) (d.1.s * (I.a - d.1.s))
          ((lqList memb I d).getD q₁.1 []) *ᵥ blk1 W q₂ - blk1 W (q₁ * q₂) + blk1 W q₁ = 0) ↔
        (liftInst memb I d w ks).IsCocycle hQ ρ (ofW W) := by
    intro W
    rw [CohomTransInst.IsCocycle, NBsp_eq_top, PBsp_eq_bot]
    simp only [Submodule.mem_top, implies_true, true_and, Submodule.mem_bot]
    constructor
    · intro h g
      rw [fin_two_eta g, δ_ofW ρ hLq, h]
      rfl
    · intro h q₁ q₂
      have h' := h ![q₁, q₂]
      rw [δ_ofW ρ hLq] at h'
      funext x
      have := congrFun h' (eD memb I d w ks x)
      simpa using this
  have hker := mem_ker_d1Mat_iff (p := I.base.p) (Q := I.base.Q) (D := d.1.s * (I.a - d.1.s))
    hmul (lqList memb I d)
  have hspan := FpLA.spanVecs_kernel_eq_ker (p := I.base.p)
    (I.base.Q.length * I.base.Q.length * (d.1.s * (I.a - d.1.s)))
    (I.base.Q.length * (d.1.s * (I.a - d.1.s)))
    (d1Mat I.base.p I.base.Q.length (d.1.s * (I.a - d.1.s)) I.base.Q (lqList memb I d))
  constructor
  · intro hf
    have hle : (liftInst memb I d w ks).Nsp hQ ρ ≤
        (z1Sub θU (fun q => (θV q)⁻¹)).comap (qEquiv (hQ := hQ)).toLinearMap := by
      refine sup_le (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨g, hg, rfl⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hg
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, qEquiv_apply,
          ← isCocycle_iff ρ hA hB, decCochain_chunk, ← hcoc, ← hker, ← hspan]
        exact Submodule.subset_span ⟨v, hv, rfl⟩
      · intro f hf
        rw [Submodule.mem_comap, LinearEquiv.coe_coe, qEquiv_apply, hinv]
        rw [mem_trivial_iff ρ hA hB, hinv] at hf
        exact b1Sub_le_z1Sub θU θV hf
    have := hle hf
    rwa [Submodule.mem_comap, LinearEquiv.coe_coe, qEquiv_apply, ← isCocycle_iff ρ hA hB] at this
  · intro hf
    refine Submodule.mem_sup_left ?_
    rw [← ofW_toW f] at hf ⊢
    have hW : toW f ∈ spanVecs (decFp I.base.p) _ (FpLA.kernel I.base.p
        (I.base.Q.length * I.base.Q.length * (d.1.s * (I.a - d.1.s)))
        (I.base.Q.length * (d.1.s * (I.a - d.1.s)))
        (d1Mat I.base.p I.base.Q.length (d.1.s * (I.a - d.1.s)) I.base.Q (lqList memb I d))) := by
      rw [hspan, hker, hcoc]
      exact hf
    have hmap := Submodule.mem_map_of_mem (f := ofWL (memb := memb) (w := w) (ks := ks)) hW
    rw [spanVecs, Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨v, hv, rfl⟩, decCochain_chunk v⟩

end Inst

end GroupIso.GroupIsoSec.ModAlg5
