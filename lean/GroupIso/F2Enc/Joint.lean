import GroupIso.F2Enc.Sem
import GroupIso.Deg2.Enc.Reduce
import GroupIso.Deg2.R4b.KerGens

/-!
# The visible action of the encoded group

`prelim:matrix-to-permutation` ("jointly faithful linear actions of `G` on spaces `V_1, …, V_s` give a faithful
permutation action on `⊔ V_i`") and `transport:local-size` (proof of `transport:local-size`: "For `H ≤ Γ`,
compute its image `H̄` in these actions. Their total degree is `p^{O_r(d)} + O(ℓ)`").

For an instance `I : QTMTSymInst S` over `F_p`, the group `H` acts on

  `X = F_{p'}^{c f'} ⊔ (F_p^{Σ d_i} ⊔ Ω)`:

on the vectors of its matrix coordinates, on the vectors of `V_1 ⊕ ⋯ ⊕ V_s` through `ρ`, and on
`Ω` (`lam`). The listed permutations `lamGens I` of the generators are computed from the matrix
coordinates (`F1Deg2.gensE`), the listed representations (`R4b.jointGens`) and the permutation
coordinates. The kernel of `lam` lies in `A = ker π` and acts trivially on every `V_i`
(`lam_ker`), so it is an elementary abelian `p`-group on which `L` is trivial. The group generated
by `lamGens I` is the image of `H` (`jGroup_eq_range`).
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA
  GroupIso.F1Deg2 Matrix

variable {S : GrpEncScheme} (I : QTMTSymInst S)

/-! ### Definitions -/

/-- The auxiliary instance with permutation coordinates on `F_p^{Σ d_i} ⊔ Ω`. -/
def Iaux : QTMTEncInst :=
  { I.enc with base := { I.B with m := nVec I.B + I.B.m, gens := jointGens I.B } }

/-- The permutations of the generators on `X`. -/
def lamGens : List (List ℕ) := gensE (Iaux I)

/-- The degree `|X|`. -/
def mX : ℕ := nV (Iaux I) + (nVec I.B + I.B.m)

/-- The visible image `J = ⟨lamGens⟩ ≤ Sym(X)`. -/
def jGrp : PermGrp := ⟨mX I, lamGens I⟩

theorem lamGens_length : (lamGens I).length = I.B.gens.length := by
  simp [lamGens, gensE, Iaux, jointGens]

/-! ### The block-diagonal matrix on the factor modules -/

section BD

variable {I}

theorem shapeDim_sumShapeS : shapeDim I.B.d (sumShape I.B.dims.length) = dimSum I.B.dims :=
  shapeDim_sumShape (I := I.B)

variable [Fact I.B.field.p.Prime]

/-- **The block-diagonal matrix** of `h` on `V_0 ⊕ ⋯ ⊕ V_{s-1}`, a homomorphism. -/
noncomputable def bdS
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) (ZMod I.B.field.p)) :
    I.H →* Matrix (Fin (dimSum I.B.dims)) (Fin (dimSum I.B.dims)) (ZMod I.B.field.p) where
  toFun h := Matrix.reindex (finCongr shapeDim_sumShapeS) (finCongr shapeDim_sumShapeS)
    (shapeMat I.B.field.p I.B.d (fun i => ρ i h) (sumShape I.B.dims.length))
  map_one' := by
    simp only [map_one]
    rw [shapeMat_one]
    simp
  map_mul' g h := by
    simp only [map_mul]
    rw [shapeMat_mul]
    simp [reindex_apply, submatrix_mul_equiv]

theorem bdS_eq_one_iff
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) (ZMod I.B.field.p))
    (h : I.H) : bdS ρ h = 1 ↔ ∀ i, ρ i h = 1 := by
  have e : bdS ρ h = 1 ↔
      shapeMat I.B.field.p I.B.d (fun i => ρ i h) (sumShape I.B.dims.length) = 1 := by
    constructor
    · intro h1
      apply (Matrix.reindex (finCongr (shapeDim_sumShapeS (I := I)))
        (finCongr (shapeDim_sumShapeS (I := I)))).injective
      refine h1.trans ?_
      rw [reindex_apply, submatrix_one_equiv]
    · intro h1
      show Matrix.reindex _ _ _ = 1
      rw [h1, reindex_apply, submatrix_one_equiv]
  rw [e, sumShape, shapeMat_sumShape_eq_one]
  constructor
  · intro h1 i
    by_cases hi : i < I.B.dims.length
    · exact h1 i (List.mem_range.2 hi)
    · have h0 : I.B.d i = 0 := by
        rw [QTMTInst.d]; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hi)
      exact matrix_subsingleton' h0 _ _
  · intro h1 i _
    exact h1 i

variable {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) (ZMod I.B.field.p)}
  {ch : I.H → Fin I.B.D → ZMod I.B.field.p} {k : ℕ}
  (hv : I.ValidOver (decFp I.B.field.p) k) (hρ : I.RepOK (decFp I.B.field.p) ρ)
  (hch : I.CocycleOK (decFp I.B.field.p) ρ ch)

include hv hρ hch in
/-- The listed matrix of a generator on the direct sum decodes to its block-diagonal matrix. -/
theorem decMat_bdGenS {j : ℕ} (hj : j < I.gensE.length) :
    decMat (decFp I.B.field.p) (dimSum I.B.dims) (dimSum I.B.dims) (bdGen I.B j) =
      bdS ρ (I.genH j hj) := by
  have hrel := carGens_rel hv hρ hch
  have hlen : (carGens I).length = I.gensE.length := by simp [carGens]
  have hr := R4b.forall₂_getD' hrel (hlen.symm ▸ hj) (cOne (par I)) 1
  have hgs : (genHs I).getD j 1 = I.genH j hj := by
    rw [List.getD_eq_getElem _ _ (by simpa [genHs] using hj)]
    simp [genHs]
  rw [hgs] at hr
  have hc : ((carGens I).getD j (cOne (par I))).2 = genData I.B j := by
    have hjB : j < I.B.gens.length := by rw [← hv.gensE_len]; exact hj
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hj)]
    simp [carGens, genData, List.getD_eq_getElem?_getD]
  have hfac : FacOK I.B.field.p I.B.dims (genData I.B j).1 (genData I.B j).2.1
      (fun i => ρ i (I.genH j hj)) := hc ▸ hr.2.1
  have key := decMat_tensorMatP hfac (sumShape I.B.dims.length)
  have e : bdGen I.B j = tensorMatP I.B.field.p (shapeDim (fun k => I.B.dims.getD k 0)
      (sumShape I.B.dims.length)) I.B.dims (genData I.B j).1 (genData I.B j).2.1
      (shapeT (sumShape I.B.dims.length)) := by
    rw [bdGen, shapeT_sumShape]
    congr 1
    exact (shapeDim_sumShape (I := I.B)).symm
  ext r c
  have := congrFun (congrFun key ((finCongr (shapeDim_sumShape (I := I.B))).symm r))
    ((finCongr (shapeDim_sumShape (I := I.B))).symm c)
  rw [← e] at this
  exact this

end BD

/-! ### The action on `X` -/

section Lam

variable {I}
variable (π : I.H →* GL (Fin I.enc.c) I.enc.ef.K × Equiv.Perm (Fin I.B.m))
  (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) (ZMod I.B.field.p))
  [Fact I.B.field.p.Prime]
  (hb1 : I.B.field.p ^ dimSum I.B.dims ≤ I.B.budget)
  (hF : I.enc.ef.Valid) (hb2 : I.enc.ef.p ^ (eA (Iaux I)) ≤ (Iaux I).base.budget)

/-- `h ↦` its matrix coordinates, and the permutation of `F_p^{Σ d_i} ⊔ Ω`. -/
noncomputable def theta : I.H →* (Iaux I).Γ :=
  (MonoidHom.fst _ _ |>.comp π).prod
    ((pairHomK hb1 I.B.m).comp ((bdS ρ).toHomUnits.prod ((MonoidHom.snd _ _).comp π)))

/-- **The action of `H` on `X`.** -/
noncomputable def lam : I.H →* Equiv.Perm (Fin (mX I)) :=
  (phiE (I := Iaux I) hF hb2).comp (theta π ρ hb1)

variable {π ρ} {ch : I.H → Fin I.B.D → ZMod I.B.field.p} {k : ℕ}
  (hv : I.ValidOver (decFp I.B.field.p) k) (hπ : I.PiOK π) (hρ : I.RepOK (decFp I.B.field.p) ρ)
  (hch : I.CocycleOK (decFp I.B.field.p) ρ ch)

include hv hπ hρ hch in
/-- **The listed permutations** are the images of the generators. -/
theorem lamGens_rep {j : ℕ} (hj : j < I.gensE.length) :
    PermRep (mX I) ((lamGens I).getD j []) (lam π ρ hb1 hF hb2 (I.genH j hj)) := by
  have hjB : j < I.B.gens.length := by rw [← hv.gensE_len]; exact hj
  have hjl : j < (gensE (Iaux I)).length := by
    have := lamGens_length I; rw [lamGens] at this; omega
  rw [lamGens, List.getD_eq_getElem _ _ hjl]
  refine gensE_rep (I := Iaux I) hF hb2 (g := theta π ρ hb1 (I.genH j hj)) ⟨by simpa [Iaux, jointGens] using hjB,
    (hπ j hj).1.symm, ?_⟩ hjl
  show PermRep (nVec I.B + I.B.m) ((jointGens I.B).getD j []) _
  rw [jointGens, getD_map_range _ _ hjB]
  exact pairPermK_rep hb1 (x := ((bdS ρ).toHomUnits (I.genH j hj), (π (I.genH j hj)).2))
    (decMat_bdGenS hv hρ hch hj) (hπ j hj).2

/-- **The kernel of the action** lies in `ker π` and in every `ker ρ_i`. -/
theorem lam_ker {h : I.H} (hh : lam π ρ hb1 hF hb2 h = 1) : π h = 1 ∧ ∀ i, ρ i h = 1 := by
  have h1 : theta π ρ hb1 h = 1 := phiE_injective (I := Iaux I) hF hb2 (by rw [map_one]; exact hh)
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  simp only [theta, Prod.fst_one, Prod.snd_one] at h2 h3
  have h4 : ((bdS ρ).toHomUnits h, (π h).2) = 1 :=
    pairHomK_injective hb1 I.B.m (by rw [map_one]; exact h3)
  have h5 : (bdS ρ).toHomUnits h = 1 := congrArg Prod.fst h4
  have h6 : (π h).2 = 1 := congrArg Prod.snd h4
  refine ⟨Prod.ext h2 h6, (bdS_eq_one_iff ρ h).1 ?_⟩
  have := congrArg Units.val h5
  simpa using this

include hv hπ hρ hch in
/-- **The group generated by the listed permutations is the image of `H`.** -/
theorem jGroup_eq_range : genGroup (mX I) (lamGens I) = (lam π ρ hb1 hF hb2).range := by
  set T : Set I.Γ := {g | ∃ j < I.gensE.length, I.gen j = g}
  have htop : Subgroup.closure (((↑) : I.H → I.Γ) ⁻¹' T) = ⊤ :=
    Subgroup.closure_closure_coe_preimage (k := T)
  rw [MonoidHom.range_eq_map, ← htop, MonoidHom.map_closure]
  unfold genGroup
  congr 1
  ext τ
  constructor
  · rintro ⟨l, hl, hτ⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have hj' : j < I.gensE.length := by rw [hv.gensE_len, ← lamGens_length I]; exact hj
    have h1 := lamGens_rep hb1 hF hb2 hv hπ hρ hch hj'
    rw [List.getD_eq_getElem _ _ hj] at h1
    exact ⟨I.genH j hj', ⟨j, hj', rfl⟩, PermRep.unique h1 hτ⟩
  · rintro ⟨g, ⟨j, hj, hg⟩, rfl⟩
    have hgj : g = I.genH j hj := Subtype.ext hg.symm
    subst hgj
    have hjl : j < (lamGens I).length := by rw [lamGens_length, ← hv.gensE_len]; exact hj
    have h1 := lamGens_rep hb1 hF hb2 hv hπ hρ hch hj
    rw [List.getD_eq_getElem _ _ hjl] at h1
    exact ⟨_, List.getElem_mem hjl, h1⟩

end Lam

end GroupIso.F2Enc
