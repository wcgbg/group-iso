import GroupIso.F2Enc.Car
import GroupIso.Deg2.Alg2.FibData
import GroupIso.Deg2.Alg.Sem

/-!
# Carried elements of an instance in the original encoding: correctness

For an instance `I : QTMTSymInst S` over `F_p` (`Deg2/Enc/SymDefs.lean`), with representations
`ρ` and a translation lift `ĉ` (`RepOK`, `CocycleOK`), a carried element `(x, a)` represents
`h ∈ H` (`CRel`) when `x` encodes `h` and `a` lists `ρ_i(h)`, `ρ_i(h)⁻¹` and a vector representing
`ĉ_h` modulo `P` (`QRelS`, the analogue of `Deg2.Alg2.QRel` for the encoded group). The
operations `cOne`, `cMul`, `cInv` respect `CRel` (`transport:local-size`: the cocycle identity
`c_{gh} = c_g + L_g c_h` modulo `P`), so straight-line programs (`cEval_rel`) and words
(`cWord_rel`) evaluate correctly.
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.CohomAlg2
  Matrix

variable {S : GrpEncScheme} (I : QTMTSymInst S)

/-- The parameters of the carried elements of an instance. -/
def par : CPar S := (I.dsc, parQ I.B)

/-- The carried generators. -/
def carGens : List (Car S) :=
  (List.range I.gensE.length).map fun j =>
    (I.gensE.getD j (S.one I.dsc), (qGenData I.B).getD j ([], [], []))

/-- The generators of `H`, as a list. -/
noncomputable def genHs : List I.H :=
  (List.range I.gensE.length).pmap (fun j hj => I.genH j hj) fun _ hj => List.mem_range.1 hj

section Rel

variable {I}
variable (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) (ZMod I.B.field.p))
  (ch : I.H → Fin I.B.D → ZMod I.B.field.p)

/-- The listed data `a` are those of `g ∈ H`. -/
def QRelS (a : QData) (g : I.H) : Prop :=
  FacOK I.B.field.p I.B.dims a.1 a.2.1 (fun k => ρ k g) ∧ WellFormedVec I.B.field.p 1 I.B.D a.2.2 ∧
    decVec (decFp I.B.field.p) I.B.D a.2.2 - ch g ∈ I.B.Psp (decFp I.B.field.p)

/-- The carried element `c` represents `g ∈ H`. -/
def CRel (c : Car S) (g : I.H) : Prop := I.de c.1 = g.1 ∧ QRelS ρ ch c.2 g

variable {ρ ch} [Fact I.B.field.p.Prime] {k : ℕ}
  (hv : I.ValidOver (decFp I.B.field.p) k) (hρ : I.RepOK (decFp I.B.field.p) ρ)
  (hch : I.CocycleOK (decFp I.B.field.p) ρ ch)

omit [Fact I.B.field.p.Prime] in
include hv in
theorem xlen_eq : I.B.x.length = I.B.D :=
  (hv.vecs_wf I.B.x (List.mem_append_right _ (List.mem_cons_self ..))).1

omit [Fact I.B.field.p.Prime] in
include hv in
theorem parQ_eqS : parQ I.B = (I.B.field.p, I.B.dims, shapeT I.B.shape, I.B.D) := by
  rw [parQ, xlen_eq hv]

theorem L_oneS : I.L ρ 1 = 1 := by
  unfold QTMTSymInst.L
  simp only [map_one]
  exact shapeMat_one I.B.shape

theorem L_mulS (g h : I.H) : I.L ρ (g * h) = I.L ρ g * I.L ρ h := by
  unfold QTMTSymInst.L
  simp only [map_mul]
  exact shapeMat_mul _ _ I.B.shape

/-- The listed tensor matrix decodes to `L_g`. -/
theorem decMat_tensorMatS {g : I.H} {as ais : List FMat}
    (hfac : FacOK I.B.field.p I.B.dims as ais (fun k => ρ k g)) :
    decMat (decFp I.B.field.p) I.B.D I.B.D
      (tensorMatP I.B.field.p I.B.D I.B.dims as ais (shapeT I.B.shape)) = I.L ρ g :=
  decMat_tensorMatP hfac I.B.shape

include hch in
theorem ch_one_memS : ch 1 ∈ I.B.Psp (decFp I.B.field.p) := by
  have h := hch.2.1 1 1
  rw [L_oneS, Matrix.one_mulVec, mul_one] at h
  have e : ch 1 = -(ch 1 - (ch 1 + ch 1)) := by abel
  rw [e]; exact Submodule.neg_mem _ h

include hch in
theorem ch_inv_memS (g : I.H) : ch g⁻¹ + (I.L ρ g⁻¹).mulVec (ch g) ∈ I.B.Psp (decFp I.B.field.p) := by
  have h1 := hch.2.1 g⁻¹ g
  rw [inv_mul_cancel] at h1
  have h0 := ch_one_memS hch
  have e : ch g⁻¹ + (I.L ρ g⁻¹).mulVec (ch g) =
      ch 1 - (ch 1 - (ch g⁻¹ + (I.L ρ g⁻¹).mulVec (ch g))) := by abel
  rw [e]; exact Submodule.sub_mem _ h0 h1

include hv hch in
theorem qRelS_one : QRelS ρ ch (qdOne (parQ I.B)) 1 := by
  rw [parQ_eqS hv]
  refine ⟨facOK_map' (fun k _ => by rw [decMat_idMatP]; exact (map_one (ρ k)).symm)
    (fun k _ => by
      rw [decMat_idMatP, map_one]; exact (Matrix.inv_eq_left_inv (mul_one 1)).symm),
    wellFormed_normVecP _ _, ?_⟩
  show decVec (decFp I.B.field.p) I.B.D (normVecP I.B.field.p I.B.D []) - ch 1 ∈ _
  rw [decVec_normVecP, decVec_nil, zero_sub]
  exact Submodule.neg_mem _ (ch_one_memS hch)

include hv hρ hch in
theorem qRelS_mul {a b : QData} {g h : I.H} (ha : QRelS ρ ch a g) (hb : QRelS ρ ch b h) :
    QRelS ρ ch (qdMul (parQ I.B) a b) (g * h) := by
  obtain ⟨ha1, -, ha3⟩ := ha
  obtain ⟨hb1, -, hb3⟩ := hb
  rw [parQ_eqS hv]
  refine ⟨facOK_map' (fun k _ => ?_) (fun k _ => ?_), wellFormed_vecAddP _ _ _, ?_⟩
  · rw [decMat_matMulP, (ha1 k).1, (hb1 k).1]
    exact (map_mul (ρ k) g h).symm
  · rw [decMat_matMulP, (ha1 k).2, (hb1 k).2]
    exact (by rw [map_mul, Matrix.mul_inv_rev] :
      (ρ k (g * h))⁻¹ = (ρ k h)⁻¹ * (ρ k g)⁻¹).symm
  · show decVec (decFp I.B.field.p) I.B.D (vecAddP I.B.field.p I.B.D a.2.2
      (matVecP I.B.field.p I.B.D
        (tensorMatP I.B.field.p I.B.D I.B.dims a.1 a.2.1 (shapeT I.B.shape)) b.2.2)) -
        ch (g * h) ∈ _
    rw [decVec_vecAddP, decVec_matVecP, decMat_tensorMatS ha1]
    have h1 := hch.2.1 g h
    have h2 := (hv.invariant ρ hρ g).2 (Submodule.mem_map_of_mem hb3)
    rw [Matrix.toLin'_apply, Matrix.mulVec_sub] at h2
    have e : decVec (decFp I.B.field.p) I.B.D a.2.2 +
        (I.L ρ g).mulVec (decVec (decFp I.B.field.p) I.B.D b.2.2) - ch (g * h) =
        (decVec (decFp I.B.field.p) I.B.D a.2.2 - ch g) +
          ((I.L ρ g).mulVec (decVec (decFp I.B.field.p) I.B.D b.2.2) - (I.L ρ g).mulVec (ch h)) -
          (ch (g * h) - (ch g + (I.L ρ g).mulVec (ch h))) := by abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ ha3 h2) h1

include hv hρ hch in
theorem qRelS_inv {a : QData} {g : I.H} (ha : QRelS ρ ch a g) :
    QRelS ρ ch (qdInv (parQ I.B) a) g⁻¹ := by
  obtain ⟨ha1, -, ha3⟩ := ha
  have hinv : ∀ k, ρ k g⁻¹ = (ρ k g)⁻¹ := fun k =>
    (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
  have hunit : ∀ k, IsUnit (ρ k g).det := fun k =>
    Matrix.isUnit_det_of_right_inverse (B := ρ k g⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
  have hfac' : FacOK I.B.field.p I.B.dims a.2.1 a.1 (fun k => ρ k g⁻¹) := by
    intro k
    refine ⟨by rw [(ha1 k).2]; exact (hinv k).symm, ?_⟩
    rw [(ha1 k).1]
    exact (by rw [hinv, Matrix.nonsing_inv_nonsing_inv _ (hunit k)] : (ρ k g⁻¹)⁻¹ = ρ k g).symm
  rw [parQ_eqS hv]
  refine ⟨facOK_map' (fun k _ => ?_) (fun k _ => ?_), wellFormed_vecNegP _ _, ?_⟩
  · rw [decMat_normMatP]; exact (hfac' k).1
  · rw [decMat_normMatP]; exact (hfac' k).2
  · show decVec (decFp I.B.field.p) I.B.D (vecNegP I.B.field.p I.B.D (matVecP I.B.field.p I.B.D
      (tensorMatP I.B.field.p I.B.D I.B.dims a.2.1 a.1 (shapeT I.B.shape)) a.2.2)) - ch g⁻¹ ∈ _
    rw [decVec_vecNegP, decVec_matVecP, decMat_tensorMatS hfac']
    have h1 := ch_inv_memS hch g
    have h2 := (hv.invariant ρ hρ g⁻¹).2 (Submodule.mem_map_of_mem ha3)
    rw [Matrix.toLin'_apply, Matrix.mulVec_sub] at h2
    have e : -(I.L ρ g⁻¹).mulVec (decVec (decFp I.B.field.p) I.B.D a.2.2) - ch g⁻¹ =
        -((I.L ρ g⁻¹).mulVec (decVec (decFp I.B.field.p) I.B.D a.2.2) -
          (I.L ρ g⁻¹).mulVec (ch g)) - (ch g⁻¹ + (I.L ρ g⁻¹).mulVec (ch g)) := by abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ h2) h1

include hv hch in
theorem cRel_one : CRel ρ ch (cOne (par I)) 1 :=
  ⟨S.dec_one _, qRelS_one hv hch⟩

include hv hρ hch in
theorem cRel_mul {a b : Car S} {g h : I.H} (ha : CRel ρ ch a g) (hb : CRel ρ ch b h) :
    CRel ρ ch (cMul (par I) a b) (g * h) :=
  ⟨by show S.dec I.dsc (S.mul I.dsc a.1 b.1) = _; rw [S.dec_mul]; exact congrArg₂ (· * ·) ha.1 hb.1, qRelS_mul hv hρ hch ha.2 hb.2⟩

include hv hρ hch in
theorem cRel_inv {a : Car S} {g : I.H} (ha : CRel ρ ch a g) : CRel ρ ch (cInv (par I) a) g⁻¹ :=
  ⟨by show S.dec I.dsc (S.inv I.dsc a.1) = _; rw [S.dec_inv]; exact congrArg (·⁻¹) ha.1, qRelS_inv hv hρ hch ha.2⟩

include hv hρ hch in
/-- **Evaluation along a straight-line program is correct.** -/
theorem cEval_rel {gens : List (Car S)} {gs : List I.H} (hg : List.Forall₂ (CRel ρ ch) gens gs)
    (P : SLP) : List.Forall₂ (CRel ρ ch) (cEval (par I) gens P) (P.eval gs) :=
  slpEval_spec (R := CRel ρ ch) (cRel_one hv hch) (fun _ _ _ _ ha hb => cRel_mul hv hρ hch ha hb)
    (fun _ _ ha => cRel_inv hv hρ hch ha) hg P

include hv hρ hch in
theorem cConj_rel {a b : Car S} {g h : I.H} (ha : CRel ρ ch a g) (hb : CRel ρ ch b h) :
    CRel ρ ch (cConj (par I) a b) (g * h * g⁻¹) :=
  cRel_mul hv hρ hch (cRel_mul hv hρ hch ha hb) (cRel_inv hv hρ hch ha)

include hv hρ hch in
theorem cPow_rel {a : Car S} {g : I.H} (ha : CRel ρ ch a g) (n : ℕ) :
    CRel ρ ch (cPow (par I) a n) (g ^ n) := by
  unfold cPow
  induction n with
  | zero => simpa using cRel_one hv hch
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
    exact cRel_mul hv hρ hch ih ha

include hv hρ hch in
theorem cLetter_rel {gens : List (Car S)} {xs : List I.H} (hg : List.Forall₂ (CRel ρ ch) gens xs)
    (a : ℕ × Bool) :
    CRel ρ ch (cLetter (par I) gens a)
      (if h : a.1 < xs.length then (if a.2 then xs[a.1] else (xs[a.1])⁻¹) else 1) := by
  have hlen := hg.length_eq
  unfold cLetter
  by_cases h : a.1 < gens.length
  · have h' : a.1 < xs.length := hlen ▸ h
    have hx : CRel ρ ch (gens.getD a.1 (cOne (par I))) xs[a.1] := by
      rw [List.getD_eq_getElem _ _ h]
      exact List.forall₂_iff_get.1 hg |>.2 _ _ _
    simp only [h, h', ↓reduceIte, ↓reduceDIte]
    cases a.2
    · simpa using cRel_inv hv hρ hch hx
    · simpa using cRel_mul hv hρ hch (cRel_one hv hch) hx
  · have h' : ¬ a.1 < xs.length := hlen ▸ h
    simp only [h, h', ↓reduceIte, ↓reduceDIte]
    exact cRel_one hv hch

include hv hρ hch in
/-- **Evaluation of a word is correct.** -/
theorem cWord_rel {t : ℕ} {gens : List (Car S)} {xs : List I.H}
    (hg : List.Forall₂ (CRel ρ ch) gens xs) (ht : xs.length = t) (w : List (ℕ × Bool)) :
    CRel ρ ch (cWord (par I) gens w)
      (FreeGroup.lift (fun i : Fin t => xs.getD i 1) (QuotGrp.wordToFree t w)) := by
  subst ht
  have key : ∀ (acc : Car S) (y : I.H), CRel ρ ch acc y →
      CRel ρ ch (w.foldl (fun acc a => cMul (par I) acc (cLetter (par I) gens a)) acc)
        (y * FreeGroup.lift (fun i : Fin xs.length => xs.getD i 1)
          (QuotGrp.wordToFree xs.length w)) := by
    induction w with
    | nil => intro acc y h; simpa [QuotGrp.wordToFree] using h
    | cons a w ih =>
      intro acc y h
      rw [List.foldl_cons]
      have h1 := cRel_mul hv hρ hch h (cLetter_rel hv hρ hch hg a)
      have h2 := ih _ _ h1
      convert h2 using 1
      rw [mul_assoc]
      congr 1
      simp only [QuotGrp.wordToFree, List.map_cons, List.prod_cons, map_mul]
      congr 1
      by_cases ha : a.1 < xs.length
      · simp only [ha, ↓reduceDIte]
        cases a.2
        · simp
        · simp
      · simp only [ha, ↓reduceDIte, map_one]
  simpa [cWord] using key _ _ (cRel_one hv hch)

include hv hρ hch in
/-- **The carried generators represent the generators.** -/
theorem carGens_rel : List.Forall₂ (CRel ρ ch) (carGens I) (genHs I) := by
  unfold carGens genHs
  refine forall₂_map_pmap' _ _ _ _ _ fun r hr => ?_
  have hr' := List.mem_range.1 hr
  have hrB : r < I.B.gens.length := by rw [← hv.gensE_len]; exact hr'
  refine ⟨rfl, ?_⟩
  have hlen : (qGenData I.B).length = I.B.gens.length := by simp [qGenData]
  rw [show (qGenData I.B).getD r ([], [], []) = qdGen (parQ I.B) I.B.reps I.B.c r by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hrB)]; simp [qGenData], parQ_eqS hv]
  have hrep : r < I.B.reps.length := by rw [hv.reps_len]; exact hrB
  have hα : ∀ k < I.B.dims.length, decMat (decFp I.B.field.p) (I.B.d k) (I.B.d k)
      (qGenMat I.B.field.p I.B.dims I.B.reps r k) = ρ k (I.genH r hr') := by
    intro k hk
    refine Eq.trans ?_ (hρ k hk r hr').symm
    exact decMat_normMatP (p := I.B.field.p) (I.B.dims.getD k 0) _
  refine ⟨facOK_map' (fun k hk => hα k hk) (fun k hk => ?_), wellFormed_normVecP _ _, ?_⟩
  · erw [decMat_matInvP (p := I.B.field.p) (I.B.dims.getD k 0) _ (B := ρ k (I.genH r hr')⁻¹)
      (by erw [hα k hk, ← map_mul, mul_inv_cancel, map_one]; rfl), hα k hk]
  · show decVec (decFp I.B.field.p) I.B.D (normVecP I.B.field.p I.B.D (I.B.c.getD r [])) - ch _ ∈ _
    rw [decVec_normVecP]
    have := Submodule.neg_mem _ (hch.2.2 r hr')
    rwa [neg_sub] at this

end Rel

end GroupIso.F2Enc
