import GroupIso.Deg2.Alg2.FpTensor
import GroupIso.GroupIsoSec.CohomTransport.Restrict.SLPEval
import GroupIso.Deg2.Alg.Sem

/-!
# The data of group elements of a call, along straight-line programs

`deg2:quotient-affine-data` ("Affine data in quotient coordinates": the matrices `L_s` and vectors `c_s`
are stored on the current generators; for a subgroup, words for its generators are evaluated with
the cocycle identity) and `prelim:permutation-model` (the permutation-group algorithms return straight-line
programs, and "the same instructions evaluate any additional action").

For a quotient tensor module instance over `F_p`, an element `g ∈ H` acts through the matrices
`ρ_i(g)` of the factor representations and the translation `c_g` of the affine action. They are
listed on the generators only. This file computes them for products and inverses, so that
straight-line programs (`GroupIso.GroupIsoSec.CohomAlg2.slpEval`) evaluate them on any element.

* `QData`: the listed data `(as, ais, c)` of an element: the matrices `ρ_i(g)`, `ρ_i(g⁻¹)` and a
  vector representing `c_g` modulo `P`.
* `qdOne`, `qdMul`, `qdInv`: the data of `1`, of products (`c_{gh} = c_g + L_g c_h`) and of
  inverses (`c_{g⁻¹} = -L_{g⁻¹} c_g`), in normal form; `L_g` is the matrix of the tensor module
  (`FpA.tensorMatP`).
* `qGenData`, `qEval`: the data of the generators, and along a straight-line program.
* `QRel`: the data represent `g` for representations `ρ` and a translation lift `ĉ`;
  `qRel_one`, `qRel_mul`, `qRel_inv`, `qGenData_rel`: the operations are correct;
  `qEval_single`: the data of an element computed by a membership program.

The parameters `(p, dims, shape, D)` (`QPar`) are read from the instance, with `D` read from the
listed point `x`, so that no product of dimensions is formed on invalid instances.
-/

namespace GroupIso.Deg2.Alg2

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.CohomAlg2 Matrix

/-! ### Definitions -/

/-- The listed data of an element `g`: the matrices `ρ_i(g)`, the matrices `ρ_i(g⁻¹)`, and a
vector representing `c_g`. -/
abbrev QData : Type := List FMat × List FMat × FVec

/-- The parameters `(p, dims, shape, D)`: the prime, the factor dimensions, the shape in tuple
form and the dimension of `Z`. -/
abbrev QPar : Type := ℕ × List ℕ × List (List (ℕ × Bool × ℕ)) × ℕ

/-- The data of the identity. -/
def qdOne (par : QPar) : QData :=
  ((List.range par.2.1.length).map (fun k => idMatP par.1 (par.2.1.getD k 0)),
    (List.range par.2.1.length).map (fun k => idMatP par.1 (par.2.1.getD k 0)),
    normVecP par.1 par.2.2.2 [])

/-- The data of a product `g h`: `c_{gh} = c_g + L_g c_h`. -/
def qdMul (par : QPar) (a b : QData) : QData :=
  ((List.range par.2.1.length).map (fun k => matMulP par.1 (par.2.1.getD k 0)
      (a.1.getD k []) (b.1.getD k [])),
    (List.range par.2.1.length).map (fun k => matMulP par.1 (par.2.1.getD k 0)
      (b.2.1.getD k []) (a.2.1.getD k [])),
    vecAddP par.1 par.2.2.2 a.2.2
      (matVecP par.1 par.2.2.2 (tensorMatP par.1 par.2.2.2 par.2.1 a.1 a.2.1 par.2.2.1) b.2.2))

/-- The data of an inverse `g⁻¹`: `c_{g⁻¹} = -L_{g⁻¹} c_g`. -/
def qdInv (par : QPar) (a : QData) : QData :=
  ((List.range par.2.1.length).map (fun k => normMatP par.1 (par.2.1.getD k 0) (a.2.1.getD k [])),
    (List.range par.2.1.length).map (fun k => normMatP par.1 (par.2.1.getD k 0) (a.1.getD k [])),
    vecNegP par.1 par.2.2.2
      (matVecP par.1 par.2.2.2 (tensorMatP par.1 par.2.2.2 par.2.1 a.2.1 a.1 par.2.2.1) a.2.2))

/-- The matrix of the factor `k` at the generator `s`, in normal form. -/
def qGenMat (p : ℕ) (dims : List ℕ) (reps : List (List FMat)) (s k : ℕ) : FMat :=
  normMatP p (dims.getD k 0) ((reps.getD s []).getD k [])

/-- The data of the generator `s`. -/
def qdGen (par : QPar) (reps : List (List FMat)) (c : List FVec) (s : ℕ) : QData :=
  ((List.range par.2.1.length).map (fun k => qGenMat par.1 par.2.1 reps s k),
    (List.range par.2.1.length).map (fun k => matInvP par.1 (par.2.1.getD k 0)
      (qGenMat par.1 par.2.1 reps s k)),
    normVecP par.1 par.2.2.2 (c.getD s []))

/-- The parameters of an instance; `D` is read from the listed point `x`. -/
def parQ (I : QTMTInst) : QPar := (I.field.p, I.dims, shapeT I.shape, I.x.length)

/-- The data of the generators. -/
def qGenData (I : QTMTInst) : List QData :=
  (List.range I.gens.length).map (qdGen (parQ I) I.reps I.c)

/-- The data of the elements computed by a straight-line program in the generators. -/
def qEval (I : QTMTInst) (P : SLP) : List QData :=
  slpEval qdOne qdMul qdInv (parQ I) (qGenData I) P

/-! ### Lemmas on lists and matrices -/

theorem matrix_subsingleton' {R : Type*} {a : ℕ} (ha : a = 0) (A B : Matrix (Fin a) (Fin a) R) :
    A = B := by
  subst ha; ext i; exact i.elim0

theorem facOK_map' {p : ℕ} {dims : List ℕ} {M : (k : ℕ) → Matrix (Fin (dims.getD k 0))
    (Fin (dims.getD k 0)) (ZMod p)} {F G : ℕ → FMat}
    (hF : ∀ k < dims.length, decMat (decFp p) (dims.getD k 0) (dims.getD k 0) (F k) = M k)
    (hG : ∀ k < dims.length, decMat (decFp p) (dims.getD k 0) (dims.getD k 0) (G k) = (M k)⁻¹) :
    FacOK p dims ((List.range dims.length).map F) ((List.range dims.length).map G) M := by
  intro k
  by_cases hk : k < dims.length
  · rw [getD_map_range _ _ hk, getD_map_range _ _ hk]
    exact ⟨hF k hk, hG k hk⟩
  · have h0 : dims.getD k 0 = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
    exact ⟨matrix_subsingleton' h0 _ _, matrix_subsingleton' h0 _ _⟩

theorem forall₂_map_pmap' {α' β' γ' : Type*} (l : List α') (F : α' → β') {P : α' → Prop}
    (G : ∀ a, P a → γ') (H : ∀ a ∈ l, P a) (R : β' → γ' → Prop)
    (h : ∀ a (ha : a ∈ l), R (F a) (G a (H a ha))) : List.Forall₂ R (l.map F) (l.pmap G H) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    exact List.Forall₂.cons (h a (List.mem_cons_self ..))
      (ih (fun a ha => H a (List.mem_cons_of_mem _ ha)) fun a ha => h a (List.mem_cons_of_mem _ ha))

/-! ### The relation -/

section Rel

variable {I : QTMTInst} {p : ℕ}

/-- The listed data `a` are those of `g ∈ H`: the matrices decode to `ρ_i(g)` and their inverses,
and the vector is well formed and represents `ĉ_g` modulo `P`. -/
def QRel (I : QTMTInst) (p : ℕ) (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p))
    (ch : I.H → Fin I.D → ZMod p) (a : QData) (g : I.H) : Prop :=
  FacOK p I.dims a.1 a.2.1 (fun k => ρ k g) ∧ WellFormedVec p 1 I.D a.2.2 ∧
    decVec (decFp p) I.D a.2.2 - ch g ∈ I.Psp (decFp p)

variable [Fact p.Prime] {k : ℕ} (hv : I.ValidOver (decFp p) k) (hp : I.field.p = p)
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
  (hρ : I.RepOK (decFp p) ρ) {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch)

include hv

omit [Fact p.Prime] in
theorem xlen_eq' : I.x.length = I.D :=
  (hv.vecs_wf I.x (List.mem_append_right _ (List.mem_cons_self ..))).1

include hp

omit [Fact p.Prime] in
theorem parQ_eq : parQ I = (p, I.dims, shapeT I.shape, I.D) := by
  rw [parQ, xlen_eq' hv, hp]

omit hv in
/-- The listed tensor matrix decodes to `L_g`. -/
theorem decMat_tensorMatQ {g : I.H} {as ais : List FMat}
    (hfac : FacOK p I.dims as ais (fun k => ρ k g)) :
    decMat (decFp p) I.D I.D (tensorMatP p I.D I.dims as ais (shapeT I.shape)) = I.L ρ g := by
  have := decMat_tensorMatP hfac I.shape
  unfold QTMTInst.L
  rw [hp]
  exact this

include hch

omit hv in
theorem ch_one_mem : ch 1 ∈ I.Psp (decFp p) := by
  have h := hch.2.1 1 1
  rw [L_one I ρ hp, Matrix.one_mulVec, mul_one] at h
  have e : ch 1 = -(ch 1 - (ch 1 + ch 1)) := by abel
  rw [e]; exact Submodule.neg_mem _ h

omit hv in
theorem ch_inv_mem' (g : I.H) : ch g⁻¹ + (I.L ρ g⁻¹).mulVec (ch g) ∈ I.Psp (decFp p) := by
  have h1 := hch.2.1 g⁻¹ g
  rw [inv_mul_cancel] at h1
  have h0 := ch_one_mem hp hch
  have e : ch g⁻¹ + (I.L ρ g⁻¹).mulVec (ch g) =
      ch 1 - (ch 1 - (ch g⁻¹ + (I.L ρ g⁻¹).mulVec (ch g))) := by abel
  rw [e]; exact Submodule.sub_mem _ h0 h1

theorem qRel_one : QRel I p ρ ch (qdOne (parQ I)) 1 := by
  rw [parQ_eq hv hp]
  refine ⟨facOK_map' (fun k _ => by rw [decMat_idMatP]; exact (map_one (ρ k)).symm)
    (fun k _ => by
      rw [decMat_idMatP, map_one]; exact (Matrix.inv_eq_left_inv (mul_one 1)).symm), wellFormed_normVecP _ _, ?_⟩
  show decVec (decFp p) I.D (normVecP p I.D []) - ch 1 ∈ _
  rw [decVec_normVecP, decVec_nil, zero_sub]
  exact Submodule.neg_mem _ (ch_one_mem hp hch)

include hρ in
theorem qRel_mul {a b : QData} {g h : I.H} (ha : QRel I p ρ ch a g) (hb : QRel I p ρ ch b h) :
    QRel I p ρ ch (qdMul (parQ I) a b) (g * h) := by
  obtain ⟨ha1, -, ha3⟩ := ha
  obtain ⟨hb1, -, hb3⟩ := hb
  rw [parQ_eq hv hp]
  refine ⟨facOK_map' (fun k _ => ?_) (fun k _ => ?_), wellFormed_vecAddP _ _ _, ?_⟩
  · rw [decMat_matMulP, (ha1 k).1, (hb1 k).1]
    exact (map_mul (ρ k) g h).symm
  · rw [decMat_matMulP, (ha1 k).2, (hb1 k).2]
    exact (by rw [map_mul, Matrix.mul_inv_rev] :
      (ρ k (g * h))⁻¹ = (ρ k h)⁻¹ * (ρ k g)⁻¹).symm
  · show decVec (decFp p) I.D (vecAddP p I.D a.2.2 (matVecP p I.D
      (tensorMatP p I.D I.dims a.1 a.2.1 (shapeT I.shape)) b.2.2)) - ch (g * h) ∈ _
    rw [decVec_vecAddP, decVec_matVecP, decMat_tensorMatQ hp ha1]
    have h1 := hch.2.1 g h
    have h2 := (hv.invariant ρ hρ g).2 (Submodule.mem_map_of_mem hb3)
    rw [Matrix.toLin'_apply, Matrix.mulVec_sub] at h2
    have e : decVec (decFp p) I.D a.2.2 + (I.L ρ g).mulVec (decVec (decFp p) I.D b.2.2) -
        ch (g * h) = (decVec (decFp p) I.D a.2.2 - ch g) +
          ((I.L ρ g).mulVec (decVec (decFp p) I.D b.2.2) - (I.L ρ g).mulVec (ch h)) -
          (ch (g * h) - (ch g + (I.L ρ g).mulVec (ch h))) := by abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ ha3 h2) h1

include hρ in
theorem qRel_inv {a : QData} {g : I.H} (ha : QRel I p ρ ch a g) :
    QRel I p ρ ch (qdInv (parQ I) a) g⁻¹ := by
  obtain ⟨ha1, -, ha3⟩ := ha
  have hinv : ∀ k, ρ k g⁻¹ = (ρ k g)⁻¹ := fun k =>
    (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
  have hunit : ∀ k, IsUnit (ρ k g).det := fun k =>
    Matrix.isUnit_det_of_right_inverse (B := ρ k g⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
  have hfac' : FacOK p I.dims a.2.1 a.1 (fun k => ρ k g⁻¹) := by
    intro k
    refine ⟨by rw [(ha1 k).2]; exact (hinv k).symm, ?_⟩
    rw [(ha1 k).1]
    exact (by rw [hinv, Matrix.nonsing_inv_nonsing_inv _ (hunit k)] : (ρ k g⁻¹)⁻¹ = ρ k g).symm
  rw [parQ_eq hv hp]
  refine ⟨facOK_map' (fun k _ => ?_) (fun k _ => ?_), wellFormed_vecNegP _ _, ?_⟩
  · rw [decMat_normMatP]; exact (hfac' k).1
  · rw [decMat_normMatP]; exact (hfac' k).2
  · show decVec (decFp p) I.D (vecNegP p I.D (matVecP p I.D
      (tensorMatP p I.D I.dims a.2.1 a.1 (shapeT I.shape)) a.2.2)) - ch g⁻¹ ∈ _
    rw [decVec_vecNegP, decVec_matVecP, decMat_tensorMatQ hp hfac']
    have h1 := ch_inv_mem' hp hch g
    have h2 := (hv.invariant ρ hρ g⁻¹).2 (Submodule.mem_map_of_mem ha3)
    rw [Matrix.toLin'_apply, Matrix.mulVec_sub] at h2
    have e : -(I.L ρ g⁻¹).mulVec (decVec (decFp p) I.D a.2.2) - ch g⁻¹ =
        -((I.L ρ g⁻¹).mulVec (decVec (decFp p) I.D a.2.2) - (I.L ρ g⁻¹).mulVec (ch g)) -
          (ch g⁻¹ + (I.L ρ g⁻¹).mulVec (ch g)) := by abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ h2) h1

include hρ in
/-- The data of the generators represent the generators. -/
theorem qGenData_rel : ∃ gs : List I.H, gs.map Subtype.val = I.gens.map (decPerm I.m) ∧
    List.Forall₂ (QRel I p ρ ch) (qGenData I) gs := by
  have hmem : ∀ r (hr : r < I.gens.length), decPerm I.m I.gens[r] ∈ I.H := by
    intro r hr
    obtain ⟨σ, hσ⟩ := hv.perms _ (List.getElem_mem hr)
    rw [decPerm_eq hσ]
    exact mem_genGroup_of_permRep (List.getElem_mem hr) hσ
  refine ⟨(List.range I.gens.length).pmap
    (fun r hr => (⟨decPerm I.m I.gens[r], hmem r hr⟩ : I.H))
    (fun r hr => List.mem_range.1 hr), ?_, ?_⟩
  · refine List.ext_getElem (by simp) fun r h1 h2 => ?_
    simp
  · refine forall₂_map_pmap' _ _ _ _ _ fun r hr => ?_
    have hr' := List.mem_range.1 hr
    obtain ⟨σ, hσ⟩ := hv.perms _ (List.getElem_mem hr')
    have hσH : σ ∈ I.H := mem_genGroup_of_permRep (List.getElem_mem hr') hσ
    have hgσ : (⟨decPerm I.m I.gens[r], hmem r hr'⟩ : I.H) = ⟨σ, hσH⟩ :=
      Subtype.ext (decPerm_eq hσ)
    rw [hgσ, parQ_eq hv hp]
    have hrep : r < I.reps.length := by rw [hv.reps_len]; exact hr'
    have hα : ∀ k < I.dims.length, decMat (decFp p) (I.d k) (I.d k)
        (qGenMat p I.dims I.reps r k) = ρ k ⟨σ, hσH⟩ := by
      intro k hk
      refine Eq.trans ?_ (hρ k hk r hr' σ hσ).symm
      have e1 : decMat (decFp p) (I.d k) (I.d k) (qGenMat p I.dims I.reps r k) =
          decMat (decFp p) (I.d k) (I.d k) ((I.reps.getD r []).getD k []) :=
        decMat_normMatP (p := p) (I.dims.getD k 0) _
      rw [e1]
      have h1 : r < (I.reps.map fun r => decMat (decFp p) (I.d k) (I.d k) (r.getD k [])).length := by
        simpa using hrep
      rw [List.getD_eq_getElem _ _ h1, List.getElem_map, List.getD_eq_getElem _ _ hrep]
    refine ⟨facOK_map' (fun k hk => hα k hk) (fun k hk => ?_), wellFormed_normVecP _ _, ?_⟩
    · erw [decMat_matInvP (p := p) (I.dims.getD k 0) _ (B := ρ k (⟨σ, hσH⟩ : I.H)⁻¹)
        (by erw [hα k hk, ← map_mul, mul_inv_cancel, map_one]; rfl), hα k hk]
    · show decVec (decFp p) I.D (normVecP p I.D (I.c.getD r [])) - ch _ ∈ _
      rw [decVec_normVecP]
      have := Submodule.neg_mem _ (hch.2.2 r hr' σ hσ)
      rwa [neg_sub] at this

include hρ in
/-- **Evaluation of the data along a straight-line program.** -/
theorem qEval_rel (P : SLP) : ∃ gs : List I.H, gs.map Subtype.val = I.gens.map (decPerm I.m) ∧
    List.Forall₂ (QRel I p ρ ch) (qEval I P) (P.eval gs) := by
  obtain ⟨gs, hgs, hrel⟩ := qGenData_rel hv hp hρ hch
  exact ⟨gs, hgs, slpEval_spec (R := QRel I p ρ ch) (qRel_one hv hp hch)
    (fun _ _ _ _ ha hb => qRel_mul hv hp hρ hch ha hb) (fun _ _ ha => qRel_inv hv hp hρ hch ha)
    hrel P⟩

include hρ in
/-- The data of an element given by a straight-line program in the generators. -/
theorem qEval_single {P : SLP} {l : List ℕ} (hP : PermSLP I.m I.gens P [l]) :
    ∃ g : I.H, PermRep I.m l g.1 ∧ List.Forall₂ (QRel I p ρ ch) (qEval I P) [g] := by
  obtain ⟨gs, hgs, hrel⟩ := qEval_rel hv hp hρ hch P
  obtain ⟨-, hs, hrep, heval⟩ := hP
  have hmap : (P.eval gs).map Subtype.val = hs := by
    rw [← heval, ← hgs]
    have := SLP.eval_map I.H.subtype gs P
    simpa using this.symm
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ, PermRep I.m l σ ∧ hs = [σ] := by
    cases hrep with
    | cons h hnil => cases hnil; exact ⟨_, h, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : I.H, P.eval gs = [g] := by
    rcases h : P.eval gs with _ | ⟨g, _ | ⟨g', rest⟩⟩
    · rw [h] at hmap; simp at hmap
    · exact ⟨g, rfl⟩
    · rw [h] at hmap; simp at hmap
  rw [hg] at hmap hrel
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
  exact ⟨g, hmap ▸ hσ, hrel⟩

end Rel

end GroupIso.Deg2.Alg2
