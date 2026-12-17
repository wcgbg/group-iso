import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.ObsMath
import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.Coord
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupAlg
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadTrans

/-!
# The bad-tuple family with at least two pairs: the exact comparisons of the observations

The degree-2 comparisons of the bad-tuple family of `tensor:affine-reduction` ("match the complete operator tuple under `H_0`, modulo its scalar projection
subspaces [...] This is a degree-2 comparison: fixing the contracted arguments leaves two active
factors; the invariant scalar subspaces are its explicit relations") in the self-dual and mixed
general-linear patterns, for a paired pair `(j, l)` with slices along `i`.

The relations `𝕂 P_v N₀` depend on the mark `v`, so they are not invariant under `H` and cannot be
the relations of one instance of `quadratic:evaluation-problem` under `H`. Instead the scalar
`c ∈ 𝕂` of each mark is enumerated: for a source triple `S`, a candidate image `S'` and scalars
`cs`, the instance `instP C I i S S' cs` compares exactly (no relations) the marks of `S` and the
observations `P_v (M - c) P_v N₀` of the source with the marks of `S'` and the observations
`P_{v'} M' P_{v'} N₀` of the target. The union over `cs` of these transporters is the transporter
modulo the relations (`TTI2/Deep/W19Paired/Cos.lean`).

* `opBLc`, `dOpc`, `obsP`: the listed operator `(T(ξ) - c N₀) N₀^{-1}`, its compression
  `P_v (-) P_v`, and the listed observation `P_v (M - c) P_v N₀`; `opBLc_mul`, `obsP_dec`: their
  decoding;
* `triK`, `csK`, `x6`: the listed vector `((ξₖ, Oₖ))ₖ, ((ηₖ, 0))ₖ` of the module `W19Paired.sh6`;
* `instP`, `evalP`: the instance (the group, modules and matrices of the call, no relations, no
  translations);
* `validP`: it is valid for every catalogue constant and threshold;
* `transP_iff`: its transporter is the set of `h` mapping the marks exactly and the source
  observations exactly to the target observations.

Not a numbered environment; all proved.
-/

namespace GroupIso.W19Paired

open Matrix
open GroupIso.W17Bal (Ten con slcN kAll n0L resI eta0 Setting needT D_eq dim_eq_of_setting
  decMat_resL decMat_matV rank_N₀ sqM_cancel)
open GroupIso.W18Paired (MP pv Adm dmP dTri Tri prjL decMat_prjL jSl)
open GroupIso.W18Bal (flatM decFp_flatM wf_flatM length_flatM sh1 shB3 vB3 mkB mtB mkB_mulVec
  mtB_mulVec mkB_vB3 mtB_vB3 vecB3_ext wf_vec2B wf_zeroV ch_mem_Psp decFp_zeroV)
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1)
open GroupIso.W10DeepG2 (unitRows spanVecs_unitRows)
open GroupIso.W11DeepT (vec2 zeroV cat0)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (commSub)
open GroupIso.GroupIsoSec.CohomAlg2 (matMulP matInvP)

/-! ### The listed observations -/

section Alg

variable (C : ℕ) (I : QTMTInst) (i : ℕ)

/-- **The listed operator** `(T(ξ) - c N₀) N₀^{-1}` of the mark `ξ` for the tensor `t`. -/
noncomputable def opBLc (t ξ : FVec) (c : FMat) : FMat :=
  matMulP I.field.p (I.d (othJ i)) (resI C I i ξ t c)
    (matInvP I.field.p (I.d (othJ i)) (n0L C I i))

/-- **The listed projected operator** `P_v (M - c) P_v`. -/
noncomputable def dOpc (t : FVec) (v : FVec × FVec) (c : FMat) : FMat :=
  matMulP I.field.p (I.d (othJ i)) (matMulP I.field.p (I.d (othJ i)) (prjL C I i v)
    (opBLc C I i t v.1 c)) (prjL C I i v)

/-- **The listed observation** `P_v (M - c) P_v N₀`, as a listed vector of `V_j ⊗ V_l`. -/
noncomputable def obsP (t : FVec) (v : FVec × FVec) (c : FMat) : FVec :=
  flatM I.field.p (I.d (othJ i)) (I.d (othL i))
    (matMulP I.field.p (I.d (othJ i)) (dOpc C I i t v c) (n0L C I i))

/-- The marks of a listed triple, by index. -/
def triK (S : Tri) : Fin 3 → FVec × FVec := ![S.1, S.2.1, S.2.2]

/-- The scalars of a listed triple, by index. -/
def csK (cs : FMat × FMat × FMat) : Fin 3 → FMat := ![cs.1, cs.2.1, cs.2.2]

/-- **The listed vector of the observation module**: the first vectors of the marks with the
observations shifted by the scalars, and the second vectors of the marks. -/
noncomputable def x6 (t : FVec) (S : Tri) (cs : FMat × FMat × FMat) : FVec :=
  v6 I.field.p (I.d i) (fun k => (triK S k).1) (fun k => obsP C I i t (triK S k) (csK cs k))
    (fun k => (triK S k).2) (fun _ => zeroV (I.d (othJ i) * I.d (othL i)))

/-- The dimension of the observation module. -/
def d6 (I : QTMTInst) (i : ℕ) : ℕ := 6 * (I.d i + I.d (othJ i) * I.d (othL i))

/-- **The exact comparison of the observations of a triple of marks** (`tensor:affine-reduction`),
with the scalars `cs` of the source marks. -/
noncomputable def instP (S S' : Tri) (cs : FMat × FMat × FMat) : QTMTInst where
  field := I.field
  m := I.m
  gens := I.gens
  dims := I.dims
  reps := I.reps
  shape := sh6 i
  P := []
  N := unitRows (d6 I i)
  c := I.gens.map fun _ => zeroV (d6 I i)
  x := x6 C I i I.x S cs
  y := x6 C I i I.y S' ([], [], [])
  budget := I.budget

/-- **The exact comparison with the empty catalogue.** -/
noncomputable def evalP (S S' : Tri) (cs : FMat × FMat × FMat) : EvalQTMTInst :=
  ⟨instP C I i S S' cs, I.dims.length, cat0⟩

theorem instP_D (S S' : Tri) (cs : FMat × FMat × FMat) : (instP C I i S S' cs).D = d6 I i := by
  show shapeDim I.d (sh6 i) = _
  simp only [sh6, shB3, sh1, GroupIso.W18Bal.shapeDim_shB, d6]
  show I.d i * 1 + (I.d (othJ i) * (I.d (othL i) * 1) + (I.d i * 1 + (I.d (othJ i) *
    (I.d (othL i) * 1) + (I.d i * 1 + (I.d (othJ i) * (I.d (othL i) * 1) + (I.d i * 1 +
    (I.d (othJ i) * (I.d (othL i) * 1) + (I.d i * 1 + (I.d (othJ i) * (I.d (othL i) * 1) +
    (I.d i * 1 + (I.d (othJ i) * (I.d (othL i) * 1) + 0))))))))))) = _
  ring

theorem length_obsP (t : FVec) (v : FVec × FVec) (c : FMat) :
    (obsP C I i t v c).length = I.d (othJ i) * I.d (othL i) := length_flatM _ _ _ _

end Alg

/-! ### Decoding -/

/-- The product of list matrices `n × n` and `n × m` for `n = m`. -/
theorem decMat_matMulP_rect {p : ℕ} [Fact p.Prime] {n m : ℕ} (h : n = m) (A B : FMat) :
    decMat (decFp p) n m (matMulP p n A B) = decMat (decFp p) n n A * decMat (decFp p) n m B := by
  subst h
  exact GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP n A B

theorem dTri_triK (p n : ℕ) (S : Tri) (k : Fin 3) : dTri p n S k = dmP p n (triK S k) := by
  fin_cases k <;> rfl

section Dec

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  {i : ℕ} (hi : i < 3)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
include hg hi hS

/-- **The listed shifted operator** `X` satisfies `X N₀ = T(ξ) - c N₀`. -/
theorem opBLc_mul (t ξ : FVec) (c : FMat) :
    decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (opBLc C g.1 i t ξ c) *
        vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) =
      con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
        (decVec (decFp g.1.field.p) (g.1.d i) ξ) -
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) c *
        vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) := by
  have hd := dim_eq_of_setting hS
  set N₀ := vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))
  have hN : decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othL i)) (n0L C g.1 i) = N₀ := by
    rw [n0L, decMat_matV]
  have hX : decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othL i)) (resI C g.1 i ξ t c) =
      con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
        (decVec (decFp g.1.field.p) (g.1.d i) ξ) -
      decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) c * N₀ := by
    rw [resI, decMat_resL g.1.d hi (D_eq hg.shape), hN]
  have hrk : (GroupIso.W14T23.sqM hd N₀).rank = g.1.d (othJ i) := by
    rw [GroupIso.W14T23.sqM, show (Fin.cast hd : Fin (g.1.d (othJ i)) → Fin (g.1.d (othL i))) =
      (finCongr hd : Fin (g.1.d (othJ i)) ≃ Fin (g.1.d (othL i))) from rfl]
    rw [show N₀.submatrix id (finCongr hd) = N₀.submatrix (Equiv.refl _) (finCongr hd) from rfl,
      Matrix.rank_submatrix N₀ (Equiv.refl _) (finCongr hd)]
    exact rank_N₀ hS
  obtain ⟨Bi, hBi⟩ := GroupIso.W15T23.exists_mul_eq_one_of_rank _ hrk
  have hBi' : decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (n0L C g.1 i) * Bi =
      1 := by
    rw [GroupIso.W15T23.decMat_sq hd, hN]; exact hBi
  rw [opBLc, GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP,
    GroupIso.GroupIsoSec.CohomAlg2.decMat_matInvP _ _ hBi', GroupIso.W15T23.decMat_sq hd,
    GroupIso.W15T23.decMat_sq hd, hN, hX]
  exact sqM_cancel hd _ _ (Matrix.isUnit_det_of_right_inverse hBi)

/-- **The listed observation decodes to `P_v X P_v N₀`** for an admissible mark, with
`X = (T(ξ) - c N₀) N₀^{-1}` (`opBLc_mul`). -/
theorem obsP_dec (t : FVec) (v : FVec × FVec) (c : FMat)
    (hv : Adm (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmP g.1.field.p (g.1.d i) v)) :
    (Matrix.of fun (y1 : Fin (g.1.d (othJ i))) (y2 : Fin (g.1.d (othL i))) =>
        decFp g.1.field.p ((obsP C g.1 i t v c).getD (y2 + g.1.d (othL i) * y1) [])) =
      pv (jSl C g i (othL i)) (jSl C g i (othJ i))
          (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
          (dmP g.1.field.p (g.1.d i) v) *
        decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (opBLc C g.1 i t v.1 c) *
        pv (jSl C g i (othL i)) (jSl C g i (othJ i))
          (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
          (dmP g.1.field.p (g.1.d i) v) *
        vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) := by
  have hd := dim_eq_of_setting hS
  ext y1 y2
  rw [Matrix.of_apply, obsP, decFp_flatM, decMat_matMulP_rect hd, n0L, decMat_matV, dOpc,
    GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP, GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP,
    decMat_prjL hg hi v hv]

end Dec

/-! ### Validity and the transporter -/

section Spec

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {i : ℕ} (hi : i < 3)

/-- The decoded observation of a listed vector. -/
noncomputable def obsD (C : ℕ) (g : CallSt) (i : ℕ) (t : FVec) (v : FVec × FVec) (c : FMat) :
    Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othL i))) (ZMod g.1.field.p) :=
  Matrix.of fun y1 y2 => decFp g.1.field.p ((obsP C g.1 i t v c).getD (y2 + g.1.d (othL i) * y1) [])

omit [Fact g.1.field.p.Prime] in
theorem psp_nil (S S' : Tri) (cs : FMat × FMat × FMat) :
    (instP C g.1 i S S' cs).Psp (decFp g.1.field.p) = ⊥ := by
  show spanVecs _ _ [] = ⊥
  rw [spanVecs]; simp

include hg in
theorem wf_x6 (t : FVec) (S : Tri) (cs : FMat × FMat × FMat) :
    WellFormedVec g.1.field.p g.1.field.deg (d6 g.1 i) (x6 C g.1 i t S cs) := by
  have hp0 : 0 < g.1.field.p := (Fact.out : g.1.field.p.Prime).pos
  have hdeg : g.1.field.deg = 1 := by rw [hg.ok.1.2.1]; rfl
  rw [hdeg]
  refine ⟨?_, fun e he => ?_⟩
  · simp only [x6, v6, vB3, List.length_append, GroupIso.W18Bal.length_vec2, length_obsP, GroupIso.W18Bal.length_zeroV,
      List.length_nil, d6]
    ring
  · simp only [x6, v6, vB3, List.append_nil, List.mem_append] at he
    rcases he with he | he | he | he | he | he
    · exact wf_vec2B hp0 _ _ _ (wf_flatM hp0 _ _ _) e he
    · exact wf_vec2B hp0 _ _ _ (wf_flatM hp0 _ _ _) e he
    · exact wf_vec2B hp0 _ _ _ (wf_flatM hp0 _ _ _) e he
    · exact wf_vec2B hp0 _ _ _ (wf_zeroV hp0 _) e he
    · exact wf_vec2B hp0 _ _ _ (wf_zeroV hp0 _) e he
    · exact wf_vec2B hp0 _ _ _ (wf_zeroV hp0 _) e he

include hg hi in
/-- **The exact comparison is valid** for every catalogue constant and threshold. -/
theorem validP (S S' : Tri) (cs : FMat × FMat × FMat) (κ β C' : ℕ) :
    (evalP C g.1 i S S' cs).Valid 2 κ β C' := by
  obtain ⟨hpr, hfield, hv⟩ := hg.ok.1
  have hp0 : 0 < g.1.field.p := hpr.pos
  have hdeg : g.1.field.deg = 1 := by rw [hfield]; rfl
  set J := instP C g.1 i S S' cs with hJ
  have hD : J.D = d6 g.1 i := instP_D C g.1 i S S' cs
  have hN : J.Nsp (decFp g.1.field.p) = ⊤ := spanVecs_unitRows hD
  have hc0 : ∀ j, decVec (decFp g.1.field.p) J.D (J.c.getD j []) = 0 := by
    intro j
    by_cases hj : j < g.1.gens.length
    · show decVec _ _ ((g.1.gens.map fun _ => zeroV (d6 g.1 i)).getD j []) = 0
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hD]
      exact GroupIso.W11DeepT.decVec_zeroV _
    · show decVec _ _ ((g.1.gens.map fun _ => zeroV (d6 g.1 i)).getD j []) = 0
      rw [List.getD_eq_default _ _ (by simpa using hj)]
      funext k; simp [decVec, decFp]
  have hsh : ∀ c ∈ sh6 i, c = [⟨i, true, 0⟩] ∨
      c = [⟨othJ i, false, 0⟩, ⟨othL i, false, 0⟩] := by
    intro c hc
    simp only [sh6, shB3, sh1, GroupIso.W18Bal.shB, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain h | h | h | h | h | h | h | h | h | h | h | h := hc <;> simp [h]
  have hval : J.ValidOver (decFp g.1.field.p) 2 := by
    refine
      { perms := hv.perms
        reps_len := hv.reps_len
        reps_wf := hv.reps_wf
        rep := hv.rep
        factors := fun c hc f hf => ?_
        degree := by simp [TensorShape.degree, J, instP, sh6, shB3, sh1, GroupIso.W18Bal.shB]
        vecs_wf := fun u hu => ?_
        P_le_N := by rw [hN]; exact le_top
        invariant := fun ρ' _ h => ⟨by rw [hN]; exact le_top, by
          rw [psp_nil]; exact le_of_eq (Submodule.map_bot _)⟩
        cocycle := fun ρ' _ => ⟨fun _ => 0, fun h => by rw [hN]; trivial,
          fun g h => by simp, fun j hj σ _ => by rw [hc0 j]; simp⟩
        x_mem := by rw [hN]; trivial
        y_mem := by rw [hN]; trivial
        budget := hv.budget }
    · show f.idx < g.1.dims.length
      have hs3 : 3 ≤ g.1.dims.length := by rcases hg.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      have h1 := GroupIso.W16Jz.othJ_lt' i
      have h2 : othL i < 3 := GroupIso.W16Jz.othL_lt' i
      rcases hsh c hc with rfl | rfl <;> simp at hf
      · rw [hf]; simp; omega
      · rcases hf with rfl | rfl <;> simp <;> omega
    · show WellFormedVec g.1.field.p g.1.field.deg J.D u
      simp only [J, instP, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with ((hu | hu) | hu) | rfl | rfl
      · simp at hu
      · rw [hD, hdeg]
        simp only [unitRows, List.mem_map, List.mem_range] at hu
        obtain ⟨k, -, rfl⟩ := hu
        refine ⟨by simp [GroupIso.Deg2.Alg2.FpA.unitV], fun e he => ?_⟩
        simp only [GroupIso.Deg2.Alg2.FpA.unitV, List.mem_map, List.mem_range] at he
        obtain ⟨k', -, rfl⟩ := he
        refine ⟨rfl, fun x hx => ?_⟩
        rw [List.mem_singleton.1 hx]
        split_ifs <;> [exact hpr.one_lt; exact hp0]
      · rw [hD, hdeg]
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hu
        exact ⟨GroupIso.W18Bal.length_zeroV _, wf_zeroV hp0 _⟩
      · rw [hD]; exact wf_x6 hg _ _ _
      · rw [hD]; exact wf_x6 hg _ _ _
  refine ⟨⟨hpr, hfield, hval⟩, ?_, fun ρ' _ => ?_⟩
  · intro c hc
    rcases hsh c hc with rfl | rfl <;> exact (List.length_filter_le _ _).trans (by simp)
  · exact GroupIso.W11DeepT.catalogueOK_cat0 hp0 _ _ _ ρ' κ β C'

/-- **The transporter of the exact comparison** (`tensor:affine-reduction`): the `h ∈ H` mapping the
marks `vₖ` of `S` to the marks `v'ₖ` of `S'` and the shifted source observations exactly to the
target observations. -/
theorem transP_iff (S S' : Tri) (cs : FMat × FMat × FMat)
    {ch : g.1.H → Fin (instP C g.1 i S S' cs).D → ZMod g.1.field.p}
    (hch : (instP C g.1 i S S' cs).CocycleOK (decFp g.1.field.p) ρ ch) (σ : Equiv.Perm (Fin g.1.m)) :
    σ ∈ (instP C g.1 i S S' cs).Trans (decFp g.1.field.p) ρ ch ↔ ∃ h : g.1.H, h.1 = σ ∧
      ∀ k, (ρ i h)⁻¹ᵀ *ᵥ (dmP g.1.field.p (g.1.d i) (triK S k)).1 =
          (dmP g.1.field.p (g.1.d i) (triK S' k)).1 ∧
        (ρ i h)⁻¹ᵀ *ᵥ (dmP g.1.field.p (g.1.d i) (triK S k)).2 =
          (dmP g.1.field.p (g.1.d i) (triK S' k)).2 ∧
        ρ (othJ i) h * obsD C g i g.1.x (triK S k) (csK cs k) * (ρ (othL i) h)ᵀ =
          obsD C g i g.1.y (triK S' k) [] := by
  have hD : (instP C g.1 i S S' cs).D = d6 g.1 i := instP_D C g.1 i S S' cs
  have hc0 : ∀ j < (instP C g.1 i S S' cs).gens.length,
      decVec (decFp g.1.field.p) (instP C g.1 i S S' cs).D ((instP C g.1 i S S' cs).c.getD j []) =
        0 := by
    intro j hj
    show decVec _ _ ((g.1.gens.map fun _ => zeroV (d6 g.1 i)).getD j []) = 0
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map, hD]
    exact GroupIso.W11DeepT.decVec_zeroV _
  have hch0 : ∀ h, ch h = 0 := fun h => by
    have := ch_mem_Psp (I := instP C g.1 i S S' cs) (p := g.1.field.p) rfl hc0
      (fun h => by rw [psp_nil]; exact le_of_eq (Submodule.map_bot _)) hch h
    rwa [psp_nil, Submodule.mem_bot] at this
  have hlen : ∀ (t : FVec) (S₀ : Tri) (cs₀ : FMat × FMat × FMat) (k : Fin 3),
      ((fun k => obsP C g.1 i t (triK S₀ k) (csK cs₀ k)) k).length =
        g.1.d (othJ i) * g.1.d (othL i) := fun t S₀ cs₀ k => length_obsP _ _ _ _ _ _
  have hlen0 : ∀ k : Fin 3, ((fun _ => zeroV (g.1.d (othJ i) * g.1.d (othL i))) k : FVec).length =
      g.1.d (othJ i) * g.1.d (othL i) := fun k => GroupIso.W18Bal.length_zeroV _
  have key : ∀ h : g.1.H,
      (instP C g.1 i S S' cs).L ρ h *ᵥ decVec (decFp g.1.field.p) (instP C g.1 i S S' cs).D
          (instP C g.1 i S S' cs).x + ch h -
        decVec (decFp g.1.field.p) (instP C g.1 i S S' cs).D (instP C g.1 i S S' cs).y ∈
          (instP C g.1 i S S' cs).Psp (decFp g.1.field.p) ↔
      ∀ k, (ρ i h)⁻¹ᵀ *ᵥ (dmP g.1.field.p (g.1.d i) (triK S k)).1 =
          (dmP g.1.field.p (g.1.d i) (triK S' k)).1 ∧
        (ρ i h)⁻¹ᵀ *ᵥ (dmP g.1.field.p (g.1.d i) (triK S k)).2 =
          (dmP g.1.field.p (g.1.d i) (triK S' k)).2 ∧
        ρ (othJ i) h * obsD C g i g.1.x (triK S k) (csK cs k) * (ρ (othL i) h)ᵀ =
          obsD C g i g.1.y (triK S' k) [] := by
    intro h
    rw [psp_nil, Submodule.mem_bot, hch0, add_zero, sub_eq_zero]
    show shapeMat g.1.field.p g.1.d (fun i => ρ i h) (sh6 i) *ᵥ (decVec (decFp g.1.field.p) (shapeDim g.1.d (sh6 i)) (x6 C g.1 i g.1.x S cs)) = (decVec (decFp g.1.field.p) (shapeDim g.1.d (sh6 i)) (x6 C g.1 i g.1.y S' ([], [], []))) ↔ _
    have hcsK : csK ([], [], []) = fun _ => ([] : FMat) := by
      funext k; fin_cases k <;> rfl
    have hmkX : ∀ k, mkA g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (sh6 i)) (x6 C g.1 i g.1.x S cs)) k = decVec (decFp g.1.field.p) (g.1.d i) (triK S k).1 :=
      mkA_v6 (d := g.1.d) (i := i) (p := g.1.field.p) (fun k => (triK S k).1) (fun k => obsP C g.1 i g.1.x (triK S k) (csK cs k))
        (fun k => (triK S k).2) (fun _ => zeroV (g.1.d (othJ i) * g.1.d (othL i))) (hlen g.1.x S cs)
    have hmkY : ∀ k, mkA g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (sh6 i)) (x6 C g.1 i g.1.y S' ([], [], []))) k = decVec (decFp g.1.field.p) (g.1.d i) (triK S' k).1 :=
      mkA_v6 (d := g.1.d) (i := i) (p := g.1.field.p) (fun k => (triK S' k).1)
        (fun k => obsP C g.1 i g.1.y (triK S' k) (csK ([], [], []) k)) (fun k => (triK S' k).2)
        (fun _ => zeroV (g.1.d (othJ i) * g.1.d (othL i))) (hlen g.1.y S' ([], [], []))
    have hmtX : ∀ k, mtA g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (sh6 i)) (x6 C g.1 i g.1.x S cs)) k = obsD C g i g.1.x (triK S k) (csK cs k) :=
      mtA_v6 (d := g.1.d) (i := i) (p := g.1.field.p) (fun k => (triK S k).1) (fun k => obsP C g.1 i g.1.x (triK S k) (csK cs k))
        (fun k => (triK S k).2) (fun _ => zeroV (g.1.d (othJ i) * g.1.d (othL i))) (hlen g.1.x S cs)
    have hmtY : ∀ k, mtA g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (sh6 i)) (x6 C g.1 i g.1.y S' ([], [], []))) k = obsD C g i g.1.y (triK S' k) [] := fun k => by
      rw [x6, mtA_v6 (d := g.1.d) (i := i) (p := g.1.field.p) (fun k => (triK S' k).1)
        (fun k => obsP C g.1 i g.1.y (triK S' k) (csK ([], [], []) k)) (fun k => (triK S' k).2)
        (fun _ => zeroV (g.1.d (othJ i) * g.1.d (othL i))) (hlen g.1.y S' ([], [], [])), hcsK]
      rfl
    have htX : tl3 g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (sh6 i)) (x6 C g.1 i g.1.x S cs)) = decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i))
        (vB3 g.1.field.p (g.1.d i) (fun k => (triK S k).2) (fun _ => zeroV (g.1.d (othJ i) * g.1.d (othL i)))) :=
      tl3_v6 (d := g.1.d) (i := i) (p := g.1.field.p) (fun k => (triK S k).1) (fun k => obsP C g.1 i g.1.x (triK S k) (csK cs k))
        (fun k => (triK S k).2) (fun _ => zeroV (g.1.d (othJ i) * g.1.d (othL i))) (hlen g.1.x S cs)
    have htY : tl3 g.1.d i (decVec (decFp g.1.field.p) (shapeDim g.1.d (sh6 i)) (x6 C g.1 i g.1.y S' ([], [], []))) = decVec (decFp g.1.field.p) (shapeDim g.1.d (shB3 i))
        (vB3 g.1.field.p (g.1.d i) (fun k => (triK S' k).2) (fun _ => zeroV (g.1.d (othJ i) * g.1.d (othL i)))) :=
      tl3_v6 (d := g.1.d) (i := i) (p := g.1.field.p) (fun k => (triK S' k).1)
        (fun k => obsP C g.1 i g.1.y (triK S' k) (csK ([], [], []) k)) (fun k => (triK S' k).2)
        (fun _ => zeroV (g.1.d (othJ i) * g.1.d (othL i))) (hlen g.1.y S' ([], [], []))
    have e0 : ∀ k : Fin 3, (Matrix.of fun (y1 : Fin (g.1.d (othJ i))) (y2 : Fin (g.1.d (othL i))) =>
        decFp g.1.field.p (((fun _ => zeroV (g.1.d (othJ i) * g.1.d (othL i))) k : FVec).getD (y2 + g.1.d (othL i) * y1) []))
          = 0 := fun k => by
      ext y1 y2; rw [Matrix.of_apply, decFp_zeroV]; rfl
    constructor
    · intro e k
      have e1 := congrArg (fun z => mkA g.1.d i z k) e
      have e2 := congrArg (fun z => mtA g.1.d i z k) e
      have e3 := congrArg (fun z => mkB g.1.d i (tl3 g.1.d i z) k) e
      rw [mkA_mulVec, hmkX, hmkY] at e1
      rw [mtA_mulVec, hmtX, hmtY] at e2
      rw [tl3_mulVec, mkB_mulVec, htX, htY, mkB_vB3 _ _ hlen0, mkB_vB3 _ _ hlen0] at e3
      exact ⟨e1, e3, e2⟩
    · intro hk
      refine vec6_ext (fun k => ⟨?_, ?_⟩) ?_
      · rw [mkA_mulVec, hmkX, hmkY]; exact (hk k).1
      · rw [mtA_mulVec, hmtX, hmtY]; exact (hk k).2.2
      · rw [tl3_mulVec, htX, htY]
        refine GroupIso.W18Bal.vecB3_ext fun k => ⟨?_, ?_⟩
        · rw [mkB_mulVec, mkB_vB3 _ _ hlen0, mkB_vB3 _ _ hlen0]; exact (hk k).2.1
        · rw [mtB_mulVec, mtB_vB3 _ _ hlen0, mtB_vB3 _ _ hlen0, e0 k, Matrix.mul_zero,
            Matrix.zero_mul]
  constructor
  · rintro ⟨h, rfl, e⟩
    exact ⟨h, rfl, (key h).1 e⟩
  · rintro ⟨h, rfl, e⟩
    exact ⟨h, rfl, (key h).2 e⟩

end Spec

end GroupIso.W19Paired
