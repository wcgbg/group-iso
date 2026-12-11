import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.BCoord
import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GObs
import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GAlg
import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.Inst

/-!
# The mixed general-linear pattern: the exact comparisons of the observations

The degree-2 comparisons of the bad-tuple family of `tensor:affine-reduction` ("match the complete operator tuple under `H_0`, modulo its scalar projection
subspaces [...] This is a degree-2 comparison: fixing the contracted arguments leaves two active
factors; the invariant scalar subspaces are its explicit relations") in the mixed general-linear
pattern, with the marks `v = (ξ, u, ψ)` of `TTI2/Deep/W21PGL/GMath.lean`, for a paired pair
`(j, l)` with slices along `i`. This is `TTI2/Deep/W19Paired/Inst.lean` for these marks: as there,
the scalar `c ∈ 𝕂` of each mark is enumerated (the relations `𝕂 P_v N₀` depend on the mark), and
for a source triple `S`, a candidate image `S'` and scalars `cs` the instance compares exactly the
marks and the shifted observations `P_v (M - c) P_v N₀` of the source with the marks and the
observations `P_{v'} M' P_{v'} N₀` of the target.

* `dOpcG`, `obsG`: the compression `P_v (M - c) P_v` of the listed operator
  `W19Paired.opBLc` and the listed observation; `obsG_dec`: its decoding;
* `triKG`, `x6G`, `d6G`: the listed vector `((ξₖ, Oₖ))ₖ, ((uₖ, ψₖ))ₖ` of the module
  `W21PGL.sh6G`;
* `instG`, `evalG`: the instance (the group, modules and matrices of the call, no relations, no
  translations); `validG`: it is valid for every catalogue constant and threshold;
* `transG_iff`: its transporter is the set of `h` mapping the marks exactly and the source
  observations exactly to the target observations.

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix
open GroupIso.W17Bal (Ten con slcN kAll n0L resI eta0 Setting needT D_eq dim_eq_of_setting
  decMat_matV rank_N₀ sqM_cancel)
open GroupIso.W18Paired (jSl)
open GroupIso.W19Paired (opBLc opBLc_mul csK decMat_matMulP_rect)
open GroupIso.W18Bal (flatM decFp_flatM wf_flatM length_flatM sh1 wf_vec2B wf_zeroV ch_mem_Psp)
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1)
open GroupIso.W10DeepG2 (unitRows spanVecs_unitRows)
open GroupIso.W11DeepT (vec2 zeroV cat0)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (commSub)
open GroupIso.GroupIsoSec.CohomAlg2 (matMulP)

/-! ### The listed observations -/

section Alg

variable (C : ℕ) (I : QTMTInst) (i : ℕ)

/-- **The listed projected operator** `P_v (M - c) P_v`. -/
noncomputable def dOpcG (t : FVec) (v : MLG) (c : FMat) : FMat :=
  matMulP I.field.p (I.d (othJ i)) (matMulP I.field.p (I.d (othJ i)) (prjG C I i v)
    (opBLc C I i t v.1 c)) (prjG C I i v)

/-- **The listed observation** `P_v (M - c) P_v N₀`, as a listed vector of `V_j ⊗ V_l`. -/
noncomputable def obsG (t : FVec) (v : MLG) (c : FMat) : FVec :=
  flatM I.field.p (I.d (othJ i)) (I.d (othL i))
    (matMulP I.field.p (I.d (othJ i)) (dOpcG C I i t v c) (n0L C I i))

/-- The marks of a listed triple, by index. -/
def triKG (S : TriG) : Fin 3 → MLG := ![S.1, S.2.1, S.2.2]

/-- **The listed vector of the observation module**: the vectors `ξ` of the marks with the
observations shifted by the scalars, and the vectors `u` and functionals `ψ` of the marks. -/
noncomputable def x6G (t : FVec) (S : TriG) (cs : FMat × FMat × FMat) : FVec :=
  v6G I.field.p (I.d i) (I.d (othJ i)) (fun k => (triKG S k).1)
    (fun k => obsG C I i t (triKG S k) (csK cs k)) (fun k => (triKG S k).2.1)
    (fun k => (triKG S k).2.2)

/-- The dimension of the observation module. -/
def d6G (I : QTMTInst) (i : ℕ) : ℕ :=
  3 * (I.d i + I.d (othJ i) * I.d (othL i)) + 6 * I.d (othJ i)

/-- **The exact comparison of the observations of a triple of marks** (`tensor:affine-reduction`),
with the scalars `cs` of the source marks. -/
noncomputable def instG (S S' : TriG) (cs : FMat × FMat × FMat) : QTMTInst where
  field := I.field
  m := I.m
  gens := I.gens
  dims := I.dims
  reps := I.reps
  shape := sh6G i
  P := []
  N := unitRows (d6G I i)
  c := I.gens.map fun _ => zeroV (d6G I i)
  x := x6G C I i I.x S cs
  y := x6G C I i I.y S' ([], [], [])
  budget := I.budget

/-- **The exact comparison with the empty catalogue.** -/
noncomputable def evalG (S S' : TriG) (cs : FMat × FMat × FMat) : EvalQTMTInst :=
  ⟨instG C I i S S' cs, I.dims.length, cat0⟩

theorem instG_D (S S' : TriG) (cs : FMat × FMat × FMat) : (instG C I i S S' cs).D = d6G I i := by
  show shapeDim I.d (sh6G i) = _
  simp only [sh6G, shU3, sh1, GroupIso.W18Bal.shapeDim_shB, shapeDim_shU, d6G]
  show I.d i * 1 + (I.d (othJ i) * (I.d (othL i) * 1) + (I.d i * 1 + (I.d (othJ i) *
    (I.d (othL i) * 1) + (I.d i * 1 + (I.d (othJ i) * (I.d (othL i) * 1) +
    (I.d (othJ i) * 1 + (I.d (othJ i) * 1 + (I.d (othJ i) * 1 + (I.d (othJ i) * 1 +
    (I.d (othJ i) * 1 + (I.d (othJ i) * 1 + 0))))))))))) = _
  ring

theorem length_obsG (t : FVec) (v : MLG) (c : FMat) :
    (obsG C I i t v c).length = I.d (othJ i) * I.d (othL i) := length_flatM _ _ _ _

end Alg

theorem dTriG_triKG (p m n : ℕ) (S : TriG) (k : Fin 3) :
    dTriG p m n S k = dmG p m n (triKG S k) := by
  fin_cases k <;> rfl

/-! ### Decoding -/

section Dec

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  {i : ℕ} (hi : i < 3) {o : Bool} (hC : lcC1 ≤ C) (hρ : g.1.RepOK (decFp g.1.field.p) ρ)
  (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
include hg hi hC hρ hirr hS

/-- **The listed observation decodes to `P_v X P_v N₀`** for an admissible mark, with
`X = (T(ξ) - c N₀) N₀^{-1}` (`W19Paired.opBLc_mul`). -/
theorem obsG_dec (t : FVec) (v : MLG) (c : FMat)
    (hv : AdmG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v)) :
    (Matrix.of fun (y1 : Fin (g.1.d (othJ i))) (y2 : Fin (g.1.d (othL i))) =>
        decFp g.1.field.p ((obsG C g.1 i t v c).getD (y2 + g.1.d (othL i) * y1) [])) =
      pvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
          (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) *
        decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (opBLc C g.1 i t v.1 c) *
        pvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
          (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) *
        vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) := by
  have hd := dim_eq_of_setting hS
  ext y1 y2
  rw [Matrix.of_apply, obsG, decFp_flatM, decMat_matMulP_rect hd, n0L, decMat_matV, dOpcG,
    GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP, GroupIso.GroupIsoSec.CohomAlg2.decMat_matMulP,
    decMat_prjG hg hi hC hρ hirr hS v hv]

end Dec

/-! ### Validity and the transporter -/

section Spec

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ}
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  {i : ℕ} (hi : i < 3)

/-- The decoded observation of a listed vector. -/
noncomputable def obsDG (C : ℕ) (g : CallSt) (i : ℕ) (t : FVec) (v : MLG) (c : FMat) :
    Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othL i))) (ZMod g.1.field.p) :=
  Matrix.of fun y1 y2 => decFp g.1.field.p ((obsG C g.1 i t v c).getD (y2 + g.1.d (othL i) * y1) [])

omit [Fact g.1.field.p.Prime] in
theorem pspG_nil (S S' : TriG) (cs : FMat × FMat × FMat) :
    (instG C g.1 i S S' cs).Psp (decFp g.1.field.p) = ⊥ := by
  show spanVecs _ _ [] = ⊥
  rw [spanVecs]; simp

include hg in
theorem wf_x6G (t : FVec) (S : TriG) (cs : FMat × FMat × FMat) :
    WellFormedVec g.1.field.p g.1.field.deg (d6G g.1 i) (x6G C g.1 i t S cs) := by
  have hp0 : 0 < g.1.field.p := (Fact.out : g.1.field.p.Prime).pos
  have hdeg : g.1.field.deg = 1 := by rw [hg.ok.1.2.1]; rfl
  have hnil : ∀ e ∈ ([] : FVec), e.length = 1 ∧ ∀ x ∈ e, x < g.1.field.p := by simp
  have huL : ∀ n u ψ, ∀ e ∈ uL g.1.field.p n u ψ, e.length = 1 ∧ ∀ x ∈ e, x < g.1.field.p :=
    fun n u ψ => wf_vec2B hp0 _ _ _ (wf_vec2B hp0 _ _ _ hnil)
  rw [hdeg]
  refine ⟨?_, fun e he => ?_⟩
  · simp only [x6G, v6G, vU3, List.length_append, GroupIso.W18Bal.length_vec2, length_obsG,
      length_uL, List.length_nil, d6G]
    ring
  · simp only [x6G, v6G, vU3, List.append_nil, List.mem_append] at he
    rcases he with he | he | he | he | he | he
    · exact wf_vec2B hp0 _ _ _ (wf_flatM hp0 _ _ _) e he
    · exact wf_vec2B hp0 _ _ _ (wf_flatM hp0 _ _ _) e he
    · exact wf_vec2B hp0 _ _ _ (wf_flatM hp0 _ _ _) e he
    · exact huL _ _ _ e he
    · exact huL _ _ _ e he
    · exact huL _ _ _ e he

include hg hi in
/-- **The exact comparison is valid** for every catalogue constant and threshold. -/
theorem validG (S S' : TriG) (cs : FMat × FMat × FMat) (κ β C' : ℕ) :
    (evalG C g.1 i S S' cs).Valid 2 κ β C' := by
  obtain ⟨hpr, hfield, hv⟩ := hg.ok.1
  have hp0 : 0 < g.1.field.p := hpr.pos
  have hdeg : g.1.field.deg = 1 := by rw [hfield]; rfl
  set J := instG C g.1 i S S' cs with hJ
  have hD : J.D = d6G g.1 i := instG_D C g.1 i S S' cs
  have hN : J.Nsp (decFp g.1.field.p) = ⊤ := spanVecs_unitRows hD
  have hc0 : ∀ j, decVec (decFp g.1.field.p) J.D (J.c.getD j []) = 0 := by
    intro j
    by_cases hj : j < g.1.gens.length
    · show decVec _ _ ((g.1.gens.map fun _ => zeroV (d6G g.1 i)).getD j []) = 0
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, hD]
      exact GroupIso.W11DeepT.decVec_zeroV _
    · show decVec _ _ ((g.1.gens.map fun _ => zeroV (d6G g.1 i)).getD j []) = 0
      rw [List.getD_eq_default _ _ (by simpa using hj)]
      funext k; simp [decVec, decFp]
  have hsh : ∀ c ∈ sh6G i, c = [⟨i, true, 0⟩] ∨
      c = [⟨othJ i, false, 0⟩, ⟨othL i, false, 0⟩] ∨ c = [⟨othJ i, false, 0⟩] ∨
      c = [⟨othJ i, true, 0⟩] := by
    intro c hc
    simp only [sh6G, shU3, shU, sh1, GroupIso.W18Bal.shB, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain h | h | h | h | h | h | h | h | h | h | h | h := hc <;> simp [h]
  have hval : J.ValidOver (decFp g.1.field.p) 2 := by
    refine
      { perms := hv.perms
        reps_len := hv.reps_len
        reps_wf := hv.reps_wf
        rep := hv.rep
        factors := fun c hc f hf => ?_
        degree := by simp [TensorShape.degree, J, instG, sh6G, shU3, shU, sh1, GroupIso.W18Bal.shB]
        vecs_wf := fun u hu => ?_
        P_le_N := by rw [hN]; exact le_top
        invariant := fun ρ' _ h => ⟨by rw [hN]; exact le_top, by
          rw [pspG_nil]; exact le_of_eq (Submodule.map_bot _)⟩
        cocycle := fun ρ' _ => ⟨fun _ => 0, fun h => by rw [hN]; trivial,
          fun g h => by simp, fun j hj σ _ => by rw [hc0 j]; simp⟩
        x_mem := by rw [hN]; trivial
        y_mem := by rw [hN]; trivial
        budget := hv.budget }
    · show f.idx < g.1.dims.length
      have hs3 : 3 ≤ g.1.dims.length := by rcases hg.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      have h1 := GroupIso.W16Jz.othJ_lt' i
      have h2 : othL i < 3 := GroupIso.W16Jz.othL_lt' i
      rcases hsh c hc with rfl | rfl | rfl | rfl <;> simp at hf
      · rw [hf]; simp; omega
      · rcases hf with rfl | rfl <;> simp <;> omega
      · rw [hf]; simp; omega
      · rw [hf]; simp; omega
    · show WellFormedVec g.1.field.p g.1.field.deg J.D u
      simp only [J, instG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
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
      · rw [hD]; exact wf_x6G hg _ _ _
      · rw [hD]; exact wf_x6G hg _ _ _
  refine ⟨⟨hpr, hfield, hval⟩, ?_, fun ρ' _ => ?_⟩
  · intro c hc
    rcases hsh c hc with rfl | rfl | rfl | rfl <;> exact (List.length_filter_le _ _).trans (by simp)
  · exact GroupIso.W11DeepT.catalogueOK_cat0 hp0 _ _ _ ρ' κ β C'

/-- **The transporter of the exact comparison** (`tensor:affine-reduction`): the `h ∈ H` mapping the
marks `vₖ = (ξₖ, uₖ, ψₖ)` of `S` to the marks `v'ₖ` of `S'` and the shifted source observations
exactly to the target observations. -/
theorem transG_iff (S S' : TriG) (cs : FMat × FMat × FMat)
    {ch : g.1.H → Fin (instG C g.1 i S S' cs).D → ZMod g.1.field.p}
    (hch : (instG C g.1 i S S' cs).CocycleOK (decFp g.1.field.p) ρ ch)
    (σ : Equiv.Perm (Fin g.1.m)) :
    σ ∈ (instG C g.1 i S S' cs).Trans (decFp g.1.field.p) ρ ch ↔ ∃ h : g.1.H, h.1 = σ ∧
      ∀ k, (ρ i h)⁻¹ᵀ *ᵥ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)).1 =
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S' k)).1 ∧
        ρ (othJ i) h *ᵥ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)).2.1 =
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S' k)).2.1 ∧
        (ρ (othJ i) h)⁻¹ᵀ *ᵥ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)).2.2 =
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S' k)).2.2 ∧
        ρ (othJ i) h * obsDG C g i g.1.x (triKG S k) (csK cs k) * (ρ (othL i) h)ᵀ =
          obsDG C g i g.1.y (triKG S' k) [] := by
  have hD : (instG C g.1 i S S' cs).D = d6G g.1 i := instG_D C g.1 i S S' cs
  have hc0 : ∀ j < (instG C g.1 i S S' cs).gens.length,
      decVec (decFp g.1.field.p) (instG C g.1 i S S' cs).D
        ((instG C g.1 i S S' cs).c.getD j []) = 0 := by
    intro j hj
    show decVec _ _ ((g.1.gens.map fun _ => zeroV (d6G g.1 i)).getD j []) = 0
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map, hD]
    exact GroupIso.W11DeepT.decVec_zeroV _
  have hch0 : ∀ h, ch h = 0 := fun h => by
    have := ch_mem_Psp (I := instG C g.1 i S S' cs) (p := g.1.field.p) rfl hc0
      (fun h => by rw [pspG_nil]; exact le_of_eq (Submodule.map_bot _)) hch h
    rwa [pspG_nil, Submodule.mem_bot] at this
  have hlen : ∀ (t : FVec) (S₀ : TriG) (cs₀ : FMat × FMat × FMat) (k : Fin 3),
      ((fun k => obsG C g.1 i t (triKG S₀ k) (csK cs₀ k)) k).length =
        g.1.d (othJ i) * g.1.d (othL i) := fun t S₀ cs₀ k => length_obsG _ _ _ _ _ _
  have hcsK : csK ([], [], []) = fun _ => ([] : FMat) := by
    funext k; fin_cases k <;> rfl
  set z := decVec (decFp g.1.field.p) (shapeDim g.1.d (sh6G i)) (x6G C g.1 i g.1.x S cs)
  set z' := decVec (decFp g.1.field.p) (shapeDim g.1.d (sh6G i))
    (x6G C g.1 i g.1.y S' ([], [], []))
  have hKX : ∀ k, obK g.1.d i z k = decVec (decFp g.1.field.p) (g.1.d i) (triKG S k).1 :=
    obK_v6G (d := g.1.d) (i := i) (p := g.1.field.p) _ _ _ _ (hlen g.1.x S cs)
  have hKY : ∀ k, obK g.1.d i z' k = decVec (decFp g.1.field.p) (g.1.d i) (triKG S' k).1 :=
    obK_v6G (d := g.1.d) (i := i) (p := g.1.field.p) _ _ _ _ (hlen g.1.y S' ([], [], []))
  have hMX : ∀ k, obM g.1.d i z k = obsDG C g i g.1.x (triKG S k) (csK cs k) :=
    obM_v6G (d := g.1.d) (i := i) (p := g.1.field.p) _ _ _ _ (hlen g.1.x S cs)
  have hMY : ∀ k, obM g.1.d i z' k = obsDG C g i g.1.y (triKG S' k) [] := fun k => by
    have := obM_v6G (d := g.1.d) (i := i) (p := g.1.field.p) (fun k => (triKG S' k).1)
      (fun k => obsG C g.1 i g.1.y (triKG S' k) (csK ([], [], []) k)) (fun k => (triKG S' k).2.1)
      (fun k => (triKG S' k).2.2) (hlen g.1.y S' ([], [], [])) k
    refine this.trans ?_
    rw [hcsK]
    rfl
  have hUX : ∀ k, obU g.1.d i z k =
      decVec (decFp g.1.field.p) (g.1.d (othJ i)) (triKG S k).2.1 :=
    obU_v6G (d := g.1.d) (i := i) (p := g.1.field.p) _ _ _ _ (hlen g.1.x S cs)
  have hUY : ∀ k, obU g.1.d i z' k =
      decVec (decFp g.1.field.p) (g.1.d (othJ i)) (triKG S' k).2.1 :=
    obU_v6G (d := g.1.d) (i := i) (p := g.1.field.p) _ _ _ _ (hlen g.1.y S' ([], [], []))
  have hPX : ∀ k, obP g.1.d i z k =
      decVec (decFp g.1.field.p) (g.1.d (othJ i)) (triKG S k).2.2 :=
    obP_v6G (d := g.1.d) (i := i) (p := g.1.field.p) _ _ _ _ (hlen g.1.x S cs)
  have hPY : ∀ k, obP g.1.d i z' k =
      decVec (decFp g.1.field.p) (g.1.d (othJ i)) (triKG S' k).2.2 :=
    obP_v6G (d := g.1.d) (i := i) (p := g.1.field.p) _ _ _ _ (hlen g.1.y S' ([], [], []))
  have key : ∀ h : g.1.H,
      (instG C g.1 i S S' cs).L ρ h *ᵥ decVec (decFp g.1.field.p) (instG C g.1 i S S' cs).D
          (instG C g.1 i S S' cs).x + ch h -
        decVec (decFp g.1.field.p) (instG C g.1 i S S' cs).D (instG C g.1 i S S' cs).y ∈
          (instG C g.1 i S S' cs).Psp (decFp g.1.field.p) ↔
      ∀ k, (ρ i h)⁻¹ᵀ *ᵥ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)).1 =
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S' k)).1 ∧
        ρ (othJ i) h *ᵥ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)).2.1 =
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S' k)).2.1 ∧
        (ρ (othJ i) h)⁻¹ᵀ *ᵥ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)).2.2 =
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S' k)).2.2 ∧
        ρ (othJ i) h * obsDG C g i g.1.x (triKG S k) (csK cs k) * (ρ (othL i) h)ᵀ =
          obsDG C g i g.1.y (triKG S' k) [] := by
    intro h
    rw [pspG_nil, Submodule.mem_bot, hch0, add_zero, sub_eq_zero]
    show shapeMat g.1.field.p g.1.d (fun i => ρ i h) (sh6G i) *ᵥ z = z' ↔ _
    constructor
    · intro e k
      have e1 := congrArg (fun z => obK g.1.d i z k) e
      have e2 := congrArg (fun z => obM g.1.d i z k) e
      have e3 := congrArg (fun z => obU g.1.d i z k) e
      have e4 := congrArg (fun z => obP g.1.d i z k) e
      rw [obK_mulVec, hKX, hKY] at e1
      rw [obM_mulVec, hMX, hMY] at e2
      rw [obU_mulVec, hUX, hUY] at e3
      rw [obP_mulVec, hPX, hPY] at e4
      exact ⟨e1, e3, e4, e2⟩
    · intro hk
      refine vec6G_ext (fun k => ⟨?_, ?_, ?_, ?_⟩)
      · rw [obK_mulVec, hKX, hKY]; exact (hk k).1
      · rw [obM_mulVec, hMX, hMY]; exact (hk k).2.2.2
      · rw [obU_mulVec, hUX, hUY]; exact (hk k).2.1
      · rw [obP_mulVec, hPX, hPY]; exact (hk k).2.2.1
  constructor
  · rintro ⟨h, rfl, e⟩
    exact ⟨h, rfl, (key h).1 e⟩
  · rintro ⟨h, rfl, e⟩
    exact ⟨h, rfl, (key h).2 e⟩

end Spec

end GroupIso.W21PGL
