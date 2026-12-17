import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.Inst
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadCos
import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.Union

/-!
# The bad-tuple family with at least two pairs: the candidate cosets

The candidate cosets of the bad-tuple family of `tensor:affine-reduction`
in the self-dual and mixed general-linear patterns: for a source triple `S` of marks
`vₖ = (ξₖ, ηₖ)` of the argument `i`, and each of the at most `p^{6 d_i}` candidate images `S'`,
the transporter of the marks and of the projected observations modulo the relations
`𝕂 P_{v'} N₀` (`tensor:affine-reduction`), as the union (`transport:union`, `W16T3b.unionOut`) over
the scalars `cs ∈ 𝕂³` of the exact comparisons `W19Paired.evalP` (by
`transport:degree-two-evaluation`). The nonempty answers `u K` are cosets of the common group
`K = Stab_H(S, ε_S(x))` (the stabilizer of the marks and of their observations modulo the
relations), and they cover the transporter ("Every original solution has one of these images, and
after the observation comparison the original affine equation is still solved in the resulting
coset", `tensor:affine-reduction`).

* `kTri`, `uniP`, `ansP`, `cosP`: the listed scalar triples, the union for one image, the nonempty
  answers and the outcome (the witnesses, with a succinct generating set of `K`);
* `cosP_len`: at most `p^{6 d_i}` cosets;
* `cosP_spec`: on the comparison of Step G7, for a triple of admissible marks one of which is
  moved by `H`, the outcome meets `W11DeepT.CoreOK`, and its group is exactly `K`.

Deviation (equivalent): the paper first computes the mark transporter `r H_0` and compares the
observations modulo the relations under `H_0`; here, for each scalar triple, one exact degree-2
comparison of the marks and of the shifted observations is made in `H`, and the answers are
combined by `transport:union`; the union is the same coset.

Not a numbered environment; all proved.
-/

namespace GroupIso.W19Paired

open Matrix
open GroupIso.W17Bal (Ten con slcN kAll n0L eta0 Setting kAll_mem kAll_complete slcN_L slcN_add)
open GroupIso.W18Paired (MP pv Adm AdmV dmP dTri Tri pairsI triplesP jSl actV adm_act
  inJ2_of_jSpan jSl_act)
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt grp tr pOf compress compress_spec permsOK_of_forall₂
  closure_eq_genGroup)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W5Deep (sgT sgT_ok)
open GroupIso.W9Deep (othJ othL lcC1)
open GroupIso.W10Deep (jSpan)
open GroupIso.W11DeepT (TCore CoreOK two_mul_imgCard_le)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12T (ArgFactorAt)
open GroupIso.W16Jz (commSub)
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_complete)

/-! ### The algorithm -/

section Alg

variable (alg2 : EvalQTMTInst → TransOut) (C : ℕ) (I : QTMTInst) (i : ℕ)

/-- **The listed scalar triples** `cs ∈ 𝕂³`. -/
noncomputable def kTri : List (FMat × FMat × FMat) :=
  (kAll C I i).flatMap fun a => (kAll C I i).flatMap fun b => (kAll C I i).map fun c => (a, b, c)

/-- **The comparison of the observations for one candidate image**: the union over the scalar
triples of the exact comparisons. -/
noncomputable def uniP (S S' : Tri) : TransOut :=
  GroupIso.W16T3b.unionOut I.m ((kTri C I i).map fun cs => alg2 (evalP C I i S S' cs))

/-- The nonempty answers of the comparisons of the observations of the triple `S`, one per
candidate image. -/
noncomputable def ansP (S : Tri) : List (List ℕ × List (List ℕ)) :=
  (triplesP I i).filterMap fun S' => uniP alg2 C I i S S'

/-- **The candidate cosets of the bad-tuple family** for the source triple `S` (`tensor:affine-reduction`): the witnesses of the nonempty answers, with a succinct generating set of the common
group `K`. -/
noncomputable def cosP (S : Tri) : TCore :=
  (none, (ansP alg2 C I i S).map Prod.fst, compress sgT I.m ((ansP alg2 C I i S).headD ([], [])).2)

end Alg

/-! ### Counting -/

theorem length_pairsI (I : QTMTInst) (i : ℕ) :
    (pairsI I i).length ≤ I.field.p ^ (2 * I.d i) := by
  have hm : (allVecs I.field.p (I.d i) I.budget).length ≤ I.field.p ^ I.d i :=
    GroupIso.W14T23.length_allVecs_le _ _ _
  unfold pairsI
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (I.field.p ^ I.d i) ?_).trans ?_
  · intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    rw [List.length_map]; exact hm
  · rw [List.length_map, smul_eq_mul, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ hm

theorem length_triplesP (I : QTMTInst) (i : ℕ) :
    (triplesP I i).length ≤ I.field.p ^ (6 * I.d i) := by
  have hm := length_pairsI I i
  set P := I.field.p ^ (2 * I.d i)
  unfold triplesP
  rw [List.length_flatMap]
  have : ∀ a ∈ pairsI I i, ((pairsI I i).flatMap fun b =>
      (pairsI I i).map fun c => (a, b, c)).length ≤ P * P := by
    intro a _
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ P ?_).trans ?_
    · intro x hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      rw [List.length_map]; exact hm
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hm
  refine (List.sum_le_length_nsmul _ (P * P) ?_).trans ?_
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact this a ha
  · rw [List.length_map, smul_eq_mul, show 6 * I.d i = 2 * I.d i + 2 * I.d i + 2 * I.d i by ring,
      pow_add, pow_add]
    exact Nat.mul_le_mul_right _ hm |>.trans (le_of_eq (by ring))

/-- **At most `p^{6 d_i}` candidate cosets** (`tensor:affine-reduction`). -/
theorem cosP_len (alg2 : EvalQTMTInst → TransOut) (C : ℕ) (I : QTMTInst) (i : ℕ) (S : Tri) :
    (cosP alg2 C I i S).2.1.length ≤ I.field.p ^ (6 * I.d i) := by
  show ((ansP alg2 C I i S).map Prod.fst).length ≤ _
  rw [List.length_map]
  exact (List.length_filterMap_le _ _).trans (length_triplesP I i)

theorem triplesP_complete {I : QTMTInst} {i : ℕ} [Fact I.field.p.Prime]
    (hb : I.field.p ^ I.d i ≤ I.budget) (v : Fin 3 → MP (ZMod I.field.p) (I.d i)) :
    ∃ S ∈ triplesP I i, dTri I.field.p (I.d i) S = v := by
  have hc : ∀ k, ∃ w ∈ pairsI I i, dmP I.field.p (I.d i) w = v k := by
    intro k
    obtain ⟨u, hu, e1⟩ := allVecs_complete hb (v k).1
    obtain ⟨w, hw, e2⟩ := allVecs_complete hb (v k).2
    exact ⟨(u, w), List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨w, hw, rfl⟩⟩, Prod.ext e1 e2⟩
  obtain ⟨a, ha, e0⟩ := hc 0
  obtain ⟨b, hb', e1⟩ := hc 1
  obtain ⟨c, hc', e2⟩ := hc 2
  refine ⟨(a, b, c), List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨b, hb', List.mem_map.2
    ⟨c, hc', rfl⟩⟩⟩, funext fun k => ?_⟩
  fin_cases k
  · exact e0
  · exact e1
  · exact e2

theorem mem_kTri {C : ℕ} {I : QTMTInst} {i : ℕ} {a b c : FMat} (ha : a ∈ kAll C I i)
    (hb : b ∈ kAll C I i) (hc : c ∈ kAll C I i) : (a, b, c) ∈ kTri C I i :=
  List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨c, hc, rfl⟩⟩⟩

theorem csK_mem_kAll {C : ℕ} {I : QTMTInst} {i : ℕ} {cs : FMat × FMat × FMat}
    (hcs : cs ∈ kTri C I i) (k : Fin 3) : csK cs k ∈ kAll C I i := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hcs
  obtain ⟨b, hb, hy⟩ := List.mem_flatMap.1 hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
  fin_cases k
  · exact ha
  · exact hb
  · exact hc

/-! ### Correctness -/

/-- `ρ_i(h⁻¹)ᵀ = ρ_i(h)⁻¹ᵀ`. -/
theorem rho_invT {G : Type*} [Group G] {K : Type*} [Field K] {n : ℕ}
    (A : G →* Matrix (Fin n) (Fin n) K) (h : G) : (A h⁻¹)ᵀ = (A h)⁻¹ᵀ := by
  rw [GroupIso.W18Bal.rho_inv]

section Spec

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {i : ℕ} (hi : i < 3) (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
include hg hC hρ hi hirr hS

omit hS in
theorem jl_inv : ∀ h, ∀ T ∈ jSl C g i (othL i),
    GroupIso.W17Bal.act (ρ i) (ρ (othJ i)) (ρ (othL i)) h T ∈ jSl C g i (othL i) :=
  fun h _ hT => jSl_act hg hC hρ hirr hi (GroupIso.W16Jz.othL_lt' i) h hT

omit hS in
theorem jj_inv : ∀ h, ∀ T ∈ jSl C g i (othJ i),
    GroupIso.W17Bal.act (ρ i) (ρ (othJ i)) (ρ (othL i)) h T ∈ jSl C g i (othJ i) :=
  fun h _ hT => jSl_act hg hC hρ hirr hi (GroupIso.W16Jz.othJ_lt' i) h hT

/-- The decoded source observations of a triple (no shift). -/
noncomputable def obsS (C : ℕ) (g : CallSt) (i : ℕ) (t : FVec) (S : Tri) :
    Fin 3 → Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othL i))) (ZMod g.1.field.p) :=
  fun k => obsD C g i t (triK S k) []

omit hC hρ hirr in
/-- **The decoded observation of an admissible mark**, as `P_v X P_v N₀` with
`X N₀ = T(ξ) - c N₀`. -/
theorem obsD_eq (t : FVec) (v : FVec × FVec) (c : FMat)
    (hv : Adm (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmP g.1.field.p (g.1.d i) v)) :
    obsD C g i t v c = pv (jSl C g i (othL i)) (jSl C g i (othJ i))
          (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
          (dmP g.1.field.p (g.1.d i) v) *
        decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (opBLc C g.1 i t v.1 c) *
        pv (jSl C g i (othL i)) (jSl C g i (othJ i))
          (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
          (dmP g.1.field.p (g.1.d i) v) *
        vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) :=
  obsP_dec hg hi hS t v c hv

omit hC hρ hirr in
/-- The listed unshifted operator: `X₀ N₀ = T(ξ)`. -/
theorem opBLc_nil (t ξ : FVec) :
    decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (opBLc C g.1 i t ξ []) *
        vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) =
      con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
        (decVec (decFp g.1.field.p) (g.1.d i) ξ) := by
  rw [opBLc_mul hg hi hS, GroupIso.W18Paired.decMat_nil, Matrix.zero_mul, sub_zero]

/-- **An exact match lies in the transporter modulo the relations.** -/
theorem exact_mapP {S S' : Tri} {cs : FMat × FMat × FMat} (hcs : cs ∈ kTri C g.1 i)
    (hV : AdmV (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dTri g.1.field.p (g.1.d i) S)) (h : g.1.H)
    (he : ∀ k, (ρ i h)⁻¹ᵀ *ᵥ (dmP g.1.field.p (g.1.d i) (triK S k)).1 =
          (dmP g.1.field.p (g.1.d i) (triK S' k)).1 ∧
        (ρ i h)⁻¹ᵀ *ᵥ (dmP g.1.field.p (g.1.d i) (triK S k)).2 =
          (dmP g.1.field.p (g.1.d i) (triK S' k)).2 ∧
        ρ (othJ i) h * obsD C g i g.1.x (triK S k) (csK cs k) * (ρ (othL i) h)ᵀ =
          obsD C g i g.1.y (triK S' k) []) :
    MapP (Dh C g ρ) (ρ i) (ρ (othJ i)) (ρ (othL i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) h
      (dTri g.1.field.p (g.1.d i) S) (dTri g.1.field.p (g.1.d i) S')
      (obsS C g i g.1.x S) (obsS C g i g.1.y S') := by
  intro k
  obtain ⟨h1, h2, h3⟩ := he k
  have hv : Adm (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmP g.1.field.p (g.1.d i) (triK S k)) := by rw [← dTri_triK]; exact hV k
  have hact : actV (ρ i) h (dTri g.1.field.p (g.1.d i) S k) = dTri g.1.field.p (g.1.d i) S' k := by
    rw [dTri_triK, dTri_triK]
    simp only [actV, rho_invT]
    exact Prod.ext h1 h2
  refine ⟨hact, ?_⟩
  rw [← hact]
  have hJl := jl_inv hg hC hρ hi hirr
  have hJj := jj_inv hg hC hρ hi hirr
  have hc := kAll_mem hg hC hρ hirr (csK_mem_kAll hcs k)
  have key := exact_relP (Cm := ρ i) hS hJl hJj hv h hc (opBLc_mul hg hi hS g.1.x _ _)
    (opBLc_nil hg hi hS g.1.x _) (O' := obsD C g i g.1.y (triK S' k) [])
    (by rw [← obsD_eq hg hi hS _ _ _ hv]; exact h3)
  rw [dTri_triK]
  show GroupIso.W19Paired.RelP _ _ _ _ _ _ (ρ (othJ i) h * obsD C g i g.1.x (triK S k) [] *
    (ρ (othL i) h)ᵀ - obsD C g i g.1.y (triK S' k) [])
  rw [obsD_eq hg hi hS _ _ _ hv]
  exact key

/-- **A match modulo the relations is an exact match for some listed scalar triple.** -/
theorem mapP_exact {S S' : Tri}
    (hV : AdmV (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dTri g.1.field.p (g.1.d i) S)) (h : g.1.H)
    (hm : MapP (Dh C g ρ) (ρ i) (ρ (othJ i)) (ρ (othL i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) h
      (dTri g.1.field.p (g.1.d i) S) (dTri g.1.field.p (g.1.d i) S')
      (obsS C g i g.1.x S) (obsS C g i g.1.y S')) :
    ∃ cs ∈ kTri C g.1 i, ∀ k, (ρ i h)⁻¹ᵀ *ᵥ (dmP g.1.field.p (g.1.d i) (triK S k)).1 =
          (dmP g.1.field.p (g.1.d i) (triK S' k)).1 ∧
        (ρ i h)⁻¹ᵀ *ᵥ (dmP g.1.field.p (g.1.d i) (triK S k)).2 =
          (dmP g.1.field.p (g.1.d i) (triK S' k)).2 ∧
        ρ (othJ i) h * obsD C g i g.1.x (triK S k) (csK cs k) * (ρ (othL i) h)ᵀ =
          obsD C g i g.1.y (triK S' k) [] := by
  have hJl := jl_inv hg hC hρ hi hirr
  have hJj := jj_inv hg hC hρ hi hirr
  have hv : ∀ k, Adm (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmP g.1.field.p (g.1.d i) (triK S k)) := fun k => by rw [← dTri_triK]; exact hV k
  have hc : ∀ k, ∃ c ∈ kAll C g.1 i, ρ (othJ i) h * obsD C g i g.1.x (triK S k) c *
      (ρ (othL i) h)ᵀ = obsD C g i g.1.y (triK S' k) [] := by
    intro k
    obtain ⟨-, hr⟩ := hm k
    rw [← (hm k).1, dTri_triK] at hr
    have hr' := hr
    simp only [obsS] at hr'
    rw [obsD_eq hg hi hS _ _ _ (hv k)] at hr'
    obtain ⟨c, hc, hX⟩ := relP_exact (Cm := ρ i) hS hJl hJj (hv k) h (opBLc_nil hg hi hS g.1.x _)
      hr'
    obtain ⟨c', hc', ec⟩ := kAll_complete hg hC hρ hirr hS hc
    refine ⟨c', hc', ?_⟩
    rw [obsD_eq hg hi hS _ _ _ (hv k)]
    exact hX _ (by rw [opBLc_mul hg hi hS, ec]; rfl)
  obtain ⟨c0, h0, e0⟩ := hc 0
  obtain ⟨c1, h1, e1⟩ := hc 1
  obtain ⟨c2, h2, e2⟩ := hc 2
  refine ⟨(c0, c1, c2), mem_kTri h0 h1 h2, fun k => ⟨?_, ?_, ?_⟩⟩
  · have := congrArg Prod.fst (hm k).1
    rw [dTri_triK, dTri_triK] at this
    simpa only [actV, rho_invT] using this
  · have := congrArg Prod.snd (hm k).1
    rw [dTri_triK, dTri_triK] at this
    simpa only [actV, rho_invT] using this
  · fin_cases k
    · exact e0
    · exact e1
    · exact e2

/-- **A solution maps the observations of a triple to those of its image modulo the relations**
(`tensor:affine-reduction`: "Pairing translations map into those relations"). -/
theorem sol_mapP {ch : g.1.H → Fin g.1.D → ZMod g.1.field.p} (h : g.1.H)
    (hc : ch h ∈ jSpan C g)
    (hT : g.1.L ρ h *ᵥ decVec (decFp g.1.field.p) g.1.D g.1.x + ch h =
      decVec (decFp g.1.field.p) g.1.D g.1.y) {S S' : Tri}
    (hV : AdmV (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dTri g.1.field.p (g.1.d i) S))
    (hS' : dTri g.1.field.p (g.1.d i) S' = fun k => actV (ρ i) h (dTri g.1.field.p (g.1.d i) S k)) :
    MapP (Dh C g ρ) (ρ i) (ρ (othJ i)) (ρ (othL i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) h
      (dTri g.1.field.p (g.1.d i) S) (dTri g.1.field.p (g.1.d i) S')
      (obsS C g i g.1.x S) (obsS C g i g.1.y S') := by
  have hJl := jl_inv hg hC hρ hi hirr
  have hJj := jj_inv hg hC hρ hi hirr
  have hJ := inJ2_of_jSpan hg hC hρ hirr hi hc
  have hy : slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.y) =
      GroupIso.W17Bal.act (ρ i) (ρ (othJ i)) (ρ (othL i)) h
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) + slcN g.1.d i (ch h) := by
    rw [← hT, slcN_add, slcN_L hg.shape hi ρ h]
  intro k
  have hv : Adm (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmP g.1.field.p (g.1.d i) (triK S k)) := by rw [← dTri_triK]; exact hV k
  have hk : dmP g.1.field.p (g.1.d i) (triK S' k) =
      actV (ρ i) h (dmP g.1.field.p (g.1.d i) (triK S k)) := by
    rw [← dTri_triK, ← dTri_triK, hS']
  have hv' := adm_act hJl hJj hS h hv
  rw [← hk] at hv'
  refine ⟨by rw [hS'], ?_⟩
  rw [hS']
  simp only [obsS]
  rw [obsD_eq hg hi hS _ _ _ hv, obsD_eq hg hi hS _ _ _ hv', dTri_triK, hk]
  refine sol_relP (Cm := ρ i) hS hJl hJj hv h hJ (opBLc_nil hg hi hS g.1.x _) ?_
  rw [opBLc_nil hg hi hS, ← hy]
  exact congrArg (fun v => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.y)) v.1) hk

end Spec

end GroupIso.W19Paired
