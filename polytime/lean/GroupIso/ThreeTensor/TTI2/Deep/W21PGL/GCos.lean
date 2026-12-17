import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GInst
import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.Cos

/-!
# The mixed general-linear pattern: the candidate cosets

The candidate cosets of the bad-tuple family of `tensor:affine-reduction`
in the mixed general-linear pattern: for a source triple `S` of marks `vₖ = (ξₖ, uₖ, ψₖ)` of the
shape of the orientation (`W21PGL.ShO`), and each listed candidate image `S'` of the same shape,
the transporter of the marks and of the projected observations modulo the relations
`𝕂 P_{v'} N₀` (`tensor:affine-reduction`), as the union (`transport:union`, `W16T3b.unionOut`) over
the scalars `cs ∈ 𝕂³` of the exact comparisons `W21PGL.evalG` (by
`transport:degree-two-evaluation`). This is `TTI2/Deep/W19Paired/Cos.lean` for the marks
`(x, φ)` of `tensor:mixed-general-linear-pattern`.

* `uniG`, `ansG`, `cosG`: the union for one image, the nonempty answers and the outcome (the
  witnesses, with a succinct generating set of the common group `K`);
* `cosG_len`: at most `p^{3 (d_i + d_j)}` cosets (a mark of the shape has `d_i + d_j`
  prime-field coordinates);
* `triplesG_complete`: every triple of marks of the shape is listed;
* `exact_mapG`, `mapG_exact`, `sol_mapG`: an exact match for some listed scalar triple is a
  match modulo the relations and conversely, and a solution maps the observations of a triple to
  those of its image modulo the relations (`tensor:affine-reduction`).

Deviation (equivalent), as in `W19Paired.cosP`: instead of the mark transporter `r H_0` followed by
the comparison modulo `𝕂 P_v` under `H_0`, one exact degree-2 comparison of the marks and of the
shifted observations is made in `H` for each scalar triple, and the answers are combined by
`transport:union`; the union is the same coset.

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix
open GroupIso.W17Bal (Ten con slcN kAll n0L eta0 Setting kAll_mem kAll_complete slcN_L slcN_add)
open GroupIso.W18Paired (jSl inJ2_of_jSpan jSl_act decVec_nil)
open GroupIso.W19Paired (opBLc opBLc_mul csK kTri mem_kTri csK_mem_kAll rho_invT jl_inv jj_inv)
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt grp tr pOf compress)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W5Deep (sgT)
open GroupIso.W9Deep (othJ othL lcC1)
open GroupIso.W10Deep (jSpan)
open GroupIso.W11DeepT (TCore)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (commSub)
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_complete)

/-! ### The algorithm -/

section Alg

variable (alg2 : EvalQTMTInst → TransOut) (C : ℕ) (I : QTMTInst) (i : ℕ)

/-- **The comparison of the observations for one candidate image**: the union over the scalar
triples of the exact comparisons. -/
noncomputable def uniG (S S' : TriG) : TransOut :=
  GroupIso.W16T3b.unionOut I.m ((kTri C I i).map fun cs => alg2 (evalG C I i S S' cs))

/-- The nonempty answers of the comparisons of the observations of the triple `S`, one per
listed candidate image of the shape of the orientation `i`. -/
noncomputable def ansG (S : TriG) : List (List ℕ × List (List ℕ)) :=
  (triplesG I i (oG C I i)).filterMap fun S' => uniG alg2 C I i S S'

/-- **The candidate cosets of the bad-tuple family** for the source triple `S` (`tensor:affine-reduction`): the witnesses of the nonempty answers, with a succinct generating set of the common
group `K`. -/
noncomputable def cosG (S : TriG) : TCore :=
  (none, (ansG alg2 C I i S).map Prod.fst,
    compress sgT I.m ((ansG alg2 C I i S).headD ([], [])).2)

end Alg

/-! ### Counting -/

theorem length_pairsG (I : QTMTInst) (i : ℕ) (o : Bool) :
    (pairsG I i o).length ≤ I.field.p ^ (I.d i + I.d (othJ i)) := by
  have hm : (allVecs I.field.p (I.d i) I.budget).length ≤ I.field.p ^ I.d i :=
    GroupIso.W14T23.length_allVecs_le _ _ _
  have hn : (allVecs I.field.p (I.d (othJ i)) I.budget).length ≤ I.field.p ^ I.d (othJ i) :=
    GroupIso.W14T23.length_allVecs_le _ _ _
  unfold pairsG
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (I.field.p ^ I.d (othJ i)) ?_).trans ?_
  · intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    rw [List.length_map]; exact hn
  · rw [List.length_map, smul_eq_mul, pow_add]
    exact Nat.mul_le_mul_right _ hm

theorem length_triplesG (I : QTMTInst) (i : ℕ) (o : Bool) :
    (triplesG I i o).length ≤ I.field.p ^ (3 * (I.d i + I.d (othJ i))) := by
  have hm := length_pairsG I i o
  set P := I.field.p ^ (I.d i + I.d (othJ i))
  unfold triplesG
  rw [List.length_flatMap]
  have : ∀ a ∈ pairsG I i o, ((pairsG I i o).flatMap fun b =>
      (pairsG I i o).map fun c => (a, b, c)).length ≤ P * P := by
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
  · rw [List.length_map, smul_eq_mul, show 3 * (I.d i + I.d (othJ i)) =
      (I.d i + I.d (othJ i)) + (I.d i + I.d (othJ i)) + (I.d i + I.d (othJ i)) by ring,
      pow_add, pow_add]
    exact Nat.mul_le_mul_right _ hm |>.trans (le_of_eq (by ring))

/-- **At most `p^{3 (d_i + d_j)}` candidate cosets** (`tensor:affine-reduction`). -/
theorem cosG_len (alg2 : EvalQTMTInst → TransOut) (C : ℕ) (I : QTMTInst) (i : ℕ) (S : TriG) :
    (cosG alg2 C I i S).2.1.length ≤ I.field.p ^ (3 * (I.d i + I.d (othJ i))) := by
  show ((ansG alg2 C I i S).map Prod.fst).length ≤ _
  rw [List.length_map]
  exact (List.length_filterMap_le _ _).trans (length_triplesG I i _)

/-- **Every triple of marks of the shape `o` is listed.** -/
theorem triplesG_complete {I : QTMTInst} {i : ℕ} {o : Bool} [Fact I.field.p.Prime]
    (hb : I.field.p ^ I.d i ≤ I.budget) (hbj : I.field.p ^ I.d (othJ i) ≤ I.budget)
    (v : Fin 3 → MG (ZMod I.field.p) (I.d i) (I.d (othJ i))) (hsh : ∀ k, ShO o (v k)) :
    ∃ S ∈ triplesG I i o, dTriG I.field.p (I.d i) (I.d (othJ i)) S = v := by
  have hc : ∀ k, ∃ w ∈ pairsG I i o, dmG I.field.p (I.d i) (I.d (othJ i)) w = v k := by
    intro k
    have hs := hsh k
    obtain ⟨u, hu, e1⟩ := allVecs_complete hb (v k).1
    cases o
    · obtain ⟨w, hw, e2⟩ := allVecs_complete hbj (v k).2.1
      refine ⟨(u, w, []), List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨w, hw, rfl⟩⟩, ?_⟩
      simp only [ShO, Bool.false_eq_true, ite_false] at hs
      exact Prod.ext e1 (Prod.ext e2 ((decVec_nil _).trans hs.symm))
    · obtain ⟨w, hw, e2⟩ := allVecs_complete hbj (v k).2.2
      refine ⟨(u, [], w), List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨w, hw, rfl⟩⟩, ?_⟩
      simp only [ShO, ite_true] at hs
      exact Prod.ext e1 (Prod.ext ((decVec_nil _).trans hs.symm) e2)
  obtain ⟨a, ha, e0⟩ := hc 0
  obtain ⟨b, hb', e1⟩ := hc 1
  obtain ⟨c, hc', e2⟩ := hc 2
  refine ⟨(a, b, c), List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨b, hb', List.mem_map.2
    ⟨c, hc', rfl⟩⟩⟩, funext fun k => ?_⟩
  fin_cases k
  · exact e0
  · exact e1
  · exact e2

/-! ### Correctness -/

/-- The action on a decoded mark, componentwise. -/
theorem actG_eq {G : Type*} [Group G] {K : Type*} [Field K] {m a : ℕ}
    (Cm : G →* Matrix (Fin m) (Fin m) K) (A : G →* Matrix (Fin a) (Fin a) K) (h : G)
    (v : MG K m a) :
    actG Cm A h v = ((Cm h)⁻¹ᵀ *ᵥ v.1, A h *ᵥ v.2.1, (A h)⁻¹ᵀ *ᵥ v.2.2) := by
  simp only [actG, rho_invT]

section Spec

variable {R : TRoot} {g : CallSt} (hg : TInv R g) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {i : ℕ} (hi : i < 3) (hirr : ∀ k < 3, IrredArg g k)
  (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
  {o : Bool}
include hg hC hρ hi hirr hS

/-- The decoded source observations of a triple (no shift). -/
noncomputable def obsSG (C : ℕ) (g : CallSt) (i : ℕ) (t : FVec) (S : TriG) :
    Fin 3 → Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othL i))) (ZMod g.1.field.p) :=
  fun k => obsDG C g i t (triKG S k) []

/-- **The decoded observation of an admissible mark**, as `P_v X P_v N₀` with
`X N₀ = T(ξ) - c N₀`. -/
theorem obsDG_eq (t : FVec) (v : MLG) (c : FMat)
    (hv : AdmG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v)) :
    obsDG C g i t v c = pvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
          (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) *
        decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (opBLc C g.1 i t v.1 c) *
        pvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
          (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) v) *
        vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) :=
  obsG_dec hg hi hC hρ hirr hS t v c hv

omit hC hρ hirr in
/-- The listed unshifted operator: `X₀ N₀ = T(ξ)`. -/
theorem opBLc_nilG (t ξ : FVec) :
    decMat (decFp g.1.field.p) (g.1.d (othJ i)) (g.1.d (othJ i)) (opBLc C g.1 i t ξ []) *
        vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)) =
      con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D t))
        (decVec (decFp g.1.field.p) (g.1.d i) ξ) :=
  GroupIso.W19Paired.opBLc_nil hg hi hS t ξ

/-- **An exact match lies in the transporter modulo the relations.** -/
theorem exact_mapG {S S' : TriG} {cs : FMat × FMat × FMat} (hcs : cs ∈ kTri C g.1 i)
    (hV : AdmVG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S)) (h : g.1.H)
    (he : ∀ k, (ρ i h)⁻¹ᵀ *ᵥ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)).1 =
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S' k)).1 ∧
        ρ (othJ i) h *ᵥ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)).2.1 =
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S' k)).2.1 ∧
        (ρ (othJ i) h)⁻¹ᵀ *ᵥ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)).2.2 =
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S' k)).2.2 ∧
        ρ (othJ i) h * obsDG C g i g.1.x (triKG S k) (csK cs k) * (ρ (othL i) h)ᵀ =
          obsDG C g i g.1.y (triKG S' k) []) :
    MapG (Dh C g ρ) (ρ i) (ρ (othJ i)) (ρ (othL i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) h
      (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S)
      (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S')
      (obsSG C g i g.1.x S) (obsSG C g i g.1.y S') := by
  intro k
  obtain ⟨h1, h2, h3, h4⟩ := he k
  have hv : AdmG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)) := by
    rw [← dTriG_triKG]; exact hV k
  have hact : actG (ρ i) (ρ (othJ i)) h (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S k) =
      dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S' k := by
    rw [dTriG_triKG, dTriG_triKG, actG_eq]
    exact Prod.ext h1 (Prod.ext h2 h3)
  refine ⟨hact, ?_⟩
  rw [← hact]
  have hJl := jl_inv hg hC hρ hi hirr
  have hJj := jj_inv hg hC hρ hi hirr
  have hc := kAll_mem hg hC hρ hirr (csK_mem_kAll hcs k)
  have key := exact_relG (Cm := ρ i) hS hJl hJj hv h hc (opBLc_mul hg hi hS g.1.x _ _)
    (opBLc_nilG hg hi hS g.1.x _) (O' := obsDG C g i g.1.y (triKG S' k) [])
    (by rw [← obsDG_eq hg hC hρ hi hirr hS _ _ _ hv]; exact h4)
  rw [dTriG_triKG]
  show RelG _ _ _ _ _ _ (ρ (othJ i) h * obsDG C g i g.1.x (triKG S k) [] *
    (ρ (othL i) h)ᵀ - obsDG C g i g.1.y (triKG S' k) [])
  rw [obsDG_eq hg hC hρ hi hirr hS _ _ _ hv]
  exact key

/-- **A match modulo the relations is an exact match for some listed scalar triple.** -/
theorem mapG_exact {S S' : TriG}
    (hV : AdmVG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S)) (h : g.1.H)
    (hm : MapG (Dh C g ρ) (ρ i) (ρ (othJ i)) (ρ (othL i)) (jSl C g i (othL i))
      (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) h
      (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S)
      (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S')
      (obsSG C g i g.1.x S) (obsSG C g i g.1.y S')) :
    ∃ cs ∈ kTri C g.1 i, ∀ k,
        (ρ i h)⁻¹ᵀ *ᵥ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)).1 =
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S' k)).1 ∧
        ρ (othJ i) h *ᵥ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)).2.1 =
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S' k)).2.1 ∧
        (ρ (othJ i) h)⁻¹ᵀ *ᵥ (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)).2.2 =
          (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S' k)).2.2 ∧
        ρ (othJ i) h * obsDG C g i g.1.x (triKG S k) (csK cs k) * (ρ (othL i) h)ᵀ =
          obsDG C g i g.1.y (triKG S' k) [] := by
  have hJl := jl_inv hg hC hρ hi hirr
  have hJj := jj_inv hg hC hρ hi hirr
  have hv : ∀ k, AdmG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)) := fun k => by
    rw [← dTriG_triKG]; exact hV k
  have hc : ∀ k, ∃ c ∈ kAll C g.1 i, ρ (othJ i) h * obsDG C g i g.1.x (triKG S k) c *
      (ρ (othL i) h)ᵀ = obsDG C g i g.1.y (triKG S' k) [] := by
    intro k
    obtain ⟨-, hr⟩ := hm k
    rw [← (hm k).1, dTriG_triKG] at hr
    have hr' := hr
    simp only [obsSG] at hr'
    rw [obsDG_eq hg hC hρ hi hirr hS _ _ _ (hv k)] at hr'
    obtain ⟨c, hc, hX⟩ := relG_exact (Cm := ρ i) hS hJl hJj (hv k) h
      (opBLc_nilG hg hi hS g.1.x _) hr'
    obtain ⟨c', hc', ec⟩ := kAll_complete hg hC hρ hirr hS hc
    refine ⟨c', hc', ?_⟩
    rw [obsDG_eq hg hC hρ hi hirr hS _ _ _ (hv k)]
    exact hX _ (by rw [opBLc_mul hg hi hS, ec]; rfl)
  obtain ⟨c0, h0, e0⟩ := hc 0
  obtain ⟨c1, h1, e1⟩ := hc 1
  obtain ⟨c2, h2, e2⟩ := hc 2
  refine ⟨(c0, c1, c2), mem_kTri h0 h1 h2, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
  · have := congrArg Prod.fst (hm k).1
    rw [dTriG_triKG, dTriG_triKG, actG_eq] at this
    exact this
  · have := congrArg (fun v => v.2.1) (hm k).1
    rw [dTriG_triKG, dTriG_triKG, actG_eq] at this
    exact this
  · have := congrArg (fun v => v.2.2) (hm k).1
    rw [dTriG_triKG, dTriG_triKG, actG_eq] at this
    exact this
  · fin_cases k
    · exact e0
    · exact e1
    · exact e2

/-- **A solution maps the observations of a triple to those of its image modulo the relations**
(`tensor:affine-reduction`: "Pairing translations map into those relations"). -/
theorem sol_mapG {ch : g.1.H → Fin g.1.D → ZMod g.1.field.p} (h : g.1.H)
    (hc : ch h ∈ jSpan C g)
    (hT : g.1.L ρ h *ᵥ decVec (decFp g.1.field.p) g.1.D g.1.x + ch h =
      decVec (decFp g.1.field.p) g.1.D g.1.y) {S S' : TriG}
    (hV : AdmVG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S))
    (hS' : dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S' =
      fun k => actG (ρ i) (ρ (othJ i)) h (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S k)) :
    MapG (Dh C g ρ) (ρ i) (ρ (othJ i)) (ρ (othL i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) h
      (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S)
      (dTriG g.1.field.p (g.1.d i) (g.1.d (othJ i)) S')
      (obsSG C g i g.1.x S) (obsSG C g i g.1.y S') := by
  have hJl := jl_inv hg hC hρ hi hirr
  have hJj := jj_inv hg hC hρ hi hirr
  have hJ := inJ2_of_jSpan hg hC hρ hirr hi hc
  have hy : slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.y) =
      GroupIso.W17Bal.act (ρ i) (ρ (othJ i)) (ρ (othL i)) h
        (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) + slcN g.1.d i (ch h) := by
    rw [← hT, slcN_add, slcN_L hg.shape hi ρ h]
  intro k
  have hv : AdmG o (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)) := by
    rw [← dTriG_triKG]; exact hV k
  have hk : dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S' k) =
      actG (ρ i) (ρ (othJ i)) h (dmG g.1.field.p (g.1.d i) (g.1.d (othJ i)) (triKG S k)) := by
    rw [← dTriG_triKG, ← dTriG_triKG, hS']
  have hv' := admG_act hJl hJj hS h hv
  rw [← hk] at hv'
  refine ⟨by rw [hS'], ?_⟩
  rw [hS']
  simp only [obsSG]
  rw [obsDG_eq hg hC hρ hi hirr hS _ _ _ hv, obsDG_eq hg hC hρ hi hirr hS _ _ _ hv',
    dTriG_triKG, hk]
  refine sol_relG (Cm := ρ i) hS hJl hJj hv h hJ (opBLc_nilG hg hi hS g.1.x _) ?_
  rw [opBLc_nilG hg hi hS, ← hy]
  exact congrArg (fun v => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.y)) v.1) hk

end Spec

end GroupIso.W21PGL
