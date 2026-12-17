import GroupIso.Deg2.Alg2.FibCall

/-!
# Coordinate projections of quotient tensor module instances

`transport:selected-coordinates-splitting-parameter` (the coordinate projection `pr_A : Z → Z_A` and the induced quotient map
`q_A : Q ↠ pr_A(N)/pr_A(P)`), `transport:r3-selected-summands-exact-fibers` (`transport:reset`) and `transport:from-factor-flags-filtration-z-q`
(`transport:current-filtration`). The children of the steps R1 and R3 of
`rewrite:common-algorithm` present their quotients on a selection of the coordinates of the
parent's tensor module `Z`. This file proves the part of these presentations that does not depend
on the tensor structure.

For an instance `I` and a list `srcL` of coordinates of `Z = F_p^D`, the projected instance
`projInst I dims reps shape srcL` has a new tensor structure (`dims`, `reps`, `shape`) on
`Z' = F_p^{D'}`, `D' = |srcL|`, the same group, and the projected data
`P' = pr(P)`, `N' = pr(N)`, `c' = pr(c)`, `x' = pr(x)`, `y' = pr(y)`, where `pr = prL` reads the
coordinates `srcL`. If `pr` is equivariant on `N` (`ProjHyp`), then

* `projInst_valid`: the projected instance is valid;
* `projInst_trans_sub`: its transporter contains that of `I` (the quotient call returns all
  elements satisfying the projected equation, `deg2:quotient-affine-data`);
* `projInst_trans_eq`: the transporters agree when `N ∩ ker pr ≤ P` (the induced map
  `N/P → pr(N)/pr(P)` is injective, as in `transport:reset` and `transport:current-filtration`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.GroupIsoSec.CohomAlg Matrix

/-! ### Selections of coordinates -/

/-- The coordinates `srcL` of a listed vector. -/
def selV (srcL : List ℕ) (v : FVec) : FVec := srcL.map fun s => v.getD s []

section Sel

variable {K : Type*} [CommRing K]

/-- The coordinate selection `z ↦ (z_{s_k})_k`, as a linear map `K^D → K^{D'}`. -/
def prL (D D' : ℕ) (srcL : List ℕ) : (Fin D → K) →ₗ[K] (Fin D' → K) where
  toFun z k := vv z (srcL.getD k 0)
  map_add' z w := by
    funext k
    simp only [vv, Pi.add_apply]
    split_ifs <;> simp
  map_smul' a z := by
    funext k
    simp only [vv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem prL_apply (D D' : ℕ) (srcL : List ℕ) (z : Fin D → K) (k : Fin D') :
    prL D D' srcL z k = vv z (srcL.getD k 0) := rfl

theorem decVec_selV (dec : FElt → K) {D D' : ℕ} {srcL : List ℕ} (hlen : srcL.length = D')
    (hlt : ∀ s ∈ srcL, s < D) (v : FVec) :
    decVec dec D' (selV srcL v) = prL D D' srcL (decVec dec D v) := by
  funext k
  have hk : (k : ℕ) < srcL.length := hlen ▸ k.2
  have hs : srcL.getD k 0 < D := hlt _ (getD_mem_of_lt hk 0)
  rw [prL_apply, vv, dite_eq_left hs]
  simp only [decVec, selV]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hk]

theorem spanVecs_selV (dec : FElt → K) {D D' : ℕ} {srcL : List ℕ} (hlen : srcL.length = D')
    (hlt : ∀ s ∈ srcL, s < D) (vs : List FVec) :
    spanVecs dec D' (vs.map (selV srcL)) = (spanVecs dec D vs).map (prL D D' srcL) := by
  unfold spanVecs
  rw [Submodule.map_span]
  congr 1
  ext w
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, (decVec_selV dec hlen hlt v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, decVec_selV dec hlen hlt v⟩

end Sel

/-! ### The projected instance -/

/-- **The projected instance**: the tensor structure `dims`, `reps`, `shape`, the same group and
budget, and the data `P, N, c, x, y` read at the coordinates `srcL`. -/
def projInst (I : QTMTInst) (dims : List ℕ) (reps : List (List FMat)) (shape : TensorShape)
    (srcL : List ℕ) : QTMTInst :=
  { I with
    dims := dims
    reps := reps
    shape := shape
    P := I.P.map (selV srcL)
    N := I.N.map (selV srcL)
    c := I.c.map (selV srcL)
    x := selV srcL I.x
    y := selV srcL I.y }

section Proj

variable {p : ℕ} [Fact p.Prime] {I : QTMTInst} {dims : List ℕ} {reps : List (List FMat)}
  {shape : TensorShape} {srcL : List ℕ}

/-- The projection `pr : Z → Z'` of `projInst`. -/
abbrev prJ (I : QTMTInst) (dims : List ℕ) (reps : List (List FMat)) (shape : TensorShape)
    (srcL : List ℕ) : (Fin I.D → ZMod p) →ₗ[ZMod p] (Fin (projInst I dims reps shape srcL).D → ZMod p) :=
  prL I.D (projInst I dims reps shape srcL).D srcL

/-- **The hypotheses of a projection**: the selected coordinates lie in `Z` and are as many as
the coordinates of `Z'`; the new tensor structure is well formed, of degree at most `k`, and
within the budget; and every representation of `I` has a counterpart for the new structure, for
which `pr` is equivariant on `N`. -/
structure ProjHyp (I : QTMTInst) (p : ℕ) (k : ℕ) (dims : List ℕ) (reps : List (List FMat))
    (shape : TensorShape) (srcL : List ℕ) : Prop where
  len : srcL.length = (projInst I dims reps shape srcL).D
  lt : ∀ s ∈ srcL, s < I.D
  reps_len : reps.length = I.gens.length
  reps_wf : ∀ r ∈ reps, r.length = dims.length ∧
    ∀ i < dims.length, WellFormedMat p 1 (dims.getD i 0) (dims.getD i 0) (r.getD i [])
  factors : ∀ c ∈ shape, ∀ f ∈ c, f.idx < dims.length
  degree : shape.degree ≤ k
  budget : p ^ dims.sum ≤ I.budget
  rep : ∀ ρ, I.RepOK (decFp p) ρ → ∃ ρ', (projInst I dims reps shape srcL).RepOK (decFp p) ρ' ∧
    ∀ (h : I.H), ∀ z ∈ I.Nsp (decFp p),
      prL I.D (projInst I dims reps shape srcL).D srcL ((I.L ρ h).mulVec z) =
        ((projInst I dims reps shape srcL).L ρ' h).mulVec
          (prL I.D (projInst I dims reps shape srcL).D srcL z)

variable {k : ℕ} (hJ : ProjHyp I p k dims reps shape srcL)
include hJ

theorem projInst_N : (projInst I dims reps shape srcL).Nsp (decFp p) =
    (I.Nsp (decFp p)).map (prJ I dims reps shape srcL) :=
  spanVecs_selV _ hJ.len hJ.lt _

theorem projInst_P : (projInst I dims reps shape srcL).Psp (decFp p) =
    (I.Psp (decFp p)).map (prJ I dims reps shape srcL) :=
  spanVecs_selV _ hJ.len hJ.lt _

theorem projInst_x : decVec (decFp p) (projInst I dims reps shape srcL).D
    (projInst I dims reps shape srcL).x =
      prJ I dims reps shape srcL (decVec (decFp p) I.D I.x) :=
  decVec_selV _ hJ.len hJ.lt _

theorem projInst_y : decVec (decFp p) (projInst I dims reps shape srcL).D
    (projInst I dims reps shape srcL).y =
      prJ I dims reps shape srcL (decVec (decFp p) I.D I.y) :=
  decVec_selV _ hJ.len hJ.lt _

theorem projInst_c (j : ℕ) : decVec (decFp p) (projInst I dims reps shape srcL).D
    ((projInst I dims reps shape srcL).c.getD j []) =
      prJ I dims reps shape srcL (decVec (decFp p) I.D (I.c.getD j [])) := by
  by_cases hj : j < I.c.length
  · rw [← decVec_selV _ hJ.len hJ.lt]
    congr 1
    show (I.c.map (selV srcL)).getD j [] = _
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
  · have e : (projInst I dims reps shape srcL).c.getD j [] = [] := by
      show (I.c.map (selV srcL)).getD j [] = _
      rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega)]
    rw [e, List.getD_eq_default _ _ (by omega), FpA.decVec_nil, FpA.decVec_nil, map_zero]

omit [Fact p.Prime] in
theorem wf_selV {v : FVec} (hv : WellFormedVec p 1 I.D v) :
    WellFormedVec p 1 (projInst I dims reps shape srcL).D (selV srcL v) := by
  refine ⟨by rw [selV, List.length_map, hJ.len], fun e he => ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
  have hsD : s < v.length := hv.1 ▸ hJ.lt s hs
  exact hv.2 _ (getD_mem_of_lt hsD [])

variable (hv : I.ValidOver (decFp p) k) (hfield : I.field = FieldPres.prime p)
include hv hfield

omit [Fact p.Prime] hJ hv in
theorem projInst_field : (projInst I dims reps shape srcL).field = FieldPres.prime p := hfield

omit hv hfield in
/-- The projected translations `pr ∘ ĉ` form a cocycle of the projected instance. -/
theorem projInst_cocycle {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch)
    {ρ' : (i : ℕ) → (projInst I dims reps shape srcL).H →* Matrix
      (Fin ((projInst I dims reps shape srcL).d i)) (Fin ((projInst I dims reps shape srcL).d i))
        (ZMod p)}
    (heq : ∀ (h : I.H), ∀ z ∈ I.Nsp (decFp p),
      prL I.D (projInst I dims reps shape srcL).D srcL ((I.L ρ h).mulVec z) =
        ((projInst I dims reps shape srcL).L ρ' h).mulVec
          (prL I.D (projInst I dims reps shape srcL).D srcL z)) :
    (projInst I dims reps shape srcL).CocycleOK (decFp p) ρ'
      (fun h => prJ I dims reps shape srcL (ch h)) := by
  have hN := projInst_N hJ
  have hP := projInst_P hJ
  refine ⟨fun h => by rw [hN]; exact Submodule.mem_map_of_mem (hch.1 h), fun g h => ?_,
    fun j hj σ hσ => ?_⟩
  · rw [hP]
    refine ⟨_, hch.2.1 g h, ?_⟩
    rw [map_sub, map_add, heq g _ (hch.1 h)]
    rfl
  · rw [hP]
    refine ⟨_, hch.2.2 j hj σ hσ, ?_⟩
    rw [map_sub, projInst_c hJ]
    rfl

/-- **The projected instance is valid.** -/
theorem projInst_valid : (projInst I dims reps shape srcL).ValidOver (decFp p) k := by
  set J := projInst I dims reps shape srcL with hJdef
  have hp : I.field.p = p := by rw [hfield]; rfl
  have hdeg : J.field.deg = 1 := by rw [projInst_field hfield]; rfl
  have hpJ : J.field.p = p := hp
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  obtain ⟨ρ', hρ', heq⟩ := hJ.rep ρ hρ
  have hrepeq : ∀ ρ'', J.RepOK (decFp p) ρ'' → ρ'' = ρ' := fun ρ'' h => rep_unique h hρ'
  have hN := projInst_N hJ
  have hP := projInst_P hJ
  have hPN := hv.P_le_N
  refine ⟨hv.perms, hJ.reps_len, fun r hr => ?_, ⟨ρ', hρ'⟩, hJ.factors, hJ.degree, ?_, ?_,
    fun ρ'' hρ'' h => ?_, fun ρ'' hρ'' => ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hJ.reps_wf r hr
    refine ⟨h1, fun i hi => ?_⟩
    rw [hdeg, hpJ]
    exact h2 i hi
  · intro v hv'
    rw [hdeg, hpJ]
    have hwf : ∀ w ∈ I.P ++ I.N ++ I.c ++ [I.x, I.y], WellFormedVec p 1 I.D w := by
      intro w hw
      have := hv.vecs_wf w hw
      rwa [hfield] at this
    simp only [J, projInst, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
      or_false] at hv'
    rcases hv' with ((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | rfl | rfl
    · exact wf_selV hJ (hwf w (by simp [hw]))
    · exact wf_selV hJ (hwf w (by simp [hw]))
    · exact wf_selV hJ (hwf w (by simp [hw]))
    · exact wf_selV hJ (hwf _ (by simp))
    · exact wf_selV hJ (hwf _ (by simp))
  · rw [hN, hP]; exact Submodule.map_mono hPN
  · rw [hrepeq ρ'' hρ'', hN, hP]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      refine ⟨(I.L ρ h).mulVec n, (hv.invariant ρ hρ h).1 ⟨n, hn, rfl⟩, ?_⟩
      exact (heq h n hn)
    · rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      refine ⟨(I.L ρ h).mulVec n, (hv.invariant ρ hρ h).2 ⟨n, hn, rfl⟩, ?_⟩
      exact (heq h n (hPN hn))
  · rw [hrepeq ρ'' hρ'']
    exact ⟨fun h => prJ I dims reps shape srcL (ch h), (projInst_cocycle hJ hch heq)⟩
  · rw [hN, projInst_x hJ]; exact Submodule.mem_map_of_mem hv.x_mem
  · rw [hN, projInst_y hJ]; exact Submodule.mem_map_of_mem hv.y_mem
  · show I.field.p ^ (J.field.deg * dims.sum) ≤ I.budget
    rw [hdeg, one_mul, hp]; exact hJ.budget

omit hfield in
/-- **Transporters under a projection** (`deg2:quotient-affine-data`, `transport:r3-selected-summands-exact-fibers`): for the counterparts
`ρ'` of `ρ` and `pr ∘ ĉ` of `ĉ`, the transporter of the projected instance contains that of `I`,
and equals it when `N ∩ pr⁻¹(pr(P)) ≤ P` (the map `N/P → pr(N)/pr(P)` is injective). -/
theorem projInst_trans {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (hρ : I.RepOK (decFp p) ρ) {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch) :
    ∃ ρ' ch', (projInst I dims reps shape srcL).RepOK (decFp p) ρ' ∧
      (projInst I dims reps shape srcL).CocycleOK (decFp p) ρ' ch' ∧
      I.Trans (decFp p) ρ ch ⊆ (projInst I dims reps shape srcL).Trans (decFp p) ρ' ch' ∧
      ((∀ n ∈ I.Nsp (decFp p), prJ I dims reps shape srcL n ∈
          (I.Psp (decFp p)).map (prJ I dims reps shape srcL) → n ∈ I.Psp (decFp p)) →
        (projInst I dims reps shape srcL).Trans (decFp p) ρ' ch' ⊆ I.Trans (decFp p) ρ ch) := by
  obtain ⟨ρ', hρ', heq⟩ := hJ.rep ρ hρ
  have hP := projInst_P hJ
  set pr := prJ (p := p) I dims reps shape srcL
  have key : ∀ h : I.H, decVec (decFp p) (projInst I dims reps shape srcL).D
      (projInst I dims reps shape srcL).y =
        pr (decVec (decFp p) I.D I.y) →
      ((projInst I dims reps shape srcL).L ρ' h).mulVec
          (decVec (decFp p) (projInst I dims reps shape srcL).D
            (projInst I dims reps shape srcL).x) + pr (ch h) -
        decVec (decFp p) (projInst I dims reps shape srcL).D (projInst I dims reps shape srcL).y =
      pr ((I.L ρ h).mulVec (decVec (decFp p) I.D I.x) + ch h - decVec (decFp p) I.D I.y) := by
    intro h hy
    rw [projInst_x hJ, hy, ← heq h _ hv.x_mem, map_sub, map_add]
  refine ⟨ρ', fun h => pr (ch h), hρ', projInst_cocycle hJ hch heq, ?_, ?_⟩
  · rintro σ ⟨h, rfl, hh⟩
    refine ⟨h, rfl, ?_⟩
    show _ + pr (ch h) - _ ∈ _
    rw [key h (projInst_y hJ), hP]
    exact Submodule.mem_map_of_mem hh
  · intro hker σ hσ
    obtain ⟨h, rfl, hh⟩ := hσ
    refine ⟨h, rfl, ?_⟩
    have hh' : _ + pr (ch h) - _ ∈ _ := hh
    rw [key h (projInst_y hJ), hP] at hh'
    have hN : (I.L ρ h).mulVec (decVec (decFp p) I.D I.x) + ch h - decVec (decFp p) I.D I.y ∈
        I.Nsp (decFp p) :=
      Submodule.sub_mem _ (Submodule.add_mem _ ((hv.invariant ρ hρ h).1 ⟨_, hv.x_mem, rfl⟩)
        (hch.1 h)) hv.y_mem
    exact hker _ hN hh'

end Proj

end GroupIso.Deg2.Alg3
