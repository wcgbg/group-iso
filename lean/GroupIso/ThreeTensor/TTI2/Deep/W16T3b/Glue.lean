import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.InstPoly
import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.Union
import GroupIso.ThreeTensor.TTI2.Deep.T.T23Cos

/-!
# Step T3(b): the complete answer from candidate actions on `A₁`

The last part of Step T3(b) of Algorithm `tensor:algorithm` (`tensor:T3`) and of the
injective case of `tensor:g7-field-value-exits`: "Injectivity fixes the
action on `A₁` within each coset, so the remaining tensor comparison there is bilinear. Combine
the completed answers by `(transport:union)`."

Given a list of candidate actions `M` on `A₁` (each listed by the images `M e₁, …, M e_a` of the
unit vectors) containing the action of every tensor solution, the solutions acting on `A₁` by `M`
are the `h ∈ H` with `h eᵢ = M eᵢ` and `h·C_{eᵢ}(T) = C_{M eᵢ}(T')` for all `i`: indeed a tensor is
determined by its contractions at a basis (`eq_of_contr_basis`), and contraction is covariant. This
is one degree-2 comparison (`W16T3b.instK`), solved completely by
`transport:degree-two-evaluation`; the answers are combined by `transport:union` (`unionOut`).

* `eq_of_contr_basis`: a tensor of `V₁ ⊗ V₂ ⊗ V₃` is determined by its contractions at the
  images of the unit vectors under an invertible matrix.
* `t3bOf alg2 cands`: the algorithm; `t3bOf_spec`: its answer is the complete transporter
  (`PostT`) when the candidates contain the action of every tensor solution;
  `t3bOf_polyTime`: it is polynomial-time when `alg2` and `cands` are.

Not a numbered environment; all proved.
-/

namespace GroupIso.W16T3b

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr pOf trans_coset)
open GroupIso.ThreeTensor.TTI (TRoot PostT rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (eG)
open GroupIso.W10DeepG2 (unitRows decVec_unitV)
open GroupIso.W11DeepT (Ordinary contr actA actC contr_cov trans_root contr_actA inv_rho)
open GroupIso.W14T23 (PairEq)

/-! ### A tensor is determined by its contractions at a basis -/

/-- **A tensor is determined by its contractions at a basis**: if `A` is invertible and the
contractions of `X` and `Y` at the columns `A eᵢ` of `A` agree, then `X = Y`. -/
theorem eq_of_contr_basis {K : Type*} [Field K] {d : ℕ → ℕ}
    (A B : Matrix (Fin (d 0)) (Fin (d 0)) K) (hAB : A * B = 1)
    {X Y : Fin (shapeDim d rootShape) → K}
    (h : ∀ i, contr d (A *ᵥ Pi.single i 1) X = contr d (A *ᵥ Pi.single i 1) Y) : X = Y := by
  have hx : ∀ (b : Fin (d 1)) (c : Fin (d 2)), (fun a => X (eG d (a, b, c))) ᵥ* A =
      (fun a => Y (eG d (a, b, c))) ᵥ* A := by
    intro b c
    funext i
    have := congrFun (congrFun (h i) b) c
    simp only [contr, mulVec_single_one] at this
    simp only [vecMul, dotProduct, Matrix.col_apply] at this ⊢
    simpa only [mul_comm] using this
  have hx' : ∀ (b : Fin (d 1)) (c : Fin (d 2)), (fun a => X (eG d (a, b, c))) =
      (fun a => Y (eG d (a, b, c))) := by
    intro b c
    have e := congrArg (fun v => v ᵥ* B) (hx b c)
    simp only [vecMul_vecMul, hAB, vecMul_one] at e
    exact e
  funext t
  obtain ⟨⟨a, b, c⟩, rfl⟩ := (eG d).surjective t
  exact congrFun (hx' b c) a

/-! ### The candidate comparisons -/

/-- The degree-2 comparison of a candidate action `c` (the images of the unit vectors of `A₁`). -/
def candInst (I : QTMTInst) (c : List FVec) : EvalQTMTInst :=
  evalInstK I (unitRows (I.d 0)) c

/-- **Step T3(b) from candidate actions on `A₁`** (`tensor:T3`): the union of the complete
answers of the degree-2 comparisons of the candidates. -/
noncomputable def t3bOf (alg2 : EvalQTMTInst → TransOut) (cands : CallSt → List (List FVec))
    (g : CallSt) : TransOut :=
  unionOut g.1.m ((cands g).map fun c => alg2 (candInst g.1 c))

theorem length_unitRows (n : ℕ) : (unitRows n).length = n := by simp [unitRows]

/-- The pairs of a candidate, entry by entry. -/
theorem forall₂_cand_iff {I : QTMTInst} {p : ℕ} [Fact p.Prime]
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)} (h : I.H) (c : List FVec) :
    List.Forall₂ (PairEq ρ h) (unitRows (I.d 0)) (normL (unitRows (I.d 0)).length c) ↔
      ∀ i < I.d 0, PairEq ρ h (GroupIso.Deg2.Alg2.FpA.unitV (I.d 0) i) (c.getD i []) := by
  rw [length_unitRows, unitRows, normL, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  simp

section Spec

variable {p : ℕ} [Fact p.Prime]

/-- **A candidate comparison selects the tensor solutions with the candidate action**: if `h`
maps each `(eᵢ, C_{eᵢ}(T))` to `(wᵢ, C_{wᵢ}(T'))`, then `h` maps `T` to `T'`; conversely a tensor
solution maps `(eᵢ, C_{eᵢ}(T))` to `(h eᵢ, C_{h eᵢ}(T'))`. -/
theorem solution_of_pairs {I : QTMTInst} (hp : I.field.p = p)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)} (h : I.H) (c : List FVec)
    (hc : ∀ i < I.d 0, PairEq ρ h (GroupIso.Deg2.Alg2.FpA.unitV (I.d 0) i) (c.getD i [])) :
    shapeMat p I.d (fun i => ρ i h) rootShape *ᵥ decVec (decFp p) (shapeDim I.d rootShape) I.x =
      decVec (decFp p) (shapeDim I.d rootShape) I.y := by
  subst hp
  set X := shapeMat I.field.p I.d (fun i => ρ i h) rootShape *ᵥ
    decVec (decFp I.field.p) (shapeDim I.d rootShape) I.x
  have hinv : (ρ 0 h)⁻¹ᵀ * (ρ 0 h)ᵀ = 1 := by
    rw [← transpose_mul, inv_rho, ← map_mul, mul_inv_cancel, map_one, transpose_one]
  refine eq_of_contr_basis ((ρ 0 h)⁻¹ᵀ) ((ρ 0 h)ᵀ) hinv fun i => ?_
  obtain ⟨h0, h1⟩ := hc i i.2
  rw [decVec_unitV] at h0 h1
  have hX := contr_actA ρ h (T := decVec (decFp I.field.p) (shapeDim I.d rootShape) I.x)
    (T' := X) rfl (Pi.single i 1)
  rw [actA] at hX
  rw [hX, actC, h1, h0]

theorem pairs_of_solution {I : QTMTInst} (hp : I.field.p = p)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)} (h : I.H) (c : List FVec)
    (hT : shapeMat p I.d (fun i => ρ i h) rootShape *ᵥ decVec (decFp p) (shapeDim I.d rootShape) I.x =
      decVec (decFp p) (shapeDim I.d rootShape) I.y)
    (hc : ∀ i : Fin (I.d 0), decVec (decFp p) (I.d 0) (c.getD i []) = actA ρ h (Pi.single i 1)) :
    ∀ i < I.d 0, PairEq ρ h (GroupIso.Deg2.Alg2.FpA.unitV (I.d 0) i) (c.getD i []) := by
  subst hp
  intro i hi
  have e : decVec (decFp I.field.p) (I.d 0) (c.getD i []) = actA ρ h (Pi.single ⟨i, hi⟩ 1) :=
    hc ⟨i, hi⟩
  have hu : decVec (decFp I.field.p) (I.d 0) (GroupIso.Deg2.Alg2.FpA.unitV (I.d 0) i) =
      Pi.single ⟨i, hi⟩ 1 := decVec_unitV (I.d 0) ⟨i, hi⟩
  refine ⟨?_, ?_⟩
  · rw [hu, e]; rfl
  · rw [hu, e]
    exact (contr_actA ρ h hT _).symm

end Spec

/-- **Step T3(b) from candidate actions is correct** (`tensor:T3`, `tensor:g7-field-value-exits`): on a call
satisfying the invariant whose comparison is ordinary, if the candidates `cands g` contain the
action on `A₁` of every tensor solution, then `t3bOf alg2 cands g` is the complete transporter with
at most `L²` generators. -/
theorem t3bOf_spec (C₀ : ℕ) {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {cands : CallSt → List (List FVec)} {R : TRoot} {g : CallSt} (hf : TInv R g)
    (hord : Ordinary g)
    (hc : ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
        (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ → ∀ h : g.1.H,
        shapeMat (pOf g) g.1.d (fun i => ρ i h) rootShape *ᵥ
            decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) g.1.x =
          decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) g.1.y →
        ∃ c ∈ cands g, ∀ i : Fin (g.1.d 0),
          decVec (decFp (pOf g)) (g.1.d 0) (c.getD i []) = actA ρ h (Pi.single i 1)) :
    PostT R g (t3bOf alg2 cands g) := by
  have : Fact (pOf g).Prime := ⟨hf.ok.1.1⟩
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hf.ok.1.2.2
  have hm : g.1.m = R.m := hf.ok.2
  have hs3 : 3 ≤ g.1.dims.length := by rcases hf.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hmL : R.m ≤ R.L := hf.m_le
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm hmL
  subst hm
  -- the sets described by the candidate answers
  set S : List FVec → Set (Equiv.Perm (Fin g.1.m)) := fun c =>
    {σ | ∃ h : g.1.H, h.1 = σ ∧
      List.Forall₂ (PairEq ρ h) (unitRows (g.1.d 0)) (normL (unitRows (g.1.d 0)).length c)}
    with hSdef
  have hspec : ∀ c, TransOutSpec g.1.H (S c) (alg2 (candInst g.1 c)) := by
    intro c
    have hval := validK hf.ok.1 hs3 (unitRows (g.1.d 0)) c 0 0 C₀
    obtain ⟨ch, hch⟩ := hval.base.2.2.cocycle ρ hρ
    have h1 := halg _ hval ρ hρ ch hch
    have h2 : S c = (candInst g.1 c).base.Trans (decFp (candInst g.1 c).base.field.p) ρ ch := by
      ext σ
      exact (transK_iff rfl (unitRows (g.1.d 0)) c hch σ).symm
    rw [h2]; exact h1
  have htr : ∀ σ, σ ∈ tr g g.1.m ↔ ∃ h : g.1.H, h.1 = σ ∧
      shapeMat (pOf g) g.1.d (fun i => ρ i h) rootShape *ᵥ
          decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) g.1.x =
        decVec (decFp (pOf g)) (shapeDim g.1.d rootShape) g.1.y :=
    trans_root hv hf.shape hf.P_nil hord hρ
  have hcos : ∀ a ∈ tr g g.1.m, ∀ b ∈ tr g g.1.m, ∀ c ∈ tr g g.1.m, a * b⁻¹ * c ∈ tr g g.1.m :=
    fun a ha b hb c hc' ρ' ch' hρ' hch' =>
      trans_coset hv rfl hρ' hch' (ha ρ' ch' hρ' hch') (hb ρ' ch' hρ' hch') (hc' ρ' ch' hρ' hch')
  have hU := unionOut_spec (G := g.1.H) (T := tr g g.1.m) hcos (cands g)
    (fun c => alg2 (candInst g.1 c)) S
    (fun c _ => ⟨fun σ ⟨h, hσ, hpairs⟩ => (htr σ).2 ⟨h, hσ,
      solution_of_pairs rfl h c ((forall₂_cand_iff h c).1 hpairs)⟩, hspec c⟩)
    (fun σ hσG hσT => by
      obtain ⟨h, rfl, hT⟩ := (htr σ).1 hσT
      obtain ⟨c, hcm, hcc⟩ := hc ρ hρ h hT
      exact ⟨c, hcm, h, rfl, (forall₂_cand_iff h c).2 (pairs_of_solution rfl h c hT hcc)⟩)
  refine ⟨hU.1, fun w gs he => le_trans (hU.2 w gs he) (Nat.mul_le_mul hmL hmL)⟩

/-- **Step T3(b) from candidate actions is computed in polynomial time** when the degree-2
algorithm and the candidates are. -/
theorem t3bOf_polyTime {alg2 : EvalQTMTInst → TransOut}
    (halg2 : ComputableInPolyTime alg2 EvalQTMTInst.enc QTMTInst.encOut)
    {cands : CallSt → List (List FVec)}
    (hcands : ComputableInPolyTime cands encCallSt (encList (encList QTMTInst.encFVec))) :
    ComputableInPolyTime (t3bOf alg2 cands) encCallSt QTMTInst.encOut := by
  have hI : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hm := GroupIso.W5Deep.qm_polyTime.comp hI
  have hd0 := (GroupIso.W9Deep.qdk_polyTime 0).comp hI
  have hu : ComputableInPolyTime (fun g : CallSt => unitRows (g.1.d 0)) encCallSt
      (encList QTMTInst.encFVec) := GroupIso.W10DeepG2.unitRows_polyTime.comp hd0
  have ha : ComputableInPolyTime (fun q : CallSt × List FVec => alg2 (candInst q.1.1 q.2))
      (encPair encCallSt (encList QTMTInst.encFVec)) QTMTInst.encOut := by
    refine halg2.comp (evalInstK_polyTime.comp
      (g := fun q : CallSt × List FVec => (q.1.1, unitRows (q.1.1.d 0), q.2)) ?_)
    exact (hI.comp (fst _ _)).prod ((hu.comp (fst _ _)).prod (snd _ _))
  have hl : ComputableInPolyTime (fun g : CallSt => (cands g).map fun c => alg2 (candInst g.1 c))
      encCallSt (encList QTMTInst.encOut) :=
    mapWithInput (f := fun (g : CallSt) (c : List FVec) => alg2 (candInst g.1 c)) hcands ha
  exact unionOut_polyTime.comp (g := fun g : CallSt =>
    (g.1.m, (cands g).map fun c => alg2 (candInst g.1 c))) (hm.prod hl)

end GroupIso.W16T3b
