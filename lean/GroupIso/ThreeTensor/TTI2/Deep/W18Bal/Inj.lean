import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.Frame
import GroupIso.ThreeTensor.TTI2.Deep.G2.Main
import GroupIso.ThreeTensor.TTI2.G2Solve
import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.Union
import GroupIso.ThreeTensor.TTI2.Deep.G4.Restrict

/-!
# The balanced one-pair pattern: the complete answer from candidate actions on `V_i`

The second half of the injective case of `tensor:g7-field-value-exits`, in
the balanced one-pair pattern of `tensor:affine-reduction`: "For a
nonempty answer, its source stabilizer `K_{θ,κ}` fixes `A_i` pointwise [...]. Under `K_{θ,κ}`, the
entire original tensor module therefore has at most two active factors. Give the fixed argument its
trivial evaluation presentation, and apply Theorem `transport:degree-two-evaluation` to the full
affine comparison in `(tensor:restricted-call)`. [...] Complete every `(θ, κ)` case before
combining the answers by `(tensor:union-return)`."

Given a list of candidate actions on the marks of `V_i` (each listed by the images of the unit
vectors under `ξ ↦ ρ_i(h)^{-T} ξ`) containing the action of every solution, for each candidate `c`:

1. the elements of `H` with the action `c` form one coset `u K` of the subgroup `K` fixing `V_i`
   pointwise (`W18Bal.evalInstF`, a comparison of degree one, by
   `transport:degree-two-evaluation`);
2. in the restricted comparison `(tensor:restricted-call)` of the coset (`W5Deep.rCall`, with a
   succinct generating set of `K`), the group acts trivially on `V_i`, so `V_i` is a catalogue
   module with one summand and a trivial image (`W10DeepG2.presInst`, the presentation of Step G2
   for a bounded argument, here of order one): a degree-2 presentation with evaluation arguments
   (`trivPres`), solved completely by Step G2 (`step_G2_solve`);
3. the answer, multiplied by `u`, is the set of solutions with the action `c`.

The answers are combined by `transport:union` (`W16T3b.unionOut`). The candidates differ from
the paper's pairs `(θ, κ)` only in that each pair determines its action on `V_i` (by the
injectivity of `λ_y`); the cosets and the answers are the same.

* `transOutSpec_mulOut`: an answer for a coset, multiplied by its representative.
* `trivPres`: a call whose group acts trivially on `V_k` has the presentation of Step G2.
* `markSet ρ i c`: the elements of `H` with the action `c` on the marks of `V_i`; `mark_one`:
  two of them differ by an element acting trivially on `V_i`.
* `candOut`, `candOut_spec`: the complete answer for one candidate.
* `injOut`, `injOut_post`: the union over the candidates is the complete transporter.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Bal

open Matrix
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt grp tr pOf mulOut compress compress_spec permMulL permRep_permMulL
  closure_eq_genGroup permsOK_of_forall₂ genGroup_le rep_unique trans_coset)
open GroupIso.ThreeTensor.TTI (TRoot PostT rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W10DeepG2 (unitRows presInst presBase genMats catK_ok presBase_valid tr_presBase
  dims_ge_three card_range_eq_genL decVec_unitV)
open GroupIso.W5Deep (rCall tinv_rCall tr_rCall fibIn_rCall sgT sgT_ok)
open GroupIso.Deg2.Alg2 (resRep resRep_ok fibInst_H_le)
open GroupIso.MatrixGroup.W3Coords (genL)

/-! ### Multiplying a coset answer -/

/-- If `T ∩ H = w (T_F ∩ K)` with `K ≤ H` and `w ∈ H`, a complete answer for `T_F` in `K`,
multiplied by `w`, is a complete answer for `T` in `H`. -/
theorem transOutSpec_mulOut {m : ℕ} {H K : Subgroup (Equiv.Perm (Fin m))} (hKH : K ≤ H)
    {T TF : Set (Equiv.Perm (Fin m))} {w : List ℕ} {w' : Equiv.Perm (Fin m)} (hw : PermRep m w w')
    (hwH : w' ∈ H) (hT : ∀ σ ∈ H, σ ∈ T ↔ w'⁻¹ * σ ∈ K ∧ w'⁻¹ * σ ∈ TF) {out : TransOut}
    (hout : TransOutSpec K TF out) : TransOutSpec H T (mulOut m w out) := by
  rcases out with _ | ⟨u, gs⟩
  · intro σ hσ hσT
    obtain ⟨h1, h2⟩ := (hT σ hσ).1 hσT
    exact hout _ h1 h2
  · obtain ⟨u', hu, huK, huT, gs', hgs, hgsK, hcl⟩ := hout
    refine ⟨w' * u', permRep_permMulL hw hu, H.mul_mem hwH (hKH huK), ?_, gs', hgs,
      fun g hg => hKH (hgsK g hg), fun h => ?_⟩
    · rw [hT _ (H.mul_mem hwH (hKH huK)), inv_mul_cancel_left]
      exact ⟨huK, huT⟩
    · rw [hcl h]
      constructor
      · rintro ⟨hK, hT'⟩
        refine ⟨hKH hK, ?_⟩
        rw [hT _ (H.mul_mem (H.mul_mem hwH (hKH huK)) (hKH hK)), mul_assoc, inv_mul_cancel_left]
        exact ⟨K.mul_mem huK hK, hT'⟩
      · rintro ⟨hH, hT'⟩
        rw [hT _ (H.mul_mem (H.mul_mem hwH (hKH huK)) hH), mul_assoc, inv_mul_cancel_left] at hT'
        refine ⟨?_, hT'.2⟩
        have := K.mul_mem (K.inv_mem huK) hT'.1
        rwa [inv_mul_cancel_left] at this

/-! ### The trivial evaluation presentation -/

/-- **A call whose group acts trivially on `V_k` has a degree-2 presentation with evaluation
arguments** (`tensor:g7-field-value-exits`: "Give the fixed argument its trivial evaluation presentation"):
the presentation `W10DeepG2.presInst` of Step G2 with the catalogue `R_0 = V_k`, whose image has
order one, with `κ = 1` and `β = 0`. -/
theorem trivPres {R : TRoot} {q : CallSt} (hq : TInv R q) {k : ℕ} (hk : k < 3)
    (hpos : 0 < q.1.d k)
    (htriv : ∀ ρ : (i : ℕ) → q.1.H →* Matrix (Fin (q.1.d i)) (Fin (q.1.d i)) (ZMod q.1.field.p),
      q.1.RepOK (decFp q.1.field.p) ρ → ∀ h, ρ k h = 1) (C : ℕ) :
    G2Pres 1 0 C q (presInst q.1 k) := by
  have hsh := hq.shape
  have hs := dims_ge_three hq
  obtain ⟨hp, hF, hV⟩ := hq.ok.1
  have : Fact q.1.field.p.Prime := ⟨hp⟩
  have hbnd : Nat.card (genL q.1.field.p (q.1.d k) (genMats q.1 k)) ≤
      q.1.field.p ^ (0 * q.1.dims.sum) := by
    obtain ⟨ρ, hρ⟩ := hV.rep
    have hlen : (genMats q.1 k).length = q.1.gens.length := by
      simp [genMats, hV.reps_len]
    have hφ : HomOnGens q.1.gens ((genMats q.1 k).map
        (decMat (decFp q.1.field.p) (q.1.d k) (q.1.d k))) (ρ k) := by
      have := hρ k (by omega)
      rw [genMats, List.map_map]
      exact this
    rw [← card_range_eq_genL hV.perms hlen (ρ k) hφ]
    have hsub : (Set.range ⇑(ρ k)).Subsingleton := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      rw [htriv ρ hρ a, htriv ρ hρ b]
    have h1 : Nat.card (Set.range ⇑(ρ k)) ≤ 1 := by
      rw [Nat.card_coe_set_eq]
      exact (Set.ncard_le_one_iff_subsingleton (s := Set.range ⇑(ρ k))).2 hsub
    exact le_trans h1 (by simp)
  refine ⟨⟨presBase_valid hq.ok.1 hsh hs hk, ?_, fun ρ hρ =>
    catK_ok hq.ok.1 rfl hs hk hpos le_rfl (Nat.zero_le C) hbnd ρ hρ⟩, rfl, rfl, rfl,
    tr_presBase q.2 hq.ok.1 hsh hs hk⟩
  intro c hc
  simp only [presInst, presBase, GroupIso.W10DeepG2.presShape, List.mem_singleton] at hc
  subst hc
  have h0 : 0 < q.1.dims.length := by omega
  have h1 : 1 < q.1.dims.length := by omega
  have h2 : 2 < q.1.dims.length := by omega
  interval_cases k <;> simp [presInst, GroupIso.W10DeepG2.sub, h0, h1, h2]

/-! ### The elements with a given action on the marks -/

section Mark

variable {g : CallSt} {p : ℕ}

/-- **The elements of `H` with the action `c` on the marks of `V_i`**: `ρ_i(h)^{-T} e_t` is the
`t`-th listed vector of `c`. -/
def markSet (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod p)) (i : ℕ)
    (c : List FVec) : Set (Equiv.Perm (Fin g.1.m)) :=
  {σ | ∃ h : g.1.H, h.1 = σ ∧
    ∀ t : Fin (g.1.d i), (ρ i h)⁻¹ᵀ *ᵥ Pi.single t 1 = decVec (decFp p) (g.1.d i) (c.getD t [])}

theorem inv_hom {G : Type*} [Group G] {n : ℕ} (A : G →* Matrix (Fin n) (Fin n) (ZMod p))
    (x : G) : (A x)⁻¹ = A x⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])

/-- **Two elements with the same action on the marks differ by an element acting trivially on
`V_i`.** -/
theorem mark_one {G : Type*} [Group G] {n : ℕ} (A : G →* Matrix (Fin n) (Fin n) (ZMod p))
    {u k : G} {w : Fin n → Fin n → ZMod p}
    (hu : ∀ t, (A u)⁻¹ᵀ *ᵥ Pi.single t 1 = w t) (huk : ∀ t, (A (u * k))⁻¹ᵀ *ᵥ Pi.single t 1 = w t) :
    A k = 1 := by
  have e : (A (u * k)⁻¹)ᵀ = (A u⁻¹)ᵀ := by
    ext a b
    have h1 := congrFun (huk b) a
    have h2 := congrFun (hu b) a
    rw [inv_hom] at h1 h2
    simp only [mulVec_single_one, col_apply] at h1 h2
    rw [h1, h2]
  have e' : A (u * k)⁻¹ = A u⁻¹ := by
    have := congrArg Matrix.transpose e
    simpa using this
  rw [_root_.mul_inv_rev, map_mul] at e'
  have hk : A k⁻¹ = 1 := by
    have := congrArg (· * A u) e'
    simp only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    exact this
  rw [← inv_inv k, ← inv_hom, hk, inv_one]

end Mark

/-! ### One candidate -/

/-- **The complete answer for one candidate action `c`** on the marks of `V_i`: the coset `u K` of
the elements with this action (`evalInstF`, by `alg2`), and in it the complete answer of the
restricted comparison (`W5Deep.rCall`, with a succinct generating set of `K`) by Step G2 on its
trivial evaluation presentation (`g2s`), multiplied by `u`. -/
noncomputable def candOut (alg2 : EvalQTMTInst → TransOut) (g2s : CallSt × EvalQTMTInst → TransOut)
    (i : ℕ) (g : CallSt) (c : List FVec) : TransOut :=
  (alg2 (evalInstF g.1 i (unitRows (g.1.d i)) c)).elim none fun a =>
    mulOut g.1.m a.1 (g2s (rCall g a.1 (compress sgT g.1.m a.2),
      presInst (rCall g a.1 (compress sgT g.1.m a.2)).1 i))

theorem unitRows_getD {n t : ℕ} (ht : t < n) :
    (unitRows n).getD t [] = GroupIso.Deg2.Alg2.FpA.unitV n t := by
  simp [unitRows, List.getD_eq_getElem?_getD, ht]

/-- The transporter of the frame instance of the unit vectors is `markSet`. -/
theorem trans_frame {g : CallSt} [Fact (pOf g).Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))} (i : ℕ)
    (c : List FVec) {ch : g.1.H → Fin (instF g.1 i (unitRows (g.1.d i)) c).D → ZMod (pOf g)}
    (hch : (instF g.1 i (unitRows (g.1.d i)) c).CocycleOK (decFp (pOf g)) ρ ch) :
    (instF g.1 i (unitRows (g.1.d i)) c).Trans (decFp (pOf g)) ρ ch = markSet ρ i c := by
  ext σ
  refine (transF_iff (p := pOf g) rfl i _ c hch σ).trans ?_
  refine exists_congr fun h => and_congr_right fun _ => ?_
  have hl : (unitRows (g.1.d i)).length = g.1.d i := by simp [unitRows]
  constructor
  · intro H t
    have := H t (by rw [hl]; exact t.2)
    rwa [unitRows_getD t.2, decVec_unitV] at this
  · intro H t ht
    rw [hl] at ht
    have := H ⟨t, ht⟩
    rw [unitRows_getD ht]
    have hu := decVec_unitV (p := pOf g) (g.1.d i) ⟨t, ht⟩
    exact (congrArg _ hu).trans this

/-- **The answer for one candidate is complete** (`tensor:g7-field-value-exits`): on a call satisfying the
invariant with `0 < dim V_i`, for every algorithm `alg2` of `transport:degree-two-evaluation`
(`r = 2`, `κ = β = 0`) and every algorithm `g2s` of Step G2 (`κ = 1`, `β = 0`), `candOut` is the
complete transporter restricted to the elements with the action `c` on the marks of `V_i`. -/
theorem candOut_spec {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg2 : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {C : ℕ} {g2s : CallSt × EvalQTMTInst → TransOut}
    (hg2s : ∀ R f J, TInv R f → G2Pres 1 0 C f J → PostT R f (g2s (f, J)))
    {R : TRoot} {g : CallSt} (hg : TInv R g) {i : ℕ} (hi : i < 3) (hpos : 0 < g.1.d i)
    [Fact (pOf g).Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) (c : List FVec) :
    TransOutSpec g.1.H (markSet ρ i c ∩ tr g g.1.m) (candOut alg2 g2s i g c) := by
  have hm : g.1.m = R.m := hg.ok.2
  have hmL : R.m ≤ R.L := hg.m_le
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm hmL
  subst hm
  have hs := dims_ge_three hg
  have hv1 := validF hg.ok.1 (show i < g.1.dims.length by omega) (unitRows (g.1.d i)) c 0 0 C₀
  have hs1 := halg2 _ hv1
  obtain ⟨ch1, hch1⟩ := hv1.base.2.2.cocycle ρ hρ
  have hT1 := hs1 ρ hρ ch1 hch1
  change TransOutSpec g.1.H ((instF g.1 i (unitRows (g.1.d i)) c).Trans (decFp (pOf g)) ρ ch1)
    (alg2 (evalInstF g.1 i (unitRows (g.1.d i)) c)) at hT1
  rw [trans_frame i c hch1] at hT1
  unfold candOut
  rcases hout : alg2 (evalInstF g.1 i (unitRows (g.1.d i)) c) with _ | ⟨u, gs⟩
  · rw [hout] at hT1
    rintro h hh ⟨h1, -⟩
    exact hT1 h hh h1
  rw [hout] at hT1
  obtain ⟨u', hu, huH, huT, gs', hgs, hgsH, hcl⟩ := hT1
  simp only [Option.elim_some]
  have hpg : PermsOK g.1.m gs := permsOK_of_forall₂ hgs
  obtain ⟨hsub, hgen, hlen⟩ := compress_spec sgT_ok hpg
  set gsc := compress sgT g.1.m gs with hgscdef
  have hK : genGroup g.1.m gsc = Subgroup.closure {x | x ∈ gs'} :=
    hgen.trans (closure_eq_genGroup hgs).symm
  have hcK : Subgroup.closure {x | x ∈ gs'} ≤ g.1.H :=
    (Subgroup.closure_le _).2 fun x hx => hgsH x hx
  have hgscH : ∀ l ∈ gsc, ∀ σ, PermRep g.1.m l σ → σ ∈ g.1.H := fun l hl σ hσ => by
    have := mem_genGroup_of_permRep hl hσ
    rw [hK] at this
    exact hcK this
  have hpc : PermsOK g.1.m gsc := fun l hl => hpg l (hsub l hl)
  have hlenL : gsc.length ≤ RL * RL := hlen.trans (Nat.mul_le_mul hmL hmL)
  set q := rCall g u gsc with hqdef
  have hq : TInv ⟨g.1.m, RL⟩ q := tinv_rCall hg hu huH hpc hgscH hlenL
  -- the group of the coset acts trivially on `V_i`
  have hF := fibIn_rCall hg hu huH hpc hgscH
  have hres := resRep_ok hg.ok.1.2.2 hg.ok.1.2.1 GroupIso.W4Deep.membA_spec hF hρ
  have htriv : ∀ ρq : (j : ℕ) → q.1.H →* Matrix (Fin (q.1.d j)) (Fin (q.1.d j))
      (ZMod q.1.field.p), q.1.RepOK (decFp q.1.field.p) ρq → ∀ h, ρq i h = 1 := by
    intro ρq hρq h
    have e := rep_unique hρq hres
    rw [e]
    show ρ i ⟨h.1, _⟩ = 1
    have hhK : h.1 ∈ Subgroup.closure {x | x ∈ gs'} := by rw [← hK]; exact h.2
    obtain ⟨hhH, hmk⟩ := (hcl h.1).1 hhK
    obtain ⟨u0, hu0, hu0T⟩ := huT
    obtain ⟨k0, hk0, hk0T⟩ := hmk
    have hu0e : u0 = ⟨u', huH⟩ := Subtype.ext hu0
    have hk0e : k0 = ⟨u', huH⟩ * ⟨h.1, hhH⟩ := Subtype.ext hk0
    subst hu0e hk0e
    exact mark_one (ρ i) hu0T hk0T
  have hpres := trivPres hq hi (by exact hpos) htriv C
  have hpost := (hg2s ⟨g.1.m, RL⟩ q _ hq hpres).1
  obtain ⟨hgrp, htr⟩ := tr_rCall hg hu huH hpc hgscH u' hu
  have hKH : genGroup g.1.m gsc ≤ g.1.H := genGroup_le hgscH
  rw [hgrp, htr] at hpost
  refine transOutSpec_mulOut hKH hu huH (fun σ hσ => ?_) hpost
  have hinvH : u'⁻¹ * σ ∈ g.1.H := g.1.H.mul_mem (g.1.H.inv_mem huH) hσ
  constructor
  · rintro ⟨hσM, hσT⟩
    have hKσ : u'⁻¹ * σ ∈ genGroup g.1.m gsc := by
      rw [hK, hcl]
      refine ⟨hinvH, ?_⟩
      rw [mul_inv_cancel_left]; exact hσM
    refine ⟨hKσ, hKσ, ?_⟩
    rw [mul_inv_cancel_left]; exact hσT
  · rintro ⟨hKσ, -, hσT⟩
    rw [mul_inv_cancel_left] at hσT
    refine ⟨?_, hσT⟩
    rw [hK, hcl, mul_inv_cancel_left] at hKσ
    exact hKσ.2

/-! ### The union over the candidates -/

/-- **The complete answer from candidate actions on the marks of `V_i`** (`tensor:g7-field-value-exits`):
the union (`transport:union`) of the answers of the candidates. -/
noncomputable def injOut (alg2 : EvalQTMTInst → TransOut) (g2s : CallSt × EvalQTMTInst → TransOut)
    (cands : CallSt → List (List FVec)) (i : ℕ) (g : CallSt) : TransOut :=
  GroupIso.W16T3b.unionOut g.1.m ((cands g).map (candOut alg2 g2s i g))

/-- **The union over the candidates is the complete transporter** (`tensor:g7-field-value-exits`): on a call
satisfying the invariant with `0 < dim V_i`, if the candidates contain the action on the marks of
`V_i` of every solution, `injOut` is the complete transporter, with at most `L²` generators. -/
theorem injOut_post {C₀ : ℕ} {alg2 : EvalQTMTInst → TransOut}
    (halg2 : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C₀ → J.base.SpecFp (alg2 J))
    {C : ℕ} {g2s : CallSt × EvalQTMTInst → TransOut}
    (hg2s : ∀ R f J, TInv R f → G2Pres 1 0 C f J → PostT R f (g2s (f, J)))
    {cands : CallSt → List (List FVec)}
    {R : TRoot} {g : CallSt} (hg : TInv R g) {i : ℕ} (hi : i < 3) (hpos : 0 < g.1.d i)
    (hc : ∀ (_ : Fact (pOf g).Prime)
      (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))),
      g.1.RepOK (decFp (pOf g)) ρ → ∀ σ ∈ tr g g.1.m, ∀ h : g.1.H, h.1 = σ →
        ∃ c ∈ cands g, ∀ t : Fin (g.1.d i),
          (ρ i h)⁻¹ᵀ *ᵥ Pi.single t 1 = decVec (decFp (pOf g)) (g.1.d i) (c.getD t [])) :
    PostT R g (injOut alg2 g2s cands i g) := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hm : g.1.m = R.m := hg.ok.2
  have hmL : R.m ≤ R.L := hg.m_le
  have hcs := fun c => candOut_spec halg2 hg2s hg hi hpos hρ c (alg2 := alg2) (g2s := g2s)
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm hmL
  subst hm
  have hcos : ∀ a ∈ tr g g.1.m, ∀ b ∈ tr g g.1.m, ∀ c ∈ tr g g.1.m, a * b⁻¹ * c ∈ tr g g.1.m :=
    fun a ha b hb c hc' ρ' ch' hρ' hch' =>
      trans_coset hv rfl hρ' hch' (ha ρ' ch' hρ' hch') (hb ρ' ch' hρ' hch') (hc' ρ' ch' hρ' hch')
  have hU := GroupIso.W16T3b.unionOut_spec (G := g.1.H) (T := tr g g.1.m) hcos (cands g)
    (candOut alg2 g2s i g) (fun c => markSet ρ i c ∩ tr g g.1.m)
    (fun c _ => ⟨Set.inter_subset_right, hcs c⟩)
    (fun σ hσH hσT => by
      obtain ⟨c, hcm, hcc⟩ := hc this ρ hρ σ hσT ⟨σ, hσH⟩ rfl
      exact ⟨c, hcm, ⟨⟨σ, hσH⟩, rfl, hcc⟩, hσT⟩)
  exact ⟨hU.1, fun w gs he => le_trans (hU.2 w gs he) (Nat.mul_le_mul hmL hmL)⟩

end GroupIso.W18Bal
