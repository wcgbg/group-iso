import GroupIso.ThreeTensor.TTI2.Deep.G2.Cat
import GroupIso.ThreeTensor.TTI2.Deep.G2.PolyTime

/-!
# Step G2: the presentation part, for a bounded argument

Step G2 of Algorithm `tensor:algorithm` (`tensor:G2`) with the construction of
`tensor:degree-two-exit` (`tensor:G2-proof`) in the case of a bounded argument
(`tensor:degree-two-exit`).

* `g2pWith_spec`: on every call satisfying the invariant with `N ≠ 0`, a presentation returned
  by `g2pWith ord β` (for an order algorithm `ord` meeting the specification of
  `Cited.sims71_order`) is a degree-2 presentation with evaluation arguments (`G2Pres κ β C`) for
  every `κ ≥ 1` and `C ≥ β`: a valid instance of `quadratic:evaluation-problem` with three
  positions, at most two active factors and a controlled catalogue, on the same group, with the
  transporter of the call.
* `g2pWith_none`: if `g2pWith ord β` returns `none`, then on each argument `V_k` the image of `H`
  has order greater than `p^{β d}`, `d = Σ_i dim V_i` (no argument is bounded in this sense).
* `step_G2_pres_bounded` (the standalone theorem of this wave): for every `κ ≥ 1` and every `β`
  there is a polynomial-time `g2p` such that, for every `C ≥ β`, every root parameter `R` and
  every dispatcher whose presentation step is `g2p`, the field `g2p` of `W3Deep.DeepOK8`
  (equivalently of `DeepOK`, `DeepOK6`, `DeepOK7`) holds, together with the property of
  `g2pWith_none`. It uses the cited `Cited.sims71_order` (no CFSG), already among the axioms of
  `GroupIso.headline`.

## What is not constructed

The paper's Step G2 also presents an argument without a large classical component in two other
cases (`tensor:degree-two-exit`):

* an alternating component (`thm:alternating-dominant-actions`(2)): the catalogue module is
  `R_i = F_p^{s_i} ⊗ F_p^{m_i}` with its `s_i` permuted summands, and `A_i` is an equivariant
  subquotient of `R_i`;
* a classical component `S_i` with `|S_i/Z(S_i)| ≤ T_cl`: the paper takes `R_i = A_i` with its
  one-summand decomposition, using `|G_i| ≤ p^{O(d)}`. Here the constant in `O(d)` grows with the
  threshold constant `C_*` of `T_cl = p^{C_* d}` (`|G_i| ≤ p^{5 dim A_i} |S_i|` and `|S_i|` may be
  close to `T_cl`), whereas the summand-stabilizer constant `β` of
  `quadratic:evaluation-problem` is fixed before `C_*` (`sec:deg2-controlled`; in Lean
  `G2Pres κ β C` with `κ`, `β` chosen before `C`, and `transport:degree-two-evaluation` needs
  `C ≥ C₀(κ, β)`). So this case cannot be presented with `β` independent of `C_*` without
  enlarging the original modules.

Both cases are constructed in wave 11 (`TTI2/Deep/G2/Final.lean`): the small classical case by
listing the modules of the call `2^j` times (`TTI2/Deep/G2/PadPres.lean`), so that the original
dimension is a `C_*`-dependent multiple of `d`, and the alternating case through
`app:matrix-alternating-realization` (`TTI2/Deep/G2/AltStep.lean`).

The presentation built here is that of the bounded case, which needs neither structure theorem:
the test `|G_k| ≤ p^{β d}` is decided exactly by the order algorithm. With `β ≥ c₀` (the
constant of the bounded blocks of `thm:large-component`, `|G_i| ≤ p^{c₀ dim A_i}`) it covers every
call with a bounded argument. On the calls where it returns `none`, every argument has an image of
order greater than `p^{β d}` (`g2pWith_none`); the alternating case of the paper is among them.
-/

namespace GroupIso.W10DeepG2

open Matrix Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2 (TInv ZeroN Initialized IrredArg G2Pres Algs Reach)
open GroupIso.MatrixGroup (GLin Vec matLin)
open GroupIso.MatrixGroup.W3Coords (genL permOf permOf_spec)
open GroupIso.MatrixGroup.LCLinks (IsLift)

section Spec

variable {R : TRoot} {f : CallSt}

theorem dims_ge_three (hf : TInv R f) : 3 ≤ f.1.dims.length := by
  rcases hf.mods with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- `N ≠ 0` forces every argument to be nonzero (`Z = V_0 ⊗ V_1 ⊗ V_2`). -/
theorem d_pos (hf : TInv R f) (hz : ¬ ZeroN f) {k : ℕ} (hk : k < 3) : 0 < f.1.d k := by
  by_contra h0
  have h0 : f.1.d k = 0 := by omega
  apply hz
  have hD : f.1.D = 0 := by
    have e : f.1.D = f.1.d 0 * (f.1.d 1 * (f.1.d 2 * 1)) + 0 := by rw [QTMTInst.D, hf.shape]; rfl
    rw [e]
    interval_cases k <;> simp [h0]
  have : Subsingleton (Fin f.1.D → ZMod (pOf f)) := by
    rw [hD]; infer_instance
  exact Submodule.eq_bot_of_subsingleton

theorem d_le_sum {I : QTMTInst} {k : ℕ} (hk : k < I.dims.length) : I.d k ≤ I.dims.sum := by
  unfold QTMTInst.d
  rw [List.getD_eq_getElem _ _ hk]
  exact List.le_sum_of_mem (List.getElem_mem hk)

/-- The listed generator matrices on an argument are matrices of group elements. -/
theorem genMats_lifts {I : QTMTInst} [Fact I.field.p.Prime]
    (hV : I.ValidOver (decFp I.field.p) 3) {k : ℕ} (hk : k < I.dims.length) :
    ∀ X ∈ genMats I k, ∃ g, IsLift I.field.p (I.d k) X g := by
  intro X hX
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hX
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  have hjg : j < I.gens.length := hV.reps_len ▸ hj
  obtain ⟨σ, hσ⟩ := hV.perms _ (List.getElem_mem hjg)
  obtain ⟨ρ, hρ⟩ := hV.rep
  have e := hρ k hk j hjg σ hσ
  rw [getD_map_lt _ _ _ [] hj, List.getD_eq_getElem _ _ hj] at e
  refine ⟨toGL (ρ k) ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hjg) hσ⟩, ?_⟩
  unfold IsLift matLin
  exact (congrArg Matrix.toLin' e).symm

/-- The order of the group generated by the generator matrices on `V_k`, as computed by the test
of Step G2. -/
theorem ord_eq_card {ord : PermGrp → ℕ} (hord : ∀ G : PermGrp, G.Valid → ord G = Nat.card G.G)
    {I : QTMTInst} [Fact I.field.p.Prime] (hV : I.ValidOver (decFp I.field.p) 3)
    (hdeg : I.field.deg = 1) {k : ℕ} (hk : k < I.dims.length) :
    ord (permOf I.field.p (I.d k) I.budget (genMats I k)) =
      Nat.card (genL I.field.p (I.d k) (genMats I k)) := by
  have hb : I.field.p ^ I.d k ≤ I.budget := by
    have := hV.budget
    rw [hdeg, one_mul] at this
    exact (Nat.pow_le_pow_right (Fact.out : I.field.p.Prime).pos (d_le_sum hk)).trans this
  obtain ⟨hvalid, hcard⟩ := permOf_spec hb (genMats_lifts hV hk)
  rw [hord _ hvalid, hcard]

/-- **A presentation for a bounded argument is a degree-2 presentation with evaluation
arguments** (Step G2, `tensor:G2`; `tensor:degree-two-exit`). -/
theorem presInst_spec {ord : PermGrp → ℕ} (hord : ∀ G : PermGrp, G.Valid → ord G = Nat.card G.G)
    {κ β C : ℕ} (hκ : 1 ≤ κ) (hβC : β ≤ C) (hf : TInv R f) (hz : ¬ ZeroN f) {k : ℕ} (hk : k < 3)
    (hb : bndB ord β f.1 k = true) : G2Pres κ β C f (presInst f.1 k) := by
  have hok := hf.ok.1
  have hsh := hf.shape
  have hs := dims_ge_three hf
  obtain ⟨hp, hF, hV⟩ := hok
  have : Fact f.1.field.p.Prime := ⟨hp⟩
  have hdeg : f.1.field.deg = 1 := by rw [hF]; rfl
  have hbnd : Nat.card (genL f.1.field.p (f.1.d k) (genMats f.1 k)) ≤
      f.1.field.p ^ (β * f.1.dims.sum) := by
    rw [← ord_eq_card hord hV hdeg (by omega)]
    simpa [bndB] using hb
  refine ⟨⟨presBase_valid hf.ok.1 hsh hs hk, ?_, fun ρ hρ =>
    catK_ok hf.ok.1 rfl hs hk (d_pos hf hz hk) hκ hβC hbnd ρ hρ⟩, rfl, rfl, rfl,
    tr_presBase f.2 hf.ok.1 hsh hs hk⟩
  intro c hc
  simp only [presInst, presBase, presShape, List.mem_singleton] at hc
  subst hc
  have h0 : 0 < f.1.dims.length := by omega
  have h1 : 1 < f.1.dims.length := by omega
  have h2 : 2 < f.1.dims.length := by omega
  interval_cases k <;> simp [presInst, sub, h0, h1, h2]

/-- **The presentation part of Step G2 is correct** on every call satisfying the invariant with
`N ≠ 0`, for `κ ≥ 1` and `C ≥ β`. -/
theorem g2pWith_spec {ord : PermGrp → ℕ} (hord : ∀ G : PermGrp, G.Valid → ord G = Nat.card G.G)
    {κ β C : ℕ} (hκ : 1 ≤ κ) (hβC : β ≤ C) (hf : TInv R f) (hz : ¬ ZeroN f)
    {J : EvalQTMTInst} (hJ : g2pWith ord β f = some J) : G2Pres κ β C f J := by
  unfold g2pWith at hJ
  split_ifs at hJ with h0 h1 h2 <;> cases hJ
  · exact presInst_spec hord hκ hβC hf hz (by norm_num) h0
  · exact presInst_spec hord hκ hβC hf hz (by norm_num) h1
  · exact presInst_spec hord hκ hβC hf hz (by norm_num) h2

/-- **When Step G2 finds no presentation, no argument is bounded**: on each argument `V_k` the
image of `H` has order greater than `p^{β d}`, `d = Σ_i dim V_i`. -/
theorem g2pWith_none {ord : PermGrp → ℕ} (hord : ∀ G : PermGrp, G.Valid → ord G = Nat.card G.G)
    {β : ℕ} (hf : TInv R f) (hn : g2pWith ord β f = none) {k : ℕ} (hk : k < 3)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)))
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) :
    f.1.field.p ^ (β * f.1.dims.sum) < Nat.card (Set.range (ρ k)) := by
  have hs := dims_ge_three hf
  obtain ⟨hp, hF, hV⟩ := hf.ok.1
  have : Fact f.1.field.p.Prime := ⟨hp⟩
  have hdeg : f.1.field.deg = 1 := by rw [hF]; rfl
  have hbk : bndB ord β f.1 k = false := by
    unfold g2pWith at hn
    cases h0 : bndB ord β f.1 0 <;> cases h1 : bndB ord β f.1 1 <;>
      cases h2 : bndB ord β f.1 2 <;> simp [h0, h1, h2] at hn
    interval_cases k <;> assumption
  have hlt : f.1.field.p ^ (β * f.1.dims.sum) <
      ord (permOf f.1.field.p (f.1.d k) f.1.budget (genMats f.1 k)) := by
    simpa [bndB] using hbk
  rw [ord_eq_card hord hV hdeg (by omega)] at hlt
  have hlenx : (genMats f.1 k).length = f.1.gens.length := by simp [genMats, hV.reps_len]
  have hφ := hρ k (by omega)
  rw [show (f.1.reps.map fun r => decMat (decFp (pOf f)) (f.1.d k) (f.1.d k) (r.getD k [])) =
      (genMats f.1 k).map (decMat (decFp (pOf f)) (f.1.d k) (f.1.d k)) by
    simp only [genMats, List.map_map]; rfl] at hφ
  exact hlt.trans_eq
    (card_range_eq_genL (m := f.1.m) (gens := f.1.gens) hV.perms hlenx (ρ k) hφ).symm

end Spec

/-- **Step G2, the presentation part, for a bounded argument** (`tensor:G2`, `tensor:degree-two-exit`; the standalone form of the field `g2p` of `W3Deep.DeepOK8`). For every catalogue
constant `κ ≥ 1` and every summand-stabilizer constant `β` there is a polynomial-time algorithm
`g2p` such that:

* for every threshold constant `C ≥ β`, every root parameter `R` and every dispatcher `A` whose
  presentation step is `g2p`, on every call of a run after Step G1 (satisfying the invariant,
  initialized, with `N ≠ 0` and irreducible arguments) a presentation returned by `g2p` is a
  degree-2 presentation with evaluation arguments (`G2Pres κ β C`; this is the field `g2p` of
  `W3Deep.DeepOK8`, `DeepOK7`, `DeepOK6` and `DeepOK`, for the dispatcher with any other steps);
* if `g2p` returns `none` on a call satisfying the invariant, then on each argument the image of
  `H` has order greater than `p^{β d}`, `d = Σ_i dim V_i`.

`g2p` presents the call with the first argument whose image has order at most `p^{β d}` as an
evaluation argument (`g2pWith`, the case of a bounded argument of `tensor:degree-two-exit`); see
the module docstring for the cases of the paper it does not construct. Cited input:
`Cited.sims71_order` (no CFSG). -/
theorem step_G2_pres_bounded (κ β : ℕ) (hκ : 1 ≤ κ) :
    ∃ g2p : CallSt → Option EvalQTMTInst,
      ComputableInPolyTime g2p encCallSt (encOption EvalQTMTInst.enc) ∧
      (∀ C, β ≤ C → ∀ (R : TRoot) (A : Algs), A.g2p = g2p →
        ∀ f J, TInv R f → Reach R A.loc A.fib f → Initialized f → ¬ ZeroN f →
          (∀ k < 3, IrredArg f k) → A.g2p f = some J → G2Pres κ β C f J) ∧
      (∀ (R : TRoot) (f : CallSt), TInv R f → g2p f = none → ∀ k < 3,
        ∀ ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)),
          f.1.RepOK (decFp (pOf f)) ρ →
            f.1.field.p ^ (β * f.1.dims.sum) < Nat.card (Set.range (ρ k))) := by
  obtain ⟨ord, hordP, hord⟩ := GroupIso.Cited.sims71_order
  refine ⟨g2pWith ord β, g2pWith_polyTime hordP β, ?_, ?_⟩
  · intro C hC R A hA f J hf _ _ hz _ hJ
    rw [hA] at hJ
    exact g2pWith_spec hord hκ hC hf hz hJ
  · intro R f hf hn k hk ρ hρ
    exact g2pWith_none hord hf hn hk ρ hρ

end GroupIso.W10DeepG2
