import GroupIso.ThreeTensor.TTI2.Deep.G6.Exit
import GroupIso.ThreeTensor.TTI2.Deep.G6.Joint

/-!
# Step G6: the system is solvable on the calls reaching Step G6

The solvability part of `tensor:affine-normalization` (proof of `tensor:affine-normalization`)
for the system of Step G6 (`tensor:G6`), from the exit shape of Step G2, the restriction
of the translations to the kernel, and the cohomology of the cubic quotient
(`TTI2/Deep/G6/Exit.lean`).

* `mem_of_fix` (`tensor:change-origin-h`): for a cocycle `e` and an invariant subspace `J`, if `e`
  vanishes modulo `J` on a subset `D̂` closed under conjugation and `(Z/J)^{D̂} = 0`, then
  `e` vanishes modulo `J` everywhere: `ρ_d e_h - e_h = ρ_h e_{h⁻¹ d h} - e_d`.
* `solve_isSome_of` (`tensor:change-origin-h`, "the linear system used in Step G6 has a
  solution"): if some `b ∈ Z` satisfies `(ρ_s - 1) b - c_s ∈ J(Z)` on the listed generators,
  then `FpLA.solve` finds a solution of the system of Step G6 (`W9Deep.sysMat`, `W9Deep.sysRhs`).
* `g6_solvable`: on a call satisfying the invariant, initialized, with irreducible arguments
  without permuted decomposition, in the exit shape of Step G2 (`W11Deep.G2Exit`), to which Step
  G5 does not apply, and whose kernel translations lie in `J(Z)` (`W11Deep.KerTrans`), the system
  of Step G6 is solvable (`W10Deep.G6Solvable`), for `C ≥ W9Deep.lcC1`. Proved from the sub-step
  `W11Deep.g6_cubic` (`H¹(D, Z/J(Z)) = 0` and `(Z/J(Z))^D = 0`).

Not a numbered environment.
-/

namespace GroupIso.W11Deep

open Matrix
open GroupIso.MatrixGroup (liftGroup)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.Deg2.Alg2 (QRel xlen_eq' decMat_tensorMatQ)
open GroupIso.Deg2.Alg2.FpA (md vel decFp_singleton cast_md)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (jBasis sysMat sysRhs sysRow sysBlk rhsG lZ gData gData_rel zeroC ucF wF
  sysRow_dot getD_flatMap_range lcC1 dG)
open GroupIso.W10Deep (GJ rhoJ jSpan G6Solvable)

/-! ### The cocycle vanishes modulo `J` once it vanishes on a normal subset -/

/-- **A cocycle vanishing modulo an invariant subspace on a conjugation-closed subset with no
fixed points modulo the subspace vanishes everywhere** (`tensor:change-origin-h`: for `d ∈ D` and
`h ∈ G`, `ρ_Q(d) c_Q^b(h) = c_Q^b(d h) = c_Q^b(h (h⁻¹ d h)) = c_Q^b(h)`, so
`c_Q^b(h) ∈ Q^D = 0`). -/
theorem mem_of_fix {G : Type*} [Group G] {K : Type*} [CommRing K] {n : Type*} [Fintype n]
    (L : G → Matrix n n K) (J : Submodule K (n → K)) (hJ : ∀ g v, v ∈ J → L g *ᵥ v ∈ J)
    (e : G → n → K) (he : ∀ g h, e (g * h) = e g + L g *ᵥ e h) (P : G → Prop)
    (hP : ∀ d h, P d → P (h⁻¹ * d * h)) (heD : ∀ d, P d → e d ∈ J)
    (hfix : ∀ v, (∀ d, P d → L d *ᵥ v - v ∈ J) → v ∈ J) (h : G) : e h ∈ J := by
  refine hfix _ fun d hd => ?_
  have e1 := he d h
  have e2 := he h (h⁻¹ * d * h)
  rw [show h * (h⁻¹ * d * h) = d * h by group] at e2
  have : L d *ᵥ e h - e h = L h *ᵥ e (h⁻¹ * d * h) - e d := by
    rw [← sub_eq_zero]
    have := e1.symm.trans e2
    linear_combination this
  rw [this]
  exact J.sub_mem (hJ _ _ (heD _ (hP d h hd))) (heD d hd)

/-! ### The system of Step G6 has a solution -/

/-- Summing the coefficients of the block `s` of uniform blocks of length `n`. -/
theorem sum_range_block {R : Type*} [AddCommMonoid R] (n s : ℕ) (F : ℕ → R) :
    ∀ G : ℕ, ∑ j ∈ Finset.range (G * n), (if j / n = s then F (j % n) else 0) =
      if s < G then ∑ t ∈ Finset.range n, F t else 0
  | 0 => by simp
  | G + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_block n s F G]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    have hrw : ∀ t ∈ Finset.range n, (if (G * n + t) / n = s then F ((G * n + t) % n) else 0) =
        if G = s then F t else 0 := by
      intro t ht
      have ht' : t < n := Finset.mem_range.1 ht
      have h1 : (G * n + t) / n = G := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt ht', Nat.zero_add]
      have h2 : (G * n + t) % n = t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht']
      rw [h1, h2]
    rw [Finset.sum_congr rfl hrw]
    by_cases hsG : s < G
    · have : G ≠ s := by omega
      simp [hsG, this, show s < G + 1 by omega]
    · by_cases hGs : G = s
      · subst hGs; simp
      · have : ¬ s < G + 1 := by omega
        simp [hsG, hGs, this]

section Solve

variable {p : ℕ} [Fact p.Prime] {I : QTMTInst} (hv : I.ValidOver (decFp p) 3) (hp : I.field.p = p)
include hv hp

/-- **The system of Step G6 has a solution once the cohomological problem has one** (`tensor:change-origin-h`): if `b ∈ Z` satisfies `(ρ_s - 1) b - c_s ∈ J(Z)` for every listed generator `s`
(with `ρ_s` the listed matrix `W9Deep.lZ I s` of `s` on `Z`), then `FpLA.solve` returns a
solution of the system `W9Deep.sysMat`, `W9Deep.sysRhs` of Step G6. -/
theorem solve_isSome_of {C : ℕ} {b : Fin I.D → ZMod p}
    (hb : ∀ s < I.gens.length, decMat (decFp p) I.D I.D (lZ I s) *ᵥ b - b -
      decVec (decFp p) I.D (I.c.getD s []) ∈ spanVecs (decFp p) I.D (jBasis C I)) :
    (FpLA.solve I.field.p (I.gens.length * I.x.length)
      (I.x.length + I.gens.length * (jBasis C I).length) (sysMat C I) (sysRhs I)).isSome := by
  have hD : I.x.length = I.D := xlen_eq' hv
  set D := I.x.length with hDdef
  set nJ := (jBasis C I).length with hnJ
  set G := I.gens.length with hG
  set Jb := jBasis C I with hJb
  -- the coefficients in `J(Z)`
  have hspan : spanVecs (decFp p) I.D Jb =
      Submodule.span (ZMod p) (Set.range fun t : Fin nJ => decVec (decFp p) I.D (Jb.getD t [])) := by
    unfold spanVecs
    congr 1
    ext w
    constructor
    · rintro ⟨v, hv', rfl⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hv'
      exact ⟨⟨t, ht⟩, by simp only [List.getD_eq_getElem _ _ ht]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Jb.getD t [], by rw [List.getD_eq_getElem _ _ t.2]; exact List.getElem_mem _, rfl⟩
  have hlam : ∀ s, ∃ lam : Fin nJ → ZMod p, s < G →
      ∑ t, lam t • decVec (decFp p) I.D (Jb.getD t []) =
        decMat (decFp p) I.D I.D (lZ I s) *ᵥ b - b - decVec (decFp p) I.D (I.c.getD s []) := by
    intro s
    by_cases hs : s < G
    · have := hb s hs
      rw [hspan, Submodule.mem_span_range_iff_exists_fun] at this
      obtain ⟨lam, hl⟩ := this
      exact ⟨lam, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose lam hlam using hlam
  let lam' : ℕ → ℕ → ZMod p := fun s t => if h : t < nJ then lam s ⟨t, h⟩ else 0
  let b' : ℕ → ZMod p := fun c => if h : c < I.D then b ⟨c, h⟩ else 0
  let xv : ℕ → ZMod p := fun c => if c < D then b' c else lam' ((c - D) / nJ) ((c - D) % nJ)
  let u : FVec := (List.range (D + G * nJ)).map fun c => [(xv c).val]
  have hu : ∀ c < D + G * nJ, ucF p u c = xv c := by
    intro c hc
    simp only [ucF, u]
    rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]
    simp [decFp]
  rw [Option.isSome_iff_ne_none]
  intro hnone
  rw [hp] at hnone
  refine (FpLA.solve_eq_none_iff (p := p) _ _ _ _).1 hnone ⟨fun c => ucF p u c, ?_⟩
  funext r
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · have h1 := r.2
      have h2 : G * D = 0 := by rw [h0, Nat.mul_zero]
      omega
    · exact h0
  set s := (r : ℕ) / D with hs
  set z := (r : ℕ) % D with hz
  have hzD : z < D := Nat.mod_lt _ hDpos
  have hsG : s < G := by
    rw [hs]; exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq r.2 (Nat.mul_comm _ _))
  have hr : (r : ℕ) = s * D + z := by rw [hs, hz]; exact (Nat.div_add_mod' _ _).symm
  have hblk : ∀ s' < G, (sysBlk C I s').length = D := fun s' _ => by simp [sysBlk, D]
  have hrow : (sysMat C I).getD r [] =
      sysRow I.field.p D nJ G (lZ I s) Jb s z := by
    rw [hr]
    unfold sysMat
    rw [getD_flatMap_range _ _ hblk hsG hzD]
    unfold sysBlk
    rw [GroupIso.Deg2.Alg2.FpA.getD_map_range _ _ hzD]
  have hrhs : (sysRhs I).getD r [] = [md I.field.p (vel (I.c.getD s []) z)] := by
    rw [hr]
    unfold sysRhs
    rw [getD_flatMap_range _ _ (D := D) (fun s' _ => by simp [rhsG, D]) hsG hzD]
    unfold rhsG
    rw [GroupIso.Deg2.Alg2.FpA.getD_map_range _ _ hzD]
  simp only [mulVec, dotProduct, decMat, decVec]
  rw [hrow, hrhs, hp]
  rw [sysRow_dot (p := p) D nJ G (lZ I s) Jb s z hzD u]
  have hzI : z < I.D := hD ▸ hzD
  -- the three terms
  have t1 : ∑ i ∈ Finset.range D, decFp p (((lZ I s).getD z []).getD i []) * ucF p u i =
      (decMat (decFp p) I.D I.D (lZ I s) *ᵥ b) ⟨z, hzI⟩ := by
    simp only [mulVec, dotProduct, decMat]
    rw [← Fin.sum_univ_eq_sum_range (fun i => decFp p (((lZ I s).getD z []).getD i []) *
      ucF p u i) D]
    rw [hD]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu i (by have := i.2; omega)]
    simp [xv, b', show (i : ℕ) < D by rw [hD]; exact i.2]
  have t2 : ucF p u z = b ⟨z, hzI⟩ := by
    rw [hu z (by omega)]
    simp [xv, b', hzD, hzI]
  have t3 : wF p D nJ G u Jb s D ⟨z, hzD⟩ =
      (decMat (decFp p) I.D I.D (lZ I s) *ᵥ b - b - decVec (decFp p) I.D (I.c.getD s []))
        ⟨z, hzI⟩ := by
    rw [← hlam s hsG]
    simp only [wF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, decVec]
    have hF : ∀ j ∈ Finset.range (G * nJ), (if j / nJ = s then
        ucF p u (D + j) * decFp p ((Jb.getD (j % nJ) []).getD z []) else 0) =
        if j / nJ = s then lam' s (j % nJ) * decFp p ((Jb.getD (j % nJ) []).getD z []) else 0 := by
      intro j hj
      split_ifs with hjs
      · rw [hu (D + j) (by have := Finset.mem_range.1 hj; omega)]
        simp only [xv, show ¬ D + j < D by omega, ite_false, Nat.add_sub_cancel_left, hjs]
      · rfl
    rw [Finset.sum_congr rfl hF, sum_range_block nJ s
      (fun t => lam' s t * decFp p ((Jb.getD t []).getD z [])) G, ite_eq_left hsG,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [lam', t.2]
  rw [t1, t2, t3]
  simp only [decFp_singleton, cast_md, Pi.sub_apply]
  simp only [decVec]
  ring_nf
  rfl

end Solve

/-! ### The solvability on the calls -/

/-- **The system of Step G6 is solvable on the calls reaching Step G6** (`tensor:affine-
normalization`, `tensor:affine-normalization`, proof of `tensor:affine-normalization`). On a call satisfying the invariant,
initialized, with irreducible arguments without permuted decomposition, all three with a large
classical component (`G2Exit`), to which Step G5 does not apply (`¬ W7Deep.G5Paper`), and whose
translations of the kernel of the action on the three arguments lie in `J(Z)` (`KerTrans`), for
`C ≥ W9Deep.lcC1`: every listed translation is zero or the system of Step G6 has a solution.

Proof (`tensor:change-origin-h`): by `H¹(D, Z/J(Z)) = 0` (`g6_cubic`), applied to the translation
cocycle `ĉ`, which lies in `J(Z)` on the kernel (`KerTrans`), there is `b ∈ Z` with
`ĉ_h + b - ρ_h(b) ∈ J(Z)` on the preimage `D̂` of `D`. The cocycle `e_h = ĉ_h + b - ρ_h(b)`
vanishes modulo the `H`-invariant `J(Z)` (`W10Deep.jSpan_inv`) on the normal subgroup `D̂`
(`W10Deep.dG_normal`), so by `(Z/J(Z))^D = 0` (`g6_cubic`) it vanishes modulo `J(Z)` on all of
`H` (`mem_of_fix`). On the listed generators this is `(ρ_s - 1) b - c_s ∈ J(Z)`, so the system
has a solution (`solve_isSome_of`). -/
theorem g6_solvable {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
    (hini : Initialized f) (hirr : ∀ k < 3, IrredArg f k) (hprim : ∀ k < 3, PrimArg f k)
    (hex : G2Exit C f) (hnp : ∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k)
    (hker : KerTrans C f) : G6Solvable C f := by
  have hpr : Fact f.1.field.p.Prime := ⟨hf.ok.1.1⟩
  by_cases hz : zeroC f.1 = true
  · exact Or.inl hz
  refine Or.inr ?_
  have hv := hf.ok.1.2.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  have hPI : f.1.Psp (decFp f.1.field.p) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hf.P_nil _
  have hmul : ∀ g h, ch (g * h) = ch g + f.1.L ρ g *ᵥ ch h := by
    intro g h
    have := hch.2.1 g h
    rwa [hPI, Submodule.mem_bot, sub_eq_zero] at this
  -- `H¹(D, Z/J(Z)) = 0`
  obtain ⟨hh1, hfix⟩ := g6_cubic hf hC hini hirr hprim hex hnp ρ hρ
  obtain ⟨b, hb⟩ := hh1 ch
    (fun g h _ _ => by rw [hmul, sub_self]; exact Submodule.zero_mem _)
    (fun h hk => hker ρ hρ ch hch h hk)
  -- the translated cocycle vanishes modulo `J(Z)` on all of `H`
  have hJ : ∀ g v, v ∈ jSpan C f → f.1.L ρ g *ᵥ v ∈ jSpan C f := fun g v hv' => by
    have := GroupIso.W10Deep.jSpan_inv hf hC hρ hirr g ⟨v, hv', rfl⟩
    rwa [Matrix.toLin'_apply] at this
  have hconj : ∀ d h, InD C f ρ d → InD C f ρ (h⁻¹ * d * h) := by
    intro d h hd
    have hg : (rhoJ ρ h)⁻¹ ∈ GJ f.1 :=
      (GJ f.1).inv_mem (GroupIso.W10Deep.rhoJ_mem hρ hv.reps_len hv.perms
        (GroupIso.W10Deep.dims3 hf) h)
    have := GroupIso.W10Deep.dG_normal hf hC _ hg _ hd
    rw [inv_inv] at this
    show rhoJ ρ (h⁻¹ * d * h) ∈ _
    rw [map_mul, map_mul, map_inv]
    exact this
  have hall : ∀ h, ch h + b - f.1.L ρ h *ᵥ b ∈ jSpan C f := by
    refine mem_of_fix (f.1.L ρ) (jSpan C f) hJ (fun h => ch h + b - f.1.L ρ h *ᵥ b) ?_
      (InD C f ρ) hconj ?_ hfix
    · intro g h
      rw [hmul, GroupIso.Deg2.Alg.L_mul f.1 ρ rfl, ← mulVec_mulVec, mulVec_sub, mulVec_add]
      abel
    · intro d hd
      have := hb d hd
      have e : ch d + b - f.1.L ρ d *ᵥ b = ch d - (f.1.L ρ d *ᵥ b - b) := by abel
      rw [e]; exact this
  -- the listed generators
  refine solve_isSome_of hv rfl (b := b) fun s hs => ?_
  obtain ⟨σ, hσ⟩ := hv.perms _ (List.getElem_mem hs)
  have hσH : σ ∈ f.1.H := mem_genGroup_of_permRep (List.getElem_mem hs) hσ
  have hrel : QRel f.1 f.1.field.p ρ ch (gData f.1 s) ⟨σ, hσH⟩ := gData_rel hv rfl hρ hch hs hσ
  have hc : decVec (decFp f.1.field.p) f.1.D (f.1.c.getD s []) = ch ⟨σ, hσH⟩ := by
    have := hch.2.2 s hs σ hσ
    rw [hPI, Submodule.mem_bot, sub_eq_zero] at this
    exact this.symm
  have hL : decMat (decFp f.1.field.p) f.1.D f.1.D (lZ f.1 s) = f.1.L ρ ⟨σ, hσH⟩ := by
    unfold lZ
    rw [xlen_eq' hv]
    exact decMat_tensorMatQ rfl hrel.1
  rw [hL, hc]
  have e : f.1.L ρ ⟨σ, hσH⟩ *ᵥ b - b - ch ⟨σ, hσH⟩ =
      -(ch ⟨σ, hσH⟩ + b - f.1.L ρ ⟨σ, hσH⟩ *ᵥ b) := by abel
  rw [e]
  exact (jSpan C f).neg_mem (hall _)

end GroupIso.W11Deep
