import GroupIso.ThreeTensor.TTI2.Deep.G6.Trans

/-!
# Step G6: the translations of the translated comparison lie in the pairing submodule

Step G6 of Algorithm `tensor:algorithm` (`tensor:G6`): "Solve
`(ρ_s - I) b + J(Z) = c_s + J(Z)` for `b ∈ Z` on the given generators `s` of `H`", and the
conclusion of `tensor:affine-normalization` (`tensor:change-origin-h`) on the given
generators: when the linear system of Step G6 (`W9Deep.sysMat`, `W9Deep.sysRhs`) has a solution,
the translations `c_s^b = c_s + b - ρ_s(b)` of the translated comparison lie in the span of the
listed vectors of `J(Z)` (`W9Deep.jBasis`).

* `tC_mem_span`: for the solution `u` returned by `FpLA.solve` and `b` its first `D`
  coordinates, every listed translation of `tInst I b` lies in the span of `jBasis C I`;
* `tCall_c_mem_span`: hence so do the listed translations of `tCall C f`, when the listed
  translations of `f` are not all zero and the system is solvable.

That the system is solvable on the calls reaching Step G6 is the content of
`tensor:affine-normalization`, the field `solv` of `W3Deep.DeepOK9`; it is
proved as `W11Deep.g6_solvable` (`TTI2/Deep/G6/Solv.lean`), from the cohomology of the cubic
quotient (`W11Deep.g6_cubic`) and the restriction of the translations to the kernel
(`W11Deep.KerTrans`). The cocycle identity extends the membership to every
`h ∈ H` (`W10Deep.tCall_cocycle_mem`, `TTI2/Deep/G6/JInv.lean`).
-/

namespace GroupIso.W9Deep

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.Deg2.Alg2 (affSub parQ QRel decVec_affSub xlen_eq' decMat_tensorMatQ)
open GroupIso.Deg2.Alg2.FpA (md elt vel vecNegP getD_map_range cast_md decFp_singleton)

/-! ### Lists of uniform blocks -/

theorem getD_flatMap_range {α : Type*} (f : ℕ → List α) (d : α) {G D : ℕ}
    (hlen : ∀ s < G, (f s).length = D) {s z : ℕ} (hs : s < G) (hz : z < D) :
    ((List.range G).flatMap f).getD (s * D + z) d = (f s).getD z d := by
  induction G with
  | zero => omega
  | succ G ih =>
    have hlenG : ((List.range G).flatMap f).length = G * D := by
      rw [List.length_flatMap]
      rw [List.map_congr_left (fun s hs => hlen s (by simp at hs; omega))]
      simp [List.sum_replicate, mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs' | rfl
    · rw [List.getD_append _ _ _ _ (by rw [hlenG]; nlinarith)]
      exact ih (fun s hs => hlen s (by omega)) hs'
    · rw [List.getD_append_right _ _ _ _ (by rw [hlenG]; omega), hlenG, Nat.add_sub_cancel_left]

/-! ### The rows of the system -/

section Rows

variable {p : ℕ} [Fact p.Prime]

/-- The coordinate `c` of a listed vector, decoded. -/
noncomputable def ucF (p : ℕ) (u : FVec) (c : ℕ) : ZMod p := decFp p (u.getD c [])

/-- The combination `Σ_t λ_{s,t} J_t` of the listed vectors `J_t` with the coefficients
`λ_{s,t} = u_{D + s nJ + t}` read from the solution `u`, as a vector of `F_p^n`. -/
noncomputable def wF (p D nJ G : ℕ) (u : FVec) (Jb : List FVec) (s n : ℕ) : Fin n → ZMod p :=
  fun z => ∑ j ∈ Finset.range (G * nJ),
    if j / nJ = s then ucF p u (D + j) * decFp p ((Jb.getD (j % nJ) []).getD z []) else 0

theorem wF_mem (D nJ G : ℕ) (u : FVec) (Jb : List FVec) (s n : ℕ) :
    wF p D nJ G u Jb s n ∈ spanVecs (decFp p) n Jb ∨ Jb.length ≠ nJ := by
  by_cases hn : Jb.length = nJ
  · left
    have e : wF p D nJ G u Jb s n = ∑ j ∈ Finset.range (G * nJ),
        if j / nJ = s then ucF p u (D + j) • decVec (decFp p) n (Jb.getD (j % nJ) []) else 0 := by
      funext z
      simp only [wF, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [decVec]
    rw [e]
    refine Submodule.sum_mem _ fun j hj => ?_
    split_ifs with hjs
    · have hnJ0 : 0 < nJ := by
        rcases Nat.eq_zero_or_pos nJ with h0 | h0
        · rw [Finset.mem_range, h0, Nat.mul_zero] at hj; omega
        · exact h0
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Jb.getD (j % nJ) [], ?_, rfl⟩)
      rw [List.getD_eq_getElem _ _ (by rw [hn]; exact Nat.mod_lt _ hnJ0)]
      exact List.getElem_mem _
    · exact Submodule.zero_mem _
  · exact Or.inr hn

/-- **The row `(s, z)` of the system**, decoded: the coordinate `z` of
`(K - 1) b - Σ_t λ_{s,t} J_t` for `K` the listed matrix `Ls`. -/
theorem sysRow_dot (D nJ G : ℕ) (Ls : FMat) (Jb : List FVec) (s z : ℕ) (hz : z < D) (u : FVec) :
    ∑ c : Fin (D + G * nJ), decFp p ((sysRow p D nJ G Ls Jb s z).getD c []) * ucF p u c =
      (∑ i ∈ Finset.range D, decFp p ((Ls.getD z []).getD i []) * ucF p u i) - ucF p u z -
        wF p D nJ G u Jb s D ⟨z, hz⟩ := by
  have hE1 : ∀ i : ℕ, i < D → decFp p ((sysRow p D nJ G Ls Jb s z).getD i []) =
      decFp p ((Ls.getD z []).getD i []) - if z = i then 1 else 0 := by
    intro i hi
    unfold sysRow
    rw [getD_map_range _ _ (by omega)]
    unfold sysEnt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hi), decFp_singleton, cast_md]
    have h1 : (if z == i then 1 else 0) ≤ p := by
      have := (Fact.out : p.Prime).one_lt; split_ifs <;> omega
    rw [Nat.cast_add, Nat.cast_sub h1, ZMod.natCast_self, zero_sub, ← sub_eq_add_neg]
    congr 1
    by_cases hzi : z = i <;> simp [hzi]
  have hE2 : ∀ j : ℕ, j < G * nJ → decFp p ((sysRow p D nJ G Ls Jb s z).getD (D + j) []) =
      if j / nJ = s then -decFp p ((Jb.getD (j % nJ) []).getD z []) else 0 := by
    intro j hj
    unfold sysRow
    rw [getD_map_range _ _ (by omega)]
    unfold sysEnt
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.add_sub_cancel_left]
    by_cases hjs : j / nJ = s
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hjs)),
        ite_eq_left_of_eq_true _ _ (eq_true hjs), decFp_singleton, cast_md,
        Nat.cast_sub (GroupIso.Deg2.Alg2.FpA.md_le p _), ZMod.natCast_self, cast_md, zero_sub]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hjs)),
        ite_eq_right_of_eq_false _ _ (eq_false hjs), decFp_singleton, Nat.cast_zero]
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin D, decFp p ((sysRow p D nJ G Ls Jb s z).getD
      (Fin.castAdd (G * nJ) i : ℕ) []) * ucF p u (Fin.castAdd (G * nJ) i : ℕ) =
      ∑ i ∈ Finset.range D, (decFp p ((Ls.getD z []).getD i []) - if z = i then 1 else 0) *
        ucF p u i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (decFp p ((Ls.getD z []).getD i []) -
      if z = i then 1 else 0) * ucF p u i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castAdd]
    rw [hE1 i i.2]
  have h2 : ∑ j : Fin (G * nJ), decFp p ((sysRow p D nJ G Ls Jb s z).getD
      (Fin.natAdd D j : ℕ) []) * ucF p u (Fin.natAdd D j : ℕ) =
      ∑ j ∈ Finset.range (G * nJ), (if j / nJ = s then
        -decFp p ((Jb.getD (j % nJ) []).getD z []) else 0) * ucF p u (D + j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (if j / nJ = s then
      -decFp p ((Jb.getD (j % nJ) []).getD z []) else 0) * ucF p u (D + j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_natAdd]
    rw [hE2 j j.2]
  have h3 : ∑ i ∈ Finset.range D, (decFp p ((Ls.getD z []).getD i []) - if z = i then 1 else 0) *
      ucF p u i = (∑ i ∈ Finset.range D, decFp p ((Ls.getD z []).getD i []) * ucF p u i) -
        ucF p u z := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_range, hz, ite_true]
  have h4 : ∑ j ∈ Finset.range (G * nJ), (if j / nJ = s then
      -decFp p ((Jb.getD (j % nJ) []).getD z []) else 0) * ucF p u (D + j) =
      -wF p D nJ G u Jb s D ⟨z, hz⟩ := by
    simp only [wF, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [h1, h2, h3, h4]
  ring

end Rows

/-! ### The solution of the system -/

section Solve

variable {p : ℕ} [Fact p.Prime] {I : QTMTInst} (hv : I.ValidOver (decFp p) 3) (hp : I.field.p = p)
  (hP : I.P = [])
include hv hp hP

/-- **The translations of the translated comparison lie in `J(Z)`** (`tensor:G6`, `tensor:change-origin-h`): if the system of Step G6 has the solution `u`, with `b` its first `D` coordinates,
then every listed translation `c_s^b = c_s + b - ρ_s(b)` of `tInst I b` lies in the span of the
listed vectors of `J(Z)`. -/
theorem tC_mem_span {C : ℕ} {u : FVec}
    (hsol : FpLA.solve I.field.p (I.gens.length * I.x.length)
      (I.x.length + I.gens.length * (jBasis C I).length) (sysMat C I) (sysRhs I) = some u)
    {s : ℕ} (hs : s < I.gens.length) :
    decVec (decFp p) I.D ((tInst I (u.take I.x.length)).c.getD s []) ∈
      spanVecs (decFp p) I.D (jBasis C I) := by
  have hD : I.x.length = I.D := xlen_eq' hv
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  obtain ⟨σ, hσ⟩ := hv.perms _ (List.getElem_mem hs)
  have hσH : σ ∈ I.H := mem_genGroup_of_permRep (List.getElem_mem hs) hσ
  have hrel : QRel I p ρ ch (gData I s) ⟨σ, hσH⟩ := gData_rel hv hp hρ hch hs hσ
  have hPI : I.Psp (decFp p) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hP p
  have hc : decVec (decFp p) I.D (I.c.getD s []) = ch ⟨σ, hσH⟩ := by
    have := hch.2.2 s hs σ hσ
    rw [hPI, Submodule.mem_bot, sub_eq_zero] at this
    exact this.symm
  have hL : decMat (decFp p) I.D I.D (lZ I s) = I.L ρ ⟨σ, hσH⟩ := by
    unfold lZ
    rw [hp, hD]
    exact decMat_tensorMatQ hp hrel.1
  have hbh : decVec (decFp p) I.D (u.take I.x.length) = fun c : Fin I.D => ucF p u c := by
    funext c
    have hc' : (c : ℕ) < I.x.length := by have := c.2; omega
    simp [decVec, ucF, List.getD_eq_getElem?_getD, hc']
  have key : ∀ z : Fin I.D, ((I.L ρ ⟨σ, hσH⟩) *ᵥ fun c : Fin I.D => ucF p u c) z - ucF p u z -
      wF p I.x.length (jBasis C I).length I.gens.length u (jBasis C I) s I.D z =
      ch ⟨σ, hσH⟩ z := by
    intro z
    have hz : (z : ℕ) < I.x.length := by have := z.2; omega
    have hb : s * I.x.length + z < I.gens.length * I.x.length := by nlinarith
    have hsol' := hsol
    rw [hp] at hsol'
    have heq := congrFun (FpLA.solve_some hsol').1 ⟨s * I.x.length + z, hb⟩
    simp only [mulVec, dotProduct, decMat, decVec] at heq
    have hblk : ∀ s' < I.gens.length, (sysBlk C I s').length = I.x.length := fun s' _ => by
      simp [sysBlk]
    have hrow : (sysMat C I).getD (s * I.x.length + z) [] =
        sysRow I.field.p I.x.length (jBasis C I).length I.gens.length (lZ I s) (jBasis C I)
          s z := by
      unfold sysMat
      rw [getD_flatMap_range _ _ hblk hs hz]
      unfold sysBlk
      rw [getD_map_range _ _ hz]
    have hrhs : (sysRhs I).getD (s * I.x.length + z) [] =
        [md I.field.p (vel (I.c.getD s []) z)] := by
      unfold sysRhs
      rw [getD_flatMap_range _ _ (D := I.x.length) (fun s' _ => by simp [rhsG]) hs hz]
      unfold rhsG
      rw [getD_map_range _ _ hz]
    rw [hrow, hrhs, hp] at heq
    have hdot := sysRow_dot (p := p) I.x.length (jBasis C I).length I.gens.length (lZ I s)
      (jBasis C I) s z hz u
    have e := hdot.symm.trans heq
    have e1 : ((I.L ρ ⟨σ, hσH⟩) *ᵥ fun c : Fin I.D => ucF p u c) z =
        ∑ i ∈ Finset.range I.x.length, decFp p (((lZ I s).getD z []).getD i []) * ucF p u i := by
      rw [← hL]
      simp only [mulVec, dotProduct, decMat]
      rw [hD]
      exact Fin.sum_univ_eq_sum_range
        (fun i => decFp p (((lZ I s).getD z []).getD i []) * ucF p u i) I.D
    rw [e1, ← hc]
    refine e.trans ?_
    simp only [decFp_singleton, cast_md, decVec]
    rfl
  -- the translation of the translated comparison
  have hjc : s < ((List.range I.gens.length).map fun t =>
      affSub (parQ I) (gData I t) (vecNegP I.field.p I.x.length (u.take I.x.length))
        (vecNegP I.field.p I.x.length (u.take I.x.length))).length := by simpa using hs
  have hval : decVec (decFp p) I.D ((tInst I (u.take I.x.length)).c.getD s []) =
      -wF p I.x.length (jBasis C I).length I.gens.length u (jBasis C I) s I.D := by
    show decVec (decFp p) I.D (((List.range I.gens.length).map fun t =>
      affSub (parQ I) (gData I t) (vecNegP I.field.p I.x.length (u.take I.x.length))
        (vecNegP I.field.p I.x.length (u.take I.x.length))).getD s []) = _
    have hdc := hrel.2.2
    rw [hPI, Submodule.mem_bot, sub_eq_zero] at hdc
    rw [List.getD_eq_getElem _ _ hjc, List.getElem_map, List.getElem_range,
      decVec_affSub hv hp hrel.1, hdc, decVec_negX hv hp, hbh]
    funext z
    have := key z
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, mulVec_neg]
    linear_combination -this
  rw [hval]
  refine Submodule.neg_mem _ ?_
  rcases wF_mem (p := p) I.x.length (jBasis C I).length I.gens.length u (jBasis C I) s I.D
    with h | h
  · exact h
  · exact absurd rfl h

omit hv hp hP in
theorem bVec_eq {C : ℕ} {u : FVec} (hz : zeroC I = false)
    (hsol : FpLA.solve I.field.p (I.gens.length * I.x.length)
      (I.x.length + I.gens.length * (jBasis C I).length) (sysMat C I) (sysRhs I) = some u) :
    bVec C I = u.take I.x.length := by
  simp [bVec, hz, hsol]

/-- **After Step G6 the listed translations lie in `J(Z)`** whenever the listed translations are
not all zero and the system of Step G6 is solvable (`tensor:G6`, `tensor:change-origin-h`). -/
theorem tCall_c_mem_span {C : ℕ} {bk : GroupIso.Deg2.Alg.Book} (hz : zeroC I = false)
    (hsolv : (FpLA.solve I.field.p (I.gens.length * I.x.length)
      (I.x.length + I.gens.length * (jBasis C I).length) (sysMat C I) (sysRhs I)).isSome)
    {s : ℕ} (hs : s < I.gens.length) :
    decVec (decFp p) I.D ((tCall C (I, bk)).1.c.getD s []) ∈
      spanVecs (decFp p) I.D (jBasis C I) := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsolv
  show decVec (decFp p) I.D ((tInst I (bVec C I)).c.getD s []) ∈ _
  rw [bVec_eq hz hu]
  exact tC_mem_span hv hp hP hu hs

end Solve

end GroupIso.W9Deep
