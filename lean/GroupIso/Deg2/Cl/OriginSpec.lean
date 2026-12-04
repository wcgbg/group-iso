import GroupIso.Deg2.Cl.OriginPolyTime
import GroupIso.Deg2.Cl.ResAffine

/-!
# Step C2: correctness of the change of origin

The `j`-th block of the system of `originAlg` reads
`(L^E_{g_j} - 1) Σ_k β_k A_k + Σ_l γ_{j,l} B_l = πι(c_j)` (`blk_colA`, `blk_colB`, `blk_rhsO`).
A solution exists because `H^1(D, E) = 0` and the cocycle `h ↦ πι(c_h)` of `H` factors through
`κ : H → D` (`Good`, the vanishing on the kernel of `κ`); every solution gives a change of
origin (`originOK_of_solution`).
-/

namespace GroupIso.Deg2.Cl

open Matrix GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3 GroupIso.Classical
  GroupIso.Classical.Alg

section Blocks

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem decVec_flatMap_blk (g c : ℕ) (f : ℕ → FVec) (hf : ∀ j, (f j).length = c) (j : Fin g) :
    GroupIso.Classical.Alg.blk (c := c) j (decVec (decFp p) (g * c) ((List.range g).flatMap f)) =
      decVec (decFp p) c (f j) := by
  funext a
  simp only [GroupIso.Classical.Alg.blk, decVec]
  have h := getD_flatMap_uniform f c ([] : FElt) (List.range g)
    (fun y _ => hf y) j (by simp) a a.2
  simp only [List.getElem_range] at h
  rw [show ((finProdFinEquiv (j, a) : Fin (g * c)) : ℕ) = (j : ℕ) * c + a by
    simp [finProdFinEquiv]; ring, h]

theorem blk_colA (dE g : ℕ) (act : List FMat) (A : List FVec) (k : ℕ) (j : Fin g) :
    GroupIso.Classical.Alg.blk (c := dE) j (decVec (decFp p) (g * dE) (colA p dE g act A k)) =
      decMat (decFp p) dE dE (act.getD j []) *ᵥ decVec (decFp p) dE (A.getD k []) -
        decVec (decFp p) dE (A.getD k []) := by
  rw [colA, decVec_flatMap_blk g dE _ (fun j => by simp [colABlk])]
  funext r
  simp only [colABlk, decVec, Pi.sub_apply]
  rw [getD_map_range _ _ r.2, decFp_singleton, cast_md, Nat.cast_add,
    Nat.cast_sub (md_le p _), ZMod.natCast_self, zero_sub, cast_md, ← sub_eq_add_neg]
  have := congrFun (decVec_matVecP (p := p) dE (act.getD j []) (A.getD k [])) r
  simp only [decVec] at this
  rw [decFp_eq_vel] at this
  rw [this]
  rfl

theorem blk_colB (dE g nB : ℕ) (B : List FVec) (c : ℕ) (j : Fin g) :
    GroupIso.Classical.Alg.blk (c := dE) j (decVec (decFp p) (g * dE) (colB p dE g nB B c)) =
      if (j : ℕ) = c / nB then decVec (decFp p) dE (B.getD (c % nB) []) else 0 := by
  rw [colB, decVec_flatMap_blk g dE _ (fun j => by simp [colBBlk])]
  funext r
  simp only [colBBlk, decVec]
  rw [getD_map_range _ _ r.2]
  by_cases h : (j : ℕ) = c / nB
  · simp only [h, beq_self_eq_true, ↓reduceIte, decFp_singleton, cast_md]
    rfl
  · simp only [h, ↓reduceIte, Pi.zero_apply]
    rw [ite_eq_right (by simpa using h)]
    simp [decFp]

theorem blk_rhsO (dE dI D g : ℕ) (pi iota : FMat) (cs : List FVec) (j : Fin g) :
    GroupIso.Classical.Alg.blk (c := dE) j (decVec (decFp p) (g * dE) (rhsO p dE dI D g pi iota cs)) =
      decMat (decFp p) dE dI pi *ᵥ (decMat (decFp p) dI D iota *ᵥ
        decVec (decFp p) D (cs.getD j [])) := by
  rw [rhsO, decVec_flatMap_blk g dE _ (fun j => by simp [rhsBlk, matVecR]), rhsBlk,
    decVec_matVecR, decVec_matVecR]

/-- The `j`-th block of a combination of columns. -/
theorem blk_colMat {g dE : ℕ} (S : List FVec) (x : Fin S.length → ZMod p) (j : Fin g) :
    GroupIso.Classical.Alg.blk (c := dE) j (colMat (g * dE) S *ᵥ x) =
      ∑ c, x c • GroupIso.Classical.Alg.blk (c := dE) j (decVec (decFp p) (g * dE) (S.getD c [])) := by
  funext a
  simp only [GroupIso.Classical.Alg.blk, mulVec, dotProduct, colMat, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- Equality of vectors of `F^{g c}` block by block. -/
theorem eq_of_blk {K : Type*} [AddCommMonoid K] {g c : ℕ} {v w : Fin (g * c) → K}
    (h : ∀ j, GroupIso.Classical.Alg.blk (c := c) j v = GroupIso.Classical.Alg.blk j w) : v = w := by
  rw [eq_sum_inBlk v, eq_sum_inBlk w]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]

end Blocks

section Spec

variable (J : QTMTInst) (o : ReprRedOut) [Fact J.field.p.Prime]

omit [Fact J.field.p.Prime] in
theorem length_colsA : (colsA J o).length = o.modE.A.length := by simp [colsA]

omit [Fact J.field.p.Prime] in
theorem length_colsB : (colsB J o).length = J.gens.length * o.modE.B.length := by simp [colsB]

/-- The `β`-part of a combination of the columns. -/
theorem blk_colsA (xA : Fin (colsA J o).length → ZMod J.field.p) (j : Fin J.gens.length) :
    GroupIso.Classical.Alg.blk (c := o.modE.dim) j
        (colMat (J.gens.length * o.modE.dim) (colsA J o) *ᵥ xA) =
      decMat (decFp J.field.p) o.modE.dim o.modE.dim (o.modE.act.getD j []) *ᵥ
          (colMat o.modE.dim o.modE.A *ᵥ fun k => xA (Fin.cast (length_colsA J o).symm k)) -
        colMat o.modE.dim o.modE.A *ᵥ fun k => xA (Fin.cast (length_colsA J o).symm k) := by
  rw [blk_colMat]
  have e : ∀ c : ℕ, c < o.modE.A.length → GroupIso.Classical.Alg.blk (c := o.modE.dim) j
      (decVec (decFp J.field.p) (J.gens.length * o.modE.dim) ((colsA J o).getD c [])) =
      decMat (decFp J.field.p) o.modE.dim o.modE.dim (o.modE.act.getD j []) *ᵥ
          decVec (decFp J.field.p) o.modE.dim (o.modE.A.getD c []) -
        decVec (decFp J.field.p) o.modE.dim (o.modE.A.getD c []) := by
    intro c hc
    unfold colsA
    rw [getD_map_range _ _ hc, blk_colA]
  rw [Finset.sum_congr rfl fun c _ => by
    rw [e c (lt_of_lt_of_eq c.2 (length_colsA J o))]]
  have hcol : ∀ v : Fin o.modE.A.length → ZMod J.field.p, colMat o.modE.dim o.modE.A *ᵥ v =
      ∑ k, v k • decVec (decFp J.field.p) o.modE.dim (o.modE.A.getD k []) := by
    intro v; funext r
    simp only [mulVec, dotProduct, colMat, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcol, Matrix.mulVec_sum, ← Finset.sum_sub_distrib]
  rw [← Fintype.sum_equiv (finCongr (length_colsA J o)) _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mulVec_smul, ← smul_sub]
  rfl

/-- The `γ`-part of a combination of the columns lies in the denominator of `E`. -/
theorem blk_colsB_mem (xB : Fin (colsB J o).length → ZMod J.field.p) (j : Fin J.gens.length) :
    GroupIso.Classical.Alg.blk (c := o.modE.dim) j
        (colMat (J.gens.length * o.modE.dim) (colsB J o) *ᵥ xB) ∈
      (spanVecs (decFp J.field.p) o.modE.dim o.modE.B) := by
  rw [blk_colMat]
  refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
  have hc : (c : ℕ) < J.gens.length * o.modE.B.length := lt_of_lt_of_eq c.2 (length_colsB J o)
  have e : (colsB J o).getD c [] = colB J.field.p o.modE.dim J.gens.length o.modE.B.length
      o.modE.B c := by unfold colsB; rw [getD_map_range _ _ hc]
  rw [e, blk_colB]
  split_ifs
  · by_cases hl : (c : ℕ) % o.modE.B.length < o.modE.B.length
    · exact Submodule.subset_span ⟨_, List.getElem_mem hl, by rw [List.getD_eq_getElem _ _ hl]⟩
    · rw [List.getD_eq_default _ _ (by omega)]
      have : decVec (decFp J.field.p) o.modE.dim ([] : FVec) = 0 := by
        funext r; simp [decVec, decFp]
      rw [this]; exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

/-- **Every solution of the system gives a change of origin.** -/
theorem originOK_of_solve (hxl : J.x.length = J.D) {x : FVec}
    (hs : FpLA.solve J.field.p (J.gens.length * o.modE.dim) ((colsA J o).length + (colsB J o).length)
      (repMat (J.gens.length * o.modE.dim) ((colsA J o).length + (colsB J o).length)
        (colsA J o ++ colsB J o))
      (rhsO J.field.p o.modE.dim o.modI.dim J.x.length J.gens.length o.pi o.iota J.c) = some x) :
    OriginOK J o (originAlg (J, o)) := by
  have hx := (FpLA.solve_some hs).1
  rw [mulVec_repMat] at hx
  set xA : Fin (colsA J o).length → ZMod J.field.p := fun c =>
    decVec (decFp J.field.p) ((colsA J o).length + (colsB J o).length) x (Fin.castAdd _ c)
  have hsol : solO J o = x := by unfold solO; rw [hs]; rfl
  have hb : decVec (decFp J.field.p) o.modE.dim (originAlg (J, o)) =
      colMat o.modE.dim o.modE.A *ᵥ fun k => xA (Fin.cast (length_colsA J o).symm k) := by
    rw [originAlg, decVec_lincomb]
    simp only [hsol]
    congr 1
    funext k
    simp only [decVec, xA]
    rw [getD_map_range _ _ k.2]
    rfl
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hb]
    show _ ∈ (spanVecs (decFp J.field.p) o.modE.dim o.modE.A).toAddSubgroup
    rw [Submodule.mem_toAddSubgroup, spanVecs_eq_range]
    exact ⟨_, rfl⟩
  · have hblk := congrArg (GroupIso.Classical.Alg.blk (c := o.modE.dim) (⟨j, hj⟩ : Fin J.gens.length)) hx
    rw [GroupIso.Classical.Alg.blk_add, blk_colsA, blk_rhsO, hxl] at hblk
    have hmem := blk_colsB_mem J o (fun c =>
      decVec (decFp J.field.p) ((colsA J o).length + (colsB J o).length) x (Fin.natAdd _ c)) ⟨j, hj⟩
    show _ ∈ (spanVecs (decFp J.field.p) o.modE.dim o.modE.B).toAddSubgroup
    rw [Submodule.mem_toAddSubgroup, hb]
    convert hmem using 1
    have hblk' : decMat (decFp J.field.p) o.modE.dim o.modI.dim o.pi *ᵥ
        (decMat (decFp J.field.p) o.modI.dim J.D o.iota *ᵥ
          decVec (decFp J.field.p) J.D (J.c.getD j [])) =
        (decMat (decFp J.field.p) o.modE.dim o.modE.dim (o.modE.act.getD j []) *ᵥ
          (colMat o.modE.dim o.modE.A *ᵥ fun k => xA (Fin.cast (length_colsA J o).symm k)) -
          colMat o.modE.dim o.modE.A *ᵥ fun k => xA (Fin.cast (length_colsA J o).symm k)) +
        GroupIso.Classical.Alg.blk (c := o.modE.dim) (⟨j, hj⟩ : Fin J.gens.length)
          (colMat (J.gens.length * o.modE.dim) (colsB J o) *ᵥ fun c =>
            decVec (decFp J.field.p) ((colsA J o).length + (colsB J o).length) x
              (Fin.natAdd _ c)) := hblk.symm
    show decMat (decFp J.field.p) o.modE.dim o.modI.dim o.pi *ᵥ
        (decMat (decFp J.field.p) o.modI.dim J.D o.iota *ᵥ
          decVec (decFp J.field.p) J.D (J.c.getD j [])) - _ = _
    rw [hblk']
    abel

end Spec

end GroupIso.Deg2.Cl
