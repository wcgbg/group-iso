import GroupIso.Classical.Alg.Cogen.W5.UnivBlock

/-!
# The odd-characteristic cogenerator: the extended instance

Helpers for `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`), namespace
`GroupIso.Classical.W5Cogen`. The module `I` of `univOut` is the tensor module of the extended
shape `Z' = M ⊕ chainZ t` (`extZ`). `extInst` is the instance with this shape and `P = N = 0`; it
is valid (`extInst_valid`), so the generator matrices of `I` are those of its tensor module
(`decMat_act`). The list data of a component agree with the component (`cAL_toT`, `cBL_toT`,
`compDimL_toT`, `colOffL_eq`, `dimIL_eq`).
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2

/-! ### Components on tuples -/

variable (I : ReprRedInst)

theorem cAL_toT (c : Component) : cAL I.dims (c.map toT) = cA I c := by
  match c with
  | [] => rfl
  | f :: c => rfl

theorem cBL_toT (c : Component) : cBL I.dims (c.map toT) = cB I c := by
  match c with
  | [] => rfl
  | [_] => rfl
  | f :: f' :: c => rfl

theorem compDimL_toT (c : Component) (hc : c.length ≤ 2) :
    compDimL I.dims (c.map toT) = compDim I.d c := by
  rw [compDimL, cAL_toT, cBL_toT, compDim_eq I c hc]

/-! ### The extended shape -/

/-- The extended shape `Z' = M ⊕ chainZ t`. -/
def extZ : TensorShape := I.shape ++ chainZ I.t

theorem shapeT_chainZ (t : ℕ) : shapeT (chainZ t) = chainT t := by
  simp [shapeT, chainZ, chainT, toT, List.map_map, Function.comp_def]

theorem extShape_eq : extShape I.t (shapeT I.shape) = shapeT (extZ I) := by
  rw [extShape, extZ, ← shapeT_chainZ]
  simp [shapeT]

theorem length_extZ : (extZ I).length = I.shape.length + 2 * I.t := by
  simp [extZ, chainZ]

theorem mem_chainZ {t : ℕ} {c : Component} (hc : c ∈ chainZ t) :
    ∃ m < 2 * t, c = [⟨m % t, false, 0⟩, ⟨m % t, true, 0⟩] := by
  simpa [chainZ, eq_comm] using hc

theorem extZ_getElem_shape {j : ℕ} (hj : j < I.shape.length) :
    (extZ I)[j]'(by rw [length_extZ]; omega) = I.shape[j] := by
  simp [extZ, List.getElem_append_left hj]

theorem extZ_getElem_chain {m : ℕ} (hm : m < 2 * I.t) :
    (extZ I)[I.shape.length + m]'(by rw [length_extZ]; omega) =
      [⟨m % I.t, false, 0⟩, ⟨m % I.t, true, 0⟩] := by
  simp [extZ, chainZ]

theorem length_le_two_extZ (hI : I.Valid) {c : Component} (hc : c ∈ extZ I) : c.length ≤ 2 := by
  rcases List.mem_append.1 hc with hc | hc
  · exact length_le_two I hI hc
  · obtain ⟨m, -, rfl⟩ := mem_chainZ hc; simp

theorem factors_extZ (hI : I.Valid) {c : Component} (hc : c ∈ extZ I) : ∀ f ∈ c, f.idx < I.t := by
  rcases List.mem_append.1 hc with hc | hc
  · exact hI.factors c hc
  · obtain ⟨m, hm, rfl⟩ := mem_chainZ hc
    have : 0 < I.t := by omega
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact Nat.mod_lt _ this

theorem colOffL_eq (hI : I.Valid) (j : ℕ) :
    colOffL I.dims (shapeT (extZ I)) j = compOff I.d (extZ I) j := by
  rw [colOffL, Alg.sumNat_eq, compOff, shapeT, ← List.map_take, List.map_map]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  exact compDimL_toT I c (length_le_two_extZ I hI (List.mem_of_mem_take hc))

theorem dimIL_eq (hI : I.Valid) : dimIL I.dims (shapeT I.shape) = shapeDim I.d (extZ I) := by
  rw [dimIL, extShape_eq, colOffL_eq I hI, shapeT, List.length_map, compOff_length]

/-! ### The extended instance -/

theorem spanVecs_nil {K : Type*} [Semiring K] (dec : FElt → K) (n : ℕ) :
    spanVecs dec n [] = ⊥ := by
  simp [spanVecs]

/-- The instance with the extended shape and `P = N = 0`. -/
def extInst : ReprRedInst := { I with shape := extZ I, P := [], N := [] }

theorem extInst_valid (hI : I.Valid) : (extInst I).Valid where
  prime := hI.prime
  gens_wf := hI.gens_wf
  classical := hI.classical
  factors c hc := factors_extZ I hI hc
  degree := by
    change (extZ I).degree ≤ 2
    unfold TensorShape.degree
    have : ∀ l : List ℕ, (∀ a ∈ l, a ≤ 2) → l.foldr max 0 ≤ 2 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.foldr_cons]
        exact max_le (hl a (by simp)) (ih fun b hb => hl b (by simp [hb]))
    refine this _ fun a ha => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    exact length_le_two_extZ I hI hc
  vecs_wf v hv := by simp [extInst] at hv
  P_le_N := le_refl _
  inv := by
    intro _
    have h0 : (extInst I).Nsp = ⊥ := by
      rw [ReprRedInst.Nsp, show (extInst I).N = [] from rfl, spanVecs_nil,
        Submodule.bot_toAddSubgroup]
    have h0' : (extInst I).Psp = ⊥ := by
      rw [ReprRedInst.Psp, show (extInst I).P = [] from rfl, spanVecs_nil,
        Submodule.bot_toAddSubgroup]
    refine ⟨?_, ?_⟩
    · rw [h0]; intro g x hx; rw [AddSubgroup.mem_bot.1 hx, map_zero]; exact zero_mem _
    · rw [h0']; intro g x hx; rw [AddSubgroup.mem_bot.1 hx, map_zero]; exact zero_mem _
  budget := hI.budget

theorem extInst_D : (extInst I).D = shapeDim I.d (extZ I) := rfl

theorem genMatsL_ext (hI : I.Valid) [Fact I.p.Prime] {j : ℕ} (hj : j < I.gens.length) :
    decMat (decFp I.p) (shapeDim I.d (extZ I)) (shapeDim I.d (extZ I))
      ((Alg.genMatsL I.p (shapeDim I.d (extZ I)) I.dims I.gens (shapeT (extZ I))).getD j []) =
      shapeMat I.p I.d (fun i => decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i []))
        (extZ I) :=
  have : Fact (extInst I).p.Prime := ‹_›
  Alg.decMat_genMatsL (extInst I) (extInst_valid I hI) hj

/-! ### The representation on `I` -/

/-- The action of `D` on the tensor module of the extended shape. -/
noncomputable def rhoExt [Fact I.p.Prime] : I.grp →* Matrix (Fin (shapeDim I.d (extZ I)))
    (Fin (shapeDim I.d (extZ I))) (ZMod I.p) :=
  tensorRep (p := I.p) (d := I.d) (fun i => (Units.coeHom _).comp (I.natGL i)) (extZ I)

theorem rhoExt_apply [Fact I.p.Prime] (g : I.grp) :
    rhoExt I g = shapeMat I.p I.d (fun i => ((I.natGL i g : GL _ _) :
      Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))) (extZ I) := rfl

theorem rhoExt_gen [Fact I.p.Prime] {g : I.grp} {j : ℕ}
    (hg : ∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) : Matrix _ _ (ZMod I.p)) =
      decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) :
    rhoExt I g = shapeMat I.p I.d (fun i => decMat (decFp I.p) (I.d i) (I.d i)
      ((I.gens.getD j []).getD i [])) (extZ I) := by
  rw [rhoExt_apply]
  congr 1
  funext i
  by_cases hi : i < I.t
  · rw [natGL_apply' I hi]; exact hg ⟨i, hi⟩
  · have h0 : I.d i = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hi)
    ext a
    exact absurd a.2 (by omega)

/-- The action on a space `F_p^N`, `N = dim I`, reindexed. -/
noncomputable def rhoN [Fact I.p.Prime] (N : ℕ) (hN : N = shapeDim I.d (extZ I)) :
    I.grp →* GL (Fin N) (ZMod I.p) := by
  subst hN; exact (rhoExt I).toHomUnits

theorem rhoN_val [Fact I.p.Prime] (g : I.grp) :
    ((rhoN I _ rfl g : GL _ _) : Matrix _ _ (ZMod I.p)) = rhoExt I g := rfl

end GroupIso.Classical.W5Cogen
