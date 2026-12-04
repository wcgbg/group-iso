import GroupIso.Deg2.W5Cl.Steps
import GroupIso.Deg2.W4Cl.Correct
import GroupIso.Deg2.Cl.Access
import GroupIso.Deg2.Alg2.FpArithPolyTime
import GroupIso.Deg2.W5Cl.FixedPolyTime
import GroupIso.Deg2.W5Cl.ModelRead

/-!
# The ambient matrix step of the classical solver from its parts

`cl_ambient_of_steps` proves the statement of `Deg2.W3Cl.cl_ambient` (Steps C3–C4, Subsubsection
`family:projected-equation-construction`) from the parts of
`W5Cl/Steps.lean`:

* for `p = 2`, `cl_ambient_two`;
* for odd `p`: the points `X, Y` of `E` are carried to the target model by the explicit isomorphism
  of `family:representation-reduction` (`toModel`, `family:representation-reduction`, `family:projected-equation-construction`); the
  transporter in `E` is the transporter modulo the correlated scalar subspace `C` in the model,
  since the odd models have zero denominators besides `C` (`family:odd-target-models`); the scalar shifts
  realized by `D` are listed by `odd_shifts` (`family:projected-equation-construction`); each branch `g·x = y + c` is
  solved by `odd_fixed` (`family:projected-equation-construction`), and the answer is the list of all branch cosets
  ("the complete ambient solution cosets for all scalar-shift tuples", `family:projected-equation-construction`), in
  the ambient group `gInv`, in which `D` has index at most the budget (`gInv_index`).
-/

namespace GroupIso.W5Cl

open Matrix Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.Deg2
  GroupIso.Deg2.Cl GroupIso.Deg2.W3Cl

/-! ### The target model in odd characteristic -/

section Model

theorem vget_add {P N : ℕ} (u v : Fin N → ZMod P) (k : ℕ) : vget (u + v) k = vget u k + vget v k := by
  unfold vget
  split_ifs <;> simp

/-- The flattened coordinates of a model are additive when all summand fields have
characteristic `P`. -/
theorem unflat_add (M : ModelPres) {P N : ℕ} [NeZero P] (hP : ∀ j, (M.S j).field.p = P)
    (u v : Fin N → ZMod P) : M.unflat (u + v) = M.unflat u + M.unflat v := by
  funext j
  refine Prod.ext ?_ ?_ <;>
  · ext x y
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Matrix.add_apply]
    simp only [ModelPres.unflat, SumPres.unflat]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [vget_add, cast_val_add (hP j), map_add, add_mul]

theorem unflat_neg (M : ModelPres) {P N : ℕ} [NeZero P] (hP : ∀ j, (M.S j).field.p = P)
    (u : Fin N → ZMod P) : M.unflat (-u) = -M.unflat u := by
  have h := unflat_add M hP (-u) u
  rw [neg_add_cancel] at h
  have h0 : M.unflat (0 : Fin N → ZMod P) = 0 := by
    have := unflat_add M hP (0 : Fin N → ZMod P) 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_left h.symm

variable (M : ModelPres) [∀ j, Fact (M.S j).field.p.Prime]
  [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

theorem den_eq_relSub (hk : ∀ j, (M.S j).kind = 0) (P : ℕ) : M.den P = M.relSub P := by
  have h : AddSubgroup.pi Set.univ (fun j => (M.S j).den) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [AddSubgroup.mem_bot]
    funext j
    have hj := hv j (Set.mem_univ _)
    simp only [SumPres.den, hk j] at hj
    exact (AddSubgroup.mem_bot).1 hj
  rw [ModelPres.den, h, bot_sup_eq]

theorem snd_eq_zero_of_num (hk : ∀ j, (M.S j).kind = 0) {v : M.Amb} (hv : v ∈ M.num) (j) :
    (v j).2 = 0 := by
  have hj := hv j (Set.mem_univ _)
  simp only [SumPres.num, hk j] at hj
  exact (AddSubgroup.mem_bot).1 (AddSubgroup.mem_prod.1 hj).2

theorem snd_eq_zero_of_sigma {G : Type*} [Group G] {ρ : Representation ℤ G M.Amb} {v : M.Amb}
    (hv : v ∈ M.sigma ρ) (j) : (v j).2 = 0 :=
  (AddSubgroup.mem_bot).1 (AddSubgroup.mem_prod.1 (hv.1 j (Set.mem_univ _))).2

end Model

/-! ### The branches -/

section Branches

variable {R : ReprRedInst} {o : ReprRedOut}
  {ρ₁ : ∀ j, R.grp →* GL (Fin (o.model.S j).a) (o.model.S j).L}
  {ρ₂ : ∀ j, R.grp →* GL (Fin (o.model.S j).b) (o.model.S j).L}

/-- The union of the branches: the cosets of all listed shifts. -/
theorem branches_union (fx : FVec → AmbOut) (x : o.model.Amb) (z : FVec → o.model.Amb)
    (L : List FVec) (hfx : ∀ c ∈ L, ∃ cs : List (R.Amb × List R.Amb),
      List.Forall₂ (fun o c => TupRep R o.1 c.1 ∧ List.Forall₂ (TupRep R) o.2 c.2) (fx c) cs ∧
      (∀ c ∈ cs, c.1 ∈ gInv R ∧ ∀ g ∈ c.2, g ∈ gInv R) ∧
      ∀ g : R.grp, o.model.rep ρ₁ ρ₂ g x = z c ↔
        ∃ c ∈ cs, c.1⁻¹ * (g : R.Amb) ∈ Subgroup.closure {h | h ∈ c.2}) :
    ∃ cs : List (R.Amb × List R.Amb),
      List.Forall₂ (fun o c => TupRep R o.1 c.1 ∧ List.Forall₂ (TupRep R) o.2 c.2)
        (L.flatMap fx) cs ∧
      (∀ c ∈ cs, c.1 ∈ gInv R ∧ ∀ g ∈ c.2, g ∈ gInv R) ∧
      ∀ g : R.grp, (∃ c ∈ L, o.model.rep ρ₁ ρ₂ g x = z c) ↔
        ∃ c ∈ cs, c.1⁻¹ * (g : R.Amb) ∈ Subgroup.closure {h | h ∈ c.2} := by
  induction L with
  | nil => exact ⟨[], List.Forall₂.nil, by simp, by simp⟩
  | cons c L ih =>
    obtain ⟨cs₁, h₁, m₁, e₁⟩ := hfx c List.mem_cons_self
    obtain ⟨cs₂, h₂, m₂, e₂⟩ := ih fun c hc => hfx c (List.mem_cons_of_mem _ hc)
    refine ⟨cs₁ ++ cs₂, ?_, ?_, fun g => ?_⟩
    · rw [List.flatMap_cons]
      exact List.rel_append h₁ h₂
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact m₁ c hc
      · exact m₂ c hc
    · rw [List.exists_mem_cons_iff, e₁ g, e₂ g]
      simp only [List.mem_append, or_and_right, exists_or]

end Branches

/-! ### The ambient step -/

/-- The ambient step in odd characteristic, from the shift list `sh` and the branch solver `fx`. -/
noncomputable def oddAm (sh : QTMTInst × ReprRedOut × FVec × FVec → List FVec)
    (fx : QTMTInst × ReprRedOut × FVec × FVec → AmbOut)
    (z : ClassicalQTMTInst × ReprRedOut × FVec × FVec) : AmbOut :=
  (sh (z.1.qtmt, z.2.1, modelVec z.1.qtmt.field.p z.2.1 z.2.2.1,
      modelVec z.1.qtmt.field.p z.2.1 z.2.2.2)).flatMap fun c =>
    fx (z.1.qtmt, z.2.1, modelVec z.1.qtmt.field.p z.2.1 z.2.2.1,
      Deg2.Alg2.FpA.vecAddP z.1.qtmt.field.p (mdimL z.2.1)
        (modelVec z.1.qtmt.field.p z.2.1 z.2.2.2) c)

theorem oddAm_polyTime {sh : QTMTInst × ReprRedOut × FVec × FVec → List FVec}
    {fx : QTMTInst × ReprRedOut × FVec × FVec → AmbOut}
    (hsh : ComputableInPolyTime sh encStepIn (encList QTMTInst.encFVec))
    (hfx : ComputableInPolyTime fx encStepIn encAmbOut) :
    ComputableInPolyTime (oddAm sh fx) encProjIn encAmbOut := by
  have hq : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => z.1.qtmt)
      encProjIn QTMTInst.enc := by
    have h1 : ComputableInPolyTime ClassicalQTMTInst.equivTuple ClassicalQTMTInst.enc
        (encPair QTMTInst.enc (encPair CentralProductPres.enc (encPair
          (encList (encPair encUnary encBool)) (encList (encPair encUnary QTMTInst.encFMat))))) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact (ComputableInPolyTime.fst _ _).comp (h1.comp (ComputableInPolyTime.fst _ _))
  have ho : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => z.2.1)
      encProjIn ReprRedOut.enc := by polytime
  have hX : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => z.2.2.1)
      encProjIn QTMTInst.encFVec := by polytime
  have hY : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => z.2.2.2)
      encProjIn QTMTInst.encFVec := by polytime
  have hp := q_p' hq
  have hm : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec =>
      mdimL z.2.1) encProjIn encUnary := mdimL_polyTime.comp ho
  have hmv : ∀ {V : ClassicalQTMTInst × ReprRedOut × FVec × FVec → FVec},
      ComputableInPolyTime V encProjIn QTMTInst.encFVec →
      ComputableInPolyTime (fun z => modelVec z.1.qtmt.field.p z.2.1 (V z)) encProjIn
        QTMTInst.encFVec := fun hV =>
    GroupIsoSec.CohomAlg3.matVecR_polyTime' hp hm (o_dimE' ho) (o_toModel.comp ho) hV
  have hx := hmv hX
  have hy := hmv hY
  have hlist : ComputableInPolyTime (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec =>
      sh (z.1.qtmt, z.2.1, modelVec z.1.qtmt.field.p z.2.1 z.2.2.1,
        modelVec z.1.qtmt.field.p z.2.1 z.2.2.2)) encProjIn (encList QTMTInst.encFVec) :=
    hsh.comp (hq.prod (ho.prod (hx.prod hy)))
  refine ComputableInPolyTime.flatMapWithInput hlist ?_
  have hz : ComputableInPolyTime
      (fun q : (ClassicalQTMTInst × ReprRedOut × FVec × FVec) × FVec => q.1)
      (encPair encProjIn QTMTInst.encFVec) encProjIn := ComputableInPolyTime.fst _ _
  have hc : ComputableInPolyTime
      (fun q : (ClassicalQTMTInst × ReprRedOut × FVec × FVec) × FVec => q.2)
      (encPair encProjIn QTMTInst.encFVec) QTMTInst.encFVec := ComputableInPolyTime.snd _ _
  exact hfx.comp ((hq.comp hz).prod ((ho.comp hz).prod ((hx.comp hz).prod
    (Deg2.Alg2.FpA.vecAddP_polyTime' (hp.comp hz) (hm.comp hz) (hy.comp hz) hc))))

/-- **The ambient matrix step from its parts** (`family:projected-equation-construction`): the statement of
`Deg2.W3Cl.cl_ambient`, from `cl_ambient_two`, `odd_shifts`, `odd_fixed` and `gInv_index`. -/
theorem cl_ambient_of_steps : ∃ am : ClassicalQTMTInst × ReprRedOut × FVec × FVec → AmbOut,
    ComputableInPolyTime am encProjIn encAmbOut ∧
      ∀ (I : ClassicalQTMTInst) (o : ReprRedOut) (X Y : FVec), I.Valid →
        (I.factorOf.map Prod.fst).Nodup → ∀ hG : Good I.qtmt,
        (haveI : Fact (toRR I.qtmt).p.Prime := ⟨hG.rr.prime⟩; (toRR I.qtmt).Spec o) →
        decVec (decFp I.qtmt.field.p) o.modE.dim X ∈ (toRR I.qtmt).numOf o.modE →
        decVec (decFp I.qtmt.field.p) o.modE.dim Y ∈ (toRR I.qtmt).numOf o.modE →
        ProjAmbSpec I.qtmt o X Y (am (I, o, X, Y)) := by
  obtain ⟨am2, ham2, sam2⟩ := cl_ambient_two
  obtain ⟨sh, hsh, ssh⟩ := odd_shifts
  obtain ⟨fx, hfx, sfx⟩ := odd_fixed
  have hc : ComputableInPolyTime
      (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => z.1.qtmt.field.p == 2)
      encProjIn encBool := by
    have h1 : ComputableInPolyTime ClassicalQTMTInst.equivTuple ClassicalQTMTInst.enc
        (encPair QTMTInst.enc (encPair CentralProductPres.enc (encPair
          (encList (encPair encUnary encBool)) (encList (encPair encUnary QTMTInst.encFMat))))) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hq : ComputableInPolyTime
        (fun z : ClassicalQTMTInst × ReprRedOut × FVec × FVec => z.1.qtmt) encProjIn
        QTMTInst.enc := (ComputableInPolyTime.fst _ _).comp (h1.comp (ComputableInPolyTime.fst _ _))
    have hp := q_p' hq
    polytime
  refine ⟨fun z => if z.1.qtmt.field.p == 2 then am2 z else oddAm sh fx z,
    ComputableInPolyTime.ite hc ham2 (oddAm_polyTime hsh hfx), ?_⟩
  intro I o X Y hI hd hG hSpec hX hY
  by_cases hp2 : I.qtmt.field.p = 2
  · simp only [hp2, beq_self_eq_true, ↓reduceIte]
    exact sam2 I o X Y hI hd hG hp2 hSpec hX hY
  have hb : (I.qtmt.field.p == 2) = false := by simpa using hp2
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  -- the odd case
  set J := I.qtmt with hJ
  have : Fact (toRR J).p.Prime := ⟨hG.rr.prime⟩
  have : Fact J.field.p.Prime := ⟨hG.rr.prime⟩
  intro ρE hρE
  obtain ⟨ρI, ρE₀, -, hPE, -, -, hInvN, -, -, -, -, -, -, -, ⟨-, hMod⟩, -⟩ := id hSpec
  have hE : ρE₀ = ρE := W4Cl.presRep_unique hPE hρE
  subst hE
  obtain ⟨hfield, hMod⟩ := hMod
  have hfp : ∀ j, (o.model.S j).field.p = J.field.p := fun j =>
    (hfield _ (List.getElem_mem _)).2
  have : ∀ j, Fact (o.model.S j).field.p.Prime := fun j =>
    ⟨(hfield _ (List.getElem_mem _)).1.prime⟩
  have : ∀ j, Fact (Irreducible (o.model.S j).field.toPoly) := fun j =>
    ⟨(hfield _ (List.getElem_mem _)).1.irreducible⟩
  obtain ⟨ρ₁, ρ₂, hB₁, hB₂, -, hodd, -, hiso, -⟩ := hMod
  obtain ⟨hkind, hrel⟩ := hodd hp2
  have hacts : ModelActs (toRR J) o ρ₁ ρ₂ := fun j => ⟨hB₁ j, hB₂ j⟩
  -- the points in the model
  set p := J.field.p
  set x := modelVec p o X with hx
  set y := modelVec p o Y with hy
  have hmd : mdimL o = o.model.dim := mdimL_eq o
  set f : (Fin o.modE.dim → ZMod (toRR J).p) → o.model.Amb := fun v =>
    o.model.unflat ((toRR J).matMap o.model.dim o.modE.dim o.toModel v) with hf
  have hfx' : ∀ V : FVec, o.model.unflat (decVec (decFp p) o.model.dim (modelVec p o V)) =
      f (decVec (decFp p) o.modE.dim V) := by
    intro V
    simp only [modelVec, hmd, f]
    rw [GroupIsoSec.CohomAlg3.decVec_matVecR]
    rfl
  have hxf := hfx' X
  have hyf := hfx' Y
  -- second copies
  have hnum : ∀ V, decVec (decFp p) o.modE.dim V ∈ (toRR J).numOf o.modE →
      ∀ j, (o.model.unflat (decVec (decFp p) o.model.dim (modelVec p o V)) j).2 = 0 := by
    intro V hV j
    rw [hfx' V]
    exact snd_eq_zero_of_num o.model hkind (hiso.2.1 _ hV) j
  -- the shifts and the branches
  obtain ⟨hshC, hshR⟩ := ssh J o x y hG hp2 hSpec
  have hz : ∀ c ∈ sh (J, o, x, y),
      o.model.unflat (decVec (decFp p) o.model.dim (Deg2.Alg2.FpA.vecAddP p (mdimL o) y c)) =
        o.model.unflat (decVec (decFp p) o.model.dim y) +
          o.model.unflat (decVec (decFp p) o.model.dim c) := by
    intro c _
    rw [hmd, Deg2.Alg2.FpA.decVec_vecAddP, unflat_add o.model hfp]
  obtain ⟨cs, hF, hM, he⟩ := branches_union (ρ₁ := ρ₁) (ρ₂ := ρ₂)
    (fun c => fx (J, o, x, Deg2.Alg2.FpA.vecAddP p (mdimL o) y c))
    (o.model.unflat (decVec (decFp p) o.model.dim x))
    (fun c => o.model.unflat (decVec (decFp p) o.model.dim (Deg2.Alg2.FpA.vecAddP p (mdimL o) y c)))
    (sh (J, o, x, y)) (fun c hc => sfx J o x _ hG hp2 hSpec (hnum X hX) (by
      intro j
      rw [hz c hc, Pi.add_apply, Prod.snd_add, hnum Y hY j,
        snd_eq_zero_of_sigma o.model (hrel (hshC c hc)) j, add_zero]) ρ₁ ρ₂ hacts)
  have hidx : 0 < ((toRR J).grp.subgroupOf (gInv (toRR J))).index :=
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine ⟨gInv (toRR J), grp_le_gInv _, hidx, gInv_index I hI hd hG hp2, cs, hF, hM, fun g => ?_⟩
  have key : ∀ (hg : g ∈ (toRR J).grp),
      ((ρE₀ ⟨g, hg⟩ : GL (Fin o.modE.dim) (ZMod J.field.p)) : Matrix _ _ _).mulVec
          (decVec (decFp J.field.p) o.modE.dim X) - decVec (decFp J.field.p) o.modE.dim Y ∈
        (toRR J).denOf o.modE ↔
      ∃ c ∈ sh (J, o, x, y), o.model.rep ρ₁ ρ₂ ⟨g, hg⟩
          (o.model.unflat (decVec (decFp p) o.model.dim x)) =
        o.model.unflat (decVec (decFp p) o.model.dim (Deg2.Alg2.FpA.vecAddP p (mdimL o) y c)) := by
    intro hg
    have h1 := isoVia_iff hiso hInvN ⟨g, hg⟩ hX hY
    rw [den_eq_relSub o.model hkind] at h1
    refine h1.trans ⟨fun h => ?_, fun ⟨c, hc, h⟩ => ?_⟩
    · rw [← hxf, ← hyf] at h
      obtain ⟨c, hc, hc'⟩ := hshR ρ₁ ρ₂ hacts ⟨g, hg⟩ h
      exact ⟨c, hc, hc'.trans (hz c hc).symm⟩
    · rw [← hxf, ← hyf, h, hz c hc, add_sub_cancel_left]
      exact hshC c hc
  constructor
  · rintro ⟨hg, hm⟩
    exact ⟨hg, (he ⟨g, hg⟩).1 ((key hg).1 hm)⟩
  · rintro ⟨hg, hm⟩
    exact ⟨hg, (key hg).2 ((he ⟨g, hg⟩).2 hm)⟩

end GroupIso.W5Cl
