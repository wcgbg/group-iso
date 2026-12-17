import GroupIso.Deg2.Cl2.MergeValid

/-!
# The merge of the classical solver: correctness

`mgAlg_correct`: for a valid classical instance and correct merge data, the merged instance
`W3Cl.mgAlg` is valid (`mgAlg_valid`), its argument spaces belong to distinct factors
(`mgAlg_nodup`), and every complete answer for it is a complete answer for the input
(`mgAlg_spec`). This is the correctness part of `Cl2.merge_rewrite` (`sec:deg2-classical`, `app:classical-transporter`).
-/

namespace GroupIso.Deg2.W3Cl

open GroupIso.GroupIsoSec.CohomAlg2 GroupIso.Deg2.Cl2 Matrix

section Correct

variable {I : ClassicalQTMTInst} {md : MergeData}

local notation "pp" => I.qtmt.field.p
local notation "nn" => I.qtmt.dims.length

theorem coordMap_bij_transport {F : ClassicalFactor} {P n n' : ℕ} (e : n' = n) (E : FMat) :
    Function.Bijective (F.coordMap (P := P) (d := n) E) →
      Function.Bijective (F.coordMap (P := P) (d := n') E) := by
  subst e
  exact id

theorem coordMap_rel_transport {F : ClassicalFactor} {P n n' : ℕ} (e : n' = n) (E : FMat)
    {R : Matrix (Fin n) (Fin n) (ZMod P)} {R' : Matrix (Fin n') (Fin n') (ZMod P)}
    (hR : HEq R' R) (X : Matrix (Fin F.n) (Fin F.n) F.K)
    (h : ∀ v : Fin n → ZMod P, F.coordMap E (R *ᵥ v) = X *ᵥ F.coordMap E v) :
    ∀ v : Fin n' → ZMod P, F.coordMap E (R' *ᵥ v) = X *ᵥ F.coordMap E v := by
  subst e
  rw [eq_of_heq hR]
  exact h

theorem keep_factorOf_getD (hI : I.Valid) {a : ℕ} (ha : a ∈ keepOf md nn) :
    I.factorOf.getD a (0, false) = I.factorOf[a]'(by
      rw [hI.factorOf_len]; exact ((mem_keepOf md).1 ha).1) :=
  List.getD_eq_getElem _ _ _

/-- The labels of the kept spaces are distinct. -/
theorem mgAlg_factorOf_nodup (hI : I.Valid) :
    (keepL md nn I.factorOf (0, false)).Nodup := by
  refine (keepOf_nodup md nn).map_on fun x hx y hy hxy => ?_
  rw [keep_factorOf_getD hI hx, keep_factorOf_getD hI hy] at hxy
  exact (List.Nodup.getElem_inj_iff hI.factorOf_nodup).1 hxy

/-- **Distinct argument spaces of the merged instance belong to distinct factors.** A remaining
pair of spaces with the same factor would be the natural module and the dual of that factor (the
labels are distinct), hence a dual pair, which the merge data list and the merge removes. -/
theorem mgAlg_nodup (hI : I.Valid) (hmd : MergeOK I md) :
    ((keepL md nn I.factorOf (0, false)).map Prod.fst).Nodup := by
  rw [keepL, List.map_map]
  refine (keepOf_nodup md nn).map_on fun x hx y hy hxy => ?_
  by_contra hne
  have hx' := (mem_keepOf md).1 hx
  have hy' := (mem_keepOf md).1 hy
  have hfo : I.factorOf.getD x (0, false) ≠ I.factorOf.getD y (0, false) := by
    rw [keep_factorOf_getD hI hx, keep_factorOf_getD hI hy]
    exact fun h => hne ((List.Nodup.getElem_inj_iff hI.factorOf_nodup).1 h)
  simp only [Function.comp_apply] at hxy
  have hdual : ∀ a b, a ∈ keepOf md nn → b ∈ keepOf md nn →
      (I.factorOf.getD a (0, false)).1 = (I.factorOf.getD b (0, false)).1 →
      (I.factorOf.getD a (0, false)).2 = true → (I.factorOf.getD b (0, false)).2 = false →
      False := by
    intro a b ha hb hab h1 h2
    have hpair : DualPair I a b := ⟨((mem_keepOf md).1 ha).1, ((mem_keepOf md).1 hb).1,
      Prod.ext hab h1, h2⟩
    obtain ⟨T, hT⟩ := (hmd.1 a b).1 hpair
    have : remB md a = true := remB_iff.2 ⟨_, hT, rfl⟩
    rw [((mem_keepOf md).1 ha).2] at this
    exact Bool.noConfusion this
  cases h1 : (I.factorOf.getD x (0, false)).2 <;> cases h2 : (I.factorOf.getD y (0, false)).2
  · exact hfo (Prod.ext hxy (h1.trans h2.symm))
  · exact hdual y x hy hx hxy.symm h2 h1
  · exact hdual x y hx hy hxy h1 h2
  · exact hfo (Prod.ext hxy (h1.trans h2.symm))

variable [hpf : Fact (I.qtmt.field.p).Prime]

/-- **The merged classical instance is valid.** -/
theorem mgAlg_valid (hI : I.Valid) (hmd : MergeOK I md) : (mgAlg (I, md)).Valid := by
  have hv := hI.qtmt.2.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨π, hsurj, hker, hgens, hact⟩ := hI.cover
  refine
    { qtmt := ⟨hI.qtmt.1, hI.qtmt.2.1, validOver_new hv hmd hI.qtmt.2.1⟩
      cp := hI.cp
      stable := hI.stable
      gens_len := hI.gens_len
      factorOf_len := ?_
      factorOf_nodup := mgAlg_factorOf_nodup hI
      cover := ⟨π, hsurj, hker, hgens, fun ρ' hρ' => ?_⟩
      budget := hI.budget }
  · change (keepL md nn I.factorOf (0, false)).length = (keepL md nn I.qtmt.dims 0).length
    rw [length_keepL, length_keepL]
  · rw [rep_new hv hρ hρ']
    intro i hi
    change i < (keepL md nn I.qtmt.dims 0).length at hi
    rw [length_keepL] at hi
    have hk := (keepOf_getElem_mem md hi).1
    obtain ⟨j, hj, hbij, hrel⟩ := hact ρ hρ _ hk
    have hfo : ((mgAlg (I, md)).factorOf.getD i (0, false)) =
        I.factorOf.getD (keepOf md nn)[i] (0, false) := keepL_getD md _ _ _ hi
    have hco : (mgAlg (I, md)).coords.getD i (0, []) =
        I.coords.getD (keepOf md nn)[i] (0, []) := keepL_getD md _ _ _ hi
    refine ⟨j, by rw [hfo]; exact hj, ?_, fun x v => ?_⟩
    · change Function.Bijective ((I.cp.factors[j]).coordMap
        ((mgAlg (I, md)).coords.getD i (0, [])).2)
      rw [hco]
      exact coordMap_bij_transport (dimNew I md hi) _ hbij
    · change (I.cp.factors[j]).coordMap ((mgAlg (I, md)).coords.getD i (0, [])).2
          ((newRep I md ρ i (π x)) *ᵥ v) =
        ((if ((mgAlg (I, md)).factorOf.getD i (0, false)).2 then
          Matrix.transpose ((x j).1⁻¹).1 else (x j).1.1).map
            (· ^ (pp ^ ((mgAlg (I, md)).coords.getD i (0, [])).1))) *ᵥ
          (I.cp.factors[j]).coordMap ((mgAlg (I, md)).coords.getD i (0, [])).2 v
      rw [hco, hfo]
      exact coordMap_rel_transport (dimNew I md hi) _ (newRep_heq I md ρ hi (π x)) _
        (hrel x) v

/-- **Complete answers for the merged instance are complete answers for the input.** -/
theorem mgAlg_spec (hI : I.Valid) (hmd : MergeOK I md) (out : TransOut)
    (hout : (mgAlg (I, md)).qtmt.SpecFp out) : I.qtmt.SpecFp out := by
  have hv := hI.qtmt.2.2
  intro ρ hρ ch hch
  have := hout (newRep I md ρ) (newRep_repOK I md hv hρ) (chNew hv hmd ch)
    (cocycle_new hv hmd hρ hch)
  rw [trans_new hv hmd hρ ch] at this
  exact this

end Correct

/-- **The merge is correct** (`sec:deg2-classical`, `app:classical-transporter`). -/
theorem mgAlg_correct (I : ClassicalQTMTInst) (md : MergeData) (hI : I.Valid)
    (hmd : MergeOK I md) :
    (mgAlg (I, md)).Valid ∧ ((mgAlg (I, md)).factorOf.map Prod.fst).Nodup ∧
      ∀ out, (mgAlg (I, md)).qtmt.SpecFp out → I.qtmt.SpecFp out := by
  have : Fact I.qtmt.field.p.Prime := ⟨hI.qtmt.1⟩
  exact ⟨mgAlg_valid hI hmd, mgAlg_nodup hI hmd, mgAlg_spec hI hmd⟩

end GroupIso.Deg2.W3Cl
