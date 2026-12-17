import GroupIso.Deg2.Cl2.MergeMat

/-!
# The merge of the classical solver: the action of the merged instance

For the proof of `Cl2.merge_rewrite` (`sec:deg2-classical`, `app:classical-transporter`). `newL`: the action
`L'_h` of the merged instance, with the representations `newRep ρ`, is the action `L^B_h` with the
conjugated factor matrices `B a = A₁ a ρ_a(h) A₁ a⁻¹`, up to the identification of the equal
dimensions `D' = D`. Factor by factor (`fac_kept`, `fac_rem`): at a kept space `a`, the new factor
`V_{pos a}^{(δ)}` carries `ρ_a(h)`, and `B a = ρ_a(h)`; at a removed space `k` with partner `i`, the
new factor `V_{pos i}^{(¬δ)}` carries `ρ_i(h)`, and `B k = T ρ_k(h) T^{-1} = ρ_i(h)^{-t}`
(`rel_all`), whose inverse transpose is `ρ_i(h)`.
-/

namespace GroupIso.Deg2.W3Cl

open GroupIso.GroupIsoSec.CohomAlg2 GroupIso.Deg2.Cl2 Matrix

section Act

variable {I : ClassicalQTMTInst} {md : MergeData}

local notation "pp" => I.qtmt.field.p
local notation "nn" => I.qtmt.dims.length
local notation "dd" => I.qtmt.d

theorem relabF_kept {f : Factor} (hr : remB md f.idx = false) :
    relabF md f = ⟨posOf md f.idx, f.dual, f.twist⟩ := by
  simp [relabF, relabT, hr]

theorem relabF_rem {f : Factor} (hr : remB md f.idx = true) :
    relabF md f = ⟨posOf md (entOf md f.idx).2.1, !f.dual, f.twist⟩ := by
  simp [relabF, relabT, hr]

theorem decMat_heq_left {K : Type*} (dec : FElt → K) {m m' n : ℕ} (h : m = m') (A : FMat) :
    HEq (decMat dec m n A) (decMat dec m' n A) := by
  subst h
  rfl

theorem isUnit_rep {J : QTMTInst} {K : Type*} [CommRing K] {d : ℕ}
    (ρ : J.H →* Matrix (Fin d) (Fin d) K) (h : J.H) : IsUnit (ρ h).det := by
  refine Matrix.isUnit_det_of_right_inverse (B := ρ h⁻¹) ?_
  rw [← map_mul, mul_inv_cancel, map_one]

theorem invT_invT {K : Type*} [CommRing K] {n : ℕ} {Y : Matrix (Fin n) (Fin n) K}
    (hY : IsUnit Y.det) : ((Y⁻¹)ᵀ⁻¹)ᵀ = Y := by
  rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
    Matrix.nonsing_inv_nonsing_inv _ hY]

variable [hpf : Fact (I.qtmt.field.p).Prime]

/-- A kept space `a`: the new factor `V_{pos a}^{(δ)}` carries `ρ_a(h) = B a`. -/
theorem fac_kept {ρ : Cl.Reps I.qtmt} (h : I.qtmt.H) {a : ℕ} (ha : a < nn)
    (hr : remB md a = false) (δ : Bool) (r : ℕ) :
    (mgAlg (I, md)).qtmt.d (posOf md a) = dd a ∧
      HEq (factorMat pp (mgAlg (I, md)).qtmt.d (fun a' => newRep I md ρ a' h)
          ⟨posOf md a, δ, r⟩)
        (factorMat pp dd (BB (I := I) (md := md) ρ h) ⟨a, δ, r⟩) := by
  have hpos := posOf_lt md ha hr
  have hg := getElem_posOf md ha hr
  have hdim : (mgAlg (I, md)).qtmt.d (posOf md a) = dd a :=
    (dimNew I md hpos).trans (congrArg _ hg)
  refine ⟨hdim, ?_⟩
  rw [factorMat_eq_facOf, factorMat_eq_facOf, facOf_zmod]
  erw [facOf_zmod]
  have hB : BB (I := I) (md := md) ρ h a = ρ a h := by
    rw [BB, A1]
    simp only [ha, ↓reduceIte]
    rw [A0_kept ha hr]
    simp
  rw [hB]
  exact ite_invT_heq hdim ((newRep_heq I md ρ hpos h).trans (heq_of_idx (fun b => ρ b h) hg)) δ

/-- A removed space `k = e.1` with partner `i = e.2.1`: the new factor `V_{pos i}^{(¬δ)}` carries
`ρ_i(h)`, and the factor `V_k^{(δ)}` carries `B k = ρ_i(h)^{-t}`. -/
theorem fac_rem (hmd : MergeOK I md) {ρ : Cl.Reps I.qtmt} (hρ : I.qtmt.RepOK (decFp pp) ρ)
    (hlen : I.qtmt.reps.length = I.qtmt.gens.length) (h : I.qtmt.H) {e : ℕ × ℕ × FMat}
    (he : e ∈ md) (δ : Bool) (r : ℕ) :
    (mgAlg (I, md)).qtmt.d (posOf md e.2.1) = dd e.1 ∧
      HEq (factorMat pp (mgAlg (I, md)).qtmt.d (fun a' => newRep I md ρ a' h)
          ⟨posOf md e.2.1, !δ, r⟩)
        (factorMat pp dd (BB (I := I) (md := md) ρ h) ⟨e.1, δ, r⟩) := by
  have hi := partner_lt hmd he
  have hri := remB_partner hmd he
  have hpos := posOf_lt md hi hri
  have hg := getElem_posOf md hi hri
  have hdp := dim_partner hpf.out hmd he
  have hdim0 : (mgAlg (I, md)).qtmt.d (posOf md e.2.1) = dd e.2.1 :=
    (dimNew I md hpos).trans (congrArg _ hg)
  refine ⟨hdim0.trans hdp, ?_⟩
  rw [factorMat_eq_facOf, factorMat_eq_facOf, facOf_zmod]
  erw [facOf_zmod]
  have hX : HEq (newRep I md ρ (posOf md e.2.1) h) (ρ e.2.1 h) :=
    (newRep_heq I md ρ hpos h).trans (heq_of_idx (fun b => ρ b h) hg)
  have hk : e.1 < nn := lt_of_remB hmd (remB_iff.2 ⟨e, he, rfl⟩)
  have hA : A1 I md e.1 = decMat (decFp pp) (dd e.1) (dd e.1) e.2.2 := by
    rw [A1]
    simp only [hk, ↓reduceIte]
    exact A0_rem hmd he
  obtain ⟨⟨T', h1, h2⟩, -⟩ := hmd.2.2 e he
  have hT : HEq (decMat (decFp pp) (dd e.2.1) (dd e.1) e.2.2) (A1 I md e.1) := by
    rw [hA]
    exact decMat_heq_left _ hdp _
  have hB : HEq (BB (I := I) (md := md) ρ h e.1) ((ρ e.2.1 h)⁻¹)ᵀ :=
    conj_heq hdp _ _ hT T' h1 h2 (ρ e.1 h) (ρ e.2.1 h) (rel_all hmd hρ hlen he h)
  cases δ with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    exact (invT_heq hdim0 hX).trans hB.symm
  | true =>
    simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    refine hX.trans (HEq.symm ((invT_heq hdp.symm hB).trans (heq_of_eq ?_)))
    exact invT_invT (isUnit_rep (J := I.qtmt) (ρ e.2.1) h)

/-- **The action of the merged instance** is `L^B_h`, up to the identification `D' = D`. -/
theorem newL (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md) {ρ : Cl.Reps I.qtmt}
    (hρ : I.qtmt.RepOK (decFp pp) ρ) (h : I.qtmt.H) :
    (mgAlg (I, md)).qtmt.D = I.qtmt.D ∧
      HEq ((mgAlg (I, md)).qtmt.L (newRep I md ρ) h) (LB (I := I) (md := md) ρ h) := by
  have key : ∀ c ∈ I.qtmt.shape, ∀ f ∈ c,
      (mgAlg (I, md)).qtmt.d (relabF md f).idx = dd f.idx ∧
        HEq (factorMat pp (mgAlg (I, md)).qtmt.d (fun a' => newRep I md ρ a' h) (relabF md f))
          (factorMat pp dd (BB (I := I) (md := md) ρ h) f) := by
    intro c hc f hf
    have hlt := hv.factors c hc f hf
    obtain ⟨a, δ, r⟩ := f
    cases hr : remB md a with
    | false =>
      rw [relabF_kept (f := ⟨a, δ, r⟩) hr]
      exact fac_kept h hlt hr δ r
    | true =>
      rw [relabF_rem (f := ⟨a, δ, r⟩) hr]
      obtain ⟨he, h1⟩ := entOf_spec hr
      obtain ⟨d1, d2⟩ := fac_rem hmd hρ hv.reps_len h he δ r
      refine ⟨d1.trans (congrArg _ h1), d2.trans ?_⟩
      exact heq_of_idx (fun b => factorMat pp dd (BB (I := I) (md := md) ρ h) ⟨b, δ, r⟩) h1
  obtain ⟨e1, e2⟩ := shape_relabel pp (BB (I := I) (md := md) ρ h)
    (fun a' => newRep I md ρ a' h) (relabF md) I.qtmt.shape
    (fun c hc f hf => (key c hc f hf).1) (fun c hc f hf => (key c hc f hf).2)
  refine ⟨?_, ?_⟩
  · change shapeDim _ (mgAlg (I, md)).qtmt.shape = _
    rw [mg_shape]
    exact e1
  · change HEq (shapeMat _ _ _ (mgAlg (I, md)).qtmt.shape) (shapeMat _ _ _ _)
    rw [mg_shape]
    exact e2

end Act

end GroupIso.Deg2.W3Cl
