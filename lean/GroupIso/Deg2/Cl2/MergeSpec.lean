import GroupIso.Deg2.Cl2.MergeAct

/-!
# The merge of the classical solver: correctness

The correctness of `W3Cl.mgAlg` (`Cl2/MergeAlg.lean`), the algorithm of `Cl2.merge_rewrite`
(`sec:deg2-classical`, `app:classical-transporter`). Write `Ψ w = M w` for the change of coordinates of `Z`
(followed by the identification of the equal dimensions `D = D'`). Then

* the new vectors decode to the images under `Ψ` of the old ones (`decVec_tv`), so the new `N`
  and `P` are the images of the old ones (`Nsp_new`, `Psp_new`);
* `Ψ` is injective and intertwines the actions: `L'_h Ψ = Ψ L_h` (`act_new`), with the
  representations `newRep ρ` of the merged instance, which are the only ones (`repOK_unique`);
* hence the merged instance is valid (`mgAlg_valid`), its argument spaces belong to distinct
  factors (`mgAlg_nodup`: a remaining pair natural/dual of one factor would be a dual pair, which
  the merge data list and the merge removes), and for the cocycle `Ψ ∘ ĉ` its transporter is the
  transporter of the input (`trans_new`), so every complete answer for the merged instance is a
  complete answer for the input (`mgAlg_spec`).
-/

namespace GroupIso.Deg2.W3Cl

open GroupIso.GroupIsoSec.CohomAlg2 GroupIso.Deg2.Cl2 Matrix

section Spec

variable {I : ClassicalQTMTInst} {md : MergeData}

local notation "pp" => I.qtmt.field.p
local notation "nn" => I.qtmt.dims.length
local notation "dd" => I.qtmt.d

theorem dotP_lt' {p : ℕ} (hp : 0 < p) (n : ℕ) (r v : FVec) : dotP p n r v < p := by
  rw [dotP]
  have key : ∀ (l : List ℕ) (a : ℕ), a < p → l.foldl (dotStep p r v) a < p := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons x l ih =>
      intro a _
      refine ih _ ?_
      simp only [dotStep, md, hp, ↓reduceIte]
      exact Nat.mod_lt _ hp
  exact key _ 0 hp

theorem decVec_nil {K : Type*} [CommRing K] (dec : FElt → K) (h0 : dec [] = 0) (n : ℕ) :
    decVec dec n [] = 0 := by
  funext i
  exact h0

variable [hpf : Fact (I.qtmt.field.p).Prime]

/-- The identification of the dimensions of `Z` and `Z'`. -/
theorem D_new (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md) : (mgAlg (I, md)).qtmt.D = I.qtmt.D := by
  obtain ⟨ρ, hρ⟩ := hv.rep
  exact (newL hv hmd hρ 1).1

/-- The change of coordinates `Ψ w = M w`, followed by the identification `D' = D`. -/
noncomputable def Psi (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md) :
    (Fin I.qtmt.D → ZMod pp) →ₗ[ZMod pp] (Fin (mgAlg (I, md)).qtmt.D → ZMod pp) :=
  (LinearEquiv.funCongrLeft (ZMod pp) (ZMod pp) (finCongr (D_new hv hmd))).toLinearMap ∘ₗ
    (MM I md).mulVecLin

theorem Psi_apply (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md)
    (w : Fin I.qtmt.D → ZMod pp) : Psi hv hmd w = (MM I md *ᵥ w) ∘ Fin.cast (D_new hv hmd) :=
  rfl

theorem Psi_injective (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md) :
    Function.Injective (Psi hv hmd) := by
  intro w w' h
  rw [Psi_apply, Psi_apply] at h
  have h1 : MM I md *ᵥ w = MM I md *ᵥ w' := by
    funext i
    have := congrFun h (Fin.cast (D_new hv hmd).symm i)
    simpa using this
  have h2 := congrArg (fun u => MMinv (I := I) (md := md) *ᵥ u) h1
  simpa only [Matrix.mulVec_mulVec, inv_mul_MM hmd, Matrix.one_mulVec] using h2

/-- **The new vectors decode to the images of the old ones.** -/
theorem decVec_tv (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md) (v : FVec) :
    decVec (decFp pp) (mgAlg (I, md)).qtmt.D (tv I md v) = Psi hv hmd (decVec (decFp pp) I.qtmt.D v) := by
  have hx : I.qtmt.x.length = I.qtmt.D := (hv.vecs_wf I.qtmt.x (by simp)).1
  funext i
  rw [Psi_apply]
  change decFp pp ((matVecP pp I.qtmt.x.length (chg I md) v).getD i []) = _
  rw [hx]
  change decVec (decFp pp) I.qtmt.D (matVecP pp I.qtmt.D (chg I md) v)
    (Fin.cast (D_new hv hmd) i) = _
  rw [decVec_matVecP, decMat_chg hv hmd hx]
  rfl

theorem decVec_getD_map (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md)
    (l : List FVec) (j : ℕ) :
    decVec (decFp pp) (mgAlg (I, md)).qtmt.D ((l.map (tv I md)).getD j []) =
      Psi hv hmd (decVec (decFp pp) I.qtmt.D (l.getD j [])) := by
  by_cases hj : j < l.length
  · rw [getD_map_lt _ _ _ [] hj, decVec_tv]
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hj),
      List.getD_eq_default _ _ (Nat.le_of_not_lt hj), decVec_nil _ (by simp [decFp]),
      decVec_nil _ (by simp [decFp]), map_zero]

theorem span_new (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md) (l : List FVec) :
    spanVecs (decFp pp) (mgAlg (I, md)).qtmt.D (l.map (tv I md)) =
      (spanVecs (decFp pp) I.qtmt.D l).map (Psi hv hmd) := by
  rw [spanVecs, spanVecs, Submodule.map_span]
  congr 1
  ext w
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨v', ⟨v, hv', rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv', rfl⟩, (decVec_tv hv hmd v).symm⟩
  · rintro ⟨_, ⟨v, hv', rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv', rfl⟩, decVec_tv hv hmd v⟩

theorem Psp_new (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md) :
    (mgAlg (I, md)).qtmt.Psp (decFp pp) = (I.qtmt.Psp (decFp pp)).map (Psi hv hmd) := by
  change spanVecs _ _ (mgAlg (I, md)).qtmt.P = _
  rw [mg_P]
  exact span_new hv hmd _

theorem Nsp_new (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md) :
    (mgAlg (I, md)).qtmt.Nsp (decFp pp) = (I.qtmt.Nsp (decFp pp)).map (Psi hv hmd) := by
  change spanVecs _ _ (mgAlg (I, md)).qtmt.N = _
  rw [mg_N]
  exact span_new hv hmd _

/-- **`Ψ` intertwines the actions**: `L'_h Ψ = Ψ L_h`. -/
theorem act_new (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md) {ρ : Cl.Reps I.qtmt}
    (hρ : I.qtmt.RepOK (decFp pp) ρ) (h : I.qtmt.H) (w : Fin I.qtmt.D → ZMod pp) :
    (mgAlg (I, md)).qtmt.L (newRep I md ρ) h *ᵥ Psi hv hmd w = Psi hv hmd (I.qtmt.L ρ h *ᵥ w) := by
  rw [Psi_apply, Psi_apply, heq_mulVec (D_new hv hmd) (newL hv hmd hρ h).2, Matrix.mulVec_mulVec,
    intertw hmd, ← Matrix.mulVec_mulVec]

theorem mem_map_Psi (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md)
    (S : Submodule (ZMod pp) (Fin I.qtmt.D → ZMod pp)) (w : Fin I.qtmt.D → ZMod pp) :
    Psi hv hmd w ∈ S.map (Psi hv hmd) ↔ w ∈ S := by
  constructor
  · rintro ⟨w', hw', he⟩
    rwa [← Psi_injective hv hmd he]
  · exact fun h => ⟨w, h, rfl⟩

/-- The cocycle of the merged instance. -/
noncomputable def chNew (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md)
    (ch : I.qtmt.H → Fin I.qtmt.D → ZMod pp) : (mgAlg (I, md)).qtmt.H → Fin (mgAlg (I, md)).qtmt.D → ZMod pp :=
  fun h => Psi hv hmd (ch h)

theorem cocycle_new (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md)
    {ρ : Cl.Reps I.qtmt} (hρ : I.qtmt.RepOK (decFp pp) ρ)
    {ch : I.qtmt.H → Fin I.qtmt.D → ZMod pp} (hch : I.qtmt.CocycleOK (decFp pp) ρ ch) :
    (mgAlg (I, md)).qtmt.CocycleOK (decFp pp) (newRep I md ρ) (chNew hv hmd ch) := by
  refine ⟨fun h => ?_, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · rw [Nsp_new hv hmd]
    exact ⟨_, hch.1 h, rfl⟩
  · rw [Psp_new hv hmd]
    change Psi hv hmd (ch (g * h)) - (Psi hv hmd (ch g) +
      (mgAlg (I, md)).qtmt.L (newRep I md ρ) g *ᵥ Psi hv hmd (ch h)) ∈ _
    erw [act_new hv hmd hρ g (ch h)]
    rw [← map_add, ← map_sub]
    exact ⟨_, hch.2.1 g h, rfl⟩
  · rw [Psp_new hv hmd]
    change Psi hv hmd (ch _) - decVec (decFp pp) (mgAlg (I, md)).qtmt.D ((mgAlg (I, md)).qtmt.c.getD j []) ∈ _
    rw [mg_c, decVec_getD_map hv hmd, ← map_sub]
    exact ⟨_, hch.2.2 j hj σ hσ, rfl⟩

/-- **The transporters agree.** -/
theorem trans_new (hv : I.qtmt.ValidOver (decFp pp) 2) (hmd : MergeOK I md)
    {ρ : Cl.Reps I.qtmt} (hρ : I.qtmt.RepOK (decFp pp) ρ) (ch : I.qtmt.H → Fin I.qtmt.D → ZMod pp) :
    (mgAlg (I, md)).qtmt.Trans (decFp pp) (newRep I md ρ) (chNew hv hmd ch) = I.qtmt.Trans (decFp pp) ρ ch := by
  ext σ
  change (∃ h : I.qtmt.H, h.1 = σ ∧ _) ↔ (∃ h : I.qtmt.H, h.1 = σ ∧ _)
  refine exists_congr fun h => and_congr_right fun _ => ?_
  change (mgAlg (I, md)).qtmt.L (newRep I md ρ) h *ᵥ decVec (decFp pp) (mgAlg (I, md)).qtmt.D (mgAlg (I, md)).qtmt.x + Psi hv hmd (ch h) -
    decVec (decFp pp) (mgAlg (I, md)).qtmt.D (mgAlg (I, md)).qtmt.y ∈ (mgAlg (I, md)).qtmt.Psp (decFp pp) ↔ _
  rw [mg_x, mg_y, decVec_tv hv hmd, decVec_tv hv hmd, act_new hv hmd hρ, ← map_add, ← map_sub,
    Psp_new hv hmd, mem_map_Psi]

end Spec

end GroupIso.Deg2.W3Cl
