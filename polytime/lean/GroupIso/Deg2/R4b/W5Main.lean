import GroupIso.Deg2.R4b.W5Spec
import GroupIso.Deg2.R4b.W5Group

/-!
# Step L2: the classical instance from the recognition meets `InstMats`

`quadratic:step-classical` (Step L2 of `quadratic:completion`) and `transport:quadratic-terminal` (proof of
`transport:quadratic-terminal`). Not a numbered environment.

`instMats_buildOut`: for a classical core call with two positions and a correct output of the
recognition (`RecSpec`), the output `buildOut φ o` meets the specification `InstMats` of
`GroupIso.Deg2.W3R4.classical_instance_mats`. The coordinate change is `Tm_intertwine`
(`Deg2/R4b/W5Spec.lean`), the group is `exists_piI` (`Deg2/R4b/W5Group.lean`), and the
representations of the instance are those of the labels `λ_a`, read through the isomorphism of the
cover with the group of the instance.
-/

namespace GroupIso.W5R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.W3R4 GroupIso.Deg2.W4Eval GroupIso.GroupIsoSec.CohomAlg Matrix

variable {φ : CallSt} {o : RecOut}

theorem decVec_matVecP_cast {p : ℕ} [Fact p.Prime] {D n m : ℕ} (hn : n = D) (hm : m = D)
    (A : FMat) (v : FVec) :
    decVec (decFp p) n (FpA.matVecP p D A v) = decMat (decFp p) n m A *ᵥ decVec (decFp p) m v := by
  subst hn hm
  exact FpA.decVec_matVecP _ _ _

theorem spanVecs_map_cast {p : ℕ} {n m : ℕ} {f : FVec → FVec}
    (T : Matrix (Fin n) (Fin m) (ZMod p))
    (hf : ∀ v, decVec (decFp p) n (f v) = T *ᵥ decVec (decFp p) m v) (vs : List FVec) :
    spanVecs (decFp p) n (vs.map f) = (spanVecs (decFp p) m vs).map (Matrix.toLin' T) := by
  unfold spanVecs
  rw [Submodule.map_span]
  congr 1
  ext w
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, by rw [Matrix.toLin'_apply, hf]⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, by rw [Matrix.toLin'_apply, hf]⟩

theorem degree_le' {Z : TensorShape} {k : ℕ} (h : ∀ c ∈ Z, c.length ≤ k) : Z.degree ≤ k := by
  induction Z with
  | nil => simp [TensorShape.degree]
  | cons c Z ih =>
    simp only [TensorShape.degree, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h c (List.mem_cons_self ..)) (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

theorem mem_vecs_instQ {v : FVec}
    (hv : v ∈ (instQ φ o).P ++ (instQ φ o).N ++ (instQ φ o).c ++ [(instQ φ o).x, (instQ φ o).y]) :
    ∃ w, v = mvT φ o w := by
  rcases List.mem_append.1 hv with hv | hv
  · rcases List.mem_append.1 hv with hv | hv
    · rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv; exact ⟨w, rfl⟩
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv; exact ⟨w, rfl⟩
    · exact absurd hv List.not_mem_nil
  · rcases List.mem_cons.1 hv with h | hv
    · exact ⟨_, h⟩
    · exact ⟨_, List.mem_singleton.1 hv⟩

set_option maxHeartbeats 400000 in
/-- **Step L2 from the recognition** (`quadratic:step-classical`, `transport:quadratic-terminal`): `buildOut φ o` meets
`InstMats`. -/
theorem instMats_buildOut {R : RootPar} (hr : R.r = 2) (hf : Pre φ R) (hcg : CoreGrp R φ)
    (hs : RecSpec R φ o) : InstMats R φ (buildOut φ o) := by
  have hp : φ.1.field.p = R.p := by rw [hf.field]; rfl
  obtain ⟨r, p, m, d, L, fb, kap, cstab, Cstar, wk⟩ := R
  dsimp only at hp
  subst hp
  have hpr : φ.1.field.p.Prime := hf.prime
  have : Fact φ.1.field.p.Prime := ⟨hpr⟩
  have hdeg : φ.1.field.deg = 1 := by rw [hf.field]; rfl
  have hx : φ.1.x.length = φ.1.D := R1.x_length hf
  have hD := instQ_D hf hr hs
  -- a representation of the call, the cover and the labels
  obtain ⟨ρ0, hρ0⟩ := hf.valid.rep
  obtain ⟨π0, lam0, hinj0, hrange0, hgen0, hlab0, hblk0⟩ := hs.lin ρ0 hρ0
  obtain ⟨πI, hinjI, hrangeI, hrepI⟩ := exists_piI hf hs.cp hs.Xs_len π0 hinj0
    (fun j k hk g hg => (hgen0 j k hk g hg).1)
  -- the cover is isomorphic to the group of the instance
  have hrangeI' : πI.range = (instQ φ o).H := hrangeI
  let πIe : o.cp.Cover ≃* (instQ φ o).H :=
    (MonoidHom.ofInjective hinjI).trans (MulEquiv.subgroupCongr hrangeI')
  have hπIe : ∀ x, ((πIe x : (instQ φ o).H) : Equiv.Perm (Fin (instQ φ o).m)) = πI x :=
    fun x => rfl
  -- the generators of the instance
  have hgensI : (instQ φ o).gens = o.Xs.map (vecPerm φ.1) := rfl
  have hlenG : (instQ φ o).gens.length = ngens o.cp := by
    rw [hgensI, List.length_map, hs.Xs_len]
  have hgenI : ∀ (n : ℕ) (hn : n < (instQ φ o).gens.length) (σ : Equiv.Perm (Fin (instQ φ o).m))
      (hσ : PermRep (instQ φ o).m (instQ φ o).gens[n] σ), ∃ (j : o.cp.ι) (k : ℕ)
      (hk : k < (o.cp.factors[j]).gens.length) (g : ↥(o.cp.factors[j]).group),
      decMat (o.cp.factors[j]).field.dec (o.cp.factors[j]).n (o.cp.factors[j]).n
        ((o.cp.factors[j]).gens[k]) = g.1.1 ∧ n = o.cp.genOffset j + k ∧ σ = πI (Pi.mulSingle j g) := by
    intro n hn σ hσ
    rw [hlenG] at hn
    obtain ⟨j, k, hk, rfl⟩ := exists_genOffset o.cp hn
    have hF : (o.cp.factors[j]).Valid := (hs.cp.factors _ (List.getElem_mem _)).1
    obtain ⟨g, hg⟩ := exists_gen hF hk
    refine ⟨j, k, hk, g, hg, rfl, ?_⟩
    have h1 := hrepI j k hk g hg
    rw [List.getD_eq_getElem _ _ (by rw [← hgensI, hlenG]; exact genOffset_lt o.cp j hk)] at h1
    exact hσ.unique h1
  have hsymm : ∀ x (hx : πI x ∈ (instQ φ o).H), πIe.symm ⟨πI x, hx⟩ = x := by
    intro x hx
    rw [MulEquiv.symm_apply_eq]
    exact Subtype.ext rfl
  -- the representations of the instance
  let ρIc : (a : ℕ) → (instQ φ o).H →*
      Matrix (Fin ((instQ φ o).d a)) (Fin ((instQ φ o).d a)) (ZMod φ.1.field.p) :=
    fun a => (lam0 a).comp πIe.symm.toMonoidHom
  have hdl : (instQ φ o).dims.length = o.labs.length := hs.ldims_len
  have hρIc : (instQ φ o).RepOK (decFp φ.1.field.p) ρIc := by
    intro a ha n hn σ hσ
    obtain ⟨j, k, hk, g, hg, rfl, rfl⟩ := hgenI n hn σ hσ
    have hlt := genOffset_lt o.cp j hk
    have hRl : o.cp.genOffset j + k < (instQ φ o).reps.length := by
      show _ < o.Rg.length; rw [hs.Rg_len]; exact hlt
    rw [List.getD_eq_getElem _ _ (by simpa using hRl), List.getElem_map,
      ← List.getD_eq_getElem _ [] hRl]
    show lam0 a (πIe.symm (πIe (Pi.mulSingle j g))) = _
    rw [MulEquiv.symm_apply_apply]
    exact ((hgen0 j k hk g hg).2 a (hdl ▸ ha)).symm
  have hρuniq : ∀ ρ', (instQ φ o).RepOK (decFp φ.1.field.p) ρ' → ρ' = ρIc :=
    fun ρ' h => rep_unique h hρIc
  -- the conditions of validity other than the promises
  have hcoord : ∀ i, (instC φ o).coordOf i = o.lcoords.getD i [] := fun i => by
    show ((o.lcoords.map fun C => ((0 : ℕ), C)).getD i ((fun C => ((0 : ℕ), C)) [])).2 = _
    rw [List.getD_map]
  have htwist : ∀ i, (instC φ o).twistOf i = 0 := fun i => by
    show ((o.lcoords.map fun C => ((0 : ℕ), C)).getD i ((fun C => ((0 : ℕ), C)) [])).1 = _
    rw [List.getD_map]
  have hpre : W4R4.ClassicalPre (instC φ o) := by
    refine
      { prime := hpr
        field := hf.field
        perms := ?_
        reps_len := ?_
        reps_wf := ?_
        rep := ⟨ρIc, hρIc⟩
        factors := ?_
        degree := ?_
        vecs_wf := ?_
        qbudget := ?_
        cp := hs.cp
        stable := hs.stable
        gens_len := hlenG
        factorOf_len := hs.ldims_len.symm
        factorOf_nodup := hs.labs_nodup
        cover := ?_
        budget := hs.budget_cp }
    · intro l hl
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hl
      have hn' := hn
      rw [show (instC φ o).qtmt.gens.length = ngens o.cp from hlenG] at hn'
      obtain ⟨j, k, hk, rfl⟩ := exists_genOffset o.cp hn'
      have hF : (o.cp.factors[j]).Valid := (hs.cp.factors _ (List.getElem_mem _)).1
      obtain ⟨g, hg⟩ := exists_gen hF hk
      have h1 := hrepI j k hk g hg
      have hn'' : o.cp.genOffset j + k < (o.Xs.map (vecPerm φ.1)).length := hn
      rw [List.getD_eq_getElem _ _ hn''] at h1
      exact ⟨_, h1⟩
    · show o.Rg.length = (instQ φ o).gens.length
      rw [hs.Rg_len, hlenG]
    · intro rr hrr
      obtain ⟨h1, h2⟩ := hs.Rg_wf rr hrr
      refine ⟨h1.trans hdl.symm, fun a ha => ?_⟩
      have := h2 a (hdl ▸ ha)
      show WellFormedMat φ.1.field.p φ.1.field.deg _ _ _
      rw [hdeg]; exact this
    · intro c hc f hfc
      obtain ⟨c0, hc0, -, hidx⟩ := mem_expS hc
      obtain ⟨f0, hf0, t, ht, he⟩ := hidx f hfc
      have hi := shape_idx hf c0 hc0 f0 hf0
      unfold pzOf at ht he
      split_ifs at ht he with hk
      · rw [List.getD_eq_getElem _ _ ht] at he
        simp only [List.getElem_map, Option.some.injEq] at he
        rw [← he]
        show _ < o.ldims.length
        rw [hs.ldims_len]
        exact hs.bl_lt _ hi hk _ (List.getElem_mem _)
      · rw [List.getD_eq_getElem _ _ ht] at he
        simp at he
    · refine degree_le' fun c hc => ?_
      obtain ⟨c0, hc0, hlen, -⟩ := mem_expS hc
      exact hlen.trans (shape_len hf hr c0 hc0)
    · intro v hv
      have hv' : ∃ w, v = mvT φ o w := mem_vecs_instQ hv
      obtain ⟨w, rfl⟩ := hv'
      show WellFormedVec φ.1.field.p φ.1.field.deg (instQ φ o).D _
      rw [hdeg, hD, ← hx]
      exact R1.wellFormed_matVecP _ _ _
    · show φ.1.field.p ^ (φ.1.field.deg * o.ldims.sum) ≤ φ.1.budget
      rw [hdeg, one_mul]; exact hs.budget_l
    · refine ⟨(πIe.toMonoidHom : (instC φ o).cp.Cover →* (instC φ o).qtmt.H), ?_, ?_, ?_, ?_⟩
      · exact πIe.surjective
      · have h1 : (πIe.toMonoidHom : o.cp.Cover →* (instQ φ o).H).ker = ⊥ :=
          (MonoidHom.ker_eq_bot_iff _).2 πIe.injective
        have h2 : (instC φ o).cp.centreSubgroup = ⊥ := by
          show o.cp.centreSubgroup = ⊥
          rw [CentralProductPres.centreSubgroup, hs.centre]
          simp only [List.not_mem_nil, false_and, exists_false, Set.ofPred_false]
          exact Subgroup.normalClosure_empty
        rw [h2]; exact h1
      · intro j k hk g hg
        exact hrepI j k hk g hg
      · intro ρ' hρ' i hi
        obtain rfl := hρuniq ρ' hρ'
        obtain ⟨j, hj, hbij, hint⟩ := hlab0 i (hdl ▸ hi)
        refine ⟨j, hj, ?_, fun x v => ?_⟩
        · rw [hcoord]; exact hbij
        · rw [hcoord, htwist]
          have e : ∀ y : o.cp.Cover, lam0 i (πIe.symm (πIe y)) = lam0 i y := fun y => by
            rw [MulEquiv.symm_apply_apply]
          show (o.cp.factors[j]).coordMap (o.lcoords.getD i [])
              ((lam0 i (πIe.symm (πIe x))).mulVec v) = _
          rw [e x, hint x v]
          congr 1
          ext a b
          simp only [pow_zero, pow_one, natActD]
          rfl
  -- the specification
  have hpp : (instC φ o).qtmt.field.p = φ.1.field.p := rfl
  have hT := dec_Tm hf hr hs
  have hvec : ∀ v, decVec (decFp φ.1.field.p) (instQ φ o).D (mvT φ o v) =
      decMat (decFp φ.1.field.p) (instQ φ o).D φ.1.D (Tm φ o) *ᵥ
        decVec (decFp φ.1.field.p) φ.1.D v := fun v =>
    decVec_matVecP_cast (hD.trans hx.symm) hx.symm _ _
  show InstMats _ φ (instC φ o, o.Xs, Tm φ o)
  refine ⟨hpre, rfl, ?_, fun ρ hρ => ?_⟩
  · show o.Xs.length = (instQ φ o).gens.length
    rw [hgensI, List.length_map]
  obtain rfl := rep_unique hρ hρ0
  obtain ⟨μ, hμ⟩ : ∃ μ : (instC φ o).qtmt.H →* ActTgt _ φ, ∀ g, μ g = π0 (πIe.symm g) :=
    ⟨π0.comp πIe.symm.toMonoidHom, fun _ => rfl⟩
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn σ hσ
    obtain ⟨j, k, hk, g, hg, rfl, rfl⟩ := hgenI n hn σ hσ
    have e : π0 (πIe.symm (πIe (Pi.mulSingle j g))) = π0 (Pi.mulSingle j g) := by
      rw [MulEquiv.symm_apply_apply]
    rw [hμ]
    show _ = bdMat _ φ.1 (actFam _ φ (π0 (πIe.symm (πIe (Pi.mulSingle j g)))))
    rw [e]
    exact (hgen0 j k hk g hg).1
  · have hμr : μ.range = π0.range := by
      ext y
      constructor
      · rintro ⟨g, rfl⟩; exact ⟨πIe.symm g, (hμ g).symm⟩
      · rintro ⟨x, rfl⟩
        refine ⟨πIe x, (hμ _).trans ?_⟩
        show π0 (πIe.symm (πIe x)) = π0 x
        rw [MulEquiv.symm_apply_apply]
    rw [hμr, hrange0]
    congr 1
    refine MonoidHom.ext fun h => funext fun i => Units.ext ?_
    show ((actImage φ _ ρ h) i : Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod φ.1.field.p)) =
      ρ i h
    by_cases hk : kindOf φ i = 0
    · simp [actImage, hk]
    · have h1 := congrFun ((hcg ρ hρ).1 h) i
      have hk1 : kindOf φ i = 1 := by
        have := hf.book.kind_le i i.2; omega
      simp only [auxImage, MonoidHom.pi_apply, hk1, ↓reduceIte, Pi.one_apply] at h1
      simp only [actImage, MonoidHom.pi_apply, hk, ↓reduceIte, MonoidHom.one_apply,
        Units.val_one]
      rw [← MonoidHom.coe_toHomUnits, h1, Units.val_one]
  · intro v w hvw
    change decMat _ (instQ φ o).D φ.1.D (Tm φ o) *ᵥ v = decMat _ (instQ φ o).D φ.1.D (Tm φ o) *ᵥ w
      at hvw
    rw [hT] at hvw
    have hσ := (sigE hf hr hs).surjective
    have h1 : R1.tInvM _ φ (adOf φ o) *ᵥ v = R1.tInvM _ φ (adOf φ o) *ᵥ w := by
      funext y
      obtain ⟨z, rfl⟩ := hσ y
      have := congrFun hvw z
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using this
    exact tInvM_injectiveI (invOK_adOf hf hs) h1
  · exact spanVecs_map_cast _ hvec φ.1.N
  · exact spanVecs_map_cast _ hvec φ.1.P
  · show decVec (decFp φ.1.field.p) (instQ φ o).D (mvT φ o φ.1.x) -
      decMat (decFp φ.1.field.p) (instQ φ o).D φ.1.D (Tm φ o) *ᵥ
        decVec (decFp φ.1.field.p) φ.1.D φ.1.x ∈ (instQ φ o).Psp (decFp φ.1.field.p)
    rw [hvec, sub_self]; exact Submodule.zero_mem _
  · show decVec (decFp φ.1.field.p) (instQ φ o).D (mvT φ o φ.1.y) -
      decMat (decFp φ.1.field.p) (instQ φ o).D φ.1.D (Tm φ o) *ᵥ
        decVec (decFp φ.1.field.p) φ.1.D φ.1.y ∈ (instQ φ o).Psp (decFp φ.1.field.p)
    rw [hvec, sub_self]; exact Submodule.zero_mem _
  · intro ρI hρI n hn σ hσ h hh
    obtain rfl := hρuniq ρI hρI
    rw [hμ] at hh
    exact Tm_intertwine hf hr hs π0 hrange0 lam0 hblk0 ρIc _ (πIe.symm ⟨σ, _⟩) (fun _ => rfl) h hh

end GroupIso.W5R4
