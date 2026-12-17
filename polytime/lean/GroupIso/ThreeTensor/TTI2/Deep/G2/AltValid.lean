import GroupIso.ThreeTensor.TTI2.Deep.G2.AltRepA

/-!
# Step G2 for an alternating component: validity and transporter of the presentation

`tensor:degree-two-exit`. From the output `o` of
`app:matrix-alternating-realization` for the image `P` of `H` on `V_k`, with its homomorphisms
`π, μ` and deleted presentation `ε` (`RealOK`):

* `rhoR`: the representation `h ↦ perm(π_{ψ h}) ⊗ μ_{ψ h}` of `H` on the catalogue module, which
  takes the listed matrices on the generators (`rhoR_gen`) and intertwines (`rhoR_E`, `rhoR_sum`);
* `subq_of`: the subquotient conditions;
* `altBase_valid`: the presentation `altBase I k o` is a valid degree-3 instance over `F_p`;
* `tr_altBase`: it has the transporter of the call.
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.W4Deep (Tri eG)
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.MatrixGroup (AltRealOut DeletedPresentation GLin Vec tensLin HomOnMats decPerm
  decMatP matLin)
open GroupIso.W10DeepG2 (castHom getD_map_lt toGL genMats)
open GroupIso.W5Deep (matK)
open GroupIso.Deg2.Alg (CallSt tr)
open GroupIso.GroupIsoSec.ModAlg (velt)

/-- **The data of `app:matrix-alternating-realization`** for the image `P` of `H` on `V_k`:
homomorphisms `π`, `μ` with the listed values and a deleted presentation `ε`. -/
structure RealOK (I : QTMTInst) (k : ℕ) (o : AltRealOut)
    (π : (matK I k).H →* Equiv.Perm (Fin o.1))
    (μ : (matK I k).H →* Matrix (Fin o.2.1) (Fin o.2.1) (ZMod I.field.p)) : Prop where
  homπ : HomOnMats (genMats I k) (o.2.2.2.2.1.map (decPerm o.1)) π
  homμ : HomOnMats (genMats I k) (o.2.2.2.2.2.map (decMatP I.field.p o.2.1)) μ
  del : DeletedPresentation ⊥ ⊤ (matK I k).H o.1 o.2.1
    (tensLin I.field.p (I.d k) o.1 o.2.1 o.2.2.2.1) π μ

section Rho

variable {I : QTMTInst} [Fact I.field.p.Prime] {k : ℕ} {o : AltRealOut}
  {π : (matK I k).H →* Equiv.Perm (Fin o.1)}
  {μ : (matK I k).H →* Matrix (Fin o.2.1) (Fin o.2.1) (ZMod I.field.p)}

/-- **The representation of `H` on the catalogue module**, `h ↦ perm(π_{ψ h}) ⊗ μ_{ψ h}`. -/
noncomputable def rhoR (π : (matK I k).H →* Equiv.Perm (Fin o.1))
    (μ : (matK I k).H →* Matrix (Fin o.2.1) (Fin o.2.1) (ZMod I.field.p))
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (hrange : (toGL (ρ k)).range = (matK I k).H) :
    I.H →* Matrix (Fin (o.1 * o.2.1)) (Fin (o.1 * o.2.1)) (ZMod I.field.p) :=
  permHom (π.comp (psiK ρ k hrange)) (μ.comp (psiK ρ k hrange))

theorem rhoR_apply {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hrange : (toGL (ρ k)).range = (matK I k).H) (h : I.H) :
    rhoR π μ ρ hrange h = permMat (π (psiK ρ k hrange h)) (μ (psiK ρ k hrange h)) := rfl

/-- `rhoR` takes the listed matrices of the catalogue module on the generators. -/
theorem rhoR_gen (hr : RealOK I k o π μ)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ) (hk : k < I.dims.length)
    (hrange : (toGL (ρ k)).range = (matK I k).H) (hlen : I.reps.length = I.gens.length)
    (j : ℕ) (hj : j < I.gens.length) (σ : Equiv.Perm (Fin I.m))
    (hσ : PermRep I.m I.gens[j] σ) :
    rhoR π μ ρ hrange ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
      decMat (decFp I.field.p) (o.1 * o.2.1) (o.1 * o.2.1) (rMatJ I.field.p o j) := by
  have hg := psiK_gen hρ hk hrange hlen hj hσ
  have hjg : j < (genMats I k).length := by simp [genMats, hlen, hj]
  rw [List.getD_eq_getElem _ _ hjg] at hg
  rw [rhoR_apply, decMat_rMatJ, hr.homπ j hjg _ hg, hr.homμ j hjg _ hg]

theorem rhoR_E (hr : RealOK I k o π μ)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hrange : (toGL (ρ k)).range = (matK I k).H) (h : I.H) :
    ∃ Xh : Matrix (Fin (I.d k)) (Fin o.2.1) (ZMod I.field.p),
      Em I.field.p (I.d k) o * rhoR π μ ρ hrange h = ρ k h * Em I.field.p (I.d k) o +
        Xh * sumMat := by
  have : Fact (matK I k).p.Prime := ‹Fact I.field.p.Prime›
  exact exists_E_perm hr.del (psiK ρ k hrange h) (ρ k h) (psiK_val hrange h)

theorem rhoR_sum {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hrange : (toGL (ρ k)).range = (matK I k).H) (h : I.H) :
    ∃ Mh : Matrix (Fin o.2.1) (Fin o.2.1) (ZMod I.field.p),
      (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod I.field.p)) *
        rhoR π μ ρ hrange h = Mh * sumMat :=
  ⟨_, sumMat_mul_permMat _ _⟩

end Rho

/-! ### Well-formedness of the lists -/

section WF

theorem rMat_wf {p a m : ℕ} (hp : 0 < p) (l : List ℕ) (M : FMat) :
    WellFormedMat p 1 (a * m) (a * m) (rMat p a m l M) := by
  refine ⟨by simp [rMat], fun r hr => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨i', -, rfl⟩ := List.mem_map.1 he
  unfold rEntry
  split_ifs
  · exact ⟨rfl, by simp [Nat.mod_lt _ hp]⟩
  · exact ⟨rfl, by simp [hp]⟩

theorem sumModP_lt {p : ℕ} (hp : 0 < p) (nk : ℕ) (x : ℕ → ℕ) : sumModP p nk x < p := by
  unfold sumModP
  have hm : max p 1 = p := max_eq_left hp
  rw [hm]
  rcases Nat.eq_zero_or_pos nk with rfl | hn
  · simpa using hp
  · obtain ⟨n, rfl⟩ : ∃ n, nk = n + 1 := ⟨nk - 1, by omega⟩
    rw [List.range_succ, List.foldl_append]
    simp [Nat.mod_lt _ hp]

theorem liftAt_wf {p : ℕ} (hp : 0 < p) (k nk : ℕ) (n : ℕ × ℕ × ℕ) (X : List FVec) (v : FVec) :
    WellFormedVec p 1 ((dimR k nk n).1 * ((dimR k nk n).2.1 * ((dimR k nk n).2.2 * 1)) + 0)
      (liftAt p k nk n X v) := by
  refine ⟨by simp [liftAt], fun e he => ?_⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, by simp [liftEntry, sumModP_lt hp]⟩

end WF

/-! ### Validity -/

section Valid

variable {I : QTMTInst} {k : ℕ} {o : AltRealOut}
  {π : (matK I k).H →* Equiv.Perm (Fin o.1)}
  {μ : (matK I k).H →* Matrix (Fin o.2.1) (Fin o.2.1) (ZMod I.field.p)}

theorem dimR_nJ (hs : 3 ≤ I.dims.length) (hk : k < 3) :
    dimR k (o.1 * o.2.1) (dims3 I) = (nJ I k o 0, nJ I k o 1, nJ I k o 2) := by
  rw [nJ_eq hs (by norm_num : 0 < 3), nJ_eq hs (by norm_num : 1 < 3),
    nJ_eq hs (by norm_num : 2 < 3)]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp [dimR, dims3]

theorem dimR_dimR (k a b : ℕ) (n : ℕ × ℕ × ℕ) : dimR k a (dimR k b n) = dimR k a n := by
  simp only [dimR]
  split_ifs <;> rfl

/-- The vectors of the presentation are lifts at the position `k`. -/
theorem altBase_vecs_wf (hp : 0 < I.field.p) (hs : 3 ≤ I.dims.length) (hk : k < 3) :
    ∀ v ∈ (altBase I k o).P ++ (altBase I k o).N ++ (altBase I k o).c ++
      [(altBase I k o).x, (altBase I k o).y], WellFormedVec I.field.p 1 (altBase I k o).D v := by
  have key : ∀ v, (∃ n' X w, v = liftAt I.field.p k (o.1 * o.2.1) n' X w ∧
      dimR k (o.1 * o.2.1) n' = dimR k (o.1 * o.2.1) (dims3 I)) →
      WellFormedVec I.field.p 1 (altBase I k o).D v := by
    rintro v ⟨n', X, w, rfl, hn⟩
    have h := liftAt_wf hp k (o.1 * o.2.1) n' X w
    rw [hn, dimR_nJ hs hk] at h
    exact h
  have hZ : ∀ w, ∃ n' X w', liftZ I k o w = liftAt I.field.p k (o.1 * o.2.1) n' X w' ∧
      dimR k (o.1 * o.2.1) n' = dimR k (o.1 * o.2.1) (dims3 I) :=
    fun w => ⟨_, _, _, rfl, rfl⟩
  have hK : ∀ v ∈ kerZ I k o, ∃ n' X w, v = liftAt I.field.p k (o.1 * o.2.1) n' X w ∧
      dimR k (o.1 * o.2.1) n' = dimR k (o.1 * o.2.1) (dims3 I) := by
    intro v hv
    unfold kerZ at hv
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
    exact ⟨_, _, _, rfl, dimR_dimR _ _ _ _⟩
  intro v hv
  apply key
  simp only [altBase, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hv
  rcases hv with ((hv | (⟨u, -, rfl⟩ | hv)) | ⟨u, -, rfl⟩) | rfl | rfl
  · exact hK v hv
  · exact hZ u
  · exact hK v hv
  · exact hZ u
  · exact hZ _
  · exact hZ _

end Valid

section Main

variable {I : QTMTInst} (hsh : I.shape = rootShape) {k : ℕ} {o : AltRealOut}
  {π : (matK I k).H →* Equiv.Perm (Fin o.1)}
  {μ : (matK I k).H →* Matrix (Fin o.2.1) (Fin o.2.1) (ZMod I.field.p)}

/-- **Every representation of the call gives the representation of the presentation, with the
subquotient conditions.** -/
theorem subq_of [Fact I.field.p.Prime] (hV : I.ValidOver (decFp I.field.p) 3)
    (hs : 3 ≤ I.dims.length) (hk : k < 3) (hP : I.P = []) (hr : RealOK I k o π μ)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ) :
    ∃ ρJ, (altBase I k o).RepOK (decFp I.field.p) ρJ ∧
      SubqOK (decFp I.field.p) ρ ρJ (Sl hsh k o) (ql hsh k o) (Sgl k o) := by
  have hks : k < I.dims.length := by omega
  have hrange := range_toGL_k hV hρ hks
  have hwf : ∀ r ∈ I.reps, r.length = I.dims.length := fun r hr => (hV.reps_wf r hr).1
  have : Fact (matK I k).p.Prime := ‹Fact I.field.p.Prime›
  obtain ⟨hES, hSS⟩ := Sm_spec hr.del
  refine ⟨repA ρ (rhoR π μ ρ hrange), repOK_repA hρ hV.reps_len hwf
    (rhoR_gen hr hρ hks hrange hV.reps_len), ?_⟩
  exact subqOK_alt hsh hs hk hP hES hSS (rhoR_E hr hrange) (rhoR_sum hrange)

include hsh in
/-- **The presentation is a valid degree-3 instance over `F_p`.** -/
theorem altBase_valid (hI : I.ValidFp 3) (hs : 3 ≤ I.dims.length) (hk : k < 3) (hP : I.P = [])
    (hr : RealOK I k o π μ) (hdim : 3 * (o.1 * o.2.1) ≤ 4 * I.d k) :
    (altBase I k o).ValidFp 3 := by
  obtain ⟨hp, hF, hV⟩ := hI
  have : Fact I.field.p.Prime := ⟨hp⟩
  have hdeg : I.field.deg = 1 := by rw [hF]; rfl
  have hks : k < I.dims.length := by omega
  have hwf : ∀ r ∈ I.reps, r.length = I.dims.length := fun r hr => (hV.reps_wf r hr).1
  refine ⟨hp, hF, ?_⟩
  obtain ⟨ρ₀, hρ₀⟩ := hV.rep
  obtain ⟨ρJ, hρJ, hsq⟩ := subq_of hsh hV hs hk hP hr hρ₀
  have huniq : ∀ ρ', (altBase I k o).RepOK (decFp (altBase I k o).field.p) ρ' → ρ' = ρJ :=
    fun ρ' h => GroupIso.Deg2.W3Cl.repOK_unique h hρJ
  have hdl : (altBase I k o).dims.length = I.dims.length + 1 := by simp [altBase]
  refine
    { perms := hV.perms
      reps_len := by simp [altBase, hV.reps_len]
      reps_wf := ?_
      rep := ⟨ρJ, hρJ⟩
      factors := ?_
      degree := le_of_eq (GroupIso.W10DeepG2.presShape_degree _ _)
      vecs_wf := ?_
      P_le_N := hsq.P_le_N
      invariant := ?_
      cocycle := ?_
      x_mem := ?_
      y_mem := ?_
      budget := ?_ }
  · intro r' hr'
    simp only [altBase, List.mem_map, List.mem_range] at hr'
    obtain ⟨j, hj, rfl⟩ := hr'
    have hl : (I.reps.getD j []).length = I.dims.length :=
      hwf _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    have hwfj : ∀ i < I.dims.length,
        WellFormedMat I.field.p I.field.deg (I.d i) (I.d i) ((I.reps.getD j []).getD i []) :=
      (hV.reps_wf _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)).2
    refine ⟨by rw [List.length_append, hl, hdl]; rfl, fun i hi => ?_⟩
    rw [hdl] at hi
    change WellFormedMat I.field.p I.field.deg _ _ _
    by_cases his : i = I.dims.length
    · subst his
      rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self, altBase_d_s, hdeg]
      exact rMat_wf hp.pos _ _
    · rw [List.getD_append _ _ _ _ (by omega), altBase_d_ne his]
      exact hwfj i (by omega)
  · intro c hc f hf
    simp only [altBase, GroupIso.W10DeepG2.presShape, List.mem_singleton] at hc
    subst hc
    rw [hdl]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact GroupIso.W10DeepG2.sub_lt hs (by norm_num)
  · intro v hv
    have h := altBase_vecs_wf (o := o) hp.pos hs hk v hv
    change WellFormedVec I.field.p I.field.deg _ v
    rw [hdeg]
    exact h
  · intro ρ' hρ' h
    rw [huniq ρ' hρ']
    exact hsq.invariant (fun h => (hV.invariant ρ₀ hρ₀ h).1) h
  · intro ρ' hρ'
    rw [huniq ρ' hρ']
    obtain ⟨ch, hch⟩ := hV.cocycle ρ₀ hρ₀
    exact ⟨_, hsq.cocycle_lift hch⟩
  · change decVec (decFp I.field.p) (altBase I k o).D (liftZ I k o I.x) ∈ _
    rw [hsq.dec_lift]
    exact hsq.S_mem_N hV.x_mem
  · change decVec (decFp I.field.p) (altBase I k o).D (liftZ I k o I.y) ∈ _
    rw [hsq.dec_lift]
    exact hsq.S_mem_N hV.y_mem
  · change I.field.p ^ (I.field.deg * (I.dims ++ [o.1 * o.2.1]).sum) ≤
      I.budget * I.budget * I.budget
    have hb := hV.budget
    rw [hdeg, one_mul] at hb ⊢
    have hdk : I.d k ≤ I.dims.sum := GroupIso.W10DeepG2.d_le_sum hks
    have hsum : (I.dims ++ [o.1 * o.2.1]).sum ≤ I.dims.sum + I.dims.sum + I.dims.sum := by
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      omega
    calc I.field.p ^ (I.dims ++ [o.1 * o.2.1]).sum
        ≤ I.field.p ^ (I.dims.sum + I.dims.sum + I.dims.sum) :=
          Nat.pow_le_pow_right hp.pos hsum
      _ = I.field.p ^ I.dims.sum * I.field.p ^ I.dims.sum * I.field.p ^ I.dims.sum := by
          rw [pow_add, pow_add]
      _ ≤ I.budget * I.budget * I.budget := Nat.mul_le_mul (Nat.mul_le_mul hb hb) hb

/-- **The presentation has the transporter of the call** (`tensor:G2`, `tensor:degree-two-exit`). -/
theorem tr_altBase {f : CallSt} (bk : GroupIso.Deg2.Alg.Book) (hI : f.1.ValidFp 3)
    (hsh : f.1.shape = rootShape) (hs : 3 ≤ f.1.dims.length) (hk : k < 3) (hP : f.1.P = [])
    {π : (matK f.1 k).H →* Equiv.Perm (Fin o.1)}
    {μ : (matK f.1 k).H →* Matrix (Fin o.2.1) (Fin o.2.1) (ZMod f.1.field.p)}
    (hr : RealOK f.1 k o π μ) :
    tr (altBase f.1 k o, bk) f.1.m = tr f f.1.m := by
  obtain ⟨hp, hF, hV⟩ := hI
  have : Fact f.1.field.p.Prime := ⟨hp⟩
  exact tr_subq bk f.2 hV.rep fun ρ hρ => subq_of hsh hV hs hk hP hr hρ

end Main

end GroupIso.W11DeepG2
