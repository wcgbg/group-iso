import GroupIso.Deg2.Alg2.FibSize
import GroupIso.Deg2.Alg2.Basic
import GroupIso.Cited.Algorithmic.Sims71

/-!
# The fibre call: construction and correctness

`transport:fiber`, `rewrite:step-flag` (step R1(e) of `rewrite:common-algorithm`) and
`deg2:quotient-affine-data` (the data of a subgroup, by words in the parent generators).

* `elemData memb I l`: the data `(ρ_i(g), ρ_i(g⁻¹), c_g)` of a listed element `g ∈ H`, by a
  membership program (`GroupIso.Cited.sims71_membership`) evaluated on the data of the
  generators (`qEval`); `elemData_rel`.
* `affSub par a v w`: the vector `α_g(v) - w = L_g v + c_g - w` for the data `a` of `g`.
* `fibInst memb I F a gs`: the instance on `⟨F⟩/P` with group `K = ⟨gs⟩`: the generator matrices
  of `K`, the translations `β_k = α_k(x) - x`, source `0` and target `α_{a⁻¹}(y) - x`.
* `fibInst_valid`, `fibInst_rep`, `fibInst_trans`: it is valid, its representations are the
  restrictions of those of `I`, and its transporter is `{k ∈ K : a k ∈ Trans(I)}`.
-/

namespace GroupIso.Deg2.Alg2

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.CohomAlg2 Matrix

/-! ### Definitions -/

/-- The membership algorithm is correct (`GroupIso.Cited.sims71_membership`). -/
def MembOK' (memb : PermGrp × List ℕ → Option SLP) : Prop :=
  ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) → G.MembSpec σ (memb (G, σ))

/-- The data of a listed element of `H`, by its membership program. -/
def elemData (memb : PermGrp × List ℕ → Option SLP) (I : QTMTInst) (l : List ℕ) : QData :=
  (qEval I ((memb (⟨I.m, I.gens⟩, l)).getD ⟨[], []⟩)).headD (qdOne (parQ I))

/-- `α_g(v) - w = L_g v + c_g - w`, for the data `a` of `g`. -/
def affSub (par : QPar) (a : QData) (v w : FVec) : FVec :=
  vecAddP par.1 par.2.2.2 (vecAddP par.1 par.2.2.2
    (matVecP par.1 par.2.2.2 (tensorMatP par.1 par.2.2.2 par.2.1 a.1 a.2.1 par.2.2.1) v) a.2.2)
    (vecNegP par.1 par.2.2.2 w)

/-- **The fibre instance** on `⟨F⟩/P` (`rewrite:step-flag`): group `K = ⟨gs⟩`, the matrices of its
generators, the translations `β_k = α_k(x) - x`, `N := F`, source `0` and target
`α_{a⁻¹}(y) - x`. -/
def fibInst (memb : PermGrp × List ℕ → Option SLP) (I : QTMTInst) (F : List FVec) (a : List ℕ)
    (gs : List (List ℕ)) : QTMTInst :=
  { I with
    gens := gs
    reps := gs.map fun l => (elemData memb I l).1
    N := F
    c := gs.map fun l => affSub (parQ I) (elemData memb I l) I.x I.x
    x := normVecP I.field.p I.x.length []
    y := affSub (parQ I) (elemData memb I (permInvL I.m a)) I.y I.x }

/-! ### Normal forms -/

section NF

variable {p : ℕ}

theorem md_of_pos (hp : 0 < p) (x : ℕ) : md p x = x % p := by
  unfold md; exact ite_eq_left hp

theorem md_lt' (hp : 0 < p) (x : ℕ) : md p x < p := by
  rw [md_of_pos hp]; exact Nat.mod_lt _ hp

theorem dotP_lt (hp : 0 < p) (n : ℕ) (r v : FVec) : dotP p n r v < p := by
  have key : ∀ (l : List ℕ) (a : ℕ), a < p → l.foldl (dotStep p r v) a < p := by
    intro l
    induction l with
    | nil => intro a h; exact h
    | cons x l ih => intro a _; exact ih _ (by rw [dotStep]; exact md_lt' hp _)
  exact key _ 0 hp

theorem wellFormedMat_grid {d : ℕ} {f : ℕ → ℕ → ℕ} (hf : ∀ i j, f i j < p) :
    WellFormedMat p 1 d d ((List.range d).map fun i => (List.range d).map fun j => [f i j]) := by
  refine ⟨by simp, fun r hr => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact hf i j⟩

/-- Element data in normal form: `dims.length` matrices, each well formed. -/
def QNF (p : ℕ) (dims : List ℕ) (a : QData) : Prop :=
  a.1.length = dims.length ∧ ∀ k < dims.length, WellFormedMat p 1 (dims.getD k 0)
    (dims.getD k 0) (a.1.getD k [])

theorem qnf_map {dims : List ℕ} {F : ℕ → FMat}
    (hF : ∀ k < dims.length, WellFormedMat p 1 (dims.getD k 0) (dims.getD k 0) (F k))
    (b : List FMat) (c : FVec) : QNF p dims ((List.range dims.length).map F, b, c) :=
  ⟨by simp, fun k hk => by rw [getD_map_range _ _ hk]; exact hF k hk⟩

end NF

/-! ### The data of listed elements -/

section Data

variable {I : QTMTInst} {p k : ℕ} [Fact p.Prime] (hv : I.ValidOver (decFp p) k) (hp : I.field.p = p)
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
  (hρ : I.RepOK (decFp p) ρ) {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch)
  {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb)

include hv hp hρ hch hmemb

/-- **The data of a listed element of `H`** represent it. -/
theorem elemData_rel {l : List ℕ} {σ : Equiv.Perm (Fin I.m)} (hl : PermRep I.m l σ)
    (hσ : σ ∈ I.H) : ∃ g : I.H, g.1 = σ ∧ QRel I p ρ ch (elemData memb I l) g := by
  have hspec := hmemb ⟨I.m, I.gens⟩ l hv.perms ⟨σ, hl⟩
  cases hP : memb (⟨I.m, I.gens⟩, l) with
  | none =>
    rw [hP] at hspec
    exact absurd (by rw [decPerm_eq hl]; exact hσ) hspec
  | some P =>
    rw [hP] at hspec
    obtain ⟨g, hg, hrel⟩ := qEval_single hv hp hρ hch hspec
    refine ⟨g, (hg.unique hl), ?_⟩
    obtain ⟨d, rest, hd, hrest, heq⟩ := List.forall₂_cons_right_iff.1 hrel
    rw [List.forall₂_nil_right_iff] at hrest
    subst hrest
    rw [elemData, hP, Option.getD_some, heq]
    exact hd

end Data

/-! ### Normal forms of element data -/

theorem forall₂_left_mem {α' β' : Type*} {R : α' → β' → Prop} {l₁ : List α'} {l₂ : List β'}
    (h : List.Forall₂ R l₁ l₂) {a : α'} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hR⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hR⟩

section QNF

variable {I : QTMTInst} {p : ℕ} (hp0 : 0 < p) (hp : I.field.p = p)
include hp0 hp

theorem qnf_qdOne : QNF p I.dims (qdOne (parQ I)) := by
  rw [parQ, hp]
  exact qnf_map (fun k _ => wellFormedMat_grid fun _ _ => md_lt' hp0 _) _ _

theorem qnf_qdMul (a b : QData) : QNF p I.dims (qdMul (parQ I) a b) := by
  rw [parQ, hp]
  exact qnf_map (fun k _ => wellFormedMat_grid fun _ _ => dotP_lt hp0 _ _ _) _ _

theorem qnf_qdInv (a : QData) : QNF p I.dims (qdInv (parQ I) a) := by
  rw [parQ, hp]
  exact qnf_map (fun k _ => wellFormedMat_grid fun _ _ => md_lt' hp0 _) _ _

theorem qnf_qGenData : ∀ a ∈ qGenData I, QNF p I.dims a := by
  intro a ha
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
  rw [qdGen, parQ, hp]
  exact qnf_map (fun k _ => wellFormedMat_grid fun _ _ => md_lt' hp0 _) _ _

theorem qnf_qEval (P : SLP) : ∀ a ∈ qEval I P, QNF p I.dims a := by
  have hg : List.Forall₂ (fun (a : QData) (_ : Unit) => QNF p I.dims a) (qGenData I)
      ((qGenData I).map fun _ => ()) := by
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun a ha => qnf_qGenData hp0 hp a ha
  have h := slpEval_spec (R := fun (a : QData) (_ : Unit) => QNF p I.dims a)
    (qnf_qdOne hp0 hp) (fun a b _ _ _ _ => qnf_qdMul hp0 hp a b) (fun a _ _ => qnf_qdInv hp0 hp a)
    hg P
  intro a ha
  obtain ⟨u, -, hu⟩ := forall₂_left_mem h ha
  exact hu

theorem qnf_elemData (memb : PermGrp × List ℕ → Option SLP) (l : List ℕ) :
    QNF p I.dims (elemData memb I l) := by
  unfold elemData
  cases h : qEval I ((memb (⟨I.m, I.gens⟩, l)).getD ⟨[], []⟩) with
  | nil => exact qnf_qdOne hp0 hp
  | cons a rest => exact qnf_qEval hp0 hp _ a (by rw [h]; exact List.mem_cons_self ..)

end QNF

/-! ### Decoding the affine images -/

section Aff

variable {I : QTMTInst} {p k : ℕ} [Fact p.Prime] (hv : I.ValidOver (decFp p) k) (hp : I.field.p = p)
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}

include hv hp

theorem decVec_affSub {a : QData} {g : I.H} (hfac : FacOK p I.dims a.1 a.2.1 (fun k => ρ k g))
    (v w : FVec) :
    decVec (decFp p) I.D (affSub (parQ I) a v w) =
      (I.L ρ g).mulVec (decVec (decFp p) I.D v) + decVec (decFp p) I.D a.2.2 -
        decVec (decFp p) I.D w := by
  rw [parQ_eq hv hp, affSub]
  simp only
  rw [decVec_vecAddP, decVec_vecAddP, decVec_vecNegP, decVec_matVecP, decMat_tensorMatQ hp hfac,
    sub_eq_add_neg]

theorem wf_affSub (a : QData) (v w : FVec) : WellFormedVec p 1 I.D (affSub (parQ I) a v w) := by
  rw [parQ_eq hv hp, affSub]
  exact wellFormed_vecAddP _ _ _

end Aff

/-! ### Membership modulo an invariant subspace -/

section Mod

variable {I : QTMTInst} {p : ℕ} [Fact p.Prime] (hp : I.field.p = p)
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}

include hp

/-- For a subspace invariant under all `L_g`, `L_g v ∈ T ↔ v ∈ T`. -/
theorem L_mem_iff {T : Submodule (ZMod p) (Fin I.D → ZMod p)}
    (hT : ∀ g, T.map (Matrix.toLin' (I.L ρ g)) ≤ T) (g : I.H) (v : Fin I.D → ZMod p) :
    (I.L ρ g).mulVec v ∈ T ↔ v ∈ T := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := hT g⁻¹ (Submodule.mem_map_of_mem h)
    rwa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← L_mul I ρ hp, inv_mul_cancel, L_one I ρ hp,
      Matrix.one_mulVec] at h2
  · have h2 := hT g (Submodule.mem_map_of_mem h)
    rwa [Matrix.toLin'_apply] at h2

end Mod

/-! ### The fibre instance -/

/-- The hypotheses of the fibre instance, for an instance over `F_p` (`FibHyp` read in the
coordinates of the instance). -/
structure FibIn (I : QTMTInst) (p : ℕ) (F : List FVec) (a : List ℕ) (gs : List (List ℕ)) :
    Prop where
  wf : ∀ v ∈ F, WellFormedVec p 1 I.D v
  P_le : I.Psp (decFp p) ≤ spanVecs (decFp p) I.D F
  le_N : spanVecs (decFp p) I.D F ≤ I.Nsp (decFp p)
  inv : ∀ ρ, I.RepOK (decFp p) ρ → ∀ h,
    (spanVecs (decFp p) I.D F).map (Matrix.toLin' (I.L ρ h)) ≤ spanVecs (decFp p) I.D F
  a_mem : ∃ a', PermRep I.m a a' ∧ a' ∈ I.H
  gs_perm : PermsOK I.m gs
  gs_mem : ∀ l ∈ gs, ∀ σ, PermRep I.m l σ → σ ∈ I.H
  a_mod : ∀ ρ ch, I.RepOK (decFp p) ρ → I.CocycleOK (decFp p) ρ ch → ∀ h : I.H, PermRep I.m a h.1 →
    (I.L ρ h).mulVec (decVec (decFp p) I.D I.x) + ch h - decVec (decFp p) I.D I.y ∈
      spanVecs (decFp p) I.D F
  gs_mod : ∀ ρ ch, I.RepOK (decFp p) ρ → I.CocycleOK (decFp p) ρ ch → ∀ h : I.H,
    h.1 ∈ genGroup I.m gs →
      (I.L ρ h).mulVec (decVec (decFp p) I.D I.x) + ch h - decVec (decFp p) I.D I.x ∈
        spanVecs (decFp p) I.D F

theorem fibInst_H_le {I : QTMTInst} {p : ℕ} {memb : PermGrp × List ℕ → Option SLP} {F : List FVec}
    {a : List ℕ} {gs : List (List ℕ)} (hF : FibIn I p F a gs) :
    (fibInst memb I F a gs).H ≤ I.H :=
  genGroup_le hF.gs_mem

/-- The inclusion `K ≤ H` of the fibre group. -/
def inclHom {I : QTMTInst} {memb : PermGrp × List ℕ → Option SLP} {F : List FVec} {a : List ℕ}
    {gs : List (List ℕ)} (hle : (fibInst memb I F a gs).H ≤ I.H) :
    (fibInst memb I F a gs).H →* I.H where
  toFun h := ⟨h.1, hle h.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The representations of `I`, restricted to `K = ⟨gs⟩`. -/
noncomputable def resRep {I : QTMTInst} {p : ℕ} {memb : PermGrp × List ℕ → Option SLP}
    {F : List FVec} {a : List ℕ} {gs : List (List ℕ)} (hle : (fibInst memb I F a gs).H ≤ I.H)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)) :
    (i : ℕ) → (fibInst memb I F a gs).H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p) :=
  fun i => (ρ i).comp (inclHom hle)

theorem fibInst_hp {I : QTMTInst} {p : ℕ} (hfield : I.field = FieldPres.prime p) :
    I.field.p = p := by rw [hfield]; rfl

section Fib

variable {I : QTMTInst} {p k : ℕ} [Fact p.Prime] (hv : I.ValidOver (decFp p) k)
  (hfield : I.field = FieldPres.prime p)
  {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb)
  {F : List FVec} {a : List ℕ} {gs : List (List ℕ)} (hF : FibIn I p F a gs)

include hv hfield hmemb hF

/-- The restricted representations take the listed values. -/
theorem resRep_ok {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (hρ : I.RepOK (decFp p) ρ) :
    (fibInst memb I F a gs).RepOK (decFp p) (resRep (fibInst_H_le hF) ρ) := by
  have hp := fibInst_hp hfield
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  intro i hi j hj σ hσ
  have hσH : σ ∈ I.H := hF.gs_mem _ (List.getElem_mem hj) σ hσ
  obtain ⟨g, hg, hrel⟩ := elemData_rel hv hp hρ hch hmemb hσ hσH
  have hgσ : g = ⟨σ, hσH⟩ := Subtype.ext hg
  subst hgσ
  show ρ i ⟨σ, hσH⟩ = _
  have hlen : j < ((fibInst memb I F a gs).reps.map fun r =>
      decMat (decFp p) ((fibInst memb I F a gs).d i) ((fibInst memb I F a gs).d i)
        (r.getD i [])).length := by
    simpa [fibInst] using hj
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [fibInst, List.getElem_map]
  exact ((hrel.1 i).1).symm

/-- The translations of the fibre: `β_k = α_k(x) - x`, for `k ∈ K`. -/
noncomputable def resCh (hle : (fibInst memb I F a gs).H ≤ I.H)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p))
    (ch : I.H → Fin I.D → ZMod p) : (fibInst memb I F a gs).H → Fin I.D → ZMod p :=
  fun h => (I.L ρ (inclHom hle h)).mulVec (decVec (decFp p) I.D I.x) +
    ch (inclHom hle h) - decVec (decFp p) I.D I.x

/-- The translations `β_k = α_k(x) - x` form a cocycle of the fibre with the listed values. -/
theorem resCh_ok {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (hρ : I.RepOK (decFp p) ρ) {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch) :
    (fibInst memb I F a gs).CocycleOK (decFp p) (resRep (fibInst_H_le hF) ρ)
      (resCh (fibInst_H_le hF) ρ ch) := by
  have hp := fibInst_hp hfield
  have hle := fibInst_H_le (memb := memb) hF
  refine ⟨fun h => hF.gs_mod ρ ch hρ hch _ h.2, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · show resCh hle ρ ch (g * h) - (resCh hle ρ ch g +
      (I.L ρ (inclHom hle g)).mulVec (resCh hle ρ ch h)) ∈ I.Psp (decFp p)
    have hm := map_mul (inclHom hle) g h
    have e : resCh hle ρ ch (g * h) - (resCh hle ρ ch g +
        (I.L ρ (inclHom hle g)).mulVec (resCh hle ρ ch h)) =
        ch (inclHom hle (g * h)) -
          (ch (inclHom hle g) + (I.L ρ (inclHom hle g)).mulVec
            (ch (inclHom hle h))) := by
      simp only [resCh]
      rw [hm, L_mul I ρ hp, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub]
      abel
    rw [e, hm]
    exact hch.2.1 _ _
  · have hσH : σ ∈ I.H := hF.gs_mem _ (List.getElem_mem hj) σ hσ
    obtain ⟨g, hg, hrel⟩ := elemData_rel hv hp hρ hch hmemb hσ hσH
    have hgσ : inclHom hle ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ = g :=
      Subtype.ext hg.symm
    have hc : (fibInst memb I F a gs).c.getD j [] =
        affSub (parQ I) (elemData memb I gs[j]) I.x I.x := by
      have hj' : j < gs.length := hj
      show (gs.map fun l => affSub (parQ I) (elemData memb I l) I.x I.x).getD j [] = _
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj'), List.getElem_map]
      rfl
    show resCh hle ρ ch _ - decVec (decFp p) I.D ((fibInst memb I F a gs).c.getD j []) ∈
      I.Psp (decFp p)
    have hrel' : QRel I p ρ ch (elemData memb I gs[j]) g := hrel
    rw [hc, decVec_affSub hv hp hrel'.1]
    simp only [resCh, hgσ]
    have := Submodule.neg_mem _ hrel.2.2
    convert this using 1
    abel

/-- **The fibre instance is valid.** -/
theorem fibInst_valid : (fibInst memb I F a gs).ValidOver (decFp p) k := by
  have hp := fibInst_hp hfield
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  have hle := fibInst_H_le (memb := memb) hF
  have hρJ := resRep_ok hv hfield hmemb hF hρ
  have hrepeq : ∀ ρ', (fibInst memb I F a gs).RepOK (decFp p) ρ' → ρ' = resRep hle ρ :=
    fun ρ' hρ' => rep_unique hρ' hρJ
  have hfp : (fibInst memb I F a gs).field = FieldPres.prime p := hfield
  have hx : (fibInst memb I F a gs).x = normVecP p I.D [] := by
    simp only [fibInst]; rw [hp, xlen_eq' hv]
  obtain ⟨a', ha, haH⟩ := hF.a_mem
  refine ⟨hF.gs_perm, by simp [fibInst], ?_, ⟨_, hρJ⟩, hv.factors, hv.degree, ?_, hF.P_le,
    fun ρ' hρ' h => ?_, fun ρ' hρ' => ?_, ?_, ?_, hv.budget⟩
  · intro r hr
    simp only [fibInst, List.mem_map] at hr
    obtain ⟨l, -, rfl⟩ := hr
    obtain ⟨h1, h2⟩ := qnf_elemData hp0 hp memb l (I := I)
    refine ⟨h1, fun i hi => ?_⟩
    rw [hfp]
    exact h2 i hi
  · intro v hv'
    rw [hfp]
    show WellFormedVec p 1 I.D v
    simp only [fibInst, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
      or_false] at hv'
    rcases hv' with ((hv' | hv') | ⟨l, -, rfl⟩) | rfl | rfl
    · have := hv.vecs_wf v (by simp [hv'])
      rwa [hfield] at this
    · exact hF.wf v hv'
    · exact wf_affSub hv hp _ _ _
    · rw [hp, xlen_eq' hv]; exact wellFormed_normVecP _ _
    · exact wf_affSub hv hp _ _ _
  · rw [hrepeq ρ' hρ']
    exact ⟨hF.inv ρ hρ _, (hv.invariant ρ hρ _).2⟩
  · rw [hrepeq ρ' hρ']
    exact ⟨_, resCh_ok hv hfield hmemb hF hρ hch⟩
  · show decVec (decFp p) I.D (fibInst memb I F a gs).x ∈ spanVecs (decFp p) I.D F
    rw [hx, decVec_normVecP, decVec_nil]
    exact Submodule.zero_mem _
  · -- the target `α_{a⁻¹}(y) - x` lies in `F`
    have hu : PermRep I.m (permInvL I.m a) a'⁻¹ := permRep_permInvL ha
    obtain ⟨g, hg, hrel⟩ := elemData_rel hv hp hρ hch hmemb hu (I.H.inv_mem haH)
    have hgi : g = (⟨a', haH⟩ : I.H)⁻¹ := Subtype.ext hg
    subst hgi
    show decVec (decFp p) I.D (affSub (parQ I) (elemData memb I (permInvL I.m a)) I.y I.x) ∈
      spanVecs (decFp p) I.D F
    rw [decVec_affSub hv hp hrel.1]
    set T := spanVecs (decFp p) I.D F
    set X := decVec (decFp p) I.D I.x
    set Y := decVec (decFp p) I.D I.y
    set A : I.H := ⟨a', haH⟩
    have h1 : (I.L ρ A).mulVec X + ch A - Y ∈ T := hF.a_mod ρ ch hρ hch A ha
    have h2 := (L_mem_iff hp (hF.inv ρ hρ) A⁻¹ _).2 h1
    have h3 := hF.P_le (ch_inv_mem' hp hch A)
    have h4 := hF.P_le hrel.2.2
    have e : (I.L ρ A⁻¹).mulVec Y + decVec (decFp p) I.D (elemData memb I (permInvL I.m a)).2.2 -
        X = -((I.L ρ A⁻¹).mulVec ((I.L ρ A).mulVec X + ch A - Y)) +
          (ch A⁻¹ + (I.L ρ A⁻¹).mulVec (ch A)) +
          (decVec (decFp p) I.D (elemData memb I (permInvL I.m a)).2.2 - ch A⁻¹) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← L_mul I ρ hp,
        inv_mul_cancel, L_one I ρ hp, Matrix.one_mulVec]
      abel
    rw [e]
    exact T.add_mem (T.add_mem (T.neg_mem h2) h3) h4

/-- **The transporter of the fibre instance** (`transport:fiber`): for the
witness `a ↦ a'` of the quotient, `σ ∈ Trans(fibre)` iff `σ ∈ K` and `a' σ ∈ Trans(I)`. -/
theorem fibInst_trans {ρ' : (i : ℕ) → (fibInst memb I F a gs).H →*
      Matrix (Fin ((fibInst memb I F a gs).d i)) (Fin ((fibInst memb I F a gs).d i)) (ZMod p)}
    (hρ' : (fibInst memb I F a gs).RepOK (decFp p) ρ')
    {ch' : (fibInst memb I F a gs).H → Fin (fibInst memb I F a gs).D → ZMod p}
    (hch' : (fibInst memb I F a gs).CocycleOK (decFp p) ρ' ch')
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)} (hρ : I.RepOK (decFp p) ρ)
    {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch)
    {a' : Equiv.Perm (Fin I.m)} (ha : PermRep I.m a a') (σ : Equiv.Perm (Fin I.m)) :
    σ ∈ (fibInst memb I F a gs).Trans (decFp p) ρ' ch' ↔
      σ ∈ (fibInst memb I F a gs).H ∧ a' * σ ∈ I.Trans (decFp p) ρ ch := by
  have hp := fibInst_hp hfield
  have hle := fibInst_H_le (memb := memb) hF
  have hvJ := fibInst_valid hv hfield hmemb hF
  have hρJ := resRep_ok hv hfield hmemb hF hρ
  have hchJ := resCh_ok hv hfield hmemb hF hρ hch
  rw [trans_unique hvJ hp hρ' hρJ hch' hchJ]
  obtain ⟨a'', ha'', haH⟩ := hF.a_mem
  obtain rfl : a'' = a' := ha''.unique ha
  -- the data of `a⁻¹`
  have hu : PermRep I.m (permInvL I.m a) a''⁻¹ := permRep_permInvL ha''
  obtain ⟨g, hg, hrel⟩ := elemData_rel hv hp hρ hch hmemb hu (I.H.inv_mem haH)
  set A : I.H := ⟨a'', haH⟩
  have hgi : g = A⁻¹ := Subtype.ext hg
  subst hgi
  set P := I.Psp (decFp p)
  set X := decVec (decFp p) I.D I.x
  set Y := decVec (decFp p) I.D I.y
  set cu := decVec (decFp p) I.D (elemData memb I (permInvL I.m a)).2.2
  have hPinv : ∀ g, P.map (Matrix.toLin' (I.L ρ g)) ≤ P := fun g => (hv.invariant ρ hρ g).2
  have hx : decVec (decFp p) I.D (fibInst memb I F a gs).x = 0 := by
    show decVec (decFp p) I.D (normVecP I.field.p I.x.length []) = 0
    rw [hp, xlen_eq' hv, decVec_normVecP, decVec_nil]
  have hy : decVec (decFp p) I.D (fibInst memb I F a gs).y =
      (I.L ρ A⁻¹).mulVec Y + cu - X := decVec_affSub hv hp hrel.1 _ _
  have hAinv : ch A + (I.L ρ A).mulVec (ch A⁻¹) ∈ P := by
    have h1 := hch.2.1 A A⁻¹
    rw [mul_inv_cancel] at h1
    have h0 := ch_one_mem hp hch
    have e : ch A + (I.L ρ A).mulVec (ch A⁻¹) = ch 1 - (ch 1 - (ch A + (I.L ρ A).mulVec (ch A⁻¹))) := by
      abel
    rw [e]; exact P.sub_mem h0 h1
  -- the key equivalence, for `k ∈ H`
  have key : ∀ k : I.H, ((I.L ρ k).mulVec X + ch k - X - ((I.L ρ A⁻¹).mulVec Y + cu - X) ∈ P ↔
      (I.L ρ (A * k)).mulVec X + ch (A * k) - Y ∈ P) := by
    intro k
    have hcu : cu - ch A⁻¹ ∈ P := hrel.2.2
    have hck := hch.2.1 A k
    set E1' := (I.L ρ k).mulVec X + ch k - (I.L ρ A⁻¹).mulVec Y - ch A⁻¹
    have h1 : (I.L ρ k).mulVec X + ch k - X - ((I.L ρ A⁻¹).mulVec Y + cu - X) =
        E1' - (cu - ch A⁻¹) := by simp only [E1']; abel
    have h2 : (I.L ρ (A * k)).mulVec X + ch (A * k) - Y =
        (I.L ρ A).mulVec E1' + ((ch (A * k) - (ch A + (I.L ρ A).mulVec (ch k))) +
          (ch A + (I.L ρ A).mulVec (ch A⁻¹))) := by
      simp only [E1', Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← L_mul I ρ hp,
        mul_inv_cancel, L_one I ρ hp, Matrix.one_mulVec]
      abel
    rw [h1, h2, P.sub_mem_iff_left hcu, P.add_mem_iff_left (P.add_mem hck hAinv)]
    exact (L_mem_iff hp hPinv A E1').symm
  constructor
  · rintro ⟨h, rfl, hh⟩
    refine ⟨h.2, A * inclHom hle h, rfl, ?_⟩
    have hh' : (I.L ρ (inclHom hle h)).mulVec (decVec (decFp p) I.D (fibInst memb I F a gs).x) +
        resCh hle ρ ch h - decVec (decFp p) I.D (fibInst memb I F a gs).y ∈ P := hh
    rw [hx, hy, Matrix.mulVec_zero, zero_add] at hh'
    exact (key (inclHom hle h)).1 hh'
  · rintro ⟨hσ, h₂, hh₂, hm⟩
    refine ⟨⟨σ, hσ⟩, rfl, ?_⟩
    have e : h₂ = A * inclHom hle ⟨σ, hσ⟩ := Subtype.ext hh₂
    subst e
    show (I.L ρ (inclHom hle ⟨σ, hσ⟩)).mulVec (decVec (decFp p) I.D (fibInst memb I F a gs).x) +
        resCh hle ρ ch ⟨σ, hσ⟩ - decVec (decFp p) I.D (fibInst memb I F a gs).y ∈ P
    rw [hx, hy, Matrix.mulVec_zero, zero_add]
    exact (key (inclHom hle ⟨σ, hσ⟩)).2 hm

end Fib

end GroupIso.Deg2.Alg2
