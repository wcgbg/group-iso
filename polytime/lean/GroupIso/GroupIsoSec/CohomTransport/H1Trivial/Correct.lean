import GroupIso.ThreeTensor.Deg3
import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.Lam

/-!
# Degree one with trivial coefficients: correctness

`group:h1-transport` (the paragraph "Degree one" of the proof of `group:h1-transport`). With
trivial coefficients, `H^1(Q, B) = Hom(V_Q, B)` embeds `Γ`-equivariantly into the degree-3
tensor module `Z_B ⊗ V_Q^*` by `f ↦ (f(s_1), …, f(s_r))` (`lamS`), so one call of `thm:deg3`
on `H1Triv.inst` computes the transporter (`solvesCohom_one_trivialCoeff`).

* `slice_L'`: the action of the degree-3 instance, slice by slice.
* `lamS_act_sub_mem`: `lamS` is equivariant modulo `P_B ⊗ V_Q^*`.
* `lamS_mem_inst_Psp`, `mem_Psp_of_lamS_mem`: `lamS` maps `P` into the denominator of the
  instance, and is injective modulo it on `N` (`H^1(Q, B) → Hom(V_Q, B)` is injective).
* `inst_valid`: the instance satisfies `def:QTMT-deg3`, with budget `budget · |Q| ≥ p^{d + r}`
  since `p^r ≤ |Q|`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg

open GroupIso.CayleyTable Matrix

namespace H1Triv

variable {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 1) (hQ : IsGroupTable I.base.Q)
  [Fact I.base.p.Prime]
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}

/-! ### The action, slice by slice -/

include hI in
theorem rep'_factor (h : I.base.Γ) : ∀ c ∈ I.shape, ∀ f ∈ c, ∃ e : I.d f.idx = (inst I).d f.idx,
    rep' hQ α β f.idx h = reindex (finCongr e) (finCongr e) (α f.idx h) := by
  intro c hc f hf
  have hlt := (hI.factors c hc f hf).1
  exact ⟨(inst_d_lt I hlt).symm, by rw [rep'_lt hQ α β hlt]; rfl⟩

theorem inv_repVHom (h : I.base.Γ) :
    (repVHom (p := I.base.p) hQ β h)⁻¹ = repVHom (p := I.base.p) hQ β h⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← map_mul, inv_mul_cancel, map_one]

/-- The matrix of the factor `V_Q^*`: the inverse transpose of the action on `V_Q`. -/
theorem mv_factor_f0 (h : I.base.Γ) (l l' : ℕ) (hl : l < rk I.base.p I.base.Q)
    (hl' : l' < rk I.base.p I.base.Q) :
    mv (factorMat (inst I).field.p (inst I).d (fun i => rep' hQ α β i h) (f0 I)) l l' =
      repVHom (p := I.base.p) hQ β h⁻¹ ⟨l', hl'⟩ ⟨l, hl⟩ := by
  have e : rep' hQ α β I.dims.length h = reindex (finCongr (inst_d_s I).symm)
      (finCongr (inst_d_s I).symm) (repVHom (p := I.base.p) hQ β h) := by
    rw [rep'_s]; rfl
  rw [show f0 I = ⟨I.dims.length, true, 0⟩ from rfl, mv_factorMat_dual, e, mv_inv_reindex,
    inv_repVHom]
  exact mv_fin _ ⟨l', hl'⟩ ⟨l, hl⟩

include hI in
/-- **The action of the degree-3 instance, slice by slice.** Slice `l` of `L'_h v` is
`Σ_{l'} (ρ_V(h)^{-1})_{l' l} L_h (slice l' v)`. -/
theorem slice_L' (h : I.base.Γ) (v : Fin (inst I).D → ZMod I.base.p)
    (l : Fin (rk I.base.p I.base.Q)) :
    slice (rk I.base.p I.base.Q) I.D ((inst I).L (rep' hQ α β) h *ᵥ v) l =
      ∑ l' : Fin (rk I.base.p I.base.Q), repVHom (p := I.base.p) hQ β h⁻¹ l' l •
        (I.LΓ α h *ᵥ slice (rk I.base.p I.base.Q) I.D v l') := by
  have := slice_mulVec_append' (inst I).field.p I.d (inst I).d (fun k => α k h)
    (fun i => rep' hQ α β i h) I.shape (inst I).shape (f0 I) (rk I.base.p I.base.Q)
    (inst_shape I) (inst_d_f0 I) (rep'_factor hI hQ h) v l l.2
  refine this.trans (Finset.sum_congr rfl fun l' _ => ?_)
  rw [mv_factor_f0 hQ h l l' l.2 l'.2]
  rfl

/-! ### Equivariance of `lamS` -/

theorem coordFun_inv_sElt (h : I.base.Γ) (l l' : Fin (rk I.base.p I.base.Q)) :
    coordFun I.base.p I.base.Q ((β h)⁻¹ (sElt hQ l)) l' = repVHom (p := I.base.p) hQ β h⁻¹ l' l := by
  rw [show (β h)⁻¹ = β h⁻¹ from (map_inv β h).symm, coordFun_repVHom, coordFun_sElt]
  simp [mulVec, dotProduct, Pi.single_apply]

include hI in
theorem LΓ_mem_PB {ρ} (hA : I.ActionsOK hQ ρ α β) (h : I.base.Γ) {v : I.Vec} (hv : v ∈ I.PBsp) :
    I.LΓ α h *ᵥ v ∈ I.PBsp := by
  have := (hI.coeff.2 ρ α β hA).2 h |>.2 ⟨v, hv, rfl⟩
  rwa [Matrix.toLin'_apply] at this

include hI in
/-- **Equivariance modulo `P_B ⊗ V_Q^*`.** For a homomorphism `f` modulo `P_B`,
`lamS (h f) - L'_h (lamS f)` lies in `P_B ⊗ V_Q^*`. -/
theorem lamS_act_sub_mem {ρ} (hA : I.ActionsOK hQ ρ α β) (h : I.base.Γ) {f : I.Cochain hQ}
    (hf : f ∈ homMod I hQ) :
    lamS hQ (I.act hQ α β h f) - (inst I).L (rep' hQ α β) h *ᵥ lamS hQ f ∈ pbT := by
  intro l
  rw [slice_sub, slice_lamS hQ hI, slice_L' hI hQ h]
  simp only [slice_lamS hQ hI]
  have e1 : at1 I hQ (I.act hQ α β h f) (sElt hQ l) =
      I.LΓ α h *ᵥ at1 I hQ f ((β h)⁻¹ (sElt hQ l)) := rfl
  rw [e1]
  have hmem := LΓ_mem_PB hI hQ hA h (homMod_expand hf ((β h)⁻¹ (sElt hQ l)))
  convert hmem using 1
  rw [Matrix.mulVec_sub, Matrix.mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [Matrix.mulVec_smul, coordFun_inv_sElt]

include hI in
theorem pbT_invariant {ρ} (hA : I.ActionsOK hQ ρ α β) (h : I.base.Γ)
    {v : Fin (inst I).D → ZMod I.base.p} (hv : v ∈ pbT) :
    (inst I).L (rep' hQ α β) h *ᵥ v ∈ pbT := by
  intro l
  rw [slice_L' hI hQ h]
  exact Submodule.sum_mem _ fun l' _ => Submodule.smul_mem _ _ (LΓ_mem_PB hI hQ hA h (hv l'))

/-! ### The subspaces of the instance -/

theorem spanVecs_append {K : Type*} [Semiring K] (dec : FElt → K) (n : ℕ) (l1 l2 : List FVec) :
    spanVecs dec n (l1 ++ l2) = spanVecs dec n l1 ⊔ spanVecs dec n l2 := by
  simp only [spanVecs, ← Submodule.span_union]
  congr 1
  ext w
  simp only [List.mem_append, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv | hv, rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, Or.inl hv, rfl⟩
    · exact ⟨v, Or.inr hv, rfl⟩

include hI hj in
theorem spanVecs_map_lamQ (L : List (List FVec)) :
    spanVecs (decFp I.base.p) (inst I).D (L.map (lamQ I.base.p I.base.Q (dimZ I.x))) =
      (Submodule.span (ZMod I.base.p) {f | ∃ g ∈ L, I.decCochain hQ g = f}).map (lamS hQ) := by
  rw [Submodule.map_span, spanVecs]
  congr 1
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hv
    exact ⟨_, ⟨g, hg, rfl⟩, (decVec_lamQ hQ hI hj g).symm⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map_of_mem hg, decVec_lamQ hQ hI hj g⟩

include hI hj in
theorem inst_Psp : (inst I).Psp (decFp I.base.p) =
    (Submodule.span (ZMod I.base.p) {f | ∃ g ∈ I.P, I.decCochain hQ g = f}).map (lamS hQ) ⊔ pbT := by
  rw [QTMTInst.Psp, inst_P, spanVecs_append, spanVecs_map_lamQ hI hj hQ,
    spanVecs_pbTensor hI hj]

include hI hj in
theorem inst_Nsp : (inst I).Nsp (decFp I.base.p) =
    (Submodule.span (ZMod I.base.p) {f | ∃ g ∈ I.N, I.decCochain hQ g = f}).map (lamS hQ) ⊔ pbT := by
  rw [QTMTInst.Nsp, inst_N, spanVecs_append, spanVecs_map_lamQ hI hj hQ,
    spanVecs_pbTensor hI hj]

include hI in
theorem lamS_pbVal {f : I.Cochain hQ} (hf : f ∈ pbVal I hQ) : lamS hQ f ∈ pbT := by
  intro l
  rw [slice_lamS hQ hI]
  exact hf _

include hI hj in
theorem lamS_trivial (htriv : I.TrivialCoeff) {α β} (hA : I.ActionsOK hQ ρ α β)
    {f : I.Cochain hQ} (hf : f ∈ I.Trivial hQ ρ) : lamS hQ f ∈ pbT :=
  lamS_pbVal hI hQ (trivial_le_pbVal hj (htriv hQ ρ α β hA) hf)

include hI hj in
theorem lamS_mem_inst_Psp (htriv : I.TrivialCoeff) {α β} (hA : I.ActionsOK hQ ρ α β)
    {f : I.Cochain hQ} (hf : f ∈ I.Psp hQ ρ) : lamS hQ f ∈ (inst I).Psp (decFp I.base.p) := by
  rw [inst_Psp hI hj hQ]
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left ⟨a, ha, rfl⟩)
    (Submodule.mem_sup_right (lamS_trivial hI hj hQ htriv hA hb))

include hI hj in
theorem lamS_mem_inst_Nsp (htriv : I.TrivialCoeff) {α β} (hA : I.ActionsOK hQ ρ α β)
    {f : I.Cochain hQ} (hf : f ∈ I.Nsp hQ ρ) : lamS hQ f ∈ (inst I).Nsp (decFp I.base.p) := by
  rw [inst_Nsp hI hj hQ]
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left ⟨a, ha, rfl⟩)
    (Submodule.mem_sup_right (lamS_trivial hI hj hQ htriv hA hb))

include hI hj in
/-- **Injectivity.** `H^1(Q, B) → Hom(V_Q, B)` is injective: a homomorphism modulo `P_B` whose
image lies in the denominator of the instance lies in `P`. -/
theorem mem_Psp_of_lamS_mem (htriv : I.TrivialCoeff) {α β} (hA : I.ActionsOK hQ ρ α β)
    {z : I.Cochain hQ} (hz : z ∈ homMod I hQ) (h : lamS hQ z ∈ (inst I).Psp (decFp I.base.p)) :
    z ∈ I.Psp hQ ρ := by
  rw [inst_Psp hI hj hQ] at h
  obtain ⟨_, ⟨π, hπ, rfl⟩, t, ht, hsum⟩ := Submodule.mem_sup.1 h
  have hπP : π ∈ I.Psp hQ ρ := Submodule.mem_sup_left hπ
  have hd : z - π ∈ pbVal I hQ := by
    refine pbVal_of_homMod hj (sub_mem hz (Psp_le_homMod hI hj (htriv hQ ρ α β hA) hA hπP))
      fun l => ?_
    have e : lamS hQ (z - π) = t := by rw [map_sub, ← hsum]; abel
    have := ht l
    rw [← e, slice_lamS hQ hI] at this
    exact this
  have := add_mem hπP (pbVal_le_Psp hd)
  rwa [add_sub_cancel] at this

/-! ### The transporter and the translations -/

include hI hj in
theorem decVec_inst_x : decVec (decFp I.base.p) (inst I).D (inst I).x =
    lamS hQ (I.decCochain hQ I.x) := by
  rw [inst_x, decVec_lamQ hQ hI hj]

include hI hj in
theorem decVec_inst_y : decVec (decFp I.base.p) (inst I).D (inst I).y =
    lamS hQ (I.decCochain hQ I.y) := by
  rw [inst_y, decVec_lamQ hQ hI hj]

include hI hj in
/-- The translations of the instance: `lamS ∘ ĉ`. -/
theorem cocycleOK_lamS (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β)
    {ch : I.base.Γ → I.Cochain hQ} (hch : I.CocycleOK hQ ρ α β ch) :
    (inst I).CocycleOK (decFp I.base.p) (rep' hQ α β) fun g => lamS hQ (ch g) := by
  have hNh := Nsp_le_homMod hI hj (htriv hQ ρ α β hA) hA
  refine ⟨fun g => lamS_mem_inst_Nsp hI hj hQ htriv hA (hch.1 g), fun g h => ?_, ?_⟩
  · have h1 := lamS_mem_inst_Psp hI hj hQ htriv hA (hch.2.1 g h)
    have h2 := lamS_act_sub_mem hI hQ hA g (hNh (hch.1 h))
    have h2' : lamS hQ (I.act hQ α β g (ch h)) - (inst I).L (rep' hQ α β) g *ᵥ lamS hQ (ch h) ∈
        (inst I).Psp (decFp I.base.p) := by
      rw [inst_Psp hI hj hQ]; exact Submodule.mem_sup_right h2
    have := add_mem h1 h2'
    have key : ∀ a b c d : Fin (inst I).D → ZMod I.base.p, a - (b + c) + (c - d) = a - (b + d) := by
      intros; abel
    simp only [map_sub, map_add, key] at this
    exact this
  · intro j hjl σ hσ
    have hjl' : j < I.base.Γgens.length := hjl
    have e : (inst I).c.getD j [] = lamQ I.base.p I.base.Q (dimZ I.x) (I.c.getD j []) := by
      rw [inst_c, List.getD_eq_getElem _ _ (by simpa using hjl')]
      simp
    rw [e, decVec_lamQ hQ hI hj, ← map_sub]
    exact lamS_mem_inst_Psp hI hj hQ htriv hA (hch.2.2 j hjl' σ hσ)

include hI hj in
/-- **The transporters agree.** -/
theorem inst_trans_eq (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β)
    {ch : I.base.Γ → I.Cochain hQ} (hch : I.CocycleOK hQ ρ α β ch) :
    (inst I).Trans (decFp I.base.p) (rep' hQ α β) (fun g => lamS hQ (ch g)) =
      I.Trans hQ ρ α β ch := by
  have hNh := Nsp_le_homMod hI hj (htriv hQ ρ α β hA) hA
  have hsub := hI.subquotient ρ α β hA
  ext σ
  simp only [QTMTInst.Trans, CohomTransInst.Trans, Set.mem_ofPred_eq]
  refine exists_congr fun g => and_congr_right fun _ => ?_
  rw [decVec_inst_x hI hj hQ, decVec_inst_y hI hj hQ]
  set X := I.decCochain hQ I.x
  set Y := I.decCochain hQ I.y
  have hz : I.act hQ α β g X + ch g - Y ∈ I.Nsp hQ ρ :=
    sub_mem (add_mem (hsub.2.2.1 g X hsub.2.2.2.2.2.1) (hch.1 g)) hsub.2.2.2.2.2.2
  have hdiff := lamS_act_sub_mem hI hQ hA g (hNh hsub.2.2.2.2.2.1)
  have hdiff' : lamS hQ (I.act hQ α β g X) - (inst I).L (rep' hQ α β) g *ᵥ lamS hQ X ∈
      (inst I).Psp (decFp I.base.p) := by
    rw [inst_Psp hI hj hQ]; exact Submodule.mem_sup_right hdiff
  have e : lamS hQ (I.act hQ α β g X + ch g - Y) =
      ((inst I).L (rep' hQ α β) g *ᵥ lamS hQ X + lamS hQ (ch g) - lamS hQ Y) +
        (lamS hQ (I.act hQ α β g X) - (inst I).L (rep' hQ α β) g *ᵥ lamS hQ X) := by
    simp only [map_sub, map_add]; abel
  constructor
  · intro h
    exact mem_Psp_of_lamS_mem hI hj hQ htriv hA (hNh hz) (e ▸ add_mem h hdiff')
  · intro h
    have := sub_mem (lamS_mem_inst_Psp hI hj hQ htriv hA h) hdiff'
    rwa [e, add_sub_cancel_right] at this

/-! ### Validity of the instance -/

omit [Fact I.base.p.Prime] in
/-- Two homomorphisms on a listed group with the same values on the generators agree. -/
theorem homOnGens_unique {m : ℕ} {gens : List (List ℕ)} {M : Type*} [Monoid M] {vals : List M}
    {φ ψ : genGroup m gens →* M} (hφ : HomOnGens gens vals φ) (hψ : HomOnGens gens vals ψ) :
    φ = ψ := by
  ext ⟨x, hx⟩
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hrep⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact (hφ j hj x hrep).trans (hψ j hj x hrep).symm
  | one => exact (map_one φ).trans (map_one ψ).symm
  | mul x y hx hy ihx ihy =>
    show φ (⟨x, hx⟩ * ⟨y, hy⟩) = ψ (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]
  | inv x hx ih =>
    show φ (⟨x, hx⟩⁻¹) = ψ (⟨x, hx⟩⁻¹)
    calc φ (⟨x, hx⟩⁻¹) = φ (⟨x, hx⟩⁻¹) * (ψ ⟨x, hx⟩ * ψ (⟨x, hx⟩⁻¹)) := by
          rw [← map_mul ψ, mul_inv_cancel, map_one, mul_one]
      _ = (φ (⟨x, hx⟩⁻¹) * φ ⟨x, hx⟩) * ψ (⟨x, hx⟩⁻¹) := by rw [ih, mul_assoc]
      _ = ψ (⟨x, hx⟩⁻¹) := by rw [← map_mul φ, inv_mul_cancel, map_one, one_mul]

omit [Fact I.base.p.Prime] in
include hI in
theorem inst_factors : ∀ c ∈ (inst I).shape, ∀ f ∈ c, f.idx < (inst I).dims.length := by
  rw [inst_shape, inst_dims]
  intro c hc f hf
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
  simp only [List.length_append, List.length_singleton]
  rcases List.mem_append.1 hf with hf | hf
  · have := (hI.factors c0 hc0 f hf).1; omega
  · rw [List.mem_singleton.1 hf]; simp [f0]

omit [Fact I.base.p.Prime] in
include hI in
theorem L_congr {K : Type*} [CommRing K] {dec : FElt → K}
    {ρ1 ρ2 : (i : ℕ) → (inst I).H →* Matrix (Fin ((inst I).d i)) (Fin ((inst I).d i)) K}
    (h1 : (inst I).RepOK dec ρ1) (h2 : (inst I).RepOK dec ρ2) (h : (inst I).H) :
    (inst I).L ρ1 h = (inst I).L ρ2 h :=
  shapeMat_congr _ _ _ _ _ fun c hc f hf => by
    rw [homOnGens_unique (h1 f.idx (inst_factors hI c hc f hf))
      (h2 f.idx (inst_factors hI c hc f hf))]

omit [Fact I.base.p.Prime] in
theorem inst_field_deg : (inst I).field.deg = 1 := rfl

theorem wf_entry (A : FMat) (i j : ℕ) : FpLA.entry I.base.p A i j < I.base.p :=
  Nat.mod_lt _ (Fact.out : I.base.p.Prime).pos

include hI hj in
theorem wf_lamQ (fL : List FVec) :
    WellFormedVec I.base.p (inst I).field.deg (inst I).D (lamQ I.base.p I.base.Q (dimZ I.x) fL) := by
  refine ⟨by simp [lamQ, lam, dimZ_eq hI hj, inst_D hI], fun e he => ?_⟩
  simp only [lamQ, lam, List.mem_map, List.mem_range] at he
  obtain ⟨k, -, rfl⟩ := he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact wf_entry _ _ _⟩

include hI hj in
theorem wf_pbTensor : ∀ v ∈ pbTensor I.base.p (dimZ I.x) (rk I.base.p I.base.Q) I.PB,
    WellFormedVec I.base.p (inst I).field.deg (inst I).D v := by
  intro v hv
  simp only [pbTensor, List.mem_map, List.mem_range] at hv
  obtain ⟨t, -, rfl⟩ := hv
  refine ⟨by simp [dimZ_eq hI hj, inst_D hI], fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨k, -, rfl⟩ := he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha]
  split_ifs
  · exact wf_entry _ _ _
  · exact (Fact.out : I.base.p.Prime).pos

theorem wf_reps : ∀ r ∈ (inst I).reps, r.length = (inst I).dims.length ∧
    ∀ i < (inst I).dims.length,
      WellFormedMat (inst I).field.p (inst I).field.deg ((inst I).d i) ((inst I).d i) (r.getD i []) := by
  intro row hrow
  rw [inst_reps] at hrow
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hrow
  refine ⟨by simp [repsAt, inst_dims], fun i hi => ?_⟩
  rw [inst_dims, List.length_append, List.length_singleton] at hi
  have hp := (Fact.out : I.base.p.Prime)
  have sq : ∀ (n : ℕ) (F : ℕ → ℕ → ℕ), (∀ x y, F x y < I.base.p) →
      WellFormedMat I.base.p 1 n n ((List.range n).map fun x => (List.range n).map fun y => [F x y]) := by
    intro n F hF
    refine ⟨by simp, fun row hrow => ?_⟩
    simp only [List.mem_map, List.mem_range] at hrow
    obtain ⟨x, -, rfl⟩ := hrow
    refine ⟨by simp, fun e he => ?_⟩
    simp only [List.mem_map, List.mem_range] at he
    obtain ⟨y, -, rfl⟩ := he
    exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact hF x y⟩
  rcases Nat.lt_or_ge i I.dims.length with hlt | hge
  · have e : (repsAt I.base.p I.base.Q I.dims I.alphaΓ I.base.βgens g).getD i [] =
        if g < I.alphaΓ.length then normMat I.base.p (I.dims.getD i 0) (matAt I.alphaΓ g i)
        else idMat (I.dims.getD i 0) := by
      rw [repsAt, List.getD_append _ _ _ _ (by simpa using hlt),
        List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range]
    rw [e, inst_d_lt I hlt]
    split_ifs
    · exact sq _ _ fun x y => wf_entry _ _ _
    · exact sq _ _ fun x y => by split_ifs <;> [exact hp.one_lt; exact hp.pos]
  · have his : i = I.dims.length := by omega
    subst his
    rw [inst_d_s]
    have e : (repsAt I.base.p I.base.Q I.dims I.alphaΓ I.base.βgens g).getD I.dims.length [] =
        repV I.base.p (homBasis I.base.p I.base.Q)
          (dualElts I.base.p I.base.Q.length (homBasis I.base.p I.base.Q)) (I.base.βgens.getD g []) := by
      simp [repsAt]
    rw [e]
    exact sq _ _ fun x y => wf_entry _ _ _

include hI hj in
theorem inst_invariant (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β) (h : I.base.Γ) :
    ((inst I).Nsp (decFp I.base.p)).map (Matrix.toLin' ((inst I).L (rep' hQ α β) h)) ≤
        (inst I).Nsp (decFp I.base.p) ∧
      ((inst I).Psp (decFp I.base.p)).map (Matrix.toLin' ((inst I).L (rep' hQ α β) h)) ≤
        (inst I).Psp (decFp I.base.p) := by
  have hsub := hI.subquotient ρ α β hA
  have hNh := Nsp_le_homMod hI hj (htriv hQ ρ α β hA) hA
  have key : ∀ (S : Submodule (ZMod I.base.p) (I.Cochain hQ)) (L : List (List FVec)),
      Submodule.span (ZMod I.base.p) {f | ∃ g ∈ L, I.decCochain hQ g = f} ≤ S → S ≤ I.Nsp hQ ρ →
      (∀ f ∈ S, I.act hQ α β h f ∈ S) →
      (∀ f ∈ S, lamS hQ f ∈ (Submodule.span (ZMod I.base.p) {f | ∃ g ∈ L, I.decCochain hQ g = f}).map
        (lamS hQ) ⊔ pbT) →
      ((Submodule.span (ZMod I.base.p) {f | ∃ g ∈ L, I.decCochain hQ g = f}).map (lamS hQ) ⊔
        pbT).map (Matrix.toLin' ((inst I).L (rep' hQ α β) h)) ≤
        (Submodule.span (ZMod I.base.p) {f | ∃ g ∈ L, I.decCochain hQ g = f}).map (lamS hQ) ⊔ pbT := by
    intro S L hLS hSN hSact hSlam
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨_, ⟨f, hf, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hv
    rw [Matrix.toLin'_apply, Matrix.mulVec_add]
    refine add_mem ?_ (Submodule.mem_sup_right (pbT_invariant hI hQ hA h ht))
    have e : (inst I).L (rep' hQ α β) h *ᵥ lamS hQ f = lamS hQ (I.act hQ α β h f) -
        (lamS hQ (I.act hQ α β h f) - (inst I).L (rep' hQ α β) h *ᵥ lamS hQ f) := by abel
    rw [e]
    exact sub_mem (hSlam _ (hSact f (hLS hf)))
      (Submodule.mem_sup_right (lamS_act_sub_mem hI hQ hA h (hNh (hSN (hLS hf)))))
  constructor
  · rw [inst_Nsp hI hj hQ]
    refine key _ I.N le_sup_left le_rfl (fun f hf => hsub.2.2.1 h f hf) fun f hf => ?_
    rw [← inst_Nsp hI hj hQ]
    exact lamS_mem_inst_Nsp hI hj hQ htriv hA hf
  · rw [inst_Psp hI hj hQ]
    refine key _ I.P le_sup_left hsub.2.1 (fun f hf => hsub.2.2.2.1 h f hf) fun f hf => ?_
    rw [← inst_Psp hI hj hQ]
    exact lamS_mem_inst_Psp hI hj hQ htriv hA hf

end H1Triv

open H1Triv in
/-- **`def:QTMT-deg3` holds for the instance** (`def:QTMT-deg3`, `group:degree-one`): the arguments of `Z_B`
and `V_Q`, of total dimension `d + r` with `p^r ≤ |Q|` (`pow_rk_le`), so that
`budget · |Q| ≥ p^{d + r}`; the tensor module `Z_B ⊗ V_Q^*` of degree at most `2 + 1 = 3`; and
the subspaces, translations and points of `lamS`. -/
theorem H1Triv.inst_valid {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 1)
    (htriv : I.TrivialCoeff) : ThreeTensor.def_QTMT_deg3 (inst I) := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  obtain ⟨ρ, α, β, hA⟩ := hI.actions
  have hQ := hI.base.table
  have hsub := hI.subquotient ρ α β hA
  refine ⟨hI.base.prime, rfl, ?_⟩
  exact
    { perms := hI.base.perms
      reps_len := by simp [inst_reps, inst_gens]
      reps_wf := wf_reps
      rep := ⟨rep' hQ α β, rep'_repOK hQ α β hA⟩
      factors := inst_factors hI
      degree := by
        rw [degree_le_iff, inst_shape]
        intro c hc
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
        have := (degree_le_iff _ _).1 (hI.degree hj) c0 hc0
        simp only [List.length_append, List.length_singleton]
        omega
      vecs_wf := by
        intro v hv
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, inst_P, inst_N,
          inst_c, inst_x, inst_y, List.mem_map, List.mem_range] at hv
        rcases hv with ((((⟨g, -, rfl⟩ | hv) | ⟨g, -, rfl⟩ | hv) | ⟨g, -, rfl⟩) | rfl | rfl)
        all_goals first
          | exact wf_lamQ hI hj _
          | exact wf_pbTensor hI hj _ hv
      P_le_N := by
        show (inst I).Psp (decFp I.base.p) ≤ (inst I).Nsp (decFp I.base.p)
        rw [inst_Psp hI hj hQ]
        refine sup_le ?_ ?_
        · rintro _ ⟨f, hf, rfl⟩
          exact lamS_mem_inst_Nsp hI hj hQ htriv hA (hsub.2.1 (Submodule.mem_sup_left hf))
        · rw [inst_Nsp hI hj hQ]; exact le_sup_right
      invariant := fun ρ'' h'' h => by
        rw [L_congr hI h'' (rep'_repOK hQ α β hA)]
        exact inst_invariant hI hj hQ htriv hA h
      cocycle := fun ρ'' h'' => by
        obtain ⟨ch, hch⟩ := hsub.2.2.2.2.1
        refine ⟨fun g => lamS hQ (ch g), ?_⟩
        have := cocycleOK_lamS hI hj hQ htriv hA hch
        refine ⟨this.1, fun g h => ?_, this.2.2⟩
        rw [L_congr hI h'' (rep'_repOK hQ α β hA)]
        exact this.2.1 g h
      x_mem := by
        show decVec (decFp I.base.p) _ _ ∈ (inst I).Nsp (decFp I.base.p)
        rw [decVec_inst_x hI hj hQ]
        exact lamS_mem_inst_Nsp hI hj hQ htriv hA hsub.2.2.2.2.2.1
      y_mem := by
        show decVec (decFp I.base.p) _ _ ∈ (inst I).Nsp (decFp I.base.p)
        rw [decVec_inst_y hI hj hQ]
        exact lamS_mem_inst_Nsp hI hj hQ htriv hA hsub.2.2.2.2.2.2
      budget := by
        rw [inst_field_deg, one_mul, inst_dims, List.sum_append, List.sum_singleton, pow_add,
          inst_budget]
        exact Nat.mul_le_mul hI.budget (pow_rk_le (p := I.base.p) hQ) }

/-- **Degree one with trivial coefficients** (`group:h1-transport`, in the proof of
`group:h1-transport`). When the table group acts trivially on the coefficients, complete affine
transport on subquotients of `H^1(Q, B)` is polynomial-time: `H^1(Q, B) = Hom(V_Q, B)` embeds
equivariantly into the degree-3 tensor module `Z_B ⊗ V_Q^*`, `V_Q = Q/[Q, Q]Q^p`, of total
argument dimension `d + dim V_Q ≤ d + log_p |Q|`, and one call of `thm:deg3` computes the
transporter. No `p`-group hypothesis is needed. -/
theorem solvesCohom_one_trivialCoeff : SolvesCohom 1 CohomTransInst.TrivialCoeff := by
  obtain ⟨deg3, hpoly, hspec⟩ := ThreeTensor.thm_deg3
  refine ⟨fun I => deg3 (H1Triv.inst I), hpoly.comp inst_polyTime, ?_⟩
  intro I hI hj htriv hQ ρ α β hA ch hch
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  have := hspec (H1Triv.inst I) (H1Triv.inst_valid hI hj htriv) (H1Triv.rep' hQ α β)
    (H1Triv.rep'_repOK hQ α β hA) _ (H1Triv.cocycleOK_lamS hI hj hQ htriv hA hch)
  rwa [show (H1Triv.inst I).Trans (decFp (H1Triv.inst I).field.p) (H1Triv.rep' hQ α β)
      (fun g => H1Triv.lamS hQ (ch g)) = I.Trans hQ ρ α β ch from
    H1Triv.inst_trans_eq hI hj hQ htriv hA hch] at this

end GroupIso.GroupIsoSec.CohomAlg
