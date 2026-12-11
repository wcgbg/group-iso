import GroupIso.ThreeTensor.Alg3.CubicTgtJ
import GroupIso.Deg2.W4Bridge.NatIrred

/-!
# The cubic targets of `cubic:detection`: validity

`tgt_valid`: on a valid `HeadInst`, every target is a valid instance of
`cubic:pairing-transport`. The budget `p^(Σ dim X_i + Σ dim B_i) ≤ budget^6`
comes from the dimension bound `natural_forms_finrank` on the spaces of invariant forms (`tensor:defining-fields-prime-field-pairing-coordinates`: "each nonzero `B_i` is a one-dimensional space over the relevant intertwiner field
`K_i`, so `Σ_i dim_{F_p} B_i = O(d)`"): Schur's bound `finrank_inv_le` (with
`contra_irreducible` for dual slots), from the irreducibility of the natural modules over `F_p`,
`natural_module_irreducible` (proved from `GroupIso.W4Bridge.natActD_addIrreducible`).
-/

namespace GroupIso.W4Cubic

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.GroupIsoSec.CohomAlg2

/-! ### Invariant forms between two slots -/

section Forms

variable (y : HeadInst)

/-- The `Ĥ`-invariant bilinear forms on `X_{s₁} × X_{s₂}`: the matrices `β` with
`σ₁(g)ᵀ β σ₂(g) = β`, `σ_i = slotHom ρN s_i`. -/
def invForms (ρN : NatRep y) (s₁ s₂ : Slot) :
    Submodule (ZMod y.p) (Matrix (Fin (y.nd s₁.1)) (Fin (y.nd s₂.1)) (ZMod y.p)) where
  carrier := {β | ∀ g, (slotHom y ρN s₁ g)ᵀ * β * slotHom y ρN s₂ g = β}
  add_mem' {β β'} hβ hβ' g := by rw [Matrix.mul_add, Matrix.add_mul, hβ g, hβ' g]
  zero_mem' g := by simp
  smul_mem' c β hβ g := by rw [Matrix.mul_smul, Matrix.smul_mul, hβ g]

/-- **The natural modules are irreducible over `F_p`** (elementary: `tensor:defining-fields-prime-field-pairing-coordinates`, where
"each nonzero `B_i` is a one-dimensional space over the relevant intertwiner field" uses it; the
paper states the absolute irreducibility of the natural modules at `thm:large-component`). For a valid
head instance, the natural module `X_k` of `Ĥ` has no `Ĥ`-invariant `F_p`-subspace other than `0`
and `X_k`.

Proved: by `HeadInst.Valid.classical`, `X_k` is, up to an additive isomorphism `e_k`, the natural
module `K^n` of a factor of an explicit central product in the stable range (`SL`, `SU`, `Sp` or
`Ω`, `n ≥ 64`) or its dual, with the same transformations for `Ĥ` and for the cover; the image
under `e_k` of an invariant subspace is an invariant additive subgroup, hence `0` or everything by
`GroupIso.W4Bridge.natActD_addIrreducible` (irreducibility over `F_p`, from root elements). -/
theorem natural_module_irreducible (hy : y.Valid) {ρN : NatRep y} (hρN : y.NatRepOK ρN) {k : ℕ}
    (hk : k < y.natDims.length) (U : Submodule (ZMod y.p) (Fin (y.nd k) → ZMod y.p))
    (hU : ∀ g, ∀ u ∈ U, ρN k g *ᵥ u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  obtain ⟨cp, hcp, hst, hOK⟩ := hy.classical
  obtain ⟨fac, dual, e, hsurj, -⟩ := hOK ρN hρN
  let k' : Fin y.natDims.length := ⟨k, hk⟩
  let W : AddSubgroup (Fin (cp.factors[fac k']).n → (cp.factors[fac k']).K) :=
    U.toAddSubgroup.map (e k').toAddMonoidHom
  have hW : ∀ x : cp.Cover, ∀ w ∈ W, Deg2.Alg.natActD cp (fac k') (dual k') x *ᵥ w ∈ W := by
    rintro x _ ⟨u, hu, rfl⟩
    obtain ⟨g, hg⟩ := hsurj x
    refine ⟨ρN k g *ᵥ u, hU g u hu, ?_⟩
    exact hg k' u
  rcases W4Bridge.natActD_addIrreducible cp hcp hst (fac k') (dual k') W hW with h | h
  · left
    rw [eq_bot_iff]
    intro u hu
    have hmem : (e k') u ∈ W := ⟨u, hu, rfl⟩
    rw [h, AddSubgroup.mem_bot] at hmem
    exact (Submodule.mem_bot _).2 ((e k').map_eq_zero_iff.1 hmem)
  · right
    rw [eq_top_iff]
    intro u _
    have hmem : (e k') u ∈ W := h ▸ AddSubgroup.mem_top _
    obtain ⟨u', hu', he⟩ := hmem
    rwa [(e k').injective he] at hu'

/-- The contragredient of an irreducible matrix representation is irreducible: the orthogonal
complement of an invariant subspace for `g ↦ σ(g⁻¹)ᵀ` is invariant for `σ`. -/
theorem contra_irreducible {K H : Type*} [Field K] [Group H] {n : ℕ}
    (σ : H →* Matrix (Fin n) (Fin n) K)
    (hσ : ∀ U : Submodule K (Fin n → K), (∀ g, ∀ u ∈ U, σ g *ᵥ u ∈ U) → U = ⊥ ∨ U = ⊤)
    (U : Submodule K (Fin n → K)) (hU : ∀ g, ∀ u ∈ U, (σ g⁻¹)ᵀ *ᵥ u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  let Uperp : Submodule K (Fin n → K) :=
    { carrier := {w | ∀ u ∈ U, w ⬝ᵥ u = 0}
      add_mem' := fun {w w'} hw hw' u hu => by rw [add_dotProduct, hw u hu, hw' u hu, add_zero]
      zero_mem' := fun u _ => zero_dotProduct u
      smul_mem' := fun c w hw u hu => by rw [smul_dotProduct, hw u hu, smul_zero] }
  have hperp : ∀ g, ∀ w ∈ Uperp, σ g *ᵥ w ∈ Uperp := by
    intro g w hw u hu
    have hgu : (σ g)ᵀ *ᵥ u ∈ U := by
      have := hU g⁻¹ u hu
      rwa [inv_inv] at this
    rw [← vecMul_transpose, ← dotProduct_mulVec]
    exact hw _ hgu
  rcases hσ Uperp hperp with h | h
  · right
    by_contra hne
    obtain ⟨f, hf0, hUf⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.2 hne)
    let w : Fin n → K := fun i => f fun j => if i = j then 1 else 0
    have hw : ∀ u, w ⬝ᵥ u = f u := fun u => by
      rw [LinearMap.pi_apply_eq_sum_univ f u, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, mul_comm]
    have hwU : w ∈ Uperp := fun u hu => by rw [hw]; exact hUf hu
    rw [h] at hwU
    have hw0 : w = 0 := (Submodule.mem_bot K).1 hwU
    apply hf0
    apply LinearMap.ext
    intro u
    rw [← hw, hw0, zero_dotProduct, LinearMap.zero_apply]
  · left
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    funext i
    have : (Pi.single i 1 : Fin n → K) ∈ Uperp := h ▸ Submodule.mem_top
    have h1 := this u hu
    rw [single_one_dotProduct] at h1
    exact h1

/-- **Schur's bound for invariant forms**: if `σ₁` is irreducible, a space of forms `β` with
`σ₁(g)ᵀ β σ₂(g) = β` has dimension at most `n₂`, since `β ↦ βᵀ u` is injective for `u ≠ 0` (an
invariant form vanishing at `u` vanishes on the submodule generated by `u`). -/
theorem finrank_inv_le {K H : Type*} [Field K] [Group H] {n₁ n₂ : ℕ}
    (σ₁ : H →* Matrix (Fin n₁) (Fin n₁) K) (σ₂ : H →* Matrix (Fin n₂) (Fin n₂) K)
    (hirr : ∀ U : Submodule K (Fin n₁ → K), (∀ g, ∀ u ∈ U, σ₁ g *ᵥ u ∈ U) → U = ⊥ ∨ U = ⊤)
    (S : Submodule K (Matrix (Fin n₁) (Fin n₂) K)) (hS : ∀ β ∈ S, ∀ g, (σ₁ g)ᵀ * β * σ₂ g = β) :
    Module.finrank K S ≤ n₂ := by
  rcases Nat.eq_zero_or_pos n₁ with hn | hn
  · have hsub : Subsingleton S := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      ext i
      exact absurd i.2 (by omega)
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  let u : Fin n₁ → K := Pi.single ⟨0, hn⟩ 1
  have hu : u ≠ 0 := fun h => by
    have := congrFun h ⟨0, hn⟩
    simp [u] at this
  let Φ : S →ₗ[K] (Fin n₂ → K) :=
    { toFun := fun β => (β : Matrix (Fin n₁) (Fin n₂) K)ᵀ *ᵥ u
      map_add' := fun a b => by simp [Matrix.transpose_add, Matrix.add_mulVec]
      map_smul' := fun c a => by simp [Matrix.transpose_smul, Matrix.smul_mulVec] }
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro β hβ
    have hβ' : (β : Matrix (Fin n₁) (Fin n₂) K)ᵀ *ᵥ u = 0 := hβ
    have key : ∀ g, (β : Matrix (Fin n₁) (Fin n₂) K)ᵀ * σ₁ g =
        (σ₂ g⁻¹)ᵀ * (β : Matrix (Fin n₁) (Fin n₂) K)ᵀ := by
      intro g
      have h1 := congrArg Matrix.transpose (hS β β.2 g)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at h1
      calc (β : Matrix (Fin n₁) (Fin n₂) K)ᵀ * σ₁ g
          = (σ₂ g⁻¹)ᵀ * ((σ₂ g)ᵀ * ((β : Matrix (Fin n₁) (Fin n₂) K)ᵀ * σ₁ g)) := by
            rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one,
              Matrix.transpose_one, Matrix.one_mul]
        _ = (σ₂ g⁻¹)ᵀ * (β : Matrix (Fin n₁) (Fin n₂) K)ᵀ := by rw [h1]
    let U : Submodule K (Fin n₁ → K) := LinearMap.ker (Matrix.toLin' (β : Matrix (Fin n₁) (Fin n₂) K)ᵀ)
    have hUinv : ∀ g, ∀ x ∈ U, σ₁ g *ᵥ x ∈ U := by
      intro g x hx
      have hx' : (β : Matrix (Fin n₁) (Fin n₂) K)ᵀ *ᵥ x = 0 := hx
      show (β : Matrix (Fin n₁) (Fin n₂) K)ᵀ *ᵥ (σ₁ g *ᵥ x) = 0
      rw [Matrix.mulVec_mulVec, key, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero]
    rcases hirr U hUinv with h | h
    · exact absurd ((Submodule.eq_bot_iff U).1 h u hβ') hu
    · have hT : (β : Matrix (Fin n₁) (Fin n₂) K)ᵀ = 0 := by
        have : Matrix.toLin' (β : Matrix (Fin n₁) (Fin n₂) K)ᵀ = 0 :=
          LinearMap.ker_eq_top.1 h
        exact Matrix.toLin'.injective (by rw [this, map_zero])
      ext i j
      have := congrFun (congrFun hT j) i
      simpa using this
  have := LinearMap.finrank_le_finrank_of_injective hΦ
  rwa [Module.finrank_fin_fun] at this

/-- **The spaces of invariant forms are small** (`tensor:defining-fields-prime-field-pairing-coordinates`: `Σ_i dim_{F_p} B_i = O(d)`).
For a valid head instance, the invariant bilinear forms on two natural or dual modules
`X_{s₁} × X_{s₂}` of `Ĥ` form a space of `F_p`-dimension at most `dim X_{s₂}`: by Schur's bound
(`finrank_inv_le`), since `X_{s₁}` is irreducible (`natural_module_irreducible`, and
`contra_irreducible` for a dual slot). -/
theorem natural_forms_finrank (hy : y.Valid) {ρN : NatRep y} (hρN : y.NatRepOK ρN) {s₁ s₂ : Slot}
    (h₁ : s₁.1 < y.natDims.length) :
    Module.finrank (ZMod y.p) (invForms y ρN s₁ s₂) ≤ y.nd s₂.1 := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  refine finrank_inv_le (slotHom y ρN s₁) (slotHom y ρN s₂) ?_ _ fun β hβ g => hβ g
  intro U hU
  obtain ⟨k, b⟩ := s₁
  cases b
  · exact natural_module_irreducible y hy hρN h₁ U fun g u hu => by
      have := hU g u hu
      rwa [slotHom_apply] at this
  · exact contra_irreducible (ρN k) (natural_module_irreducible y hy hρN h₁) U fun g u hu => by
      have := hU g u hu
      rwa [slotHom_apply] at this

end Forms

variable {y : HeadInst} {τ : Trip}

/-! ### Small facts -/

section Small

variable {p : ℕ} [Fact p.Prime]

theorem decVec_unitN' {n s : ℕ} (hs : s < n) :
    decVec (decFp p) n (unitN p n s) = Pi.single ⟨s, hs⟩ 1 := by
  funext t
  simp only [decVec, unitN]
  rw [getD_map_range _ _ t.2, decFp_singleton, cast_md, Pi.single_apply]
  by_cases h : (t : ℕ) = s
  · rw [ite_eq_left (Fin.ext h), show ((t : ℕ) == s) = true from beq_iff_eq.2 h]; simp
  · rw [ite_eq_right (fun h' => h (congrArg Fin.val h')),
      show ((t : ℕ) == s) = false from beq_eq_false_iff_ne.2 h]; simp

theorem decVec_zeroN' (n : ℕ) : decVec (decFp p) n (zeroN p n) = 0 := by
  funext t
  simp only [decVec, zeroN, unitN]
  rw [getD_map_range _ _ t.2, decFp_singleton, cast_md,
    show ((t : ℕ) == n) = false from beq_eq_false_iff_ne.2 (by omega)]
  simp

theorem wf_unitN (n s : ℕ) : WellFormedVec p 1 n (unitN p n s) := by
  refine ⟨by simp [unitN], fun e he => ?_⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact md_lt _⟩

theorem spanVecs_unitsN (n : ℕ) : spanVecs (decFp p) n (unitsN p n) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun (ZMod p) (Fin n)).span_eq, spanVecs]
  refine Submodule.span_mono ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨unitN p n t, List.mem_map.2 ⟨t, List.mem_range.2 t.2, rfl⟩, by
    rw [decVec_unitN' t.2, Pi.basisFun_apply]⟩

theorem wf_insVec (ds : List ℕ) (i a : ℕ) (β : FMat) :
    WellFormedVec p 1 (dimT ds) (insVec p ds i a β) := by
  refine ⟨by simp [insVec], fun e he => ?_⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
  refine ⟨rfl, fun x hx => ?_⟩
  rw [List.mem_singleton.1 hx]
  have hp := (Fact.out : p.Prime).pos
  unfold insEnt
  split_ifs <;> first | exact md_lt _ | exact hp

theorem wf_unflatL (r c : ℕ) (v : FVec) : WellFormedMat p 1 r c (unflatL p r c v) := by
  refine ⟨by simp [unflatL], fun row hr => ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact md_lt _⟩

end Small

theorem nd_le_sum {k : ℕ} (hk : k < y.natDims.length) : y.nd k ≤ y.natDims.sum := by
  unfold HeadInst.nd
  rw [List.getD_eq_getElem _ _ hk]
  exact List.le_sum_of_mem (List.getElem_mem hk)

/-! ### Validity -/

theorem tgt_Nsp_eq (hy : y.Valid) :
    (tgtInst y τ).base.Nsp (decFp (tgtInst y τ).p) = ⊤ := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  show spanVecs (decFp y.p) (tgtInst y τ).base.D (unitsN y.p (dimT (tdims y.natDims τ))) = ⊤
  rw [tgt_D, spanVecs_unitsN]

theorem tgt_Psp_le (hy : y.Valid) :
    (tgtInst y τ).base.Psp (decFp (tgtInst y τ).p) ≤ (tgtInst y τ).base.Nsp (decFp (tgtInst y τ).p) := by
  rw [tgt_Nsp_eq hy]
  exact le_top

theorem tgt_Bsp_eq₀ (hy : y.Valid) {ρN : NatRep y} (hρN : y.NatRepOK ρN)
    (hτ : TripOK y.natDims.length τ) :
    (tgtInst y τ).Bsp 0 ((tgtInst y τ).d 1) ((tgtInst y τ).d 2) = invForms y ρN τ.2.1 τ.2.2 := by
  ext β
  exact tgt_mem_Bsp hy (i := 0) (by norm_num) (tgtRep_repOK τ hy hρN hτ) β

theorem tgt_Bsp_eq₁ (hy : y.Valid) {ρN : NatRep y} (hρN : y.NatRepOK ρN)
    (hτ : TripOK y.natDims.length τ) :
    (tgtInst y τ).Bsp 1 ((tgtInst y τ).d 0) ((tgtInst y τ).d 2) = invForms y ρN τ.1 τ.2.2 := by
  ext β
  exact tgt_mem_Bsp hy (i := 1) (by norm_num) (tgtRep_repOK τ hy hρN hτ) β

theorem tgt_Bsp_eq₂ (hy : y.Valid) {ρN : NatRep y} (hρN : y.NatRepOK ρN)
    (hτ : TripOK y.natDims.length τ) :
    (tgtInst y τ).Bsp 2 ((tgtInst y τ).d 0) ((tgtInst y τ).d 1) = invForms y ρN τ.1 τ.2.1 := by
  ext β
  exact tgt_mem_Bsp hy (i := 2) (by norm_num) (tgtRep_repOK τ hy hρN hτ) β

theorem bud6_ge {p S B : ℕ} (h : p ^ S ≤ B) : p ^ (6 * S) ≤ bud6 B := by
  have e : p ^ (6 * S) = p ^ S * p ^ S * p ^ S * p ^ S * p ^ S * p ^ S := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; ring_nf
  rw [e, bud6]
  gcongr

/-- **Every target is a valid instance of `cubic:pairing-transport`**,
from the dimension bound `natural_forms_finrank`. -/
theorem tgt_valid (hy : y.Valid) (hτ : TripOK y.natDims.length τ) : (tgtInst y τ).Valid := by
  have hpr : y.p.Prime := hy.base.1
  have : Fact y.p.Prime := ⟨hpr⟩
  have : Fact (tgtInst y τ).p.Prime := ⟨hpr⟩
  obtain ⟨ρN, hρN⟩ := hy.natRep
  have hrep := tgtRep_repOK τ hy hρN hτ
  have hS : y.p ^ y.natDims.sum ≤ y.base.budget := hy.natBudget
  have hsum : (tgtInst y τ).base.dims.sum ≤ 3 * y.natDims.sum := by
    show y.nd τ.1.1 + (y.nd τ.2.1.1 + (y.nd τ.2.2.1 + 0)) ≤ _
    have := nd_le_sum hτ.1; have := nd_le_sum hτ.2.1; have := nd_le_sum hτ.2.2; omega
  have hdeg : (tgtInst y τ).base.field.deg = 1 := by
    show y.base.field.deg = 1
    rw [hy.base.2.1]; rfl
  refine ⟨⟨hpr, hy.base.2.1, ?_⟩, le_rfl, rfl, tgt_Nsp_eq hy, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨hy.base.2.2.perms, ?_, ?_, ⟨_, hrep⟩, ?_, ?_, ?_, tgt_Psp_le hy, ?_, ?_, ?_,
      ?_, ?_⟩
    · show (treps y.p y.natDims y.natReps τ).length = _
      rw [treps, List.length_map, hy.natReps_len]
      rfl
    · intro r hr
      obtain ⟨r', -, rfl⟩ := List.mem_map.1 hr
      refine ⟨rfl, fun i hi => ?_⟩
      rw [hdeg]
      have hi' : i < 3 := hi
      interval_cases i
      · exact wf_slotMat _ _ _
      · exact wf_slotMat _ _ _
      · exact wf_slotMat _ _ _
    · intro c hc f hf
      simp only [tgtInst, List.mem_singleton] at hc
      subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp [tgtInst, tdims]
    · show TensorShape.degree [[⟨0, true, 0⟩, ⟨1, true, 0⟩, ⟨2, true, 0⟩]] ≤ 3
      decide
    · intro v hv
      rw [hdeg]
      rw [show (tgtInst y τ).base.D = dimT (tdims y.natDims τ) from tgt_D]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ((hv | hv) | hv) | rfl | rfl
      · obtain ⟨i, -, a, -, β, -, rfl⟩ := mem_insVecs.1 hv
        exact wf_insVec _ _ _ _
      · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hv
        exact wf_unitN _ _
      · simp [tgtInst] at hv
      · exact wf_unitN _ _
      · exact wf_unitN _ _
    · intro ρ hρ h
      refine ⟨by rw [tgt_Nsp_eq hy]; exact le_top, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      rw [tgt_Psp_eq hy] at hv ⊢
      exact tgt_image_invariant h hy hρ v hv
    · intro ρ hρ
      refine ⟨fun _ => 0, fun _ => Submodule.zero_mem _, fun g h => by simp, ?_⟩
      intro j hj σ hσ
      have hc : (tgtInst y τ).base.c = [] := rfl
      convert Submodule.zero_mem _
      funext t
      simp [decVec, decFp, hc]
    · rw [tgt_Nsp_eq hy]; exact Submodule.mem_top
    · rw [tgt_Nsp_eq hy]; exact Submodule.mem_top
    · rw [hdeg, one_mul]
      exact (Nat.pow_le_pow_right hpr.pos (hsum.trans (by omega))).trans (bud6_ge hS)
  · refine ⟨fun β hβ => ?_, fun β hβ => ?_, fun β hβ => ?_⟩ <;>
    · rw [tgt_forms_getD _ (by norm_num)] at hβ
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hβ
      exact wf_unflatL _ _ _
  · intro ρ hρ h
    have key : ∀ (i : ℕ) (hi : i < 3) (β : Matrix (Fin ((tgtInst y τ).base.d (fj i)))
        (Fin ((tgtInst y τ).base.d (fk i))) (ZMod (tgtInst y τ).p)),
        β ∈ (tgtInst y τ).Bsp i ((tgtInst y τ).base.d (fj i)) ((tgtInst y τ).base.d (fk i)) →
        ((ρ (fj i) h)⁻¹)ᵀ * β * (ρ (fk i) h)⁻¹ ∈
          (tgtInst y τ).Bsp i ((tgtInst y τ).base.d (fj i)) ((tgtInst y τ).base.d (fk i)) := by
      intro i hi β hβ
      have hinv := (tgt_mem_Bsp hy hi hρ β).1 hβ h⁻¹
      rw [rho_inv_eq, rho_inv_eq, hinv]
      exact hβ
    exact ⟨key 0 (by norm_num), key 1 (by norm_num), key 2 (by norm_num)⟩
  · rw [tgt_Psp_eq hy]
  · have hB0 : Module.finrank (ZMod (tgtInst y τ).p)
        ((tgtInst y τ).Bsp 0 ((tgtInst y τ).d 1) ((tgtInst y τ).d 2)) ≤ y.nd τ.2.2.1 := by
      rw [tgt_Bsp_eq₀ hy hρN hτ]; exact natural_forms_finrank y hy hρN hτ.2.1
    have hB1 : Module.finrank (ZMod (tgtInst y τ).p)
        ((tgtInst y τ).Bsp 1 ((tgtInst y τ).d 0) ((tgtInst y τ).d 2)) ≤ y.nd τ.2.2.1 := by
      rw [tgt_Bsp_eq₁ hy hρN hτ]; exact natural_forms_finrank y hy hρN hτ.1
    have hB2 : Module.finrank (ZMod (tgtInst y τ).p)
        ((tgtInst y τ).Bsp 2 ((tgtInst y τ).d 0) ((tgtInst y τ).d 1)) ≤ y.nd τ.2.1.1 := by
      rw [tgt_Bsp_eq₂ hy hρN hτ]; exact natural_forms_finrank y hy hρN hτ.1
    have := nd_le_sum hτ.2.2; have := nd_le_sum hτ.2.1
    have hexp : (tgtInst y τ).base.dims.sum +
        Module.finrank (ZMod (tgtInst y τ).p)
          ((tgtInst y τ).Bsp 0 ((tgtInst y τ).d 1) ((tgtInst y τ).d 2)) +
        Module.finrank (ZMod (tgtInst y τ).p)
          ((tgtInst y τ).Bsp 1 ((tgtInst y τ).d 0) ((tgtInst y τ).d 2)) +
        Module.finrank (ZMod (tgtInst y τ).p)
          ((tgtInst y τ).Bsp 2 ((tgtInst y τ).d 0) ((tgtInst y τ).d 1)) ≤ 6 * y.natDims.sum := by
      omega
    exact (Nat.pow_le_pow_right hpr.pos hexp).trans (bud6_ge hS)

end GroupIso.W4Cubic
