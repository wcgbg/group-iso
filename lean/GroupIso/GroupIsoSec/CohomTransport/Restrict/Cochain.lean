import GroupIso.GroupIsoSec.CohomTransport.Sylow

/-!
# Cochains of `group:cohomology-problem`: equivariance and uniqueness of the action data

Mathematical facts about the instances of `group:cohomology-problem` (`CohomTransInst`,
`group:problem-and-main-results`) used to restrict an instance to a subgroup of `Γ`.

* `cobdry_equivariant`, `delta_act` (`group:problem-and-main-results`: "Compatibility makes this action commute
  with the cochain differential"): the action `(g f)(q) = α_g f(β_g⁻¹ q)` of `Γ` commutes with the
  differential, so it preserves the cocycles modulo `P_B` (`isCocycle_act`).
* `isCocycle_add`, `isCocycle_neg`, `isCocycle_zero`: the cocycles modulo `P_B` form a subspace.
* `ch_one_mem`, `ch_inv_mem`: the translations `ĉ` of an affine action satisfy `ĉ_1 ∈ P` and
  `ĉ_{g⁻¹} ≡ -g⁻¹ ĉ_g` modulo `P`.
* `actionsOK_unique`: the action data `ρ, α, β` of a valid instance are determined by their values
  on the generators. So restricting the data to a subgroup gives the only action data of the
  restricted instance.
-/

namespace GroupIso.GroupIsoSec.CohomAlg2

open GroupIso.GroupIsoSec.CohomAlg GroupIso.CayleyTable Matrix

/-! ### The coboundary -/

section Cobdry

variable {G V : Type*} [Group G] [AddCommGroup V]

theorem contractNth_map_mul {n : ℕ} (ψ : G →* G) (k : Fin (n + 1)) (q : Fin (n + 1) → G) :
    (fun t => ψ (Fin.contractNth k (· * ·) q t)) =
      Fin.contractNth k (· * ·) (fun t => ψ (q t)) := by
  funext t
  simp only [Fin.contractNth]
  split_ifs <;> simp [map_mul]

/-- The coboundary commutes with the action `f ↦ A ∘ f ∘ ψ` of a compatible pair
(`A L(ψ q) = L(q) A`). -/
theorem cobdry_equivariant (L : G → V →+ V) (A : V →+ V) (ψ : G →* G)
    (hA : ∀ q v, A (L (ψ q) v) = L q (A v)) {j : ℕ} (f : (Fin j → G) → V) :
    cobdry L (fun q => A (f fun t => ψ (q t))) = fun q => A (cobdry L f fun t => ψ (q t)) := by
  funext q
  simp only [cobdry, map_add, map_sum, map_zsmul, hA]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [contractNth_map_mul]

theorem cobdry_add (L : G → V →+ V) {j : ℕ} (f f' : (Fin j → G) → V) :
    cobdry L (f + f') = cobdry L f + cobdry L f' := by
  funext q
  simp only [cobdry, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  abel

theorem cobdry_neg (L : G → V →+ V) {j : ℕ} (f : (Fin j → G) → V) :
    cobdry L (-f) = -cobdry L f := by
  funext q
  simp only [cobdry, Pi.neg_apply, map_neg, smul_neg, Finset.sum_neg_distrib]
  abel

theorem cobdry_zero (L : G → V →+ V) {j : ℕ} : cobdry L (0 : (Fin j → G) → V) = 0 := by
  funext q
  simp [cobdry]

end Cobdry

/-! ### Cocycles of an instance -/

section Inst

variable {I : CohomTransInst} (hQ : IsGroupTable I.base.Q)
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}

/-- The compatibility of the tensor matrices: `L_g L_{β_g⁻¹ q} = L_q L_g`. -/
theorem LΓ_mul_LQ (hp : I.base.p.Prime) (hA : I.ActionsOK hQ ρ α β) (g : I.base.Γ)
    (q : TableGroup I.base.Q) :
    I.LΓ α g * I.LQ hQ ρ ((β g)⁻¹ q) = I.LQ hQ ρ q * I.LΓ α g := by
  let _ := hQ.group
  have : Fact I.base.p.Prime := ⟨hp⟩
  have key : ∀ k, α k g * ρ k ((β g)⁻¹ q) = ρ k q * α k g := by
    intro k
    rw [hA.2.2.2 k g]
    congr 2
    exact MulEquiv.apply_symm_apply _ q
  show shapeMat I.base.p I.d (fun k => α k g) I.shape *
      shapeMat I.base.p I.d (fun k => ρ k ((β g)⁻¹ q)) I.shape =
    shapeMat I.base.p I.d (fun k => ρ k q) I.shape * shapeMat I.base.p I.d (fun k => α k g) I.shape
  rw [← shapeMat_mul, ← shapeMat_mul]
  congr 1
  funext k
  exact key k

/-- **The action of `Γ` commutes with the differential** (`group:problem-and-main-results`). -/
theorem delta_act (hp : I.base.p.Prime) (hA : I.ActionsOK hQ ρ α β) (g : I.base.Γ)
    (f : I.Cochain hQ) :
    I.δ hQ ρ (I.act hQ α β g f) =
      fun q => I.LΓ α g *ᵥ I.δ hQ ρ f (fun t => (β g)⁻¹ (q t)) := by
  let _ := hQ.group
  have h := cobdry_equivariant (fun q => (Matrix.toLin' (I.LQ hQ ρ q)).toAddMonoidHom)
    (Matrix.toLin' (I.LΓ α g)).toAddMonoidHom ((β g)⁻¹ : TableAut hQ).toMonoidHom
    (fun q v => by
      simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply, MulEquiv.coe_toMonoidHom,
        Matrix.mulVec_mulVec]
      rw [LΓ_mul_LQ hQ hp hA g q]) f
  simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply, MulEquiv.coe_toMonoidHom] at h
  exact h

variable {hQ}

theorem isCocycle_add {f f' : I.Cochain hQ} (hf : I.IsCocycle hQ ρ f)
    (hf' : I.IsCocycle hQ ρ f') : I.IsCocycle hQ ρ (f + f') := by
  let _ := hQ.group
  refine ⟨fun q => add_mem (hf.1 q) (hf'.1 q), fun q => ?_⟩
  have : I.δ hQ ρ (f + f') = I.δ hQ ρ f + I.δ hQ ρ f' := cobdry_add _ f f'
  rw [this]
  exact add_mem (hf.2 q) (hf'.2 q)

theorem isCocycle_neg {f : I.Cochain hQ} (hf : I.IsCocycle hQ ρ f) :
    I.IsCocycle hQ ρ (-f) := by
  let _ := hQ.group
  refine ⟨fun q => neg_mem (hf.1 q), fun q => ?_⟩
  have : I.δ hQ ρ (-f) = -I.δ hQ ρ f := cobdry_neg _ f
  rw [this]
  exact neg_mem (hf.2 q)

theorem isCocycle_zero : I.IsCocycle hQ ρ (0 : I.Cochain hQ) := by
  let _ := hQ.group
  refine ⟨fun q => zero_mem _, fun q => ?_⟩
  have : I.δ hQ ρ (0 : I.Cochain hQ) = 0 := cobdry_zero _
  rw [this]
  exact zero_mem _

theorem mulVec_mem_of_coeff (hI : I.Valid) (hA : I.ActionsOK hQ ρ α β) (g : I.base.Γ)
    {v : I.Vec} : (v ∈ I.NBsp → I.LΓ α g *ᵥ v ∈ I.NBsp) ∧
      (v ∈ I.PBsp → I.LΓ α g *ᵥ v ∈ I.PBsp) := by
  obtain ⟨hN, hP⟩ := (hI.coeff.2 ρ α β hA).2 g
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have := hN ⟨v, hv, rfl⟩
    rwa [Matrix.toLin'_apply] at this
  · have := hP ⟨v, hv, rfl⟩
    rwa [Matrix.toLin'_apply] at this

/-- **The action of `Γ` preserves the cocycles modulo `P_B`.** -/
theorem isCocycle_act (hI : I.Valid) (hA : I.ActionsOK hQ ρ α β) (g : I.base.Γ)
    {f : I.Cochain hQ} (hf : I.IsCocycle hQ ρ f) : I.IsCocycle hQ ρ (I.act hQ α β g f) := by
  refine ⟨fun q => (mulVec_mem_of_coeff hI hA g).1 (hf.1 _), fun q => ?_⟩
  rw [delta_act hQ hI.base.prime hA g f]
  exact (mulVec_mem_of_coeff hI hA g).2 (hf.2 _)

/-! ### Translations -/

theorem act_mem_Psp (hI : I.Valid) (hA : I.ActionsOK hQ ρ α β) (g : I.base.Γ)
    {f : I.Cochain hQ} (hf : f ∈ I.Psp hQ ρ) : I.act hQ α β g f ∈ I.Psp hQ ρ :=
  (hI.subquotient ρ α β hA).2.2.2.1 g f hf

theorem act_zero (g : I.base.Γ) : I.act hQ α β g 0 = 0 := by
  funext q
  simp [CohomTransInst.act]

theorem ch_one_mem (hI : I.Valid) {ch : I.base.Γ → I.Cochain hQ}
    (hch : I.CocycleOK hQ ρ α β ch) : ch 1 ∈ I.Psp hQ ρ := by
  have h := hch.2.1 1 1
  rw [mul_one, act_one hI] at h
  have e : ch 1 - (ch 1 + ch 1) = -ch 1 := by abel
  rw [e] at h
  simpa using neg_mem h

theorem ch_inv_mem (hI : I.Valid) {ch : I.base.Γ → I.Cochain hQ}
    (hch : I.CocycleOK hQ ρ α β ch) (g : I.base.Γ) :
    ch g⁻¹ + I.act hQ α β g⁻¹ (ch g) ∈ I.Psp hQ ρ := by
  have h := hch.2.1 g⁻¹ g
  rw [inv_mul_cancel] at h
  have e : ch g⁻¹ + I.act hQ α β g⁻¹ (ch g) =
      ch 1 - (ch 1 - (ch g⁻¹ + I.act hQ α β g⁻¹ (ch g))) := by abel
  rw [e]
  exact sub_mem (ch_one_mem hI hch) h

end Inst

/-! ### Uniqueness of the action data -/

section Unique

/-- Two monoid homomorphisms from a group that agree on a generating set are equal. -/
theorem monoidHom_eq_of_closure {H M : Type*} [Group H] [Monoid M] {S : Set H}
    (hS : Subgroup.closure S = ⊤) {f f' : H →* M} (h : ∀ s ∈ S, f s = f' s) : f = f' := by
  ext x
  have hx : x ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem s hs => exact h s hs
  | one => rw [map_one, map_one]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]
  | inv a _ ha =>
    calc f a⁻¹ = f a⁻¹ * (f' a * f' a⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = f (a⁻¹ * a) * f' a⁻¹ := by rw [← ha, ← mul_assoc, ← map_mul]
      _ = f' a⁻¹ := by rw [inv_mul_cancel, map_one, one_mul]

/-- Homomorphisms on `genGroup m gens` are determined by their values on the generators. -/
theorem homOnGens_unique {m : ℕ} {M : Type*} [Monoid M] {gens : List (List ℕ)} {vals : List M}
    {f f' : genGroup m gens →* M} (hf : HomOnGens gens vals f) (hf' : HomOnGens gens vals f') :
    f = f' := by
  refine monoidHom_eq_of_closure (Subgroup.closure_closure_coe_preimage
    (k := {σ | ∃ l ∈ gens, PermRep m l σ})) ?_
  rintro ⟨σ, hσ⟩ ⟨l, hl, hrep⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
  exact (hf j hj σ hrep).trans (hf' j hj σ hrep).symm

theorem matrix_subsingleton {R : Type*} {a : ℕ} (ha : a = 0) (A B : Matrix (Fin a) (Fin a) R) :
    A = B := by
  subst ha
  ext i
  exact i.elim0

variable {I : CohomTransInst} {hQ : IsGroupTable I.base.Q}
  {ρ ρ' : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α α' : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β β' : I.base.Γ →* TableAut hQ}

theorem d_eq_zero {k : ℕ} (hk : ¬k < I.dims.length) : I.d k = 0 := by
  simp only [CohomTransInst.d]
  exact List.getD_eq_default _ _ (Nat.le_of_not_lt hk)

/-- **The action data are unique**: `ρ`, `α` and `β` are determined by their values on the
generators of `Q` and of `Γ`. -/
theorem actionsOK_unique (hgens : I.base.QGensOK hQ) (hA : I.ActionsOK hQ ρ α β)
    (hA' : I.ActionsOK hQ ρ' α' β') :
    ρ = ρ' ∧ α = α' ∧ β = β' := by
  let _ := hQ.group
  refine ⟨funext fun k => ?_, funext fun k => ?_, ?_⟩
  · by_cases hk : k < I.dims.length
    · refine monoidHom_eq_of_closure hgens.2 ?_
      rintro x hx
      obtain ⟨r, hr, hxr⟩ := List.mem_iff_getElem.1 (show x.1 ∈ I.base.qgens from hx)
      have hxe : x = ⟨I.base.qgens[r], hxr ▸ x.2⟩ := Fin.ext hxr.symm
      rw [hxe, hA.1 k hk r hr, hA'.1 k hk r hr]
    · exact MonoidHom.ext fun q => matrix_subsingleton (d_eq_zero hk) _ _
  · by_cases hk : k < I.dims.length
    · exact homOnGens_unique (hA.2.1 k hk) (hA'.2.1 k hk)
    · exact MonoidHom.ext fun g => matrix_subsingleton (d_eq_zero hk) _ _
  · refine monoidHom_eq_of_closure (Subgroup.closure_closure_coe_preimage
      (k := {σ | ∃ l ∈ I.base.Γgens, PermRep I.base.m l σ})) ?_
    rintro ⟨σ, hσ⟩ ⟨l, hl, hrep⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    have h1 := hA.2.2.1 j hj σ hrep
    have h2 := hA'.2.2.1 j hj σ hrep
    ext q
    have e1 := h1.2 q
    have e2 := h2.2 q
    exact Fin.ext (e1.symm.trans e2)

end Unique

end GroupIso.GroupIsoSec.CohomAlg2
