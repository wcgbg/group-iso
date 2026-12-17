import GroupIso.Classical.Alg.Cogen.W21Sp.SpFK
import GroupIso.Classical.Alg.Cogen.W21Sp.SpSemi
import GroupIso.Classical.Alg.Cogen.W12.Glue
import GroupIso.Classical.P6bOddImg.Centralizer

/-!
# The square of a symplectic factor: maps from `D(A_ρ)` to `M₂/M₂^D ⊕ T/A`, abstractly

A helper for `W21CogenSp.envCover0_spSquare` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:combined-characteristic-two-action`, `family:representation-reduction`),
namespace `GroupIso.W21CogenSp`. For the square component `V ⊗_{F_2} V` of a symplectic factor
(`SpSq`, `p = 2`) and two target answers `o₁`, `o₂`, where `o₁` receives the module `M` of the
component modulo its fixed vectors (`ι₁`: in the application `M₂/M₂^D` through a component of
degree two of the ambient module) and `o₂` is `T/A` in coordinates `U₂` (`symOut`), the maps

* `w ↦ ι₁(piH M (fK w))` (the injective `I_H = T/Kω`, `family:sp-injectives`, inside `M/M^D`);
* `w ↦ U₂⁻¹(piW S (fK w), 0)` (the injective `I_W = T/A`);
* `w ↦ ι₁(π_b w)` (a section of the semisimple twisted part, the identity maps of the simple twisted
  products, `family:representation-reduction`)

satisfy `W12Cogen.EnvCover0` (`envCover0_of_spSq`). Their common kernel consists of the `w`
vanishing on `𝒜₀` (`b0Dual_jointKer`; `T^D = Kω`, `fixed_T0`) and killed by `1 - e` (the twisted
part has no fixed vector), which are fixed vectors (`fixed_of_lift_zero`): the scalar socle of the
trivial-type injective, the image of the trivial line (`family:representation-reduction`). The fixed vectors are killed
by all the maps.

* `envCover0_sumOut_of`: maps into the two summands of `sumOut` glue;
* `fixed_T0`: the fixed vectors of `T` are `Kω` (the centralizer of `Sp(B)` is the scalars);
* `emb0S`, `psiMS_emb0S`, `emb0S_repM`;
* `envCover0_of_spSq`: the result.

All proved; the cited inputs are those of `SpElem.lean`, `SpSemi.lean`.
-/

namespace GroupIso.W21CogenSp

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL GroupIso.W11Cogen

/-! ### Maps into a direct sum of answers -/

/-- **Maps into the two summands of `sumOut` glue** into maps as in `EnvCover0`. -/
theorem envCover0_sumOut_of (K : ReprRedInst) [Fact K.p.Prime] (o₁ o₂ : ReprRedOut) (s₁ s₂ : ℕ)
    (π₁ : Fin s₁ → DualA K →+ (Fin o₁.modE.dim → ZMod K.p))
    (π₂ : Fin s₂ → DualA K →+ (Fin o₂.modE.dim → ZMod K.p))
    (hn₁ : ∀ k w, π₁ k w ∈ K.numOf o₁.modE) (hn₂ : ∀ k w, π₂ k w ∈ K.numOf o₂.modE)
    (hc₁ : ∀ k, ∀ j < K.gens.length, ∀ g : K.grp, (∀ i : Fin K.t, (((g : K.Amb) i : GL _ _) :
        Matrix _ _ (ZMod K.p)) =
          decMat (decFp K.p) (K.d i) (K.d i) ((K.gens.getD j []).getD i [])) →
      ∀ w, π₁ k (σA K g w) - decMat (decFp K.p) o₁.modE.dim o₁.modE.dim
        (o₁.modE.act.getD j []) *ᵥ π₁ k w ∈ K.denOf o₁.modE)
    (hc₂ : ∀ k, ∀ j < K.gens.length, ∀ g : K.grp, (∀ i : Fin K.t, (((g : K.Amb) i : GL _ _) :
        Matrix _ _ (ZMod K.p)) =
          decMat (decFp K.p) (K.d i) (K.d i) ((K.gens.getD j []).getD i [])) →
      ∀ w, π₂ k (σA K g w) - decMat (decFp K.p) o₂.modE.dim o₂.modE.dim
        (o₂.modE.act.getD j []) *ᵥ π₂ k w ∈ K.denOf o₂.modE)
    (hk : ∀ w, (∀ k, π₁ k w ∈ K.denOf o₁.modE) → (∀ k, π₂ k w ∈ K.denOf o₂.modE) →
      w ∈ AddSubgroup.closure (typeImgs K (σA K)))
    (hf₁ : ∀ k w, (∀ g, σA K g w = w) → π₁ k w ∈ K.denOf o₁.modE)
    (hf₂ : ∀ k w, (∀ g, σA K g w = w) → π₂ k w ∈ K.denOf o₂.modE) :
    EnvCover0 K (sumOut o₁ o₂) := by
  set B := vecBi (R := ZMod K.p) o₁.modE.dim o₂.modE.dim with hB
  let π : Fin (s₁ + s₂) → DualA K →+ (Fin (o₁.modE.dim + o₂.modE.dim) → ZMod K.p) := fun k =>
    Fin.addCases (fun k₁ => B.put₁.comp (π₁ k₁)) (fun k₂ => B.put₂.comp (π₂ k₂)) k
  have hπ₁ : ∀ (k₁ : Fin s₁) w, π (Fin.castAdd s₂ k₁) w = B.put₁ (π₁ k₁ w) := by
    intro k₁ w
    simp only [π, Fin.addCases_left, AddMonoidHom.comp_apply]
  have hπ₂ : ∀ (k₂ : Fin s₂) w, π (Fin.natAdd s₁ k₂) w = B.put₂ (π₂ k₂ w) := by
    intro k₂ w
    simp only [π, Fin.addCases_right, AddMonoidHom.comp_apply]
  have hnum : K.numOf (sumOut o₁ o₂).modI = B.sub (K.numOf o₁.modE) (K.numOf o₂.modE) :=
    numOf_sumQ K o₁.modE o₂.modE
  have hden : K.denOf (sumOut o₁ o₂).modI = B.sub (K.denOf o₁.modE) (K.denOf o₂.modE) :=
    denOf_sumQ K o₁.modE o₂.modE
  refine ⟨s₁ + s₂, π, fun k w => ?_, fun k j hj g hg w => ?_, fun w hw => ?_, fun k w hw => ?_⟩
  · rw [hnum]
    refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
    · erw [hπ₁]
      exact B.put₁_mem_sub (hn₁ k₁ w)
    · erw [hπ₂]
      exact B.put₂_mem_sub (hn₂ k₂ w)
  · change π k (σA K g w) - decMat (decFp K.p) (o₁.modE.dim + o₂.modE.dim)
      (o₁.modE.dim + o₂.modE.dim) ((sumQ o₁.modE o₂.modE).act.getD j []) *ᵥ π k w ∈ _
    rw [hden, decMat_sumQ_act]
    refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
    · erw [hπ₁, hπ₁]
      change W10Cogen.inlV _ _ _ - blockSum _ _ *ᵥ W10Cogen.inlV _ _ _ ∈ _
      rw [W10Cogen.blockSum_mulVec_inlV, ← map_sub]
      exact B.put₁_mem_sub (hc₁ k₁ j hj g hg w)
    · erw [hπ₂, hπ₂]
      change W10Cogen.inrV _ _ _ - blockSum _ _ *ᵥ W10Cogen.inrV _ _ _ ∈ _
      rw [W10Cogen.blockSum_mulVec_inrV, ← map_sub]
      exact B.put₂_mem_sub (hc₂ k₂ j hj g hg w)
  · refine hk w (fun k₁ => ?_) (fun k₂ => ?_)
    · have := hw (Fin.castAdd s₂ k₁)
      rw [hden] at this
      erw [hπ₁] at this
      exact Eq.subst (motive := fun x => x ∈ K.denOf o₁.modE) (B.get₁_put₁ _)
        (BiData.mem_sub.1 this).1
    · have := hw (Fin.natAdd s₁ k₂)
      rw [hden] at this
      erw [hπ₂] at this
      exact Eq.subst (motive := fun x => x ∈ K.denOf o₂.modE) (B.get₂_put₂ _)
        (BiData.mem_sub.1 this).2
  · rw [hden]
    refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
    · erw [hπ₁]
      exact B.put₁_mem_sub (hf₁ k₁ w hw)
    · erw [hπ₂]
      exact B.put₂_mem_sub (hf₂ k₂ w hw)

/-- **A fixed vector of `D(A_ρ)` is a type image** (of the trivial line). -/
theorem fixed_mem_typeImgs (K : ReprRedInst) [Fact K.p.Prime] {w : DualA K}
    (hw : ∀ g, σA K g w = w) : w ∈ typeImgs K (σA K) := by
  let X : (Fin (K.udim none) → ZMod K.p) →+ DualA K :=
    { toFun := fun x => x 0 • w
      map_zero' := by simp
      map_add' := fun x y => by simp [add_smul] }
  refine ⟨none, ⟨fun u hu => by simp at hu, ⟨X, ⟨fun g x => ?_, ⟨fun _ => 1, ?_⟩⟩⟩⟩⟩
  · 
    have h1 : ((K.kerTypeRep none g : GL _ _) :
        Matrix (Fin (K.udim none)) (Fin (K.udim none)) (ZMod K.p)) = 1 := by
      simp [ReprRedInst.kerTypeRep]
    simp only [X, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h1, Matrix.one_mulVec]
    refine DualReg.ext fun b => ?_
    have := congrArg (fun w' : DualA K => w'.toDual b) (hw g)
    simp only [σA_apply, DualReg.smul_apply, DualReg.fsmul_apply] at this ⊢
    rw [this]
  · simp [X]

/-! ### The fixed vectors of `T` and the embedding of `T` -/

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {L : Type} [Field L] [Fintype L]
  [CharP L I.p]

local notation "𝒥" => sqJ I a false 0 0

variable (hp : I.p = 2) (S : SpSq I a L)

theorem actT0_of_eq (g : (𝒥).grp) (Y : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) :
    actT S.ρ false 0 (MonoidAlgebra.of _ _ g) Y =
      ((S.ρ g : GL _ L) : Matrix _ _ L) * Y * ((S.ρ g : GL _ L) : Matrix _ _ L)ᵀ := by
  rw [actT_of]
  simp [rhoM]

/-- **The fixed vectors of `T` are the multiples of `ω`** (the centralizer of `Sp(B)` is the
scalars, `P6bOddImg.derived_centralizer`). -/
theorem fixed_T0 {Y : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L}
    (h : ∀ g, actT S.ρ false 0 (MonoidAlgebra.of _ _ g) Y = Y) : Y ∈ L ∙ omegaMat S.B := by
  have hY : ∀ g, ((S.ρ g : GL _ L) : Matrix _ _ L) * Y * ((S.ρ g : GL _ L) : Matrix _ _ L)ᵀ = Y :=
    fun g => (actT0_of_eq S g Y).symm.trans (h g)
  obtain ⟨c, hc⟩ := P6bOddImg.derived_centralizer (ClForm.symplectic S.B) S.hB S.hS
    (C := Y * S.B) (fun g hg => by
      obtain ⟨g', hg'⟩ := S.hsurj g hg
      have hgB0 : ((↑g : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L).map (RingHom.id L))ᵀ * S.B * (↑g : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) = S.B :=
        hg
      have e : (↑g : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L).map (RingHom.id L) = g := by ext; rfl
      have hgB : (↑g : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)ᵀ * S.B * (↑g : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) = S.B := by rw [← e]; exact hgB0
      have h1 := hY g'
      rw [hg'] at h1
      calc (↑g : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) * (Y * S.B)
          = (↑g : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) * Y * ((↑g : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)ᵀ * S.B * (↑g : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)) := by
            rw [hgB, Matrix.mul_assoc]
        _ = ((↑g : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) * Y * (↑g : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)ᵀ) * S.B * (↑g : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) := by
            simp only [Matrix.mul_assoc]
        _ = Y * S.B * (↑g : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) := by rw [h1])
  refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
  have hBu := S.hB.2.2
  calc c • omegaMat S.B = (Y * S.B) * S.B⁻¹ := by
        rw [hc, Matrix.smul_mul, Matrix.one_mul]; rfl
    _ = Y := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu, Matrix.mul_one]

/-- The embedding of the untwisted square `T` into the module. -/
noncomputable def emb0S : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L →+ (Fin (𝒥).D → ZMod I.p) :=
  emb0 I a false 0 0 S.hf S.hf1 S.hU

theorem psiMS_emb0S (Y : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) :
    psiMS S (emb0S S Y) = Pi.single ⟨0, S.hf1⟩ Y :=
  psiE_emb0 S.hf S.hf1 S.hU Y

theorem emb0S_repM (g : (𝒥).grp) (Y : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) :
    (𝒥).repM g (emb0S S Y) = emb0S S (actT S.ρ false 0 (MonoidAlgebra.of _ _ g) Y) := by
  apply psiMS_injective S
  funext j
  rw [psiMS_repM, psiMS_emb0S, psiMS_emb0S]
  by_cases hj : j = ⟨0, S.hf1⟩
  · subst hj
    simp
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, actT_zeroY]

theorem emb0S_omega_fixed (c : L) (g : (𝒥).grp) :
    (𝒥).repM g (emb0S S (c • omegaMat S.B)) = emb0S S (c • omegaMat S.B) := by
  rw [emb0S_repM, actT_smulY, actT0_omega, augF_of, map_one, one_smul]

theorem fixed_psi0 {v : Fin (𝒥).D → ZMod I.p} (hv : ∀ g, (𝒥).repM g v = v) :
    psiMS S v ⟨0, S.hf1⟩ ∈ L ∙ omegaMat S.B :=
  fixed_T0 S fun g => by
    have := psiMS_repM S g v ⟨0, S.hf1⟩
    rw [hv] at this
    exact this.symm

/-! ### The assembly -/

/-- The generator condition for `g` and the generator `j`. -/
abbrev IsGen (K : ReprRedInst) (j : ℕ) (g : K.grp) : Prop :=
  ∀ i : Fin K.t, (((g : K.Amb) i : GL _ _) : Matrix _ _ (ZMod K.p)) =
    decMat (decFp K.p) (K.d i) (K.d i) ((K.gens.getD j []).getD i [])

include hp in
/-- **The maps from `D(A_ρ)` for the square of a symplectic factor**, for abstract targets: `o₁`
receiving `M/M^D` through `ι₁`, and `o₂ ≅ T/A` through `U₂` (see the module docstring). -/
theorem envCover0_of_spSq [Algebra (ZMod I.p) L] (o₁ o₂ : ReprRedOut)
    (ι₁ : (Fin (𝒥).D → ZMod I.p) →+ (Fin o₁.modE.dim → ZMod I.p))
    (h₁num : ∀ v, ι₁ v ∈ (𝒥).numOf o₁.modE)
    (h₁eq : ∀ j < (𝒥).gens.length, ∀ g : (𝒥).grp, IsGen 𝒥 j g → ∀ v,
      ι₁ ((𝒥).repM g v) =
        decMat (decFp I.p) o₁.modE.dim o₁.modE.dim (o₁.modE.act.getD j []) *ᵥ ι₁ v)
    (h₁den : ∀ v, ι₁ v ∈ (𝒥).denOf o₁.modE ↔ ∀ g, (𝒥).repM g v = v)
    (U₂ : (Fin o₂.modE.dim → ZMod I.p) ≃+
      (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L × Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L))
    (h₂num : ∀ v, v ∈ (𝒥).numOf o₂.modE ↔ (U₂ v).2 = 0)
    (h₂den : ∀ v, v ∈ (𝒥).denOf o₂.modE ↔
      (U₂ v).1 ∈ (altSub : Submodule L (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)) ∧
        (U₂ v).2 = 0)
    (h₂act : ∀ j < (𝒥).gens.length, ∀ g : (𝒥).grp, IsGen 𝒥 j g → ∀ v,
      U₂ (decMat (decFp I.p) o₂.modE.dim o₂.modE.dim (o₂.modE.act.getD j []) *ᵥ v) =
        (((S.ρ g : GL _ L) : Matrix _ _ L) * (U₂ v).1 * ((S.ρ g : GL _ L) : Matrix _ _ L)ᵀ,
          ((S.ρ g : GL _ L) : Matrix _ _ L) * (U₂ v).2 * ((S.ρ g : GL _ L) : Matrix _ _ L)ᵀ)) :
    EnvCover0 𝒥 (sumOut o₁ o₂) := by
  classical
  obtain ⟨πW, hπWe, hπW0, hπWk⟩ := exists_twistedMapsS hp S
  -- the index sets
  let ιH := {M : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L // ellMat S.B (sqX M) = 0}
  let ιW := {S' : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L // S'ᵀ = S'}
  let ι1 := ιH ⊕ Fin (𝒥).D
  let πA : ι1 → (DualA 𝒥 →+ (Fin o₁.modE.dim → ZMod I.p)) := fun i =>
    match i with
    | Sum.inl M => ι₁.comp ((emb0S S).comp (piHF hp S M.2))
    | Sum.inr b => ι₁.comp (πW b)
  let πB : ιW → (DualA 𝒥 →+ (Fin o₂.modE.dim → ZMod I.p)) := fun S' =>
    U₂.symm.toAddMonoidHom.comp ((AddMonoidHom.inl _ _).comp (piWF hp S S'.1 S'.2))
  let e1 : ι1 ≃ Fin (Fintype.card ι1) := Fintype.equivFin ι1
  let e2 : ιW ≃ Fin (Fintype.card ιW) := Fintype.equivFin ιW
  have hU₂B : ∀ S' w, U₂ (πB S' w) = (piWF hp S S'.1 S'.2 w, 0) := by
    intro S' w
    change U₂ (U₂.symm _) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  -- the fixed vectors are killed
  have hfixA : ∀ i w, (∀ g, σA 𝒥 g w = w) → πA i w = 0 := by
    rintro (M | b) w hw
    · change ι₁ (emb0S S (piHF hp S M.2 w)) = 0
      rw [piHF_fixed hp S M.2 hw, map_zero, map_zero]
    · change ι₁ (πW b w) = 0
      rw [twisted_fixed_zero hp S (hπW0 b w) fun g => by rw [← hπWe, hw], map_zero]
  have hfixB : ∀ S' w, (∀ g, σA 𝒥 g w = w) → πB S' w = 0 := by
    intro S' w hw
    apply U₂.injective
    rw [hU₂B, piWF_fixed hp S S'.1 S'.2 hw, map_zero]
    rfl
  refine envCover0_sumOut_of 𝒥 o₁ o₂ (Fintype.card ι1) (Fintype.card ιW)
    (fun k => πA (e1.symm k)) (fun k => πB (e2.symm k)) (fun k w => ?_) (fun k w => ?_)
    (fun k j hj g hg w => ?_) (fun k j hj g hg w => ?_) (fun w hw₁ hw₂ => ?_)
    (fun k w hw => ?_) (fun k w hw => ?_)
  · -- numerator of `o₁`
    rcases e1.symm k with M | b <;> exact h₁num _
  · -- numerator of `o₂`
    rw [h₂num, hU₂B]
  · -- equivariance into `o₁`
    rcases e1.symm k with M | b
    · change ι₁ (emb0S S (piHF hp S M.2 (σA 𝒥 g w))) -
        decMat (decFp I.p) o₁.modE.dim o₁.modE.dim (o₁.modE.act.getD j []) *ᵥ
          ι₁ (emb0S S (piHF hp S M.2 w)) ∈ _
      rw [← h₁eq j hj g hg, emb0S_repM, ← map_sub, ← map_sub, h₁den]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (piHF_equivariant hp S M.2 g w)
      rw [← hc]
      exact emb0S_omega_fixed S c
    · change ι₁ (πW b (σA 𝒥 g w)) -
        decMat (decFp I.p) o₁.modE.dim o₁.modE.dim (o₁.modE.act.getD j []) *ᵥ ι₁ (πW b w) ∈ _
      rw [← h₁eq j hj g hg, hπWe, sub_self]
      exact zero_mem _
  · -- equivariance into `o₂`
    rw [h₂den, map_sub, h₂act j hj g hg, hU₂B, hU₂B]
    refine ⟨?_, by simp⟩
    simp only [Prod.fst_sub]
    rw [← actT0_of_eq]
    exact piWF_equivariant hp S _ _ g w
  · -- the common kernel
    have hH : ∀ (M : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) (hM : ellMat S.B (sqX M) = 0),
        piHF hp S hM w ∈ L ∙ omegaMat S.B := by
      intro M hM
      have := hw₁ (e1 (Sum.inl ⟨M, hM⟩))
      rw [Equiv.symm_apply_apply] at this
      change ι₁ (emb0S S (piHF hp S hM w)) ∈ _ at this
      have h2 := fixed_psi0 S ((h₁den _).1 this)
      rwa [psiMS_emb0S, Pi.single_eq_same] at h2
    have hW : ∀ (S' : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) (hS' : S'ᵀ = S'),
        piWF hp S S' hS' w ∈ (altSub : Submodule L (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)) := by
      intro S' hS'
      have := hw₂ (e2 ⟨S', hS'⟩)
      rw [Equiv.symm_apply_apply, h₂den, hU₂B] at this
      exact this.1
    have hT : (1 - eS hp S) • w = 0 := by
      refine hπWk w fun b => ?_
      have := hw₁ (e1 (Sum.inr b))
      rw [Equiv.symm_apply_apply] at this
      change ι₁ (πW b w) ∈ _ at this
      exact twisted_fixed_zero hp S (hπW0 b w) ((h₁den _).1 this)
    exact AddSubgroup.subset_closure (fixed_mem_typeImgs 𝒥
      (fixed_of_lift_zero hp S (lift_zero_of_piF hp S hH hW) hT))
  · rw [hfixA _ w hw]
    exact zero_mem _
  · rw [hfixB _ w hw]
    exact zero_mem _

end GroupIso.W21CogenSp
