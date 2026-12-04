import GroupIso.Classical.Alg.Cogen.W21O.Main
import GroupIso.Classical.Alg.Cogen.W21O.Data
import GroupIso.Classical.Alg.Cogen.W20.Bridge

/-!
# The components of degree two of an orthogonal factor

The proof of `W19CogenTy.envCoverK_fqOut_omega` (`app:classical-char2`, `family:representation-reduction`), namespace
`GroupIso.W21CogenO`. Every component of the block of an orthogonal factor `a` is
`V_a^{δ₁} ⊗ V_a^{δ₂}` with some Frobenius twists; twists act trivially on `F_p`-coordinates, and
over `F_p` the dual module is isomorphic to the natural module by polar duality (`family:binary-images`: `V^* ≅ V` through the polar Gram matrix, `natMat_dual_conj`). So every component is
conjugate, by a fixed invertible matrix, to the model component `V_a ⊗ V_a` (`compRep_conj`); the
restriction of the enveloping algebra to the model is injective, and maps for the model
(`envCovM_om`, with the field data `exists_omData`) give maps for `M` (`envCovM_of_blk`, the
analogue of `W20CogenSL.envCovM_of_head` for a block given by a model component). Finally
`W20CogenSL.envCoverK_fqOut_iff` translates back to `W18Cogen.EnvCoverK`.

* `sqJ_valid`, `comp_form`, `natMat_dual_conj`, `compRep_conj`, `envCovM_of_blk`.
* `envCoverK_fqOut_omega_of`: the statement of `W19CogenTy.envCoverK_fqOut_omega`.

All proved; the cited inputs are those of `envCovM_om`.
-/

namespace GroupIso.W21CogenO

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL GroupIso.W11Cogen GroupIso.W16Cogen GroupIso.W17Cogen

variable {I : ReprRedInst}

/-- The instance with the single component `V_a ⊗ V_a` is valid. -/
theorem sqJ_valid (hI : I.Valid) {a : ℕ} (ha : a < I.t) (t₁ t₂ : ℕ) :
    (sqJ I a false t₁ t₂).Valid where
  prime := hI.prime
  gens_wf := hI.gens_wf
  classical := hI.classical
  factors c hc f hf := by
    simp only [List.mem_singleton] at hc
    subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact ha
  degree := W11Cogen.degree_le_two_of fun c hc => by
    simp only [List.mem_singleton] at hc
    subst hc
    simp
  vecs_wf v hv := by simp at hv
  P_le_N := le_refl _
  inv := by
    intro _
    have h0 : (sqJ I a false t₁ t₂).Nsp = ⊥ := by
      rw [ReprRedInst.Nsp, show (sqJ I a false t₁ t₂).N = [] from rfl, W5Cogen.spanVecs_nil,
        Submodule.bot_toAddSubgroup]
    have h0' : (sqJ I a false t₁ t₂).Psp = ⊥ := by
      rw [ReprRedInst.Psp, show (sqJ I a false t₁ t₂).P = [] from rfl, W5Cogen.spanVecs_nil,
        Submodule.bot_toAddSubgroup]
    refine ⟨?_, ?_⟩
    · rw [h0]; intro g x hx; rw [AddSubgroup.mem_bot.1 hx, map_zero]; exact zero_mem _
    · rw [h0']; intro g x hx; rw [AddSubgroup.mem_bot.1 hx, map_zero]; exact zero_mem _
  budget := hI.budget

/-- The components of the block of `a` of length two. -/
theorem comp_form {a : ℕ} {c : Component} (hc : ∀ f ∈ c, f.idx = a) (h2 : c.length = 2) :
    ∃ d₁ s₁ d₂ s₂, c = [⟨a, d₁, s₁⟩, ⟨a, d₂, s₂⟩] := by
  rcases c with _ | ⟨⟨i₁, d₁, s₁⟩, _ | ⟨⟨i₂, d₂, s₂⟩, _ | ⟨f, c⟩⟩⟩
  · simp at h2
  · simp at h2
  · have e1 : i₁ = a := hc ⟨i₁, d₁, s₁⟩ (by simp)
    have e2 : i₂ = a := hc ⟨i₂, d₂, s₂⟩ (by simp)
    exact ⟨d₁, s₁, d₂, s₂, by rw [e1, e2]⟩
  · simp at h2

variable [Fact I.p.Prime]

/-- **Maps for a model block give maps for `M`**: if `b` embeds the module of `Z'` into `M`
equivariantly and every element of `F_p[D]` acting as `0` on `Z'` acts as `0` on every component
of `M`, then `EnvCovM` of `subInst I Z'` gives `EnvCovM I` (as `W20CogenSL.envCovM_of_head`). -/
theorem envCovM_of_blk {Z' : TensorShape} (b : Blk I Z')
    (hsame : ∀ x : kD I, actM I (W10Cogen.shRep I Z') x = 0 →
      ∀ c ∈ I.shape, actM I (compRep I c) x = 0)
    (h : EnvCovM (subInst I Z')) : EnvCovM I := by
  have hinj : ∀ a a' : envAlg I, b.resL a = b.resL a' → a = a' := by
    intro a a' ha
    obtain ⟨x, hx⟩ := envAlg_eq_actM a
    obtain ⟨x', hx'⟩ := envAlg_eq_actM a'
    have h1 : Matrix.toLin' (actM I (W10Cogen.shRep I Z') x) =
        Matrix.toLin' (actM I (W10Cogen.shRep I Z') x') := by
      have := congrArg Subtype.val ha
      rw [Blk.resL_val, Blk.resL_val, hx, hx', res_actM, res_actM] at this
      exact this
    have h2 : actM I (W10Cogen.shRep I Z') (x - x') = 0 := by
      rw [map_sub, Matrix.toLin'.injective h1, sub_self]
    have h4 := act_shape_zero I (x - x') I.shape (hsame _ h2)
    rw [map_sub, sub_eq_zero] at h4
    exact Subtype.ext (by rw [hx, hx', h4])
  have hsurj : ∀ w : DualA I, ∃ f, b.dualInc f = w := by
    intro w
    have := Module.Free.of_divisionRing (ZMod I.p) (envAlg (subInst I Z'))
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective b.resL (resL_range_top b)
    have hs' : ∀ c, b.resL (s c) = c := fun c => LinearMap.congr_fun hs c
    refine ⟨DualReg.ofDual (w.toDual ∘ₗ s), DualReg.ext fun a => ?_⟩
    rw [Blk.dualInc_apply]
    change w.toDual (s (b.resL a)) = w.toDual a
    congr 1
    exact hinj _ _ (hs' _)
  choose e he using hsurj
  have he' : ∀ f, e (b.dualInc f) = f := fun f => W18Cogen.dualInc_injective I b (he _)
  let eA : DualA I →+ DualA (subInst I Z') :=
    { toFun := e
      map_zero' := W18Cogen.dualInc_injective I b (by rw [he, map_zero])
      map_add' := fun w w' => W18Cogen.dualInc_injective I b (by rw [he, map_add, he, he]) }
  have heq : ∀ g w, eA (σA I g w) = σS I Z' g (eA w) := by
    intro g w
    apply W18Cogen.dualInc_injective I b
    change b.dualInc (e _) = _
    rw [he, Blk.dualInc_equivariant]
    change _ = σA I g (b.dualInc (e w))
    rw [he]
  have htype : ∀ w ∈ typeImgs I (σA I),
      eA w ∈ typeImgs (subInst I Z') (σA (subInst I Z')) := by
    rintro _ ⟨τ, hτ, X, hX, x, rfl⟩
    exact ⟨τ, hτ, eA.comp X, fun g x' => (congrArg eA (hX g x')).trans (heq g _), x, rfl⟩
  have hput : ∀ y, y ∈ fixM (subInst I Z') → b.put y ∈ fixM I := by
    intro y hy g
    rw [b.rep, hy g]
  have hput' : ∀ y, b.put y ∈ fixM I → y ∈ fixM (subInst I Z') := by
    intro y hy g
    have h2 := congrArg b.get ((b.rep g y).symm.trans (hy g))
    rwa [b.gp, b.gp] at h2
  obtain ⟨t, π, he₁, hk₁, ht₁⟩ := h
  refine ⟨t, fun k => b.put.comp ((π k).comp eA), fun k g w => ?_, fun w hw => ?_,
    fun k w hw => ?_⟩
  · change b.put (π k (eA (σA I g w))) - I.repM g (b.put (π k (eA w))) ∈ fixM I
    rw [heq, b.rep, ← map_sub]
    exact hput _ (he₁ k g (eA w))
  · have hk : eA w ∈ AddSubgroup.closure (typeImgs (subInst I Z') (σA (subInst I Z'))) :=
      hk₁ _ fun k => hput' _ (hw k)
    have := W10Cogen.closure_typeImgs_map I (σS I Z') (σA I) b.dualInc
      b.dualInc_equivariant hk
    rwa [show b.dualInc (eA w) = w from he w] at this
  · exact hput _ (ht₁ k _ (htype w hw))

/-! ### The dual module is conjugate to the natural module -/

section Conj

variable {a t₁ t₂ : ℕ} {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p]
  [hcJ : CharP L (sqJ I a false t₁ t₂).p]

local notation "𝒥" => sqJ I a false t₁ t₂

omit hcI in
/-- **Polar duality over `F_p`**: the matrices of `V^*` are conjugate to those of `V` by a fixed
invertible `F_p`-matrix (`family:binary-images`). -/
theorem natMat_dual_conj (S : OmData (sqJ I a false t₁ t₂) a L) :
    ∃ B Bi : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p), B * Bi = 1 ∧ Bi * B = 1 ∧
      ∀ g : I.grp, natMat I a true g = B * natMat I a false g * Bi := by
  classical
  set J := polarMat S.Q
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.2 (polarMat_det_ne_zero S.Q S.hV)
  let φ : (Fin (I.d a) → ZMod I.p) →+ (Fin (I.d a) → ZMod I.p) :=
    ((coE S true).symm.toAddMonoidHom.comp (Matrix.mulVecLin J).toAddMonoidHom).comp
      (coE S false).toAddMonoidHom
  let ψ : (Fin (I.d a) → ZMod I.p) →+ (Fin (I.d a) → ZMod I.p) :=
    ((coE S false).symm.toAddMonoidHom.comp (Matrix.mulVecLin J⁻¹).toAddMonoidHom).comp
      (coE S true).toAddMonoidHom
  have hφψ : ∀ x, φ (ψ x) = x := by
    intro x
    simp [φ, ψ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJu]
  have hψφ : ∀ x, ψ (φ x) = x := by
    intro x
    simp [φ, ψ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJu]
  let B := LinearMap.toMatrix' (φ.toZModLinearMap I.p)
  let Bi := LinearMap.toMatrix' (ψ.toZModLinearMap I.p)
  have hB : ∀ x, B *ᵥ x = φ x := fun x => by
    simp only [B, LinearMap.toMatrix'_mulVec]; rfl
  have hBi : ∀ x, Bi *ᵥ x = ψ x := fun x => by
    simp only [Bi, LinearMap.toMatrix'_mulVec]; rfl
  have hext : ∀ M N : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p),
      (∀ x, M *ᵥ x = N *ᵥ x) → M = N := fun M N h =>
    Matrix.toLin'.injective (LinearMap.ext h)
  refine ⟨B, Bi, hext _ _ fun x => ?_, hext _ _ fun x => ?_, fun g => hext _ _ fun x => ?_⟩
  · rw [← Matrix.mulVec_mulVec, hBi, hB, hφψ, Matrix.one_mulVec]
  · rw [← Matrix.mulVec_mulVec, hB, hBi, hψφ, Matrix.one_mulVec]
  · -- `ρ^{-T} = J ρ J⁻¹` on the orthogonal group
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBi, hB]
    apply (coE S true).injective
    have h1 := coE_natMat S true g x
    have h2 := coE_natMat S false g (ψ x)
    change coE S true (natMat 𝒥 a true g *ᵥ x) = coE S true (φ (natMat 𝒥 a false g *ᵥ ψ x))
    erw [h1]
    simp only [φ, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
      LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, AddEquiv.apply_symm_apply]
    rw [h2]
    simp only [ψ, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
      LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, AddEquiv.apply_symm_apply]
    -- `((ρ g)⁻¹)ᵀ = J (ρ g) J⁻¹`
    have hO : ((S.ρ g : GL _ _) : Matrix (Fin S.n) (Fin S.n) L)ᵀ * J *
        ((S.ρ g : GL _ _) : Matrix (Fin S.n) (Fin S.n) L) = J :=
      oG_gram S.Q (omegaG_le_oG S.Q (S.hmem g))
    have hdual :
        rhoM 𝒥 S.ρ true g = J * ((S.ρ g : GL _ _) : Matrix (Fin S.n) (Fin S.n) L) * J⁻¹ := by
      change (((S.ρ g)⁻¹ : GL _ _) : Matrix (Fin S.n) (Fin S.n) L)ᵀ = _
      have hu : ((S.ρ g : GL _ _) : Matrix (Fin S.n) (Fin S.n) L)ᵀ *
          (J * ((S.ρ g : GL _ _) : Matrix (Fin S.n) (Fin S.n) L) * J⁻¹) = 1 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hO, Matrix.mul_nonsing_inv _ hJu]
      have hinv : (((S.ρ g)⁻¹ : GL _ _) : Matrix (Fin S.n) (Fin S.n) L)ᵀ *
          ((S.ρ g : GL _ _) : Matrix (Fin S.n) (Fin S.n) L)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.transpose_one]
      calc (((S.ρ g)⁻¹ : GL _ _) : Matrix (Fin S.n) (Fin S.n) L)ᵀ =
          (((S.ρ g)⁻¹ : GL _ _) : Matrix (Fin S.n) (Fin S.n) L)ᵀ *
            (((S.ρ g : GL _ _) : Matrix (Fin S.n) (Fin S.n) L)ᵀ *
              (J * ((S.ρ g : GL _ _) : Matrix (Fin S.n) (Fin S.n) L) * J⁻¹)) := by
            rw [hu, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
    rw [hdual, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl

end Conj

/-- The conjugating matrix of `V^δ`: `1` or `B`. -/
def bOf {m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod I.p)) (δ : Bool) :
    Matrix (Fin m) (Fin m) (ZMod I.p) :=
  if δ then B else 1

/-- The flat coordinates of the module of the component `c` of the block of `a`. -/
def flatS (a : ℕ) (c : Component) (hc : shapeDim I.d [c] = I.d a * (I.d a * 1) + 0) :
    Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) ≃+ (Fin (shapeDim I.d [c]) → ZMod I.p) :=
  hc ▸ flat

omit [Fact I.p.Prime] in
theorem flatS_eq {a : ℕ} (d₁ d₂ : Bool) (s₁ s₂ : ℕ) :
    shapeDim I.d [[⟨a, d₁, s₁⟩, ⟨a, d₂, s₂⟩]] = I.d a * (I.d a * 1) + 0 := rfl

/-- The flat coordinates of the component `V_a^{d₁} ⊗ V_a^{d₂}`. -/
def flat1 (a : ℕ) (d₁ d₂ : Bool) (s₁ s₂ : ℕ) :
    Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) ≃+
      (Fin (shapeDim I.d [[⟨a, d₁, s₁⟩, ⟨a, d₂, s₂⟩]]) → ZMod I.p) :=
  flatS a [⟨a, d₁, s₁⟩, ⟨a, d₂, s₂⟩] (flatS_eq d₁ d₂ s₁ s₂)

/-- **The action on a component `V_a^{d₁} ⊗ V_a^{d₂}` in matrix form**: `X ↦ A₁ X A₂ᵀ`. -/
theorem shRep_flat {a : ℕ} (d₁ d₂ : Bool) (s₁ s₂ : ℕ) (g : I.grp)
    (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    W10Cogen.shRep I [[⟨a, d₁, s₁⟩, ⟨a, d₂, s₂⟩]] g *ᵥ flat1 a d₁ d₂ s₁ s₂ X =
      flat1 a d₁ d₂ s₁ s₂ (natMat I a d₁ g * X * (natMat I a d₂ g)ᵀ) := by
  change blockSum (kron (factorMat I.p I.d (fun i => ((I.natGL i g : GL _ _) :
      Matrix _ _ (ZMod I.p))) ⟨a, d₁, s₁⟩) (kron (factorMat I.p I.d (fun i =>
      ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p))) ⟨a, d₂, s₂⟩) 1)) 1 *ᵥ flat X = flat _
  rw [W10Cogen.factorMat_eq I, W10Cogen.factorMat_eq I, kerTypeRep_eq_natMat,
    kerTypeRep_eq_natMat]
  exact flat_mulVec _ _ _ X

section Model

variable {a : ℕ} (B Bi : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) (hBBi : B * Bi = 1)
  (hBiB : Bi * B = 1) (hB : ∀ g : I.grp, natMat I a true g = B * natMat I a false g * Bi)
  (d₁ d₂ : Bool) (s₁ s₂ : ℕ)


/-- The conjugation `X ↦ B₁ X B₂ᵀ` from the model component to the component `c`. -/
def flatConj (C : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    (Fin (shapeDim I.d [[⟨a, false, 0⟩, ⟨a, false, 0⟩]]) → ZMod I.p) →+
      (Fin (shapeDim I.d [[⟨a, d₁, s₁⟩, ⟨a, d₂, s₂⟩]]) → ZMod I.p) where
  toFun v := (flat1 a d₁ d₂ s₁ s₂) (bOf C d₁ * (flat1 a false false 0 0).symm v * (bOf C d₂)ᵀ)
  map_zero' := by simp
  map_add' v w := by simp [Matrix.mul_add, Matrix.add_mul]

/-- The inverse conjugation. -/
def flatConjInv (C : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    (Fin (shapeDim I.d [[⟨a, d₁, s₁⟩, ⟨a, d₂, s₂⟩]]) → ZMod I.p) →+
      (Fin (shapeDim I.d [[⟨a, false, 0⟩, ⟨a, false, 0⟩]]) → ZMod I.p) where
  toFun v := (flat1 a false false 0 0) (bOf C d₁ * (flat1 a d₁ d₂ s₁ s₂).symm v * (bOf C d₂)ᵀ)
  map_zero' := by simp
  map_add' v w := by simp [Matrix.mul_add, Matrix.add_mul]

include hBiB in
theorem flatConj_inv (v) : flatConjInv d₁ d₂ s₁ s₂ Bi (flatConj d₁ d₂ s₁ s₂ B v) = v := by
  have hb : ∀ δ : Bool, bOf Bi δ * bOf B δ = 1 := by
    intro δ; cases δ <;> simp [bOf, hBiB]
  change (flat1 a false false 0 0) (bOf Bi d₁ * (flat1 a d₁ d₂ s₁ s₂).symm
      ((flat1 a d₁ d₂ s₁ s₂) (bOf B d₁ * (flat1 a false false 0 0).symm v * (bOf B d₂)ᵀ)) *
      (bOf Bi d₂)ᵀ) = v
  rw [AddEquiv.symm_apply_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.transpose_mul, hb, Matrix.transpose_one, Matrix.mul_one,
    AddEquiv.apply_symm_apply]

include hBBi in
theorem flatConj_inv' (v) : flatConj d₁ d₂ s₁ s₂ B (flatConjInv d₁ d₂ s₁ s₂ Bi v) = v := by
  have hb : ∀ δ : Bool, bOf B δ * bOf Bi δ = 1 := by
    intro δ; cases δ <;> simp [bOf, hBBi]
  change (flat1 a d₁ d₂ s₁ s₂) (bOf B d₁ * (flat1 a false false 0 0).symm
      ((flat1 a false false 0 0) (bOf Bi d₁ * (flat1 a d₁ d₂ s₁ s₂).symm v * (bOf Bi d₂)ᵀ)) *
      (bOf B d₂)ᵀ) = v
  rw [AddEquiv.symm_apply_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.transpose_mul, hb, Matrix.transpose_one, Matrix.mul_one,
    AddEquiv.apply_symm_apply]

include hBiB hB in
/-- **The component is conjugate to the model `V_a ⊗ V_a`.** -/
theorem shRep_conj (g : I.grp) (v) :
    W10Cogen.shRep I [[⟨a, d₁, s₁⟩, ⟨a, d₂, s₂⟩]] g *ᵥ flatConj d₁ d₂ s₁ s₂ B v =
      flatConj d₁ d₂ s₁ s₂ B (W10Cogen.shRep I [[⟨a, false, 0⟩, ⟨a, false, 0⟩]] g *ᵥ v) := by
  obtain ⟨X, rfl⟩ := (flat1 a false false 0 0).surjective v
  have hk : ∀ δ : Bool, natMat I a δ g * bOf B δ = bOf B δ * natMat I a false g := by
    intro δ
    cases δ
    · simp [bOf]
    · simp only [bOf, ↓reduceIte, hB, Matrix.mul_assoc, hBiB, Matrix.mul_one]
  change W10Cogen.shRep I [[⟨a, d₁, s₁⟩, ⟨a, d₂, s₂⟩]] g *ᵥ
      (flat1 a d₁ d₂ s₁ s₂) (bOf B d₁ * (flat1 a false false 0 0).symm
        ((flat1 a false false 0 0) X) * (bOf B d₂)ᵀ) =
    (flat1 a d₁ d₂ s₁ s₂) (bOf B d₁ * (flat1 a false false 0 0).symm
      (W10Cogen.shRep I [[⟨a, false, 0⟩, ⟨a, false, 0⟩]] g *ᵥ (flat1 a false false 0 0) X) *
      (bOf B d₂)ᵀ)
  rw [AddEquiv.symm_apply_apply, shRep_flat, shRep_flat, AddEquiv.symm_apply_apply]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hk, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.transpose_mul, hk, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

include hBiB hB in
/-- The conjugation passes to the action of `F_p[D]`. -/
theorem actM_conj_flat (x : kD I) (v) :
    actM I (W10Cogen.shRep I [[⟨a, d₁, s₁⟩, ⟨a, d₂, s₂⟩]]) x *ᵥ flatConj d₁ d₂ s₁ s₂ B v =
      flatConj d₁ d₂ s₁ s₂ B
        (actM I (W10Cogen.shRep I [[⟨a, false, 0⟩, ⟨a, false, 0⟩]]) x *ᵥ v) := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [actM_of, actM_of, shRep_conj B Bi hBiB hB]
  | add x y hx hy => rw [map_add, map_add, Matrix.add_mulVec, Matrix.add_mulVec, hx, hy, map_add]
  | smul r x hx =>
    rw [map_smul, map_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, hx]
    have hsm : ∀ {m : ℕ} (w : Fin m → ZMod I.p), r • w = r.val • w := by
      intro m w
      conv_lhs => rw [← ZMod.natCast_zmod_val r]
      exact Nat.cast_smul_eq_nsmul (ZMod I.p) r.val w
    rw [hsm, hsm, map_nsmul]

end Model

/-- **The components of degree two of an orthogonal factor: maps from the dual of the enveloping
algebra that kill the type images** (`app:classical-char2`, `family:representation-reduction`): the statement of
`W19CogenTy.envCoverK_fqOut_omega`. -/
theorem envCoverK_fqOut_omega_of (hI : I.Valid) (hp : I.p = 2) (a : ℕ)
    (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true ∧ c.length = 2)
    (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hom : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .Omega) :
    W18Cogen.EnvCoverK I (fqOut I) := by
  classical
  rw [envCoverK_fqOut_iff I hI (List.filter_eq_self.2 fun c hc => by simp [deg2B, (hZ c hc).2])]
  obtain ⟨c₁, hc₁, -⟩ := h2
  obtain ⟨c₀, Z, hsh⟩ : ∃ c₀ Z, I.shape = c₀ :: Z := by
    cases h : I.shape with
    | nil => rw [h] at hc₁; exact absurd hc₁ List.not_mem_nil
    | cons c₀ Z => exact ⟨c₀, Z, rfl⟩
  have hc₀ : c₀ ∈ I.shape := by rw [hsh]; exact List.mem_cons_self
  have hZa : ∀ c ∈ I.shape, ∀ f ∈ c, f.idx = a := fun c hc =>
    ((W12Cogen.blockB_iff a c).1 (hZ c hc).1).2
  obtain ⟨d₁, s₁, d₂, s₂, rfl⟩ := comp_form (hZa _ hc₀) (hZ _ hc₀).2
  have ha : a < I.t := hI.factors _ hc₀ ⟨a, d₁, s₁⟩ (by simp)
  -- the model component `V_a ⊗ V_a`
  obtain ⟨K, _, _, _, _, ⟨S⟩⟩ := exists_omData hI hp ha hom 0 0
  let _ : Algebra (ZMod I.p) K := ZMod.algebra K I.p
  have hJ := sqJ_valid hI ha 0 0
  have hEnv : EnvCovM (sqJ I a false 0 0) :=
    envCovM_om hp S hJ ha fun Fs Φ hw ha' => hom Fs Φ hw ha'
  obtain ⟨B, Bi, hBBi, hBiB, hBconj⟩ := natMat_dual_conj S
  -- every component is conjugate to the model
  have hsame : ∀ x : kD I, actM I (W10Cogen.shRep I [[⟨a, false, 0⟩, ⟨a, false, 0⟩]]) x = 0 →
      ∀ c ∈ I.shape, actM I (compRep I c) x = 0 := by
    intro x hx c hc
    obtain ⟨e₁, r₁, e₂, r₂, rfl⟩ := comp_form (hZa _ hc) (hZ _ hc).2
    have h0 : actM I (W10Cogen.shRep I [[⟨a, e₁, r₁⟩, ⟨a, e₂, r₂⟩]]) x = 0 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      obtain ⟨w, rfl⟩ : ∃ w, flatConj e₁ e₂ r₁ r₂ B w = v :=
        ⟨flatConjInv e₁ e₂ r₁ r₂ Bi v, flatConj_inv' B Bi hBBi e₁ e₂ r₁ r₂ v⟩
      rw [Matrix.toLin'_apply, actM_conj_flat B Bi hBiB hBconj, hx, Matrix.zero_mulVec, map_zero,
        map_zero, LinearMap.zero_apply]
    rw [act_cons] at h0
    ext i j
    have := congrFun (congrFun h0 (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
    simp only [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₁] at this
    exact this.trans rfl
  -- the model block
  obtain ⟨b₀⟩ := exists_headBlk (I := I) _ Z hsh
  let b : Blk I [[⟨a, false, 0⟩, ⟨a, false, 0⟩]] :=
    { put := b₀.put.comp (flatConj d₁ d₂ s₁ s₂ B)
      get := (flatConjInv d₁ d₂ s₁ s₂ Bi).comp b₀.get
      gp := fun y => by
        change flatConjInv d₁ d₂ s₁ s₂ Bi (b₀.get (b₀.put (flatConj d₁ d₂ s₁ s₂ B y))) = y
        rw [b₀.gp, flatConj_inv B Bi hBiB]
      rep := fun g y => by
        change I.repM g (b₀.put (flatConj d₁ d₂ s₁ s₂ B y)) =
          b₀.put (flatConj d₁ d₂ s₁ s₂ B ((sqJ I a false 0 0).repM g y))
        rw [b₀.rep]
        congr 1
        exact shRep_conj B Bi hBiB hBconj d₁ d₂ s₁ s₂ g y }
  exact envCovM_of_blk b hsame hEnv

end GroupIso.W21CogenO
