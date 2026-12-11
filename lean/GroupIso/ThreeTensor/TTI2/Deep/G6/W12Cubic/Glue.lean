import GroupIso.ThreeTensor.TTI2.Deep.G6.W12Cubic.Coord
import GroupIso.ThreeTensor.TTI2.Deep.G6.W12Cubic.FpH0
import GroupIso.ThreeTensor.Alg3.W5Cubic.Transfer

/-!
# Step G6: the cohomology of the cubic quotient from a central-product cover of `D`

The argument of `tensor:change-origin-h` (the application of `tensor:cubic-cohomology` in the proof
of `tensor:affine-normalization`): "Theorem `tensor:cubic-cohomology` applies over `F_p`, to the
direct-sum copies indexed by a basis of `M`, and to the given central-product quotient map. It
gives `Q^D = 0`, `H^1(D, Q) = 0`", together with the inflation step of its proof (`tensor:cubic-cohomology`: "For a surjection from the product onto its central-product image, a primitive for
the pulled-back cocycle is a primitive on the image ... Surjectivity gives the same fixed vectors
in both groups").

`g6_glue`: on a call with irreducible arguments, for `C ≥ W9Deep.lcC1`, suppose that the preimage
`D̂ ≤ H` of the selected classical product (`Dh`) and the cover `∏ G_i` of a valid explicit
central product of classical groups in the stable range induce the same transformations of the
three arguments, each argument `V_k` being, through an additive isomorphism `e_k`, the natural or
dual module of a factor (`hDC`, `hCD`). Then the two conclusions of `W11Deep.g6_cubic` hold:

1. `J(Z)` (`W10Deep.jSpan`) is the pairing submodule of `Z` for `D̂` (`mem_jSpan_iff`), hence for
   the cover (`W5Cubic.pairingSub_eq_of_rel`); a cocycle of `D̂` modulo `J(Z)` that lies in
   `J(Z)` on the elements acting trivially on the three arguments is inflated from the cover, so
   `W5Cubic.fp_cubic_h1` and `W5Cubic.h1_transfer` make it a coboundary modulo `J(Z)`;
2. a vector fixed modulo `J(Z)` by `D̂` is fixed modulo `J(Z)` by the cover, so it lies in `J(Z)`
   by `fp_cubic_h0`.

`cMat`: the matrices over `F_p` of the action of the cover on `F_p^n` transported through an
additive isomorphism `e` (as `W5Cubic.coverMat`). Not a numbered environment; all proved.
-/

namespace GroupIso.W12Cubic

open Matrix GroupIso.Classical GroupIso.Deg2
open GroupIso.W5Cubic (mRep mRep_apply natActD_mul natActD_one mat_ext pairingSub_eq_of_rel
  h1_transfer fp_cubic_h1)
open GroupIso.MatrixGroup (liftGroup)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep
open GroupIso.W10Deep
open scoped TensorProduct

/-- The matrices over `F_p` of the action of the cover on `F_p^n`, transported through an
additive isomorphism `e` onto the natural module of the factor `j` (natural action for
`b = false`, dual action for `b = true`). -/
noncomputable def cMat (p : ℕ) (cp : CentralProductPres) {n : ℕ} (j : cp.ι) (b : Bool)
    (e : (Fin n → ZMod p) ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)) :
    cp.Cover →* Matrix (Fin n) (Fin n) (ZMod p) where
  toFun x := LinearMap.toMatrix' ((e.symm.toAddMonoidHom.comp
    ((Matrix.mulVecLin (Alg.natActD cp j b x)).toAddMonoidHom.comp
      e.toAddMonoidHom)).toZModLinearMap p)
  map_one' := by
    apply mat_ext
    intro v
    simp [LinearMap.toMatrix'_mulVec, natActD_one]
  map_mul' x x' := by
    apply mat_ext
    intro v
    simp [LinearMap.toMatrix'_mulVec, natActD_mul, ← Matrix.mulVec_mulVec]

theorem cMat_mulVec (p : ℕ) (cp : CentralProductPres) {n : ℕ} (j : cp.ι) (b : Bool)
    (e : (Fin n → ZMod p) ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)) (x : cp.Cover)
    (v : Fin n → ZMod p) :
    e (cMat p cp j b e x *ᵥ v) = Alg.natActD cp j b x *ᵥ e v := by
  simp [cMat, LinearMap.toMatrix'_mulVec]

/-- **The cohomology of the cubic quotient on a call, from a central-product cover of `D̂`**
(`tensor:change-origin-h`, with the inflation step of the proof of `tensor:cubic-cohomology`). On a call satisfying the invariant, with irreducible arguments, for
`C ≥ W9Deep.lcC1` and the representation `ρ` with the listed matrices: let `cp` be a valid
explicit central product of classical groups in the stable range in characteristic `p`, and let
`e_k : V_k → K_{j_k}^{n_{j_k}}` be additive isomorphisms such that every element of `D̂` acts on
the three arguments as some element of the cover acts on the natural (`b_k = false`) or dual
(`b_k = true`) modules through `e_k`, and conversely. Then the two conclusions of
`W11Deep.g6_cubic` hold: `H¹(D̂, Z/J(Z))` vanishes on the cocycles that lie in `J(Z)` on the
kernel of the action on the three arguments, and `(Z/J(Z))^{D̂} = 0`. -/
theorem g6_glue {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
    (hirr : ∀ k < 3, IrredArg f k) [Fact f.1.field.p.Prime]
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
    (hρ : f.1.RepOK (decFp f.1.field.p) ρ)
    {cp : CentralProductPres} (hcp : cp.Valid f.1.field.p) (hst : ∀ F ∈ cp.factors, F.Stable)
    (j : Fin 3 → cp.ι) (b : Fin 3 → Bool)
    (e : ∀ k : Fin 3, (Fin (f.1.d k) → ZMod f.1.field.p) ≃+
      (Fin (cp.factors[j k]).n → (cp.factors[j k]).K))
    (hDC : ∀ h, h ∈ Dh C f ρ → ∃ x : cp.Cover, ∀ (k : Fin 3) v,
      e k (ρ k h *ᵥ v) = Alg.natActD cp (j k) (b k) x *ᵥ e k v)
    (hCD : ∀ x : cp.Cover, ∃ h, h ∈ Dh C f ρ ∧ ∀ (k : Fin 3) v,
      e k (ρ k h *ᵥ v) = Alg.natActD cp (j k) (b k) x *ᵥ e k v) :
    (∀ γ : f.1.H → Fin f.1.D → ZMod f.1.field.p,
      (∀ g h, g ∈ Dh C f ρ → h ∈ Dh C f ρ →
        γ (g * h) - (γ g + f.1.L ρ g *ᵥ γ h) ∈ jSpan C f) →
      (∀ h, (∀ k < 3, ρ k h = 1) → γ h ∈ jSpan C f) →
      ∃ b : Fin f.1.D → ZMod f.1.field.p, ∀ h, h ∈ Dh C f ρ →
        γ h - (f.1.L ρ h *ᵥ b - b) ∈ jSpan C f) ∧
    ∀ v : Fin f.1.D → ZMod f.1.field.p,
      (∀ h, h ∈ Dh C f ρ → f.1.L ρ h *ᵥ v - v ∈ jSpan C f) → v ∈ jSpan C f := by
  set p := f.1.field.p
  set Ψ := ΨI (F := ZMod p) f.1 hf.shape with hΨ
  -- the cover matrices on the three arguments
  let N : ∀ k : Fin 3, cp.Cover →* Matrix (Fin (f.1.d k)) (Fin (f.1.d k)) (ZMod p) :=
    fun k => cMat p cp (j k) (b k) (e k)
  have hN : ∀ (k : Fin 3) x v, e k (N k x *ᵥ v) = Alg.natActD cp (j k) (b k) x *ᵥ e k v :=
    fun k => cMat_mulVec p cp (j k) (b k) (e k)
  let N₀ : cp.Cover →* Matrix (Fin (f.1.d 0)) (Fin (f.1.d 0)) (ZMod p) := N 0
  let N₁ : cp.Cover →* Matrix (Fin (f.1.d 1)) (Fin (f.1.d 1)) (ZMod p) := N 1
  let N₂ : cp.Cover →* Matrix (Fin (f.1.d 2)) (Fin (f.1.d 2)) (ZMod p) := N 2
  -- related elements of `D̂` and of the cover
  let Rl : ↥(Dh C f ρ) → cp.Cover → Prop := fun g x =>
    ∀ (k : Fin 3) v, e k (ρ k g *ᵥ v) = Alg.natActD cp (j k) (b k) x *ᵥ e k v
  have hrel : ∀ g x, Rl g x → ∀ k : Fin 3, ρ k g = N k x := by
    intro g x h k
    apply mat_ext
    intro v
    apply (e k).injective
    rw [h k v, hN k x v]
  have hcov : ∀ g, ∃ x, Rl g x := fun g => hDC g.1 g.2
  have hsurj : ∀ x, ∃ g, Rl g x := fun x => by
    obtain ⟨h, hh, hR⟩ := hCD x
    exact ⟨⟨h, hh⟩, hR⟩
  have hM : ∀ g x, Rl g x → mRep (Mh (C := C) (ρ := ρ) 0) g = mRep N₀ x ∧
      mRep (Mh (C := C) (ρ := ρ) 1) g = mRep N₁ x ∧
      mRep (Mh (C := C) (ρ := ρ) 2) g = mRep N₂ x := by
    intro g x h
    refine ⟨?_, ?_, ?_⟩
    · show Matrix.toLinAlgEquiv' (ρ 0 g) = Matrix.toLinAlgEquiv' (N 0 x)
      exact congrArg _ (hrel g x h 0)
    · show Matrix.toLinAlgEquiv' (ρ 1 g) = Matrix.toLinAlgEquiv' (N 1 x)
      exact congrArg _ (hrel g x h 1)
    · show Matrix.toLinAlgEquiv' (ρ 2 g) = Matrix.toLinAlgEquiv' (N 2 x)
      exact congrArg _ (hrel g x h 2)
  set T := cubeRep (mRep (Mh (C := C) (ρ := ρ) 0)) (mRep (Mh (C := C) (ρ := ρ) 1))
    (mRep (Mh (C := C) (ρ := ρ) 2))
  set T' := cubeRep (mRep N₀) (mRep N₁) (mRep N₂)
  set J := pairingSub (mRep (Mh (C := C) (ρ := ρ) 0)) (mRep (Mh (C := C) (ρ := ρ) 1))
    (mRep (Mh (C := C) (ρ := ρ) 2))
  have hJeq : J = pairingSub (mRep N₀) (mRep N₁) (mRep N₂) :=
    pairingSub_eq_of_rel _ _ _ _ _ _
      (fun g => (hcov g).imp fun x hx => hM g x hx)
      (fun x => (hsurj x).imp fun g hg => hM g x hg)
  have hJw : ∀ w, w ∈ jSpan C f ↔ Ψ w ∈ J := mem_jSpan_iff hf hC hρ hirr
  have hΨL : ∀ (g : ↥(Dh C f ρ)) w, Ψ (f.1.L ρ g *ᵥ w) = T g (Ψ w) :=
    fun g w => ΨI_L hf.shape ρ g.1 w
  have hJinv : ∀ g, ∀ w ∈ J, T g w ∈ J := fun g w hw => pairingSub_invariant _ _ _ g hw
  -- `H^1` and `H^0` of the cover
  have hH : H1QuotZero T' ⊤ J.toAddSubgroup := by
    rw [hJeq]
    exact fp_cubic_h1 (p := p) hcp hst (mRep N₀) (mRep N₁) (mRep N₂) (j 0) (j 1) (j 2)
      (b 0) (b 1) (b 2) (e 0) (e 1) (e 2) (hN 0) (hN 1) (hN 2)
  have hH0 : H0QuotZero T' ⊤ J.toAddSubgroup := by
    rw [hJeq]
    exact fp_cubic_h0 (p := p) hcp hst (mRep N₀) (mRep N₁) (mRep N₂) (j 0) (j 1) (j 2)
      (b 0) (b 1) (b 2) (e 0) (e 1) (e 2) (hN 0) (hN 1) (hN 2)
  have hmul : ∀ g h x x', Rl g x → Rl h x' → Rl (g * h) (x * x') := by
    intro g h x x' hg hh k v
    rw [Subgroup.coe_mul, map_mul, ← Matrix.mulVec_mulVec, hg k, hh k, Matrix.mulVec_mulVec,
      natActD_mul]
  have hact : ∀ g x, Rl g x → T g = T' x := by
    intro g x h
    obtain ⟨h0, h1, h2⟩ := hM g x h
    show TensorProduct.map (mRep (Mh (C := C) (ρ := ρ) 0) g)
        (TensorProduct.map (mRep (Mh (C := C) (ρ := ρ) 1) g) (mRep (Mh (C := C) (ρ := ρ) 2) g)) =
      TensorProduct.map (mRep N₀ x) (TensorProduct.map (mRep N₁ x) (mRep N₂ x))
    rw [h0, h1, h2]
  refine ⟨fun γ hγ hker => ?_, fun v hv => ?_⟩
  · have hc : ∀ g h : ↥(Dh C f ρ), Ψ (γ (g * h)) - (Ψ (γ g) + T g (Ψ (γ h))) ∈ J := by
      intro g h
      have := (hJw _).1 (hγ g h g.2 h.2)
      rwa [map_sub, map_add, hΨL] at this
    have hk : ∀ g g' x, Rl g x → Rl g' x → Ψ (γ ↑(g⁻¹ * g')) ∈ J := by
      intro g g' x hg hg'
      refine (hJw _).1 (hker _ fun k hk => ?_)
      have heq : ρ k g = ρ k g' :=
        (hrel g x hg ⟨k, hk⟩).trans (hrel g' x hg' ⟨k, hk⟩).symm
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, ← heq, ← map_mul, inv_mul_cancel, map_one]
    obtain ⟨b', hb'⟩ := h1_transfer T T' J hJinv Rl hcov hsurj hmul hact
      (fun g => Ψ (γ g)) hc hk hH
    refine ⟨Ψ.symm b', fun h hh => (hJw _).2 ?_⟩
    rw [map_sub, map_sub, hΨL ⟨h, hh⟩, LinearEquiv.apply_symm_apply]
    exact hb' ⟨h, hh⟩
  · rw [hJw]
    refine hH0 (Ψ v) (AddSubgroup.mem_top _) fun x => ?_
    obtain ⟨g, hg⟩ := hsurj x
    rw [← hact g x hg, ← hΨL, ← map_sub, Submodule.mem_toAddSubgroup]
    exact (hJw _).1 (hv g g.2)

end GroupIso.W12Cubic
