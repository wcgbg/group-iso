import GroupIso.ThreeTensor.F4Cubic.HeadL2Ann

/-!
# `cubic:detection`: every simple type outside `𝓛₂` embeds in some `C_j`

`cubic:detection`, the clause "Every simple type outside `𝓛₂` occurring in
the given degree-three tensor modules embeds in at least one `C_j`" (`cubic:detection`; proof of `cubic:detection`), in the setting of the head (`Alg3.HeadInst`) where the lemma is used (proof of
`thm:deg3`, `tensor:completing-equation-m`). The given degree-three tensor module is the explicit module `Z`
of `y` (`HeadInst.Valid.fixedCopies`: fixed copies of tensor products of at most three natural or
dual modules); a simple type occurring in it is the type of a nonzero simple subquotient `W/W'`
of `Z`; "outside `𝓛₂`" is `¬ F2Tens.HeadL2` (`F2Tens/DetectL2.lean`).

* `sqIso_of_emb`: a nonzero equivariant map from a simple subquotient `N/P` to `W/J` is an
  isomorphism of `N/P` onto the simple submodule `(φ(N) + J)/J` (`cubic:head-detection`: "A nonzero map
  from a simple module to `C_j` is injective and has image in its socle").
* `detect_sq`: `W4Cubic.cubic_targets_detect` for an arbitrary simple subquotient `W/W'` of `Z`
  (not only a simple summand `W/P` of the head): if an element of the group algebra annihilating
  `W₂ = lowShape` does not kill `W/W'`, some computed target receives a nonzero map from `W/W'`.
  The proof is that of `cubic_targets_detect` (fixed-copies decomposition, `shape_component`,
  `W4Cubic.target_simple_detect`).
* `detect_type`: with `F4Cubic.exists_ann_of_not_headL2`, every nonzero simple subquotient of `Z`
  whose type is not in `𝓛₂` is isomorphic to a nonzero simple submodule `S/J(T_j)` of some
  `C_j = T_j/J(T_j)`.
-/

namespace GroupIso.F4Cubic

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.W7Cubic
  GroupIso.W4Cubic

section Emb

variable {F G V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- **A nonzero map from a simple subquotient is an embedding** (`cubic:head-detection`): if `φ` induces a
nonzero equivariant map `N/P → W/J` (`W8Cubic.Emb`) and `N/P` is simple, then `S = φ(N) + J` is
invariant, `S/J` is a nonzero simple subquotient, and `φ` induces an isomorphism `N/P ≅ S/J`. -/
theorem sqIso_of_emb {A : G → V →ₗ[F] V} {B : G → W →ₗ[F] W} {N P : Submodule F V}
    {J : Submodule F W} {φ : V →ₗ[F] W} (hs : SQ A N P) (hJ : Inv B J)
    (hE : W8Cubic.Emb A B N P J φ) :
    SQ B (N.map φ ⊔ J) J ∧ N.map φ ⊔ J ≠ J ∧ SQIso A N P B (N.map φ ⊔ J) J := by
  obtain ⟨h1, h2, x₀, hx₀, hx₀J⟩ := hE
  have hker : ∀ x ∈ N, φ x ∈ J ↔ x ∈ P := by
    let K : Submodule F V := N ⊓ J.comap φ
    have hPK : P ≤ K := fun x hx => ⟨hs.le hx, h1 x hx⟩
    have hKinv : Inv A K := by
      intro g x hx
      refine ⟨hs.invN g x hx.1, ?_⟩
      show φ (A g x) ∈ J
      have e : φ (A g x) = (φ (A g x) - B g (φ x)) + B g (φ x) := by abel
      rw [e]
      exact J.add_mem (h2 g x hx.1) (hJ g _ hx.2)
    rcases hs.simple K hPK inf_le_left hKinv with hK | hK
    · intro x hx
      exact ⟨fun h => hK ▸ (⟨hx, h⟩ : x ∈ K), fun h => h1 x h⟩
    · exact absurd (hK ▸ hx₀ : x₀ ∈ K).2 hx₀J
  have hiso : SQIso A N P B (N.map φ ⊔ J) J := by
    refine ⟨φ, fun x hx => Submodule.mem_sup_left ⟨x, hx, rfl⟩, hker, fun y hy => ?_, h2⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, j, hj, rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨x, hx, ?_⟩
    have e : φ x - (φ x + j) = -j := by abel
    rw [e]
    exact J.neg_mem hj
  have hSinv : Inv B (N.map φ ⊔ J) := by
    intro g y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, j, hj, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (hJ g j hj))
    have e : B g (φ x) = φ (A g x) - (φ (A g x) - B g (φ x)) := by abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_, hs.invN g x hx, rfl⟩)
      (Submodule.mem_sup_right (h2 g x hx))
  have hne : N ≠ P := by
    rintro rfl
    exact hx₀J (h1 x₀ hx₀)
  exact ⟨hs.of_sqIso hiso le_sup_right hSinv hJ, sqIso_ne hs.le hiso hne, hiso⟩

end Emb

variable {y : HeadInst}

/-- **Detection for an arbitrary simple subquotient of `Z`** (`cubic:detection`, proof of `cubic:detection`): `W4Cubic.cubic_targets_detect` with the head's `P` replaced by any `W'`. Let `W/W'`
be a simple subquotient of the tensor module `Z` of a valid head instance `y`, and `c` an element
of the group algebra annihilating `W₂ = lowShape` but not `W/W'`. Then for some triple `τ` and
every representation `ρT` of `Ĥ` on the target's argument spaces, some linear map `φ : Z → T_τ`
induces a nonzero `Ĥ`-map `W/W' → C_τ = T_τ/J(T_τ)` (`W8Cubic.Emb`). -/
theorem detect_sq [Fact y.p.Prime] (hy : y.Valid)
    {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p)}
    (hρ : y.base.RepOK (decFp y.p) ρ) {ρN : NatRep y} (hρN : y.NatRepOK ρN)
    {W W' : Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p)}
    (hs : SQ (fun g => Matrix.toLin' (y.base.L ρ g)) W W')
    (c : y.base.H →₀ ZMod y.p)
    (hc : (c.sum fun g a => a • shapeMat y.p y.nd (fun k => ρN k g)
      (lowShape y.natDims.length)) = 0)
    (hcW : ∃ w ∈ W, W7Cubic.gact (fun g => Matrix.toLin' (y.base.L ρ g)) c w ∉ W') :
    ∃ τ ∈ triples y.natDims.length, ∀ ρT : (i : ℕ) → (tgtInst y τ).base.H →*
        Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod y.p),
      (tgtInst y τ).base.RepOK (decFp y.p) ρT →
      ∃ φ, W8Cubic.Emb (fun g => Matrix.toLin' (y.base.L ρ g))
        (fun g => Matrix.toLin' ((tgtInst y τ).base.L ρT g)) W W'
        ((tgtInst y τ).base.Psp (decFp y.p)) φ := by
  have hp : y.p.Prime := hy.base.1
  obtain ⟨natShape, hdeg, hidx, hfix⟩ := hy.fixedCopies
  obtain ⟨Φ, hΦ⟩ := hfix ρ hρ ρN hρN
  let M : y.base.H → (k : ℕ) → Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p) :=
    fun g k => ρN k g
  let A : y.base.H → (Fin y.base.D → ZMod y.p) →ₗ[ZMod y.p] (Fin y.base.D → ZMod y.p) :=
    fun g => Matrix.toLin' (y.base.L ρ g)
  -- transport to the tensor module over the natural modules
  have hΦ' : ∀ g x, Φ (A g x) = W7Cubic.shapeAct y.p y.nd M natShape g (Φ x) := by
    intro g x
    simp only [A, Matrix.toLin'_apply]
    exact hΦ g x
  have hiso1 := W7Cubic.sqIso_of_equiv Φ hΦ' W W'
  have hs1 := hs.of_sqIso hiso1 (Submodule.map_mono hs.le)
    (W7Cubic.inv_map_equiv Φ hΦ' hs.invN) (W7Cubic.inv_map_equiv Φ hΦ' hs.invP)
  have hc1 := W7Cubic.gact_sqIso hs.invN hiso1 c hcW
  -- a component
  obtain ⟨comp, hcomp, U, U', hU, hiso2, hcU⟩ :=
    W7Cubic.shape_component y.p y.nd M c natShape _ _ hs1 hc1
  have hlen3 : comp.length ≤ 3 := (TensorShape.length_le_degree hcomp).trans hdeg
  have hlen : ¬ comp.length ≤ 2 := by
    intro hle
    have hann := low_comp_ann hp ρN c hc comp hle (hidx comp hcomp)
    obtain ⟨u, -, hu⟩ := hcU
    apply hu
    rw [W7Cubic.gact_toLin']
    have e : (c.sum fun g a => a • compMat y.p y.nd (M g) comp) = 0 := hann
    rw [e, Matrix.zero_mulVec]
    exact U'.zero_mem
  rcases comp with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, _ | ⟨f₄, rest⟩⟩⟩⟩
  · exact absurd (by simp) hlen
  · exact absurd (by simp) hlen
  · exact absurd (by simp) hlen
  swap
  · exact absurd hlen3 (by simp)
  have hτ : W7Cubic.tripOf f₁ f₂ f₃ ∈ triples y.natDims.length :=
    W7Cubic.tripOf_mem (hidx _ hcomp f₁ (by simp)) (hidx _ hcomp f₂ (by simp))
      (hidx _ hcomp f₃ (by simp))
  refine ⟨W7Cubic.tripOf f₁ f₂ f₃, hτ, fun ρT hρT => ?_⟩
  have hρe : ρT = tgtRep y (W7Cubic.tripOf f₁ f₂ f₃) ρN :=
    tgt_rep_eq (W7Cubic.tripOf f₁ f₂ f₃) hy hρN (tripOK_of_mem hτ) hρT
  -- the component is the target
  obtain ⟨Ψ, hΨ⟩ := W7Cubic.comp_target_equiv hp ρN f₁ f₂ f₃
  let CT : y.base.H → (Fin (tgtInst y (W7Cubic.tripOf f₁ f₂ f₃)).base.D → ZMod y.p) →ₗ[ZMod y.p]
      (Fin (tgtInst y (W7Cubic.tripOf f₁ f₂ f₃)).base.D → ZMod y.p) :=
    fun g => Matrix.toLin' ((tgtInst y (W7Cubic.tripOf f₁ f₂ f₃)).base.L ρT g)
  have hΨ' : ∀ g x, Ψ (W7Cubic.compAct y.p y.nd M [f₁, f₂, f₃] g x) = CT g (Ψ x) := by
    intro g x
    simp only [CT, Matrix.toLin'_apply]
    rw [hρe]
    exact hΨ g x
  have hiso3 := W7Cubic.sqIso_of_equiv Ψ hΨ' U U'
  have hs3 := hU.of_sqIso hiso3 (Submodule.map_mono hU.le)
    (W7Cubic.inv_map_equiv Ψ hΨ' hU.invN) (W7Cubic.inv_map_equiv Ψ hΨ' hU.invP)
  have hc3 := W7Cubic.gact_sqIso hU.invN hiso3 c hcU
  have hiso := W7Cubic.sqIso_trans hs1.le hiso1 (W7Cubic.sqIso_trans hU.le hiso2 hiso3)
  -- detection inside the target
  obtain ⟨f₀, hf₀P, hf₀e, hf₀ne⟩ := target_simple_detect hy hρN c hc hτ hρT
    (U.map Ψ.toLinearMap) (U'.map Ψ.toLinearMap) hs3.le
    (fun g u hu => hs3.invN g u hu) (fun g u hu => hs3.invP g u hu)
    (fun X h1 h2 h3 => hs3.simple X h1 h2 fun g x hx => h3 g x hx) hc3
  have hE : W8Cubic.Emb CT CT (U.map Ψ.toLinearMap) (U'.map Ψ.toLinearMap)
      ((tgtInst y (W7Cubic.tripOf f₁ f₂ f₃)).base.Psp (decFp y.p)) (Matrix.toLin' f₀) := by
    refine ⟨fun u hu => ?_, fun g u hu => ?_, ?_⟩
    · rw [Matrix.toLin'_apply]
      exact hf₀P u hu
    · simp only [CT, Matrix.toLin'_apply]
      exact hf₀e g u hu
    · obtain ⟨u, hu, hfu⟩ := hf₀ne
      exact ⟨u, hu, by rw [Matrix.toLin'_apply]; exact hfu⟩
  exact W8Cubic.emb_of_sqIso hs.le hiso hE

/-- **Every simple type outside `𝓛₂` occurring in the given degree-three tensor module embeds in
some `C_j`** (`cubic:detection`; proof of `cubic:detection`), in the setting of the head. Let `y` be a
valid head instance, `ρ` and `ρN` representations of `Ĥ` with the listed matrices on the tensor
module `Z` and on the natural modules, and `W/W'` a nonzero simple subquotient of `Z` whose type
is not in `𝓛₂` (`¬ F2Tens.HeadL2`: not trivial, and not a constituent of a natural or dual module
or of a tensor product of two such). Then for some computed triple `τ` and every representation
`ρT` of `Ĥ` with the listed matrices on the target, there is a nonzero simple submodule
`S/J(T_τ)` of `C_τ = T_τ/J(T_τ)` isomorphic to `W/W'` as an `Ĥ`-module. -/
theorem detect_type [Fact y.p.Prime] (hy : y.Valid)
    {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p)}
    (hρ : y.base.RepOK (decFp y.p) ρ) {ρN : NatRep y} (hρN : y.NatRepOK ρN)
    {W W' : Submodule (ZMod y.p) (Fin y.base.D → ZMod y.p)}
    (hs : SQ (fun g => Matrix.toLin' (y.base.L ρ g)) W W') (hne : W ≠ W')
    (hL : ¬F2Tens.HeadL2 y ρN (fun g => Matrix.toLin' (y.base.L ρ g)) W W') :
    ∃ τ ∈ triples y.natDims.length, ∀ ρT : (i : ℕ) → (tgtInst y τ).base.H →*
        Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod y.p),
      (tgtInst y τ).base.RepOK (decFp y.p) ρT →
      ∃ S : Submodule (ZMod y.p) (Fin (tgtInst y τ).base.D → ZMod y.p),
        SQ (fun g => Matrix.toLin' ((tgtInst y τ).base.L ρT g)) S
          ((tgtInst y τ).base.Psp (decFp y.p)) ∧
        S ≠ (tgtInst y τ).base.Psp (decFp y.p) ∧
        SQIso (fun g => Matrix.toLin' (y.base.L ρ g)) W W'
          (fun g => Matrix.toLin' ((tgtInst y τ).base.L ρT g)) S
          ((tgtInst y τ).base.Psp (decFp y.p)) := by
  obtain ⟨c, hc, hcW⟩ := exists_ann_of_not_headL2 (fun k g h => map_mul (ρN k) g h)
    (fun k => map_one (ρN k))
    (fun g h x => by
      simp only [Matrix.toLin'_apply, Alg2.L_mul hy.base g h, Matrix.mulVec_mulVec])
    (fun x => by simp only [Matrix.toLin'_apply, Alg2.L_one hy.base, Matrix.one_mulVec])
    hs hne hL
  obtain ⟨τ, hτ, hall⟩ := detect_sq hy hρ hρN hs c hc hcW
  refine ⟨τ, hτ, fun ρT hρT => ?_⟩
  obtain ⟨φ, hE⟩ := hall ρT hρT
  have hv := tgt_valid hy (tripOK_of_mem hτ)
  have hJ : Inv (fun g => Matrix.toLin' ((tgtInst y τ).base.L ρT g))
      ((tgtInst y τ).base.Psp (decFp y.p)) := fun g x hx =>
    Alg2.Psp_mulVec_mem hv.base hρT g hx
  exact ⟨_, sqIso_of_emb hs hJ hE⟩

end GroupIso.F4Cubic
