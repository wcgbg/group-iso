import GroupIso.Classical.Alg.Cogen.W21Sp.Assembly
import GroupIso.Classical.Alg.Cogen.W20.Head
import GroupIso.Classical.Alg.Cogen.W13.BlkSep
import GroupIso.Classical.Alg.Cogen.W17.FixOut
import GroupIso.Classical.Alg.Cogen.W17.FixLemmas

/-!
# The square of a symplectic factor inside `M₂/M₂^D`

A helper for `W21CogenSp.envCover0_spSquare` (`family:binary-images`, `family:representation-reduction`),
namespace `GroupIso.W21CogenSp`. Let `c₀ = V^{δ₁} ⊗ V^{δ₂}` be a component of degree two of the
ambient module `M`, of a symplectic factor `a`. By polar duality (`dual_iso`, matrices `Q₁`, `Q₂`
with `R_{δ_i} Q_i = Q_i R`) the module `V ⊗ V` of `sqJ I a false 0 0` embeds equivariantly in the
degree-two part `M₂` of `M`, as the block `c₀`, by `X ↦ Q₁ X Q₂ᵀ` (`exists_iota`); a vector whose
image is fixed is fixed. So its maps to `M₂/M₂^D = fqOut I` (the module of `fqOut` is `M₂`, the
numerator everything, the denominator the fixed vectors `M₂^D`, and the listed matrices act as the
generators, `fq_target`) satisfy the hypotheses on `o₁` of `envCover0_of_spSq`.

* `two_repM`: the action on a component `V^{δ₁} ⊗ V^{δ₂}` in matrix coordinates;
* `shSplit_mem`, `exists_blk_mem`: a component as a block;
* `exists_iota`, `fq_target`.

All proved; no citation.
-/

namespace GroupIso.W21CogenSp

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen
  GroupIso.W17Cogen GroupIso.W11Cogen GroupIso.Classical.W5Cogen GroupIso.GroupIsoSec.ModAlg
  GroupIso.GroupIsoSec.CohomAlg2 Matrix GroupIso.W15Cogen GroupIso.W20CogenSL

/-- **The action on a component `V^{δ₁} ⊗ V^{δ₂}` is `X ↦ R_{δ₁} X R_{δ₂}ᵀ`.** -/
theorem two_repM (K : ReprRedInst) [Fact K.p.Prime] (a : ℕ) (δ₁ δ₂ : Bool) (t₁ t₂ : ℕ)
    (g : (subInst K [[⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩]]).grp)
    (X : Matrix (Fin (K.d a)) (Fin (K.d a)) (ZMod K.p)) :
    (subInst K [[⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩]]).repM g (flat X) =
      flat (natMat K a δ₁ g * X * (natMat K a δ₂ g)ᵀ) := by
  change blockSum (kron (factorMat K.p K.d (fun i =>
      (((subInst K [[⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩]]).natGL i g : GL _ _) :
      Matrix _ _ (ZMod K.p))) ⟨a, δ₁, t₁⟩) (kron (factorMat K.p K.d (fun i =>
      (((subInst K [[⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩]]).natGL i g : GL _ _) :
      Matrix _ _ (ZMod K.p))) ⟨a, δ₂, t₂⟩) 1)) 1 *ᵥ flat X = _
  rw [W10Cogen.factorMat_eq (subInst K [[⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩]]),
    W10Cogen.factorMat_eq (subInst K [[⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩]]),
    kerTypeRep_eq_natMat, kerTypeRep_eq_natMat]
  exact flat_mulVec _ _ _ X

/-- **A component is a block** of a split. -/
theorem shSplit_mem (K : ReprRedInst) [Fact K.p.Prime] (c : Component) :
    ∀ Z : TensorShape, c ∈ Z → ∃ Z', ShSplit K Z [c] Z'
  | [], h => absurd h List.not_mem_nil
  | c' :: Z, h => by
    by_cases hc : c' = c
    · subst hc
      exact ⟨Z, shSplit_head (I := K) c' Z⟩
    · have hZ : c ∈ Z := by
        rcases List.mem_cons.1 h with h' | h'
        · exact absurd h'.symm hc
        · exact h'
      obtain ⟨Z', h'⟩ := shSplit_mem K c Z hZ
      exact ⟨c' :: Z', shSplit_consR K c' h'⟩

theorem exists_blk_mem (K : ReprRedInst) [Fact K.p.Prime] (c : Component) (hc : c ∈ K.shape) :
    Nonempty (Blk K [c]) := by
  obtain ⟨Z', B, hB⟩ := shSplit_mem K c K.shape hc
  exact ⟨⟨B.put₁, B.get₁, B.get₁_put₁, fun g y => BiData.put₁_rep hB g y⟩⟩

theorem cancel_units {R : Type*} [CommRing R] {d : ℕ} {Q₁ Q₂ X Y : Matrix (Fin d) (Fin d) R}
    (hQ₁ : IsUnit Q₁.det) (hQ₂ : IsUnit Q₂.det) (h : Q₁ * X * Q₂ᵀ = Q₁ * Y * Q₂ᵀ) : X = Y := by
  have hQ₂' : IsUnit Q₂ᵀ.det := by rwa [Matrix.det_transpose]
  have h1 := congrArg (fun M => Q₁⁻¹ * M * (Q₂ᵀ)⁻¹) h
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ₁, Matrix.one_mul] at h1
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ₂'] using h1

/-- **The square `V ⊗ V` inside `M₂`**, through a component `V^{δ₁} ⊗ V^{δ₂}` of degree two and the
polar-duality isomorphisms `Q₁`, `Q₂`. -/
theorem exists_iota (I : ReprRedInst) [Fact I.p.Prime] (a : ℕ) (δ₁ δ₂ : Bool) (t₁ t₂ : ℕ)
    (hc0 : [⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩] ∈ I.shape)
    (Q₁ Q₂ : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) (hQ₁ : IsUnit Q₁.det)
    (hQ₂ : IsUnit Q₂.det) (h₁ : ∀ g, natMat I a δ₁ g * Q₁ = Q₁ * natMat I a false g)
    (h₂ : ∀ g, natMat I a δ₂ g * Q₂ = Q₂ * natMat I a false g) :
    ∃ ι : (Fin (sqJ I a false 0 0).D → ZMod I.p) →+
        (Fin (subInst I (I.shape.filter deg2B)).D → ZMod I.p),
      (∀ g v, ι ((sqJ I a false 0 0).repM g v) = (subInst I (I.shape.filter deg2B)).repM g (ι v)) ∧
      ∀ v, (∀ g, (subInst I (I.shape.filter deg2B)).repM g (ι v) = ι v) →
        ∀ g, (sqJ I a false 0 0).repM g v = v := by
  set I₂ := subInst I (I.shape.filter deg2B) with hI₂
  have hc : [⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩] ∈ I₂.shape :=
    List.mem_filter.2 ⟨hc0, by simp [deg2B]⟩
  obtain ⟨b⟩ := exists_blk_mem I₂ _ hc
  let flatC : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) ≃+
      (Fin (subInst I₂ [[⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩]]).D → ZMod I.p) := flat
  let cM : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) →+
      Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) :=
    { toFun := fun X => Q₁ * X * Q₂ᵀ
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  let cj : (Fin (sqJ I a false 0 0).D → ZMod I.p) →+
      (Fin (subInst I₂ [[⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩]]).D → ZMod I.p) :=
    flatC.toAddMonoidHom.comp (cM.comp (flatJ I a false 0 0).symm.toAddMonoidHom)
  have hcj : ∀ X, cj (flatJ I a false 0 0 X) = flatC (Q₁ * X * Q₂ᵀ) := fun X => by
    simp [cj, cM]
  have hrep : ∀ g X, (subInst I₂ [[⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩]]).repM g
      (cj (flatJ I a false 0 0 X)) = cj ((sqJ I a false 0 0).repM g (flatJ I a false 0 0 X)) := by
    intro g X
    rw [hcj]
    refine (two_repM I₂ a δ₁ δ₂ t₁ t₂ g (Q₁ * X * Q₂ᵀ)).trans ?_
    have hs := sqJ_repM (I := I) (a := a) (δ := false) (t₁ := 0) (t₂ := 0) g X
    erw [hs, hcj]
    change flatC (natMat I a δ₁ g * (Q₁ * X * Q₂ᵀ) * (natMat I a δ₂ g)ᵀ) =
      flatC (Q₁ * (natMat I a false g * X * (natMat I a false g)ᵀ) * Q₂ᵀ)
    congr 1
    have e₂ : Q₂ᵀ * (natMat I a δ₂ g)ᵀ = (natMat I a false g)ᵀ * Q₂ᵀ := by
      rw [← Matrix.transpose_mul, h₂ g, Matrix.transpose_mul]
    calc natMat I a δ₁ g * (Q₁ * X * Q₂ᵀ) * (natMat I a δ₂ g)ᵀ
        = (natMat I a δ₁ g * Q₁) * X * (Q₂ᵀ * (natMat I a δ₂ g)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = Q₁ * (natMat I a false g * X * (natMat I a false g)ᵀ) * Q₂ᵀ := by
          rw [h₁ g, e₂]; simp only [Matrix.mul_assoc]
  refine ⟨b.put.comp cj, fun g v => ?_, fun v hv g => ?_⟩
  · obtain ⟨X, rfl⟩ := (flatJ I a false 0 0).surjective v
    change b.put (cj _) = I₂.repM g (b.put (cj (flatJ I a false 0 0 X)))
    exact (congrArg b.put (hrep g X)).symm.trans (b.rep g _).symm
  · obtain ⟨X, rfl⟩ := (flatJ I a false 0 0).surjective v
    have h1 := congrArg b.get (hv g)
    change b.get (I₂.repM g (b.put (cj (flatJ I a false 0 0 X)))) =
      b.get (b.put (cj (flatJ I a false 0 0 X))) at h1
    rw [show I₂.repM g (b.put (cj (flatJ I a false 0 0 X))) =
      b.put (cj ((sqJ I a false 0 0).repM g (flatJ I a false 0 0 X))) from
        (b.rep g _).trans (congrArg b.put (hrep g X)), b.gp, b.gp] at h1
    have hs := sqJ_repM (I := I) (a := a) (δ := false) (t₁ := 0) (t₂ := 0) g X
    erw [hs] at h1 ⊢
    rw [hcj, hcj] at h1
    congr 1
    exact cancel_units hQ₁ hQ₂ (flatC.injective h1)

/-- **The target `M₂/M₂^D`**: an embedding `ι` of `V ⊗ V` into `M₂`, equivariant and reflecting
fixed vectors, gives the hypotheses on `o₁ = fqOut I` of `envCover0_of_spSq`. -/
theorem fq_target (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (a : ℕ)
    (ι : (Fin (sqJ I a false 0 0).D → ZMod I.p) →+
      (Fin (subInst I (I.shape.filter deg2B)).D → ZMod I.p))
    (hι : ∀ g v, ι ((sqJ I a false 0 0).repM g v) =
      (subInst I (I.shape.filter deg2B)).repM g (ι v))
    (hιfix : ∀ v, (∀ g, (subInst I (I.shape.filter deg2B)).repM g (ι v) = ι v) →
      ∀ g, (sqJ I a false 0 0).repM g v = v) :
    ∃ ι₁ : (Fin (sqJ I a false 0 0).D → ZMod I.p) →+ (Fin (fqOut I).modE.dim → ZMod I.p),
      (∀ v, ι₁ v ∈ (sqJ I a false 0 0).numOf (fqOut I).modE) ∧
      (∀ j < (sqJ I a false 0 0).gens.length, ∀ g : (sqJ I a false 0 0).grp,
        IsGen (sqJ I a false 0 0) j g → ∀ v,
        ι₁ ((sqJ I a false 0 0).repM g v) =
          decMat (decFp I.p) (fqOut I).modE.dim (fqOut I).modE.dim
            ((fqOut I).modE.act.getD j []) *ᵥ ι₁ v) ∧
      (∀ v, ι₁ v ∈ (sqJ I a false 0 0).denOf (fqOut I).modE ↔
        ∀ g, (sqJ I a false 0 0).repM g v = v) := by
  have hK : (subInst I (I.shape.filter deg2B)).Valid := W13Cogen.subInst_valid hI _ fun c hc => List.mem_of_mem_filter hc
  have hmod : (fqOut I).modE = ⟨shDimL (subInst I (I.shape.filter deg2B)).dims (shapeT (subInst I (I.shape.filter deg2B)).shape),
      genMatsL (subInst I (I.shape.filter deg2B)).p (shDimL (subInst I (I.shape.filter deg2B)).dims (shapeT (subInst I (I.shape.filter deg2B)).shape)) (subInst I (I.shape.filter deg2B)).dims (subInst I (I.shape.filter deg2B)).gens (shapeT (subInst I (I.shape.filter deg2B)).shape),
      idMatL (shDimL (subInst I (I.shape.filter deg2B)).dims (shapeT (subInst I (I.shape.filter deg2B)).shape)),
      fixL (subInst I (I.shape.filter deg2B)).p (shDimL (subInst I (I.shape.filter deg2B)).dims (shapeT (subInst I (I.shape.filter deg2B)).shape))
        (genMatsL (subInst I (I.shape.filter deg2B)).p (shDimL (subInst I (I.shape.filter deg2B)).dims (shapeT (subInst I (I.shape.filter deg2B)).shape)) (subInst I (I.shape.filter deg2B)).dims (subInst I (I.shape.filter deg2B)).gens (shapeT (subInst I (I.shape.filter deg2B)).shape))⟩ := by
    unfold fqOut
    rfl
  rw [hmod]
  suffices key : ∀ N (hN : N = (subInst I (I.shape.filter deg2B)).D),
      ∃ ι₁ : (Fin (sqJ I a false 0 0).D → ZMod I.p) →+ (Fin N → ZMod I.p),
        (∀ v, ι₁ v ∈ (sqJ I a false 0 0).numOf ⟨N, genMatsL (subInst I (I.shape.filter deg2B)).p N (subInst I (I.shape.filter deg2B)).dims (subInst I (I.shape.filter deg2B)).gens
          (shapeT (subInst I (I.shape.filter deg2B)).shape), idMatL N, fixL (subInst I (I.shape.filter deg2B)).p N (genMatsL (subInst I (I.shape.filter deg2B)).p N (subInst I (I.shape.filter deg2B)).dims (subInst I (I.shape.filter deg2B)).gens
          (shapeT (subInst I (I.shape.filter deg2B)).shape))⟩) ∧
        (∀ j < (sqJ I a false 0 0).gens.length, ∀ g : (sqJ I a false 0 0).grp,
          IsGen (sqJ I a false 0 0) j g → ∀ v,
          ι₁ ((sqJ I a false 0 0).repM g v) =
            decMat (decFp I.p) N N ((genMatsL (subInst I (I.shape.filter deg2B)).p N (subInst I (I.shape.filter deg2B)).dims (subInst I (I.shape.filter deg2B)).gens
              (shapeT (subInst I (I.shape.filter deg2B)).shape)).getD j []) *ᵥ ι₁ v) ∧
        (∀ v, ι₁ v ∈ (sqJ I a false 0 0).denOf ⟨N, genMatsL (subInst I (I.shape.filter deg2B)).p N (subInst I (I.shape.filter deg2B)).dims (subInst I (I.shape.filter deg2B)).gens
          (shapeT (subInst I (I.shape.filter deg2B)).shape), idMatL N, fixL (subInst I (I.shape.filter deg2B)).p N (genMatsL (subInst I (I.shape.filter deg2B)).p N (subInst I (I.shape.filter deg2B)).dims (subInst I (I.shape.filter deg2B)).gens
          (shapeT (subInst I (I.shape.filter deg2B)).shape))⟩ ↔ ∀ g, (sqJ I a false 0 0).repM g v = v) from
    key _ (shDimL_eq (subInst I (I.shape.filter deg2B)) hK)
  rintro N rfl
  have hgen : ∀ j < (subInst I (I.shape.filter deg2B)).gens.length, ∀ g : (subInst I (I.shape.filter deg2B)).grp, IsGen (subInst I (I.shape.filter deg2B)) j g → ∀ v,
      decMat (decFp I.p) (subInst I (I.shape.filter deg2B)).D (subInst I (I.shape.filter deg2B)).D ((genMatsL (subInst I (I.shape.filter deg2B)).p (subInst I (I.shape.filter deg2B)).D (subInst I (I.shape.filter deg2B)).dims (subInst I (I.shape.filter deg2B)).gens
        (shapeT (subInst I (I.shape.filter deg2B)).shape)).getD j []) *ᵥ v = (subInst I (I.shape.filter deg2B)).repM g v := by
    intro j hj g hg v
    rw [decMat_genMatsL (subInst I (I.shape.filter deg2B)) hK hj, repM_gen (subInst I (I.shape.filter deg2B)) hg]
  have hlen : (genMatsL (subInst I (I.shape.filter deg2B)).p (subInst I (I.shape.filter deg2B)).D (subInst I (I.shape.filter deg2B)).dims (subInst I (I.shape.filter deg2B)).gens (shapeT (subInst I (I.shape.filter deg2B)).shape)).length = (subInst I (I.shape.filter deg2B)).gens.length := by
    simp [genMatsL]
  have hfix : ∀ y, y ∈ spanVecs (decFp I.p) (subInst I (I.shape.filter deg2B)).D (fixL (subInst I (I.shape.filter deg2B)).p (subInst I (I.shape.filter deg2B)).D (genMatsL (subInst I (I.shape.filter deg2B)).p (subInst I (I.shape.filter deg2B)).D (subInst I (I.shape.filter deg2B)).dims
      (subInst I (I.shape.filter deg2B)).gens (shapeT (subInst I (I.shape.filter deg2B)).shape))) ↔ ∀ g, (subInst I (I.shape.filter deg2B)).repM g y = y := by
    intro y
    rw [mem_fixL_iff, hlen]
    constructor
    · intro h
      refine GroupIso.W7Cogen.grp_induction (subInst I (I.shape.filter deg2B)) (P := fun g => (subInst I (I.shape.filter deg2B)).repM g y = y) ?_ ?_ ?_ ?_
      · rw [map_one]; rfl
      · intro g h' hg hh
        rw [map_mul, mul_apply_eq_comp, hh, hg]
      · intro g hg
        have e : (subInst I (I.shape.filter deg2B)).repM g⁻¹ ((subInst I (I.shape.filter deg2B)).repM g y) = y := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
        rwa [hg] at e
      · rintro g ⟨j, hj, hgj⟩
        rw [← hgen j hj g hgj]
        exact h j hj
    · intro h j hj
      obtain ⟨g, hg⟩ := GroupIso.W7Cogen.exists_gen (subInst I (I.shape.filter deg2B)) hK hj
      rw [hgen j hj g hg]
      exact h g
  refine ⟨ι, fun v => ?_, fun j hj g hg v => ?_, fun v => ?_⟩
  · change ι v ∈ (spanVecs (decFp I.p) (subInst I (I.shape.filter deg2B)).D (idMatL (subInst I (I.shape.filter deg2B)).D)).toAddSubgroup
    rw [spanVecs_idMatL (subInst I (I.shape.filter deg2B))]
    trivial
  · rw [hι g v, hgen j hj g hg]
  · change ι v ∈ spanVecs (decFp I.p) (subInst I (I.shape.filter deg2B)).D _ ↔ _
    rw [hfix]
    exact ⟨hιfix v, fun h g => by rw [← hι g v, h g]⟩

end GroupIso.W21CogenSp
