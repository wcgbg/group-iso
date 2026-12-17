import GroupIso.ThreeTensor.F2Tens.CoverL2
import GroupIso.ThreeTensor.F1Tens.CubicH0

/-!
# `cubic:detection`: no type in `𝓛₂` embeds in any `C_j`

`tensor:cubic-targets-semisimple-comparison` (the set `𝓛₂`) and `cubic:detection` ("whereas no type in `𝓛₂` embeds in any
`C_j`"; proof of `cubic:detection`, from `tensor:insertion-support` (ii), `tensor:insertion-support`, after
prime-field descent, `tensor:insertion-support`), in the setting of the head (`Alg3.HeadInst`) where
`cubic:detection` is used.

* `HeadL2 y ρN A N P`: the simple subquotient `N/P` of a family `A` of `F_p`-linear maps indexed by
  `Ĥ` has a type in `𝓛₂`: it is trivial (degree zero), or isomorphic to a simple subquotient of a
  natural module `X_k` of `y` or of its dual (`slotM (ρN k) b`), or of a tensor product of two such
  modules. All modules here are over `F_p`; a Frobenius twist of a natural module is isomorphic to
  it over `F_p` (by the Frobenius map of the coordinates), and the tensor shapes of the head use
  untwisted `F_p`-matrices (`Alg4.untw`), so the twists of `tensor:cubic-targets-semisimple-comparison` add no types.
* `tgt_no_L2`: for every computed target `T_j` (`W4Cubic.tgtInst y τ`), no simple submodule
  `S/J(T_j)` of `C_j = T_j/J(T_j)` has a type in `𝓛₂`. Proof: the coordinates `W5Cubic.tΨ`
  identify `C_j` with `T/J(T)` for the cubic module of the cover `∏ G_i` (as in
  `F1Tens.tgt_h0`); `Ĥ` and the cover induce the same transformations on `T` and on the natural
  modules (`HeadInst.ClassicalOK`), so the type is of degree at most two over the cover
  (`Cited.OccursDeg2Fp`), which `F2Tens.cover_socle_all` excludes.
* `GroupIso.ThreeTensor.cubic_detection_L2`: `cubic_detection_full` with this clause added.
-/

namespace GroupIso.ThreeTensor.F2Tens

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.W4Cubic GroupIso.W5Cubic
open GroupIso.Classical GroupIso.GroupIsoSec.CohomAlg2 GroupIso.Deg2 GroupIso.W7Cubic
  GroupIso.W9Cubic GroupIso.W19KerR
open scoped TensorProduct

/-- **The types in `𝓛₂` for the head** (`tensor:cubic-targets-semisimple-comparison`): the simple subquotient `N/P` of the
family `A` (indexed by `Ĥ`) is trivial, or isomorphic to a nonzero simple subquotient of a natural
module `X_k` of `y` or its dual (`slotM (ρN k) b`, `b = true` for the dual), or of the tensor
product of two such modules. -/
def HeadL2 (y : HeadInst) [Fact y.p.Prime] (ρN : NatRep y) {W : Type} [AddCommGroup W] [Module (ZMod y.p) W]
    (A : y.base.H → W →ₗ[ZMod y.p] W) (N P : Submodule (ZMod y.p) W) : Prop :=
  (∀ g, ∀ x ∈ N, A g x - x ∈ P) ∨
  (∃ k < y.natDims.length, ∃ (b : Bool) (N' P' : Submodule (ZMod y.p) (Fin (y.nd k) → ZMod y.p)),
    SQ (fun g => slotM (ρN k) b g) N' P' ∧ N' ≠ P' ∧
      SQIso A N P (fun g => slotM (ρN k) b g) N' P') ∨
  (∃ k < y.natDims.length, ∃ k' < y.natDims.length, ∃ (b b' : Bool)
    (N' P' : Submodule (ZMod y.p) ((Fin (y.nd k) → ZMod y.p) ⊗[ZMod y.p] (Fin (y.nd k') → ZMod y.p))),
    SQ (fun g => (slotM (ρN k) b).tprod (slotM (ρN k') b') g) N' P' ∧ N' ≠ P' ∧
      SQIso A N P (fun g => (slotM (ρN k) b).tprod (slotM (ρN k') b') g) N' P')

variable {y : HeadInst} {τ : Trip}

/-- **No type in `𝓛₂` embeds in a computed target `C_j`** (`cubic:detection`): for a nonzero
simple submodule `S/J(T_j)` of `C_j = T_j/J(T_j)` (`S` invariant under the matrices `L_g` of the
target, `J(T_j)` its denominator), `S/J(T_j)` has no type in `𝓛₂`. -/
theorem tgt_no_L2 [Fact y.p.Prime] (hy : y.Valid) (hτ : TripOK y.natDims.length τ)
    {ρN : NatRep y} (hρN : y.NatRepOK ρN)
    {ρT : (i : ℕ) → y.base.H →*
      Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod y.p)}
    (hρT : (tgtInst y τ).base.RepOK (decFp y.p) ρT)
    (S : Submodule (ZMod y.p) (Fin (tgtInst y τ).base.D → ZMod y.p))
    (hS : SQ (fun g => Matrix.toLin' ((tgtInst y τ).base.L ρT g)) S
      ((tgtInst y τ).base.Psp (decFp y.p)))
    (hne : S ≠ (tgtInst y τ).base.Psp (decFp y.p)) :
    ¬HeadL2 y ρN (fun g => Matrix.toLin' ((tgtInst y τ).base.L ρT g)) S
      ((tgtInst y τ).base.Psp (decFp y.p)) := by
  have : Fact (tgtInst y τ).p.Prime := ⟨hy.base.1⟩
  have hρe := tgt_rep_eq τ hy hρN hτ hρT
  subst hρe
  have hρ := tgtRep_repOK τ hy hρN hτ
  obtain ⟨cp, hcp, hst, hOK⟩ := hy.classical
  obtain ⟨fac, dual, e, hsurj, hcov⟩ := hOK ρN hρN
  obtain ⟨N₀, j₀, b₀, e₀, he₀, hr₀⟩ := slot_cover cp hcp fac dual e τ.1 hτ.1
  obtain ⟨N₁, j₁, b₁, e₁, he₁, hr₁⟩ := slot_cover cp hcp fac dual e τ.2.1 hτ.2.1
  obtain ⟨N₂, j₂, b₂, e₂, he₂, hr₂⟩ := slot_cover cp hcp fac dual e τ.2.2 hτ.2.2
  set ρ := tgtRep y τ ρN
  let N₀' : cp.Cover →* Matrix (Fin ((tgtInst y τ).base.d 0)) (Fin ((tgtInst y τ).base.d 0))
    (ZMod (tgtInst y τ).p) := N₀
  let N₁' : cp.Cover →* Matrix (Fin ((tgtInst y τ).base.d 1)) (Fin ((tgtInst y τ).base.d 1))
    (ZMod (tgtInst y τ).p) := N₁
  let N₂' : cp.Cover →* Matrix (Fin ((tgtInst y τ).base.d 2)) (Fin ((tgtInst y τ).base.d 2))
    (ZMod (tgtInst y τ).p) := N₂
  -- related elements of `Ĥ` and of the cover
  let R : y.base.H → cp.Cover → Prop := fun g x =>
    ∀ k : Fin y.natDims.length, ∀ v, e k (ρN k g *ᵥ v) =
      ThreeTensor.Alg.LocInst.natAct cp (fac k) (dual k) x *ᵥ e k v
  have hM : ∀ g x, R g x → mRep (tM ρ 0) g = mRep N₀' x ∧
      mRep (tM ρ 1) g = mRep N₁' x ∧ mRep (tM ρ 2) g = mRep N₂' x := by
    intro g x h
    refine ⟨?_, ?_, ?_⟩
    · show Matrix.toLinAlgEquiv' (contra (slotHom y ρN τ.1) g) = Matrix.toLinAlgEquiv' (N₀ x)
      rw [hr₀ g x (h ⟨τ.1.1, hτ.1⟩)]
    · show Matrix.toLinAlgEquiv' (contra (slotHom y ρN τ.2.1) g) = Matrix.toLinAlgEquiv' (N₁ x)
      rw [hr₁ g x (h ⟨τ.2.1.1, hτ.2.1⟩)]
    · show Matrix.toLinAlgEquiv' (contra (slotHom y ρN τ.2.2) g) = Matrix.toLinAlgEquiv' (N₂ x)
      rw [hr₂ g x (h ⟨τ.2.2.1, hτ.2.2⟩)]
  set T := cubeRep (mRep (tM ρ 0)) (mRep (tM ρ 1)) (mRep (tM ρ 2))
  set T' := cubeRep (mRep N₀') (mRep N₁') (mRep N₂')
  have hJeq : pairingSub (mRep (tM ρ 0)) (mRep (tM ρ 1)) (mRep (tM ρ 2)) =
      pairingSub (mRep N₀') (mRep N₁') (mRep N₂') :=
    pairingSub_eq_of_rel _ _ _ _ _ _
      (fun g => (hcov g).imp fun x hx => hM g x hx)
      (fun x => (hsurj x).imp fun g hg => hM g x hg)
  have hact : ∀ g x, R g x → T g = T' x := by
    intro g x h
    obtain ⟨h0, h1, h2⟩ := hM g x h
    show TensorProduct.map (mRep (tM ρ 0) g) (TensorProduct.map (mRep (tM ρ 1) g)
        (mRep (tM ρ 2) g)) =
      TensorProduct.map (mRep N₀' x) (TensorProduct.map (mRep N₁' x) (mRep N₂' x))
    rw [h0, h1, h2]
  -- the natural modules of `Ĥ` and of the cover
  let Nk : (k : Fin y.natDims.length) → cp.Cover →* Matrix (Fin (y.nd k)) (Fin (y.nd k))
      (ZMod y.p) := fun k => coverMat (y := y) cp (fac k) (dual k) (e k)
  have hNk : ∀ g x, R g x → ∀ k : Fin y.natDims.length, ρN k g = Nk k x := by
    intro g x h k
    apply mat_ext
    intro v
    apply (e k).injective
    rw [h k v]
    exact (coverMat_mulVec cp (fac k) (dual k) (e k) x v).symm
  have hnatk : ∀ (k : Fin y.natDims.length) (b : Bool),
      Cited.IsNatFp cp (fac k) (if b then !dual k else dual k) (slotM (Nk k) b) :=
    fun k b => isNatFp_slot hcp (Nk k) (e k) (coverMat_mulVec cp (fac k) (dual k) (e k)) b
  -- the coordinates
  let Φ := tΨ (y := y) (τ := τ)
  have hΦ : ∀ g w, Φ (Matrix.toLin' ((tgtInst y τ).base.L ρ g) w) = T g (Φ w) := fun g w => by
    rw [Matrix.toLin'_apply]
    exact tΨ_L g w
  let J := (tgtInst y τ).base.Psp (decFp (tgtInst y τ).p)
  let S' : Submodule (ZMod (tgtInst y τ).p) (Fin (tgtInst y τ).base.D → ZMod (tgtInst y τ).p) := S
  have hS' : SQ (fun g => Matrix.toLin' ((tgtInst y τ).base.L ρ g)) S' J := hS
  have hne' : S' ≠ J := hne
  have hJΦ : J.map Φ.toLinearMap = pairingSub (mRep N₀') (mRep N₁') (mRep N₂') := by
    rw [← hJeq]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (tΨ_Psp hy hρ w).1 hw
    · intro hz
      refine ⟨Φ.symm z, (tΨ_Psp hy hρ _).2 ?_, Φ.apply_symm_apply z⟩
      show Φ (Φ.symm z) ∈ _
      rw [Φ.apply_symm_apply]
      exact hz
  set S₁ := S'.map Φ.toLinearMap
  have iso0 := sqIso_of_equiv (A := fun g => Matrix.toLin' ((tgtInst y τ).base.L ρ g))
    (B := fun g => T g) Φ hΦ S' J
  have hS₁ : SQ (fun g => T g) S₁ (J.map Φ.toLinearMap) :=
    hS'.of_sqIso iso0 (Submodule.map_mono hS'.le) (inv_map_equiv Φ hΦ hS'.invN)
      (inv_map_equiv Φ hΦ hS'.invP)
  have hrelT₁ : ∀ x, ∃ g, T' x = T g := fun x => by
    obtain ⟨g, hg⟩ := hsurj x
    exact ⟨g, (hact g x hg).symm⟩
  have hrelT₂ : ∀ g, ∃ x, T g = T' x := fun g => by
    obtain ⟨x, hx⟩ := hcov g
    exact ⟨x, hact g x hx⟩
  have hS₁' : SQ (fun x => T' x) S₁ (pairingSub (mRep N₀') (mRep N₁') (mRep N₂')) := by
    rw [← hJΦ]
    exact sq_of_rel hrelT₁ hrelT₂ hS₁
  have hne₁ : S₁ ≠ pairingSub (mRep N₀') (mRep N₁') (mRep N₂') := by
    rw [← hJΦ]
    intro h
    exact hne' (Submodule.map_injective_of_injective Φ.injective h)
  have iso1 : SQIso (fun g => T g) S₁ (J.map Φ.toLinearMap)
      (fun g => Matrix.toLin' ((tgtInst y τ).base.L ρ g)) S' J := sqIso_symm hS' hS₁ iso0
  -- the three positions are natural or dual modules of the cover
  have h₀ : Cited.IsNatFp (p := (tgtInst y τ).p) cp j₀ b₀ (mRep N₀') := ⟨e₀, fun x v => he₀ x v⟩
  have h₁ : Cited.IsNatFp (p := (tgtInst y τ).p) cp j₁ b₁ (mRep N₁') := ⟨e₁, fun x v => he₁ x v⟩
  have h₂ : Cited.IsNatFp (p := (tgtInst y τ).p) cp j₂ b₂ (mRep N₂') := ⟨e₂, fun x v => he₂ x v⟩
  refine fun hL => cover_socle_all (p := (tgtInst y τ).p) hcp hst h₀ h₁ h₂ ((List.finRange y.natDims.length).map fac) S₁
    hS₁' hne₁ ?_
  rw [← hJΦ]
  have hmemjs : ∀ k : Fin y.natDims.length, fac k ∈ (List.finRange y.natDims.length).map fac :=
    fun k => List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩
  rcases hL with htriv | ⟨k, hk, b, N', P', hsq, hne', hiso⟩ |
    ⟨k, hk, k', hk', b, b', N', P', hsq, hne', hiso⟩
  · -- trivial
    refine Or.inl fun x z hz => ?_
    obtain ⟨g, hg⟩ := hsurj x
    obtain ⟨w, hw, rfl⟩ := hz
    refine ⟨Matrix.toLin' ((tgtInst y τ).base.L ρ g) w - w, htriv g w hw, ?_⟩
    show Φ (Matrix.toLin' ((tgtInst y τ).base.L ρ g) w - w) = T' x (Φ w) - Φ w
    rw [map_sub, ← hact g x hg]
    exact congrArg (· - Φ w) (hΦ g w)
  · -- a natural or dual module
    let kk : Fin y.natDims.length := ⟨k, hk⟩
    let _ : Module (ZMod (tgtInst y τ).p) (Fin (y.nd k) → ZMod y.p) :=
      inferInstanceAs (Module (ZMod y.p) (Fin (y.nd k) → ZMod y.p))
    have hslot : ∀ g x, R g x → slotM (ρN k) b g = slotM (Nk kk) b x := fun g x h =>
      slotM_eq_of (ρN k) (Nk kk) (hNk g x h kk) b
    refine Or.inr (Or.inl ⟨fac kk, hmemjs kk, _, _, _, _, slotM (Nk kk) b, hnatk kk b, N', P',
      (isq_iff _ _ _).2 ⟨sq_of_rel (A := fun g => slotM (ρN k) b g) (fun x => ?_) (fun g => ?_)
        hsq, hne'⟩, ?_⟩)
    · obtain ⟨g, hg⟩ := hsurj x
      exact ⟨g, (hslot g x hg).symm⟩
    · obtain ⟨x, hx⟩ := hcov g
      exact ⟨x, hslot g x hx⟩
    · refine sqIso_of_rel (A := fun g => T g) (C := fun g => slotM (ρN k) b g)
        (fun x => ?_) (sqIso_trans hS'.le iso1 hiso)
      obtain ⟨g, hg⟩ := hsurj x
      exact ⟨g, (hact g x hg).symm, (hslot g x hg).symm⟩
  · -- a tensor product of two natural or dual modules
    let kk : Fin y.natDims.length := ⟨k, hk⟩
    let kk' : Fin y.natDims.length := ⟨k', hk'⟩
    let _ : Module (ZMod (tgtInst y τ).p)
        ((Fin (y.nd k) → ZMod y.p) ⊗[ZMod y.p] (Fin (y.nd k') → ZMod y.p)) :=
      inferInstanceAs (Module (ZMod y.p)
        ((Fin (y.nd k) → ZMod y.p) ⊗[ZMod y.p] (Fin (y.nd k') → ZMod y.p)))
    have htp : ∀ g x, R g x → (slotM (ρN k) b).tprod (slotM (ρN k') b') g =
        (slotM (Nk kk) b).tprod (slotM (Nk kk') b') x := fun g x h => by
      rw [Representation.tprod_apply, Representation.tprod_apply,
        slotM_eq_of (ρN k) (Nk kk) (hNk g x h kk) b, slotM_eq_of (ρN k') (Nk kk') (hNk g x h kk') b']
    refine Or.inr (Or.inr ⟨fac kk, hmemjs kk, fac kk', hmemjs kk', _, _, _, _, _, _, _, _,
      slotM (Nk kk) b, slotM (Nk kk') b', hnatk kk b, hnatk kk' b', N', P',
      (isq_iff _ _ _).2 ⟨sq_of_rel
        (A := fun g => (slotM (ρN k) b).tprod (slotM (ρN k') b') g) (fun x => ?_) (fun g => ?_)
        hsq, hne'⟩, ?_⟩)
    · obtain ⟨g, hg⟩ := hsurj x
      exact ⟨g, (htp g x hg).symm⟩
    · obtain ⟨x, hx⟩ := hcov g
      exact ⟨x, htp g x hx⟩
    · refine sqIso_of_rel (A := fun g => T g)
        (C := fun g => (slotM (ρN k) b).tprod (slotM (ρN k') b') g) (fun x => ?_)
        (sqIso_trans hS'.le iso1 hiso)
      obtain ⟨g, hg⟩ := hsurj x
      exact ⟨g, (hact g x hg).symm, (htp g x hg).symm⟩

end GroupIso.ThreeTensor.F2Tens

namespace GroupIso.ThreeTensor

open Turing.MultiTapeTM GroupIso Matrix GroupIso.W7Cubic
open GroupIso.ThreeTensor.Alg3 (HeadInst)
open GroupIso.ThreeTensor.W3Cubic (tgtOf HomOK)
open GroupIso.ThreeTensor.F2Tens (HeadL2)

/-- **`cubic:detection`, with the `𝓛₂`-exclusion clause** (`cubic:detection`). The statement
of `cubic_detection_full` (polynomial-time targets `C_j = T_j/J(T_j)` that are valid pairing
instances, with `H¹ = 0` for the cocycles that occur, `C_j^D = 0`, and detection of every simple
type of the head outside `𝓛₂`), together with the clause "no type in `𝓛₂` embeds in any `C_j`"
(`cubic:detection`): for every target, every nonzero simple submodule `S/J(T_j)` of
`C_j` has no type in `𝓛₂` (`F2Tens.HeadL2`: trivial, or a constituent of a natural or dual module
of `y`, or of a tensor product of two such; `F2Tens.tgt_no_L2`). -/
theorem cubic_detection_L2 :
    ∃ targ : HeadInst → List PairingInst,
      ComputableInPolyTime targ HeadInst.enc (encList PairingInst.enc) ∧
      ∀ y : HeadInst, y.Valid → y.NonTrivial →
        (∀ T ∈ targ y, (tgtOf y T).Valid) ∧
        (∀ T ∈ targ y, ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ρT,
          (tgtOf y T).base.RepOK (decFp y.p) ρT → ∀ f, HomOK y ρ T ρT f → ∀ ch,
            y.base.CocycleOK (decFp y.p) ρ ch → ∃ b, ∀ g : y.base.H,
              f *ᵥ ch g - ((tgtOf y T).base.L ρT g *ᵥ b - b) ∈ (tgtOf y T).base.Psp (decFp y.p)) ∧
        (∀ T ∈ targ y, ∀ ρT, (tgtOf y T).base.RepOK (decFp y.p) ρT →
          ∀ v, (∀ g : (tgtOf y T).base.H, (tgtOf y T).base.L ρT g *ᵥ v - v ∈
            (tgtOf y T).base.Psp (decFp y.p)) → v ∈ (tgtOf y T).base.Psp (decFp y.p)) ∧
        (∀ [Fact y.p.Prime], ∀ T ∈ targ y, ∀ ρN, y.NatRepOK ρN → ∀ ρT,
          (tgtOf y T).base.RepOK (decFp y.p) ρT →
          ∀ S : Submodule (ZMod y.p) (Fin (tgtOf y T).base.D → ZMod y.p),
            SQ (fun g => Matrix.toLin' ((tgtOf y T).base.L ρT g)) S
              ((tgtOf y T).base.Psp (decFp y.p)) →
            S ≠ (tgtOf y T).base.Psp (decFp y.p) →
            ¬HeadL2 y ρN (fun g => Matrix.toLin' ((tgtOf y T).base.L ρT g)) S
              ((tgtOf y T).base.Psp (decFp y.p))) ∧
        ∃ shape₂ : TensorShape, shape₂.degree ≤ 2 ∧
          (∀ c ∈ shape₂, ∀ f ∈ c, f.idx < y.natDims.length) ∧
          ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ρN, y.NatRepOK ρN → ∀ c : y.base.H →₀ ZMod y.p,
            (c.sum fun g a => a • shapeMat y.p y.nd (fun k => ρN k g) shape₂) = 0 →
            ∀ v ∈ y.base.Nsp (decFp y.p),
              (∀ T ∈ targ y, ∀ ρT, (tgtOf y T).base.RepOK (decFp y.p) ρT → ∀ f,
                HomOK y ρ T ρT f → f *ᵥ v ∈ (tgtOf y T).base.Psp (decFp y.p)) →
              (c.sum fun g a => a • (y.base.L ρ g).mulVec v) ∈ y.base.Psp (decFp y.p) := by
  refine ⟨W4Cubic.cubicTargets, W4Cubic.cubicTargets_polyTime,
    fun y hy hnt => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro T hT
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    exact W4Cubic.tgt_valid hy (W4Cubic.tripOK_of_mem hτ)
  · intro T hT ρ hρ ρT hρT f hf ch hch
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    exact W3Cubic.targets_h1 hy hnt (W4Cubic.tripOK_of_mem hτ) hρ hρT hf hch
  · intro T hT ρT hρT v hv
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    obtain ⟨ρN, hρN⟩ := hy.natRep
    exact F1Tens.tgt_h0 hy (W4Cubic.tripOK_of_mem hτ) hρN hρT v hv
  · intro _ T hT ρN hρN ρT hρT S hS hne
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
    exact F2Tens.tgt_no_L2 hy (W4Cubic.tripOK_of_mem hτ) hρN hρT S hS hne
  · refine ⟨W4Cubic.lowShape y.natDims.length, W4Cubic.lowShape_degree _,
      W4Cubic.lowShape_factors _, fun ρ hρ ρN hρN c hc v hv hall => ?_⟩
    refine W4Cubic.targets_detect hy hnt hρ hρN c hc hv fun τ hτ ρT hρT f hfP hfeq => ?_
    exact hall (W4Cubic.tgtInst y τ) (List.mem_map.2 ⟨τ, hτ, rfl⟩) ρT hρT f ⟨hfP, hfeq⟩

end GroupIso.ThreeTensor
