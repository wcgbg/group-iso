import GroupIso.Classical.Alg.Cogen.W12.Glue
import GroupIso.Classical.Alg.Cogen.W13.BlkSep
import GroupIso.Classical.Alg.Cogen.W10.LinDual
import GroupIso.Classical.Alg.Cogen.W17.FixOut
import GroupIso.Classical.Alg.Cogen.W17.FixLemmas

/-!
# Removing the degree-one components of one factor

A helper for `W17Cogen.envCover0_fqOut_linear` (`family:binary-images`, `family:representation-reduction`), namespace
`GroupIso.W18Cogen`.

"In particular, adjoining a natural occurrence whose simple type already occurs in a square adds
no new algebra factor: its matrices are the quotient matrices already determined by the square
action" (`family:binary-images`); "Separate only the semisimple direct factors whose simple modules
occur in degree at most one [...] Take `π_lin : I_lin → 0` to be zero" (`family:representation-reduction`).

Let the shape of `M` be split into its components of degree two (`M₂`, the shape `Z₂`) and the
others (`M₁`, of degree at most one). Then `D(A_ρ) = ι₂ D(A₂) + ι₁ D(A₁)`
(`W12Cogen.exists_dual_split`), where `ι₁ D(A₁)` is spanned by the images of the natural modules
and their duals (`W10Cogen.dualA_mem_closure_of_lin`). Maps `π_k : D(A₂) → E₀` that kill every
image of the trivial line, a natural module or a dual in `D(A₂)` (`EnvCoverK`) therefore kill
`ι₂⁻¹(ι₁ D(A₁))`, which is spanned by such images (`mem_closure_of_inj`: a submodule of a sum of
simple type images is spanned by type images), so `π_k ∘ e₂` is compatible with `D` for any
additive choice `w = ι₂(e₂ w) + ι₁(e₁ w)`, and has the same common kernel up to `ι₁ D(A₁)`
(`envCover0_of_deg2`). The fixed vectors go to the denominator when the target modulo its
denominator has no nonzero vector fixed by the generators, which holds for `W17Cogen.fqOut` since
`D` is perfect (`fqOut_noFix`).

* `mem_closure_of_inj`: type images in a submodule, pulled back along an injective map.
* `EnvCoverK`: `EnvCover0` whose maps kill every type image.
* `envCover0_of_deg2`: the reduction to the components of degree two.
* `fqOut_noFix`: `M₂/M₂^D` has no nonzero fixed vectors.

All proved.
-/

namespace GroupIso.W18Cogen

open GroupIso.Classical GroupIso.W9Cogen GroupIso.W12Cogen Matrix

variable (I : ReprRedInst) [Fact I.p.Prime]

/-! ### Type images in a submodule of a sum of type images -/

/-- **Type images in a submodule.** Let `ι : W' → W` be injective and equivariant and `S'` an
invariant subgroup of `W'` whose image lies in the span of the type images of `W`. Then `S'` lies
in the span of the type images of `W'`: the type images are simple, so `ι(S')` has an invariant
complement in their span (`W9Cogen.exists_compl_of_simple`); projecting the type maps onto `ι(S')`
and lifting along `ι` gives type maps into `S'` whose images span it. -/
theorem mem_closure_of_inj (hI : I.Valid) {W W' : Type} [AddCommGroup W] [AddCommGroup W']
    [Finite W] (σ : Representation ℤ I.grp W) (σ' : Representation ℤ I.grp W') (ι : W' →+ W)
    (hι : Function.Injective ι) (hιe : ∀ g x, ι (σ' g x) = σ g (ι x)) (S' : AddSubgroup W')
    (hS' : IsInv σ' S') (hSK : ∀ x ∈ S', ι x ∈ AddSubgroup.closure (typeImgs I σ)) :
    ∀ x ∈ S', x ∈ AddSubgroup.closure (typeImgs I σ') := by
  set S : AddSubgroup W := S'.map ι
  have hSinv : IsInv σ S := by
    rintro g _ ⟨y, hy, rfl⟩
    exact ⟨_, hS' g y hy, hιe g y⟩
  -- the images of the kernel types are simple relative to invariant subgroups
  set T : Set (AddSubgroup W) := {Y | ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) ∧
    ∃ X : (Fin (I.udim τ) → ZMod I.p) →+ W,
      (∀ (g : I.grp) x, X (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
        σ g (X x)) ∧ Y = X.range}
  have hTi : ∀ Y ∈ T, IsInv σ Y := by
    rintro _ ⟨τ, hτ, X, hX, rfl⟩ g _ ⟨x, rfl⟩
    exact ⟨_, hX g x⟩
  have hT : ∀ Y ∈ T, ∀ Z, IsInv σ Z → Y ⊓ Z = ⊥ ∨ Y ≤ Z := by
    rintro _ ⟨τ, hτ, X, hX, rfl⟩ Z hZ
    rcases GroupIso.W7Cogen.kerType_simple I hI τ hτ (Z.comap X) (fun g x hx => by
        change X _ ∈ Z
        rw [hX]
        exact hZ g _ hx) with h | h
    · left
      rw [eq_bot_iff]
      rintro _ ⟨⟨x, rfl⟩, hxZ⟩
      have : x ∈ Z.comap X := hxZ
      rw [h, AddSubgroup.mem_bot] at this
      rw [this, map_zero]
      exact zero_mem _
    · right
      rintro _ ⟨x, rfl⟩
      have : x ∈ Z.comap X := by rw [h]; trivial
      exact this
  obtain ⟨C, hCi, hSC, hYC⟩ := exists_compl_of_simple σ T hTi hT S hSinv
  have hX_SC : ∀ τ (hτ : ∀ u, τ = some u → u.1 < I.t) (X : (Fin (I.udim τ) → ZMod I.p) →+ W)
      (hX : ∀ (g : I.grp) x, X (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
        σ g (X x)) (x : Fin (I.udim τ) → ZMod I.p), X x ∈ S ⊔ C :=
    fun τ hτ X hX x => hYC _ ⟨τ, hτ, X, hX, rfl⟩ ⟨x, rfl⟩
  have hK_SC : AddSubgroup.closure (typeImgs I σ) ≤ S ⊔ C := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨τ, hτ, X, hX, x, rfl⟩
    exact hX_SC τ hτ X hX x
  -- the type maps projected onto `S = ι(S')`
  set U' : Set W := {u | ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) ∧
    ∃ Y : (Fin (I.udim τ) → ZMod I.p) →+ W,
      (∀ (g : I.grp) x, Y (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
        σ g (Y x)) ∧ (∀ x, Y x ∈ S) ∧ ∃ x, u = Y x}
  have hpr : ∀ w ∈ AddSubgroup.closure (typeImgs I σ), pr S C w ∈ AddSubgroup.closure U' := by
    intro w hw
    induction hw using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨τ, hτ, X, hX, x, rfl⟩ := hw
      refine AddSubgroup.subset_closure ⟨τ, hτ, prMap hSC X (hX_SC τ hτ X hX), fun g x => ?_,
        fun x => pr_mem (hX_SC τ hτ X hX x), x, rfl⟩
      rw [prMap_apply, prMap_apply, hX, pr_rep σ hSC hSinv hCi g (hX_SC τ hτ X hX x)]
    | zero => rw [pr_zero hSC]; exact zero_mem _
    | add a b ha hb iha ihb =>
      rw [pr_add hSC (hK_SC ha) (hK_SC hb)]
      exact add_mem iha ihb
    | neg a ha iha =>
      rw [pr_neg hSC (hK_SC ha)]
      exact neg_mem iha
  -- lifting the projected type maps along `ι`
  have hlift : ∀ u ∈ AddSubgroup.closure U', ∃ v ∈ AddSubgroup.closure (typeImgs I σ'),
      ι v = u := by
    intro u hu
    induction hu using AddSubgroup.closure_induction with
    | mem u hu =>
      obtain ⟨τ, hτ, Y, hY, hYS, x, rfl⟩ := hu
      have hl : ∀ z, ∃ y, ι y = Y z := fun z => by
        obtain ⟨y, -, hy⟩ := hYS z
        exact ⟨y, hy⟩
      choose f hf using hl
      let Y' : (Fin (I.udim τ) → ZMod I.p) →+ W' :=
        { toFun := f
          map_zero' := hι (by rw [hf, map_zero, map_zero])
          map_add' := fun z z' => hι (by rw [hf, map_add, map_add, hf, hf]) }
      refine ⟨Y' x, AddSubgroup.subset_closure ⟨τ, hτ, Y', fun g z => hι ?_, x, rfl⟩, hf x⟩
      change ι (f _) = ι (σ' g (f z))
      rw [hf, hιe, hf, hY]
    | zero => exact ⟨0, zero_mem _, map_zero ι⟩
    | add a b _ _ iha ihb =>
      obtain ⟨v, hv, rfl⟩ := iha
      obtain ⟨v', hv', rfl⟩ := ihb
      exact ⟨v + v', add_mem hv hv', map_add ι v v'⟩
    | neg a _ iha =>
      obtain ⟨v, hv, rfl⟩ := iha
      exact ⟨-v, neg_mem hv, map_neg ι v⟩
  intro x hx
  obtain ⟨v, hv, hve⟩ := hlift (ι x) (by
    rw [← pr_self hSC (⟨x, hx, rfl⟩ : ι x ∈ S)]
    exact hpr _ (hSK x hx))
  rwa [← hι hve]

/-! ### Maps that kill the type images -/

/-- **Maps from `D(A_ρ)` that kill every type image** (`family:representation-reduction`):
`EnvCover0` (maps into the numerator of `E₀`, compatible with the listed generators modulo the
denominator, with a common kernel in the span of the type images), whose maps moreover send every
image of the trivial line, a natural module or its dual in `D(A_ρ)` into the denominator (in
particular every fixed vector, the image of the trivial line). So the common kernel modulo the
denominator is exactly the span of the type images. -/
def EnvCoverK (o : ReprRedOut) : Prop :=
  ∃ (s : ℕ) (π : Fin s → DualA I →+ (Fin o.modI.dim → ZMod I.p)),
    (∀ k w, π k w ∈ I.numOf o.modI) ∧
    (∀ k, ∀ j < I.gens.length, ∀ g : I.grp, (∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) :
        Matrix _ _ (ZMod I.p)) =
          decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) →
      ∀ w, π k (σA I g w) - decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []) *ᵥ
        π k w ∈ I.denOf o.modI) ∧
    (∀ w, (∀ k, π k w ∈ I.denOf o.modI) → w ∈ AddSubgroup.closure (typeImgs I (σA I))) ∧
    ∀ k, ∀ w ∈ typeImgs I (σA I), π k w ∈ I.denOf o.modI

/-- `dualInc` is injective, since the restriction to a block is onto. -/
theorem dualInc_injective {Z' : TensorShape} (b : Blk I Z') : Function.Injective b.dualInc := by
  intro f f' h
  refine DualReg.ext fun c => ?_
  obtain ⟨a, rfl⟩ := b.resL_surj c
  rw [← Blk.dualInc_apply, ← Blk.dualInc_apply, h]

/-- **Reduction to the components of degree two** (`family:binary-images`, `family:representation-reduction`). If the
components of degree two of `M` (the instance `subInst I Z₂`, `Z₂ = I.shape.filter deg2B`) admit
maps to the target `o` that kill every type image (`EnvCoverK`), and the target has no nonzero
vector fixed modulo its denominator by the listed generators, then `M` itself admits maps to `o`
as in `EnvCover0`: the degree-one components contribute only type images to `D(A_ρ)`. -/
theorem envCover0_of_deg2 (hI : I.Valid) (o : ReprRedOut)
    (hfix : ∀ v ∈ I.numOf o.modI, (∀ j < I.gens.length,
      decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []) *ᵥ v - v ∈ I.denOf o.modI) →
      v ∈ I.denOf o.modI)
    (h₂ : EnvCoverK (subInst I (I.shape.filter W17Cogen.deg2B)) o) : EnvCover0 I o := by
  set Z₂ := I.shape.filter W17Cogen.deg2B with hZ₂
  set Z₁ := I.shape.filter fun c => !W17Cogen.deg2B c with hZ₁
  obtain ⟨b₂, b₁, hsum⟩ := W13Cogen.exists_blks (I := I) W17Cogen.deg2B
  obtain ⟨e₂, e₁, he⟩ := exists_dual_split I b₂ b₁ hsum
  obtain ⟨s, π, h1, h2, h3, h4⟩ := h₂
  -- the degree-one part of `D(A_ρ)` is spanned by type images
  have hlin : ∀ c ∈ (subInst I Z₁).shape, c.length ≤ 1 ∧ ∀ f ∈ c, f.idx < (subInst I Z₁).t := by
    intro c hc
    obtain ⟨hcI, hc2⟩ := List.mem_filter.1 hc
    have hle := (TensorShape.length_le_degree hcI).trans hI.degree
    have hne : c.length ≠ 2 := by simpa [W17Cogen.deg2B] using hc2
    exact ⟨by omega, hI.factors c hcI⟩
  have hA : ∀ y, b₁.dualInc y ∈ AddSubgroup.closure (typeImgs I (σA I)) := fun y =>
    W10Cogen.closure_typeImgs_map I (σS I Z₁) (σA I) b₁.dualInc (b₁.dualInc_equivariant)
      (W10Cogen.dualA_mem_closure_of_lin (subInst I Z₁) hlin y)
  -- the maps kill the part of `D(A₂)` mapped into the degree-one part
  set X : AddSubgroup (DualA (subInst I Z₂)) := (b₁.dualInc.range).comap b₂.dualInc with hXdef
  have hXinv : IsInv (σS I Z₂) X := by
    rintro g x ⟨y, hy⟩
    refine ⟨σS I Z₁ g y, ?_⟩
    change _ = b₂.dualInc (σS I Z₂ g x)
    rw [b₁.dualInc_equivariant, b₂.dualInc_equivariant, hy]
  have hXK : ∀ x ∈ X, x ∈ AddSubgroup.closure (typeImgs I (σS I Z₂)) :=
    mem_closure_of_inj I hI (σA I) (σS I Z₂) b₂.dualInc (dualInc_injective I b₂)
      (fun g x => b₂.dualInc_equivariant g x) X hXinv fun x ⟨y, hy⟩ => hy ▸ hA y
  have hkill' : ∀ k, ∀ x ∈ AddSubgroup.closure (typeImgs I (σS I Z₂)),
      π k x ∈ I.denOf o.modI := by
    intro k x hc
    induction hc using AddSubgroup.closure_induction with
    | mem w hw => exact h4 k w hw
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | neg a _ ha => rw [map_neg]; exact neg_mem ha
  have hkill : ∀ k, ∀ x ∈ X, π k x ∈ I.denOf o.modI := fun k x hx => hkill' k x (hXK x hx)
  -- the defect of `e₂` from equivariance lies in `X`
  have hdef : ∀ g w, e₂ (σA I g w) - σS I Z₂ g (e₂ w) ∈ X := by
    intro g w
    refine ⟨σS I Z₁ g (e₁ w) - e₁ (σA I g w), ?_⟩
    have key : b₂.dualInc (e₂ (σA I g w)) + b₁.dualInc (e₁ (σA I g w)) =
        b₂.dualInc (σS I Z₂ g (e₂ w)) + b₁.dualInc (σS I Z₁ g (e₁ w)) := by
      rw [he, b₂.dualInc_equivariant, b₁.dualInc_equivariant, ← map_add, he]
    rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, key, add_comm]
  refine ⟨s, fun k => (π k).comp e₂, fun k w => h1 k _, ?_, ?_, ?_⟩
  · -- compatibility with the listed generators
    intro k j hj g hg w
    have hA1 := hkill k _ (hdef g w)
    have hA2 := h2 k j hj g hg (e₂ w)
    rw [map_sub] at hA1
    have := add_mem hA1 hA2
    simp only [AddMonoidHom.comp_apply]
    convert this using 1
    change _ = π k (e₂ (σA I g w)) - π k (σS I Z₂ g (e₂ w)) + (π k (σS I Z₂ g (e₂ w)) - _)
    abel
  · -- the common kernel
    intro w hw
    rw [← he w]
    refine add_mem ?_ (hA _)
    exact W10Cogen.closure_typeImgs_map I (σS I Z₂) (σA I) b₂.dualInc b₂.dualInc_equivariant
      (h3 _ hw)
  · -- the fixed vectors
    intro k w hw
    refine hfix _ (h1 k _) fun j hj => ?_
    obtain ⟨g, hg⟩ := GroupIso.W7Cogen.exists_gen I hI hj
    have hA1 := hkill k _ (hdef g w)
    have hA2 := h2 k j hj g hg (e₂ w)
    rw [hw g, map_sub] at hA1
    have := neg_mem (add_mem hA1 hA2)
    convert this using 1
    simp only [AddMonoidHom.comp_apply]
    change _ = -(π k (e₂ w) - π k (σS I Z₂ g (e₂ w)) + (π k (σS I Z₂ g (e₂ w)) - _))
    abel

/-! ### `M₂/M₂^D` has no nonzero fixed vectors -/

open GroupIso.Classical.Alg GroupIso.Classical.W5Cogen GroupIso.W11Cogen
  GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2 in
/-- **`M₂/M₂^D` has no nonzero fixed vectors** (`D` is perfect): a vector of `M₂` fixed by the
listed generator matrices modulo the fixed vectors `M₂^D` is fixed. Indeed `g ↦ g v - v` is then
a homomorphism from `D` to the abelian group `M₂^D`, trivial since `D` is perfect
(`W12Cogen.isPerfect_grp`). -/
theorem fqOut_noFix (hI : I.Valid) : ∀ v ∈ I.numOf (W17Cogen.fqOut I).modI,
    (∀ j < I.gens.length, decMat (decFp I.p) (W17Cogen.fqOut I).modI.dim
      (W17Cogen.fqOut I).modI.dim ((W17Cogen.fqOut I).modI.act.getD j []) *ᵥ v - v ∈
        I.denOf (W17Cogen.fqOut I).modI) → v ∈ I.denOf (W17Cogen.fqOut I).modI := by
  set J := subInst I (I.shape.filter W17Cogen.deg2B) with hJdef
  have hJ : J.Valid := W13Cogen.subInst_valid hI _ fun c hc => List.mem_of_mem_filter hc
  obtain ⟨-, -, -, ρ₀, hpres₀, -, -, -⟩ := W11Cogen.shapeOut_facts J hJ
  have hEI : (W17Cogen.fqOut I).modI = (W17Cogen.fqOut I).modE := rfl
  rw [hEI]
  set Q := (W17Cogen.fqOut I).modE with hQdef
  have hlen : Q.act.length = I.gens.length := by
    change (genMatsL J.p (shDimL J.dims (shapeT J.shape)) J.dims J.gens
      (shapeT J.shape)).length = _
    rw [genMatsL, List.length_map]
  obtain ⟨ρ, hpresQ⟩ : ∃ ρ : I.grp →* GL (Fin Q.dim) (ZMod I.p), I.PresRep Q ρ := ⟨ρ₀, hpres₀⟩
  -- the denominator is the space of fixed vectors
  have hF : ∀ v, v ∈ I.denOf Q ↔ ∀ g, ((ρ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ v = v := by
    intro v
    change v ∈ spanVecs (decFp I.p) Q.dim (W17Cogen.fixL I.p Q.dim Q.act) ↔ _
    rw [W17Cogen.mem_fixL_iff, W17Cogen.fixed_iff_gens I hI Q ρ hpresQ hlen]
  intro v _ hv
  set c : I.grp → (Fin Q.dim → ZMod I.p) :=
    fun g => ((ρ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ v - v with hc
  have hcF : ∀ g, c g ∈ I.denOf Q := by
    refine GroupIso.W7Cogen.grp_induction I (P := fun g => c g ∈ I.denOf Q) ?_ ?_ ?_ ?_
    · simp [hc]
    · intro g h hg hh
      have e : c (g * h) = ((ρ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ c h + c g := by
        simp only [hc, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
        abel
      rw [e, (hF _).1 hh g]
      exact add_mem hh hg
    · intro g hg
      have e : c g⁻¹ = -(((ρ g⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ c g) := by
        simp only [hc, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul,
          inv_mul_cancel, map_one, Units.val_one, Matrix.one_mulVec]
        abel
      rw [e, (hF _).1 hg g⁻¹]
      exact neg_mem hg
    · rintro g ⟨j, hj, hgj⟩
      have := hv j hj
      rw [← hpresQ j g hgj hj] at this
      exact this
  have hcmul : ∀ g h, c (g * h) = c g + c h := by
    intro g h
    have e : c (g * h) = ((ρ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ c h + c g := by
      simp only [hc, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
      abel
    rw [e, (hF _).1 (hcF h) g, add_comm]
  let f : I.grp →* Multiplicative (I.denOf Q) :=
    { toFun := fun g => Multiplicative.ofAdd ⟨c g, hcF g⟩
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        simp [hc]
      map_mul' := fun g h => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        simp [hcmul] }
  have hf1 := (W12Cogen.isPerfect_grp I hI).hom_eq_one f
  refine (hF v).2 fun g => ?_
  have hg : f g = 1 := by rw [hf1]; rfl
  have := congrArg (fun z : Multiplicative (I.denOf Q) =>
    ((Multiplicative.toAdd z : I.denOf Q) : Fin Q.dim → ZMod I.p)) hg
  exact sub_eq_zero.1 this

end GroupIso.W18Cogen
