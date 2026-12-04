import GroupIso.Classical.Alg.Cogen.W20.Head
import GroupIso.Classical.Alg.Cogen.W10.LinSpan

/-!
# Two modules with the same annihilator in the group algebra

A helper for `W19CogenTy.envCover0_symplectic` (`family:binary-images`, `family:representation-reduction`), namespace
`GroupIso.W21CogenSp`. "Adjoining a natural occurrence whose simple type already occurs [...] adds
no new algebra factor" (`family:binary-images`): if the modules `M` of `I` and `M'` of another shape
`Z'` (same group and factors) have the same annihilator in `F_p[D]`, then their enveloping algebras
are isomorphic compatibly with `D` (`envIso`), so are the duals, and maps from `D(A_{M'})` as in
`W12Cogen.EnvCover0` give such maps from `D(A_M)` (`envCover0_of_ann`).

* `el`: the image of `x ∈ F_p[D]` in `A_ρ`.
* `envCover0_of_ann`: the transfer.

All proved; no citation.
-/

namespace GroupIso.W21CogenSp

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W20CogenSL

/-- The image of `x ∈ F_p[D]` in `A_ρ`. -/
noncomputable def el (K : ReprRedInst) [Fact K.p.Prime] (x : kD K) : envAlg K :=
  ⟨Matrix.toLin' (actM K (W10Cogen.shRep K K.shape) x), toLin'_actM_mem K x⟩

theorem el_surj (K : ReprRedInst) [Fact K.p.Prime] (c : envAlg K) : ∃ x, el K x = c := by
  obtain ⟨x, hx⟩ := envAlg_eq_actM c
  exact ⟨x, Subtype.ext hx.symm⟩

theorem el_sub (K : ReprRedInst) [Fact K.p.Prime] (x y : kD K) : el K (x - y) = el K x - el K y :=
  Subtype.ext (by simp only [el, map_sub]; rfl)

theorem el_add (K : ReprRedInst) [Fact K.p.Prime] (x y : kD K) : el K (x + y) = el K x + el K y :=
  Subtype.ext (by simp only [el, map_add]; rfl)

theorem el_smul (K : ReprRedInst) [Fact K.p.Prime] (r : ZMod K.p) (x : kD K) :
    el K (r • x) = r • el K x :=
  Subtype.ext (by simp only [el, map_smul]; rfl)

theorem el_mul (K : ReprRedInst) [Fact K.p.Prime] (x y : kD K) : el K (x * y) = el K x * el K y :=
  Subtype.ext (by simp only [el, map_mul, Matrix.toLin'_mul]; rfl)

theorem el_of (K : ReprRedInst) [Fact K.p.Prime] (g : K.grp) :
    el K (MonoidAlgebra.of _ _ g) = envOf K g :=
  Subtype.ext (by simp only [el, actM_of]; rfl)

theorem el_eq_zero_iff (K : ReprRedInst) [Fact K.p.Prime] (x : kD K) :
    el K x = 0 ↔ actM K (W10Cogen.shRep K K.shape) x = 0 := by
  constructor
  · intro h
    have := congrArg Subtype.val h
    exact Matrix.toLin'.injective (this.trans (map_zero _).symm)
  · intro h
    exact Subtype.ext (by simp only [el, h, map_zero]; rfl)

variable {I : ReprRedInst} [Fact I.p.Prime] {Z' : TensorShape}

local notation "𝒥" => subInst I Z'

/-- **Transfer of maps along an equality of annihilators** (`family:binary-images`): if the modules of
`I` and of the shape `Z'` have the same annihilator in `F_p[D]`, maps from `D(A_{M'})` as in
`EnvCover0` give maps from `D(A_M)`. -/
theorem envCover0_of_ann (o : ReprRedOut)
    (hann : ∀ x : kD I, actM I (W10Cogen.shRep I I.shape) x = 0 ↔
      actM (subInst I Z') (W10Cogen.shRep (subInst I Z') (subInst I Z').shape) x = 0)
    (h : EnvCover0 (subInst I Z') o) : EnvCover0 I o := by
  classical
  have key : ∀ x y : kD 𝒥, el 𝒥 x = el 𝒥 y ↔ el I x = el I y := by
    intro x y
    have e1 : el 𝒥 x - el 𝒥 y = el 𝒥 (x - y) := (el_sub 𝒥 x y).symm
    have e2 : el I x - el I y = el I (x - y) := (el_sub I x y).symm
    rw [← sub_eq_zero, e1, ← sub_eq_zero (a := el I x), e2, el_eq_zero_iff 𝒥 (x - y),
      el_eq_zero_iff I (x - y)]
    exact (hann (x - y)).symm
  -- the isomorphism `A_{M'} → A_M`
  choose xJ hxJ using el_surj 𝒥
  let Θ : envAlg 𝒥 → envAlg I := fun c => el I (xJ c)
  have hΘ : ∀ x : kD 𝒥, Θ (el 𝒥 x) = el I x := fun x => (key _ _).1 (hxJ (el 𝒥 x))
  have hΘadd : ∀ c c', Θ (c + c') = Θ c + Θ c' := by
    intro c c'
    obtain ⟨x, rfl⟩ := el_surj 𝒥 c
    obtain ⟨y, rfl⟩ := el_surj 𝒥 c'
    rw [← el_add 𝒥 x y, hΘ, hΘ, hΘ]
    exact el_add I x y
  have hΘsmul : ∀ (r : ZMod I.p) c, Θ (r • c) = r • Θ c := by
    intro r c
    obtain ⟨x, rfl⟩ := el_surj 𝒥 c
    rw [← el_smul 𝒥 r x, hΘ, hΘ]
    exact el_smul I r x
  have hΘmul : ∀ c c', Θ (c * c') = Θ c * Θ c' := by
    intro c c'
    obtain ⟨x, rfl⟩ := el_surj 𝒥 c
    obtain ⟨y, rfl⟩ := el_surj 𝒥 c'
    rw [← el_mul 𝒥 x y, hΘ, hΘ, hΘ]
    exact el_mul I x y
  have hΘinj : Function.Injective Θ := by
    intro c c' hc
    obtain ⟨x, rfl⟩ := el_surj 𝒥 c
    obtain ⟨y, rfl⟩ := el_surj 𝒥 c'
    rw [hΘ, hΘ] at hc
    exact (key x y).2 hc
  have hΘsurj : Function.Surjective Θ := by
    intro c
    obtain ⟨x, rfl⟩ := el_surj I c
    exact ⟨el 𝒥 x, hΘ x⟩
  let ΘL : envAlg 𝒥 →ₗ[ZMod I.p] envAlg I :=
    { toFun := Θ, map_add' := hΘadd, map_smul' := hΘsmul }
  have hΘg : ∀ g : I.grp, Θ (envOf 𝒥 g) = envOf I g := by
    intro g
    rw [← el_of 𝒥 g, ← el_of I g]
    exact hΘ (MonoidAlgebra.of _ _ g)
  -- the dual map
  let Ψ : DualA I →+ DualA 𝒥 :=
    { toFun := fun f => DualReg.ofDual (f.toDual ∘ₗ ΘL)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hΨ : ∀ f c, (Ψ f).toDual c = f.toDual (Θ c) := fun _ _ => rfl
  have hΨe : ∀ g f, Ψ (σA I g f) = σA 𝒥 g (Ψ f) := by
    intro g f
    refine DualReg.ext fun c => ?_
    rw [σA_apply I g f, σA_apply 𝒥 g (Ψ f), DualReg.smul_apply, hΨ, hΨ, DualReg.smul_apply,
      hΘmul, hΘg]
  have hΨinj : Function.Injective Ψ := by
    intro f f' hf
    refine DualReg.ext fun c => ?_
    obtain ⟨c', rfl⟩ := hΘsurj c
    rw [← hΨ, ← hΨ, hf]
  -- an equivariant inverse
  have hΨsurj : ∀ f' : DualA 𝒥, ∃ f, Ψ f = f' := by
    intro f'
    obtain ⟨Θi, hΘi⟩ : ∃ Θi : envAlg I →ₗ[ZMod I.p] envAlg 𝒥, ∀ c, ΘL (Θi c) = c := by
      have := Module.Free.of_divisionRing (ZMod I.p) (envAlg 𝒥)
      obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective ΘL
        (LinearMap.range_eq_top.2 hΘsurj)
      exact ⟨s, fun c => LinearMap.congr_fun hs c⟩
    refine ⟨DualReg.ofDual (f'.toDual ∘ₗ Θi), DualReg.ext fun c => ?_⟩
    rw [hΨ]
    change f'.toDual (Θi (Θ c)) = f'.toDual c
    congr 1
    exact hΘinj (hΘi _)
  choose Φ hΦ using hΨsurj
  let ΦA : DualA 𝒥 →+ DualA I :=
    { toFun := Φ
      map_zero' := hΨinj (by rw [hΦ, map_zero])
      map_add' := fun w w' => hΨinj (by rw [hΦ, map_add, hΦ, hΦ]) }
  have hΦe : ∀ g w, ΦA (σA 𝒥 g w) = σA I g (ΦA w) := by
    intro g w
    apply hΨinj
    change Ψ (Φ _) = Ψ (σA I g (Φ w))
    rw [hΦ, hΨe g (Φ w), hΦ]
  have hΦΨ : ∀ w, ΦA (Ψ w) = w := fun w => hΨinj (hΦ _)
  obtain ⟨s, π, h1, h2, h3, h4⟩ := h
  refine ⟨s, fun k => (π k).comp Ψ, fun k w => h1 k _, fun k j hj g hg w => ?_,
    fun w hw => ?_, fun k w hw => ?_⟩
  · change π k (Ψ (σA I g w)) - _ ∈ _
    rw [hΨe]
    exact h2 k j hj g hg (Ψ w)
  · have hk := h3 (Ψ w) hw
    have := W10Cogen.closure_typeImgs_map I (σA 𝒥) (σA I) ΦA hΦe hk
    rwa [hΦΨ] at this
  · refine h4 k (Ψ w) fun g => ?_
    rw [← hΨe g w, hw g]

end GroupIso.W21CogenSp
