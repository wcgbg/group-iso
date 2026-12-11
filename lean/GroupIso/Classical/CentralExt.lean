import GroupIso.Classical.Basic
import GroupIso.Prelim.RestrictionAverage
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.Commutator.Finite
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.OrderOfElement

/-!
# Trivial coefficients in degrees one and two

The elementary part of the proof of `family:trivial-h2` (`family:general-linear-cohomology-intertwining-maps`), apart from
Steinberg's theorem (`Cited.steinberg81_derived_perfect_centralExt_split`):

* `IsPerfect`, `isPerfect_pi`: a finite product of perfect groups is perfect;
  `IsPerfect.hom_eq_one`: a perfect group has no nontrivial homomorphism to an abelian group;
  `IsPerfect.eq_of_central`: two homomorphisms from a perfect group that agree modulo a central
  subgroup are equal.
* `CentralSplitP p D`: every central extension of `D` by a finite group of exponent dividing `p`
  splits; `centralSplitP_pi` (`family:trivial-h2`): sections on distinct perfect factors commute,
  so their product is a section of the product.
* `CocExt c`: the central extension `T × D` with product `(a, g)(b, h) = (a + b + f(g, h), gh)`
  of a normalized 2-cocycle `f` with trivial coefficients (`family:trivial-h2`, `group:product`).
* `h1_h2_trivial_of_split` (`family:trivial-h2`): for a perfect `D` all of whose central extensions
  by finite exponent-`p` groups split, `H^1(D, T) = H^2(D, T) = 0` for every finite trivial
  `p`-torsion module `T`.
* `h1_h2_trivial_overgroup` (`family:trivial-h2`): the same for a group containing such a `D` as a
  normal subgroup of index prime to `p`, by `group:restriction-average`.

All results here are proved.
-/

namespace GroupIso.Classical

/-! ## Perfect groups -/

/-- A group is perfect: it equals its commutator subgroup. -/
def IsPerfect (D : Type*) [Group D] : Prop := ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤

/-- A perfect group has only the trivial homomorphism to an abelian group. -/
theorem IsPerfect.hom_eq_one {D A : Type*} [Group D] [Group A] [IsMulCommutative A]
    (hD : IsPerfect D)
    (f : D →* A) : f = 1 := by
  ext x
  have hx : x ∈ commutator D := by
    show x ∈ ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆
    rw [hD]; trivial
  simpa using Group.Abelianization.commutator_le_ker f hx

/-- Two homomorphisms from a perfect group that agree modulo the center are equal. -/
theorem IsPerfect.eq_of_central {D E : Type*} [Group D] [Group E] (hD : IsPerfect D)
    (f g : D →* E) (h : ∀ y, (f y)⁻¹ * g y ∈ Subgroup.center E) : f = g := by
  let z : D →* Subgroup.center E :=
    { toFun := fun y => ⟨(f y)⁻¹ * g y, h y⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by
        ext
        simp only [map_mul, mul_inv_rev, Subgroup.coe_mul]
        have hc := Subgroup.mem_center_iff.1 (h a) ((f b)⁻¹)
        calc (f b)⁻¹ * (f a)⁻¹ * (g a * g b) = ((f b)⁻¹ * ((f a)⁻¹ * g a)) * g b := by group
          _ = ((f a)⁻¹ * g a) * (f b)⁻¹ * g b := by rw [hc]
          _ = (f a)⁻¹ * g a * ((f b)⁻¹ * g b) := by group }
  have hz := hD.hom_eq_one z
  ext y
  have h1 : ((z y : Subgroup.center E) : E) = 1 := by rw [hz]; rfl
  have h2 : (f y)⁻¹ * g y = 1 := h1
  exact (inv_mul_eq_one.1 h2)

/-- A finite product of perfect groups is perfect (`family:trivial-h2`). -/
theorem isPerfect_pi {ι : Type*} [Finite ι] {D : ι → Type*} [∀ i, Group (D i)]
    (h : ∀ i, IsPerfect (D i)) : IsPerfect (∀ i, D i) := by
  have e := Subgroup.commutator_pi_pi_of_finite (fun i => (⊤ : Subgroup (D i))) (fun i => ⊤)
  rw [Subgroup.pi_top] at e
  unfold IsPerfect
  rw [e]
  simp only [IsPerfect] at h
  simp only [h]
  exact Subgroup.pi_top _

/-! ## Central extensions -/

/-- Every central extension of `D` by a finite group of exponent dividing `p` splits. This is the
form of [SteinbergCoveringsII, Thm 1.1] in `Cited.steinberg81_derived_perfect_centralExt_split`. -/
def CentralSplitP (p : ℕ) (D : Type) [Group D] : Prop :=
  ∀ (E : Type) [Group E] (π : E →* D), Function.Surjective π → π.ker ≤ Subgroup.center E →
    Finite π.ker → (∀ x ∈ π.ker, x ^ p = 1) → ∃ s : D →* E, π.comp s = MonoidHom.id D

/-- **Products** (`family:trivial-h2`). If every factor of a finite product is perfect and all its
central extensions by finite exponent-`p` groups split, so do those of the product: sections over
distinct factors commute (their commutators are central and, for a fixed element of one section,
a homomorphism on the other perfect factor), so their product is a section. -/
theorem centralSplitP_pi {ι : Type} [Finite ι] {D : ι → Type} [∀ i, Group (D i)] {p : ℕ}
    (hP : ∀ i, IsPerfect (D i)) (hS : ∀ i, CentralSplitP p (D i)) :
    CentralSplitP p (∀ i, D i) := by
  classical
  cases nonempty_fintype ι
  intro E _ π hπ hc hfin hexp
  -- a section over each factor
  have key : ∀ i, ∃ t : D i →* E, ∀ x, π (t x) = Pi.mulSingle i x := by
    intro i
    let Ei : Subgroup E := (MonoidHom.mulSingle D i).range.comap π
    let πi : Ei →* D i := (Pi.evalMonoidHom D i).comp (π.comp Ei.subtype)
    have hmem : ∀ e : Ei, π e = Pi.mulSingle i (πi e) := by
      intro e
      obtain ⟨y, hy⟩ := e.2
      have hy' : Pi.mulSingle i y = π e := hy
      simp [πi, ← hy']
    have hsurj : Function.Surjective πi := fun y => by
      obtain ⟨e, he⟩ := hπ (Pi.mulSingle i y)
      exact ⟨⟨e, ⟨y, he.symm⟩⟩, by simp [πi, he]⟩
    have hker : ∀ e : Ei, e ∈ πi.ker → (e : E) ∈ π.ker := fun e he => by
      rw [MonoidHom.mem_ker] at he ⊢
      rw [hmem e, he, Pi.mulSingle_one]
    have hcen : πi.ker ≤ Subgroup.center Ei := fun e he =>
      Subgroup.mem_center_iff.2 fun x => Subtype.ext (Subgroup.mem_center_iff.1 (hc (hker e he)) x)
    have hfin' : Finite πi.ker :=
      Finite.of_injective (fun e : πi.ker => (⟨e.1.1, hker e.1 e.2⟩ : π.ker))
        (fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun x : π.ker => (x : E)) hab)))
    have hexp' : ∀ x ∈ πi.ker, x ^ p = 1 := fun e he =>
      Subtype.ext (by simpa using hexp _ (hker e he))
    obtain ⟨s, hs⟩ := hS i Ei πi hsurj hcen hfin' hexp'
    refine ⟨Ei.subtype.comp s, fun x => ?_⟩
    have h2 : πi (s x) = x := DFunLike.congr_fun hs x
    simpa [h2] using hmem (s x)
  choose t ht using key
  have hcomm : Pairwise fun i j => ∀ x y, Commute (t i x) (t j y) := by
    intro i j hij x y
    have hconj := (hP j).eq_of_central (t j) ((MulAut.conj (t i x)).toMonoidHom.comp (t j))
      (fun y => hc (by
        rw [MonoidHom.mem_ker]
        have hpc := (Pi.mulSingle_commute hij x y).eq
        simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
          MulAut.conj_apply, map_mul, map_inv, ht]
        rw [hpc]; group))
    have hy := DFunLike.congr_fun hconj y
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      MulAut.conj_apply] at hy
    show t i x * t j y = t j y * t i x
    calc t i x * t j y = (t i x * t j y * (t i x)⁻¹) * t i x := by group
      _ = t j y * t i x := by rw [← hy]
  refine ⟨MonoidHom.noncommPiCoprod t hcomm, MonoidHom.pi_ext fun i x => ?_⟩
  rw [MonoidHom.comp_apply, MonoidHom.noncommPiCoprod_mulSingle, ht, MonoidHom.id_apply]

/-! ## The extension defined by a 2-cocycle with trivial coefficients -/

section CocExt

/-- A normalized 2-cocycle `f : D × D → A` with trivial coefficients. -/
structure NormCoc (D A : Type*) [Group D] [AddCommGroup A] where
  /-- The cocycle. -/
  f : D → D → A
  coc : ∀ g h l, f h l - f (g * h) l + f g (h * l) - f g h = 0
  one_left : ∀ h, f 1 h = 0

variable {D A : Type*} [Group D] [AddCommGroup A]

theorem NormCoc.one_right (c : NormCoc D A) (g : D) : c.f g 1 = 0 := by
  have := c.coc g 1 1
  simp only [mul_one, c.one_left, zero_sub] at this
  -- this : -c.f g 1 ... = 0
  have h' : c.f g 1 = - (-c.f g 1 + c.f g 1 - c.f g 1) := by abel
  rw [h', this, neg_zero]

/-- The central extension `A × D` of a normalized 2-cocycle, with product
`(a, g)(b, h) = (a + b + f(g, h), gh)` (`family:trivial-h2`). -/
@[ext] structure CocExt (c : NormCoc D A) where
  /-- The coefficient coordinate. -/
  a : A
  /-- The group coordinate. -/
  g : D

namespace CocExt

variable (c : NormCoc D A)

instance : Mul (CocExt c) := ⟨fun x y => ⟨x.a + y.a + c.f x.g y.g, x.g * y.g⟩⟩
instance : One (CocExt c) := ⟨⟨0, 1⟩⟩
instance : Inv (CocExt c) := ⟨fun x => ⟨-x.a - c.f x.g⁻¹ x.g, x.g⁻¹⟩⟩

variable {c}

@[simp] theorem mul_a (x y : CocExt c) : (x * y).a = x.a + y.a + c.f x.g y.g := rfl
@[simp] theorem mul_g (x y : CocExt c) : (x * y).g = x.g * y.g := rfl
@[simp] theorem one_a : (1 : CocExt c).a = 0 := rfl
@[simp] theorem one_g : (1 : CocExt c).g = 1 := rfl
@[simp] theorem inv_a (x : CocExt c) : x⁻¹.a = -x.a - c.f x.g⁻¹ x.g := rfl
@[simp] theorem inv_g (x : CocExt c) : x⁻¹.g = x.g⁻¹ := rfl

instance : Group (CocExt c) :=
  Group.ofLeftAxioms
    (fun x y z => by
      ext
      · simp only [mul_a, mul_g]
        have h := c.coc x.g y.g z.g
        rw [← sub_eq_zero]
        have e : x.a + y.a + c.f x.g y.g + z.a + c.f (x.g * y.g) z.g -
            (x.a + (y.a + z.a + c.f y.g z.g) + c.f x.g (y.g * z.g)) =
            -(c.f y.g z.g - c.f (x.g * y.g) z.g + c.f x.g (y.g * z.g) - c.f x.g y.g) := by abel
        rw [e, h, neg_zero]
      · simp only [mul_g, mul_assoc])
    (fun x => by ext <;> simp [c.one_left])
    (fun x => by
      ext
      · simp only [mul_a, inv_a, inv_g, one_a]; abel
      · simp)

/-- The projection `A × D → D`. -/
def proj (c : NormCoc D A) : CocExt c →* D where
  toFun x := x.g
  map_one' := rfl
  map_mul' _ _ := rfl

theorem proj_surjective : Function.Surjective (proj c) := fun d => ⟨⟨0, d⟩, rfl⟩

theorem mem_ker_proj {x : CocExt c} : x ∈ (proj c).ker ↔ x.g = 1 := MonoidHom.mem_ker

theorem ker_le_center : (proj c).ker ≤ Subgroup.center (CocExt c) := fun x hx => by
  rw [mem_ker_proj] at hx
  refine Subgroup.mem_center_iff.2 fun y => ?_
  ext
  · simp only [mul_a, hx, c.one_left, c.one_right]; abel
  · simp [hx]

theorem pow_of_g_eq_one {x : CocExt c} (hx : x.g = 1) (k : ℕ) : x ^ k = ⟨k • x.a, 1⟩ := by
  induction k with
  | zero => rw [pow_zero]; ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext
    · simp [hx, c.one_left, succ_nsmul]
    · simp [hx]

end CocExt

end CocExt

/-! ## Degrees one and two -/

/-- **Trivial coefficients, one perfect group** (`family:trivial-h2`). Let `D` be perfect, with
every central extension by a finite group of exponent dividing `p` split. Then
`H^1(D, T) = H^2(D, T) = 0` for every finite `p`-torsion subgroup `T` of a `D`-module fixed
pointwise by `D`: a 1-cocycle is a homomorphism to `(T, +)`, hence zero; a normalized 2-cocycle
defines the central extension `CocExt`, whose section `g ↦ (-b(g), g)` gives `f = δb`. -/
theorem h1_h2_trivial_of_split {D : Type} [Group D] {p : ℕ} (hP : IsPerfect D)
    (hS : CentralSplitP p D) {W : Type} [AddCommGroup W] (ρ : Representation ℤ D W)
    (T : AddSubgroup W) (hfin : Finite T) (htor : ∀ x ∈ T, p • x = 0)
    (hfix : ∀ g, ∀ x ∈ T, ρ g x = x) :
    H1QuotZero ρ T ⊥ ∧ H2QuotZero ρ T ⊥ := by
  constructor
  · intro c hcT hc
    have hc' : ∀ g h, c (g * h) = c g + c h := fun g h => by
      have := hc g h
      rw [AddSubgroup.mem_bot, sub_eq_zero, hfix g _ (hcT h)] at this
      exact this
    let φ : D →* Multiplicative T :=
      { toFun := fun g => Multiplicative.ofAdd ⟨c g, hcT g⟩
        map_one' := by
          have h1 := hc' 1 1
          simp only [mul_one, left_eq_add] at h1
          apply Multiplicative.toAdd.injective
          exact Subtype.ext (by simpa using h1)
        map_mul' := fun g h => by
          apply Multiplicative.toAdd.injective
          exact Subtype.ext (by simp [hc' g h]) }
    have hφ := hP.hom_eq_one φ
    refine ⟨0, T.zero_mem, fun g => ?_⟩
    have : c g = 0 := by
      have := congrArg (fun ψ : D →* Multiplicative T => ((Multiplicative.toAdd (ψ g) : T) : W)) hφ
      simpa [φ] using this
    simp [this]
  · intro f hfT hf
    -- the trivial-coefficient cocycle identity
    have hf' : ∀ g h l, f h l - f (g * h) l + f g (h * l) - f g h = 0 := fun g h l => by
      have := hf g h l
      rwa [AddSubgroup.mem_bot, hfix g _ (hfT h l)] at this
    -- normalize: `f₀ = f - f(1, 1)`, with values in `T`
    let c : NormCoc D T :=
      { f := fun g h => ⟨f g h, hfT g h⟩ - ⟨f 1 1, hfT 1 1⟩
        coc := fun g h l => by
          apply Subtype.ext
          simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, ZeroMemClass.coe_zero]
          rw [← hf' g h l]; abel
        one_left := fun h => by
          apply Subtype.ext
          have := hf' 1 1 h
          simp only [one_mul, sub_self, zero_add] at this
          simpa using this }
    obtain ⟨s, hs⟩ := hS (CocExt c) (CocExt.proj c) CocExt.proj_surjective CocExt.ker_le_center
      (Finite.of_injective (fun x : (CocExt.proj c).ker => x.1.a) (fun x y hxy => by
        have hx := CocExt.mem_ker_proj.1 x.2
        have hy := CocExt.mem_ker_proj.1 y.2
        exact Subtype.ext (CocExt.ext hxy (hx.trans hy.symm))))
      (fun x hx => by
        rw [CocExt.pow_of_g_eq_one (CocExt.mem_ker_proj.1 hx)]
        ext
        · simpa using htor _ x.a.2
        · rfl)
    have hsg : ∀ d, (s d).g = d := fun d => DFunLike.congr_fun hs d
    have hsa : ∀ d e, ((s (d * e)).a : W) = (s d).a + (s e).a + (f d e - f 1 1) := fun d e => by
      have h := congrArg (fun x : CocExt c => (x.a : W)) (map_mul s d e)
      simp only [CocExt.mul_a, hsg] at h
      rw [h]; simp [c]
    refine ⟨fun g => f 1 1 - (s g).a, fun g => T.sub_mem (hfT 1 1) (s g).a.2, fun g h => ?_⟩
    beta_reduce
    rw [AddSubgroup.mem_bot, hfix g _ (T.sub_mem (hfT 1 1) (s h).a.2), hsa]
    abel

/-- **Prime-to-`p` overgroups** (`family:trivial-h2`, by `group:restriction-average`). If `G'`
contains an injective image of `D` as a normal subgroup of index prime to `p`, and `D` satisfies
the hypotheses of `h1_h2_trivial_of_split`, then `H^1(G', T) = H^2(G', T) = 0` for every finite
trivial `p`-torsion `T`. -/
theorem h1_h2_trivial_overgroup {D : Type} [Group D] {p : ℕ} [hp : Fact p.Prime]
    (hD : ∀ (W : Type) [AddCommGroup W] (ρ : Representation ℤ D W) (T : AddSubgroup W),
      Finite T → (∀ x ∈ T, p • x = 0) → (∀ g, ∀ x ∈ T, ρ g x = x) →
        H1QuotZero ρ T ⊥ ∧ H2QuotZero ρ T ⊥)
    {G' : Type} [Group G'] (ι : D →* G') (hι : Function.Injective ι) [ι.range.Normal]
    (hidx : Nat.Coprime ι.range.index p)
    {W : Type} [AddCommGroup W] (ρ : Representation ℤ G' W) (T : AddSubgroup W) (hfin : Finite T)
    (htor : ∀ x ∈ T, p • x = 0) (hfix : ∀ g, ∀ x ∈ T, ρ g x = x) :
    H1QuotZero ρ T ⊥ ∧ H2QuotZero ρ T ⊥ := by
  have hDρ := hD W (ρ.comp ι) T hfin htor (fun g x hx => hfix (ι g) x hx)
  constructor
  · intro c hcT hc
    have hc' : ∀ g h, c (g * h) = c g + c h := fun g h => by
      have := hc g h
      rw [AddSubgroup.mem_bot, sub_eq_zero, hfix g _ (hcT h)] at this
      exact this
    -- `c` vanishes on the image of `D`
    have h0 : ∀ d, c (ι d) = 0 := by
      obtain ⟨b, hbT, hb⟩ := hDρ.1 (fun d => c (ι d)) (fun d => hcT _) (fun d e => by
        rw [map_mul]; exact hc (ι d) (ι e))
      intro d
      have := hb d
      rwa [AddSubgroup.mem_bot, MonoidHom.coe_comp, Function.comp_apply, hfix _ b hbT, sub_self,
        sub_zero] at this
    have hpow : ∀ (g : G') (k : ℕ), c (g ^ k) = k • c g := fun g k => by
      induction k with
      | zero =>
        have h1 := hc' 1 1
        simp only [mul_one, left_eq_add] at h1
        simpa using h1
      | succ k ih => rw [pow_succ, hc', ih, succ_nsmul]
    refine ⟨0, T.zero_mem, fun g => ?_⟩
    have hm : ι.range.index • c g = 0 := by
      obtain ⟨d, hd⟩ := ι.range.pow_index_mem g
      rw [← hpow, ← hd, h0]
    have hpg : p • c g = 0 := htor _ (hcT g)
    have : c g = 0 := by
      obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * ι.range.index + v * p = 1 := by
        have := Nat.Coprime.isCoprime hidx
        obtain ⟨u, v, h⟩ := this
        exact ⟨u, v, by exact_mod_cast h⟩
      calc c g = ((u * ι.range.index + v * p : ℤ)) • c g := by rw [huv, one_zsmul]
        _ = u • (ι.range.index • c g) + v • (p • c g) := by
          rw [add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]
        _ = 0 := by rw [hm, hpg, zsmul_zero, zsmul_zero, add_zero]
    simp [this]
  · intro f hfT hf
    -- `T` as a trivial `G'`-module over `F_p`
    have : NeZero p := ⟨hp.out.ne_zero⟩
    let _ : Module (ZMod p) T := AddCommGroup.zmodModule (fun x => Subtype.ext (htor _ x.2))
    let _ : DistribMulAction G' T :=
      { smul := fun _ x => x
        one_smul := fun _ => rfl
        mul_smul := fun _ _ _ => rfl
        smul_zero := fun _ => rfl
        smul_add := fun _ _ _ => rfl }
    have hsm : ∀ (g : G') (x : T), g • x = x := fun _ _ => rfl
    let F : G' × G' → T := fun x => ⟨f x.1 x.2, hfT _ _⟩
    have hF : groupCohomology.IsCocycle₂ F := fun g h l => by
      apply Subtype.ext
      have := hf g h l
      rw [AddSubgroup.mem_bot, hfix g _ (hfT h l)] at this
      simp only [hsm, AddSubgroup.coe_add, F]
      rw [← sub_eq_zero, ← neg_eq_zero, ← this]; abel
    have hres : groupCohomology.IsCoboundary₂ fun x : ι.range × ι.range => F (x.1, x.2) := by
      let e := MonoidHom.ofInjective hι
      obtain ⟨b, hbT, hb⟩ := hDρ.2 (fun d d' => f (ι d) (ι d')) (fun _ _ => hfT _ _)
        (fun d d' d'' => by
          simpa only [MonoidHom.coe_comp, Function.comp_apply, map_mul] using
            hf (ι d) (ι d') (ι d''))
      refine ⟨fun s => ⟨b (e.symm s), hbT _⟩, fun s t => ?_⟩
      apply Subtype.ext
      have := hb (e.symm s) (e.symm t)
      rw [AddSubgroup.mem_bot, MonoidHom.coe_comp, Function.comp_apply, hfix _ _ (hbT _),
        sub_eq_zero] at this
      have hs : ι (e.symm s) = s := by
        rw [← MonoidHom.ofInjective_apply hι (x := e.symm s)]
        exact congrArg Subtype.val (e.apply_symm_apply s)
      have ht : ι (e.symm t) = t := by
        rw [← MonoidHom.ofInjective_apply hι (x := e.symm t)]
        exact congrArg Subtype.val (e.apply_symm_apply t)
      show b (e.symm t) - b (e.symm (s * t)) + b (e.symm s) = f s t
      rw [hs, ht] at this
      rw [map_mul, this]
    obtain ⟨x, hx⟩ := group_restriction_average_two (p := p) ι.range hidx hF hres
    refine ⟨fun g => x g, fun g => (x g).2, fun g h => ?_⟩
    rw [AddSubgroup.mem_bot, hfix g _ (x h).2]
    have := congrArg Subtype.val (hx g h)
    simp only [hsm, AddSubgroup.coe_add, AddSubgroup.coe_sub, F] at this
    rw [← this]; abel

end GroupIso.Classical
