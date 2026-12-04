import GroupIso.MatrixGroup.LC.LinkCore
import GroupIso.ThreeTensor.Alg3.W19KerR.Dual

/-!
# Identifying two natural modules of one quasisimple group over the prime field

The identification of the natural modules in the first step of "The restriction of `c` to `R`"
in the proof of `tensor:affine-normalization` (`tensor:restriction-c-r`): a component of the image of
`H` on the original spaces acts on a layer through its natural module, and on an argument `V_k`
through the natural or dual module of a factor of the selected classical product; over `F_p` the
two are isomorphic, up to duality. This is Steinberg's isomorphism theorem as used at `thm:large-component` (`Cited.steinberg60_iso_semilinear`), with the scalar discrepancy removed by
perfectness (`thm:large-component`) and the Frobenius twist absorbed over `F_p`.

* `mk_mem_center_iff`: for `G/O` quasisimple and `π` a nontrivial homomorphism trivial on `O`,
  `π(g)` is central in `π(G)` iff `g` is central modulo `O`. Hence two such homomorphisms have
  the same central kernels (the hypothesis of the cited axiom).
* `link_core0`: `LCLink.link_core` for classical images without the Witt-index bound.
* `nat_iso`: **two natural modules of `G` over `F_p`**: if `π₁ : G → GL(m₁, K₁)` and
  `π₂ : G → GL(m₂, K₂)` have classical images in dimension at least `64`, are trivial on `O` and
  nontrivial, `G/O` is quasisimple, and `F_p^d` is, through an additive isomorphism, the natural
  or dual module of `π₂`, then `F_p^d` or its prime-field contragredient is isomorphic to the
  natural module `K₁^{m₁}` of `π₁`.

Not a numbered environment; all proved from `Cited.steinberg60_iso_semilinear`.
-/

namespace GroupIso.W20KerR

open Matrix GroupIso.MatrixGroup GroupIso.MatrixGroup.LCLink

section Central

variable {G : Type*} [Group G]

/-- **Central elements of the image of a quasisimple quotient.** If `G/O` is quasisimple and `π`
is a homomorphism trivial on `O` and not trivial, then `π(g)` commutes with `π(G)` iff `g` is
central modulo `O`. -/
theorem mk_mem_center_iff {X : Type*} [Group X] (O : Subgroup G) [O.Normal]
    (hq : IsQuasisimple (G ⧸ O)) (π : G →* X) (hO : ∀ o ∈ O, π o = 1) (hne : ∃ g, π g ≠ 1)
    (g : G) :
    (∀ h, π g * π h = π h * π g) ↔ (QuotientGroup.mk g : G ⧸ O) ∈ Subgroup.center (G ⧸ O) := by
  have hOk : O ≤ π.ker := fun o ho => (MonoidHom.mem_ker).2 (hO o ho)
  set π' : G ⧸ O →* X := QuotientGroup.lift O π hOk with hπ'
  have hπ'mk : ∀ x : G, π' (QuotientGroup.mk x) = π x := fun x => rfl
  have hker : π'.ker ≤ Subgroup.center (G ⧸ O) := by
    refine hq.le_center_of_normal (MonoidHom.normal_ker π') fun htop => ?_
    obtain ⟨g₀, hg₀⟩ := hne
    apply hg₀
    rw [← hπ'mk]
    exact (MonoidHom.mem_ker).1 (htop ▸ Subgroup.mem_top _)
  constructor
  · intro hc
    set x : G ⧸ O := QuotientGroup.mk g
    have hcx : ∀ y : G ⧸ O, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center (G ⧸ O) := by
      intro y
      induction y using QuotientGroup.induction_on with
      | H y =>
        refine hker ((MonoidHom.mem_ker).2 ?_)
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hπ'mk, hπ'mk, hc y]
        group
    let c : G ⧸ O →* Subgroup.center (G ⧸ O) :=
      { toFun := fun y => ⟨x * y * x⁻¹ * y⁻¹, hcx y⟩
        map_one' := by ext; simp
        map_mul' := fun y z => by
          ext
          have hw := Subgroup.mem_center_iff.1 (hcx z) y⁻¹
          simp only [Subgroup.coe_mul]
          calc x * (y * z) * x⁻¹ * (y * z)⁻¹ =
              x * y * x⁻¹ * ((x * z * x⁻¹ * z⁻¹) * y⁻¹) := by group
            _ = x * y * x⁻¹ * (y⁻¹ * (x * z * x⁻¹ * z⁻¹)) := by rw [hw]
            _ = x * y * x⁻¹ * y⁻¹ * (x * z * x⁻¹ * z⁻¹) := by group }
    have hle : commutator (G ⧸ O) ≤ c.ker := Group.Abelianization.commutator_le_ker c
    rw [hq.1] at hle
    rw [Subgroup.mem_center_iff]
    intro y
    have h1 : c y = 1 := hle (Subgroup.mem_top y)
    have h2 : x * y * x⁻¹ * y⁻¹ = 1 := congrArg Subtype.val h1
    calc y * x = x * y * x⁻¹ * y⁻¹ * (y * x) := by rw [h2, one_mul]
      _ = x * y := by group
  · intro hc h
    have := Subgroup.mem_center_iff.1 hc (QuotientGroup.mk h)
    have e := congrArg π' this
    rw [map_mul, map_mul, hπ'mk, hπ'mk] at e
    exact e.symm

/-- `G/O` quasisimple makes `G` perfect modulo `O`. -/
theorem commutator_sup_eq_top (O : Subgroup G) [O.Normal] (hq : IsQuasisimple (G ⧸ O)) :
    commutator G ⊔ O = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  have hg : (QuotientGroup.mk g : G ⧸ O) ∈ commutator (G ⧸ O) := hq.1 ▸ Subgroup.mem_top _
  rw [commutator_def, ← Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective O),
    ← Subgroup.map_commutator] at hg
  obtain ⟨c, hc, hcg⟩ := hg
  have ho : c⁻¹ * g ∈ O := QuotientGroup.eq.1 hcg
  have e : g = c * (c⁻¹ * g) := by group
  rw [e]
  exact Subgroup.mul_mem_sup (by rwa [commutator_def]) ho

end Central

section Link

variable {G : Type} [Group G] {K K' : Type} [Field K] [Fintype K] [Field K'] [Fintype K']
  {a a' : ℕ}

/-- **The diagonal link without the Witt-index bound** (`LCLink.link_core`, whose proof uses the
bound only through `Cited.steinberg60_iso_semilinear`, stated for `IsClassicalMatrixGroup 64 0`):
for classical images in dimension at least `64` with the same central kernels and `G` perfect
modulo a subgroup on which both homomorphisms are trivial, `π₂(g) T = T φ(π₁(g))` with `φ` the
twist by a field isomorphism and possibly the inverse transpose, `T` bijective. -/
theorem link_core0 (π₁ : G →* GL (Fin a) K) (π₂ : G →* GL (Fin a') K')
    (h₁ : IsClassicalMatrixGroup 64 0 π₁.range) (h₂ : IsClassicalMatrixGroup 64 0 π₂.range)
    (hZ : ∀ g, (∀ h, π₁ g * π₁ h = π₁ h * π₁ g) ↔ (∀ h, π₂ g * π₂ h = π₂ h * π₂ g))
    (N : Subgroup G) (hperf : commutator G ⊔ N = ⊤) (hN₁ : ∀ g ∈ N, π₁ g = 1)
    (hN₂ : ∀ g ∈ N, π₂ g = 1) :
    ∃ (σ : K ≃+* K') (dual : Bool) (T : Matrix (Fin a') (Fin a) K'),
      Function.Bijective (fun y => T *ᵥ y) ∧
      ∀ g, ((π₂ g : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T =
        T * ((twistHom (σ : K →+* K') dual (π₁ g) : GL (Fin a) K') :
          Matrix (Fin a) (Fin a) K') := by
  obtain ⟨σ, dual, T, hT, hc⟩ := Cited.steinberg60_iso_semilinear G K K' a a' π₁ π₂ h₁ h₂ hZ
  refine ⟨σ, dual, T, hT, ?_⟩
  set φ : G →* GL (Fin a) K' := (twistHom (σ : K →+* K') dual).comp π₁ with hφ
  have hc' : ∀ g, ∃ c : K', ((π₂ g : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T =
      c • (T * ((φ g : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')) := fun g => by
    obtain ⟨c, h⟩ := hc g
    refine ⟨c, ?_⟩
    rw [h, hφ, MonoidHom.comp_apply, twistHom_val]
    rfl
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) h₁.1
  have hinj : ∀ g, Function.Injective
      (fun y => (T * ((φ g : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')) *ᵥ y) := by
    intro g y z h
    simp only [← Matrix.mulVec_mulVec] at h
    have h' := hT.1 h
    have := congrArg (fun v => (((φ g)⁻¹ : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') *ᵥ v) h'
    simp only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at this
    exact this
  choose c hcg using hc'
  have hc_unique : ∀ g (c' : K'), ((π₂ g : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T =
      c' • (T * ((φ g : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')) → c' = c g := fun g c' h =>
    smul_cancel_of_injective ha (hinj g) (h.symm.trans (hcg g))
  have hc_mul : ∀ g h, c (g * h) = c g * c h := by
    intro g h
    symm
    refine hc_unique (g * h) _ ?_
    rw [map_mul, Units.val_mul, Matrix.mul_assoc, hcg h, Matrix.mul_smul, ← Matrix.mul_assoc,
      hcg g, map_mul, Units.val_mul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm]
  have hc_one : c 1 = 1 := by
    symm
    refine hc_unique 1 1 ?_
    simp
  have hc_unit : ∀ g, c g * c g⁻¹ = 1 := fun g => by rw [← hc_mul, mul_inv_cancel, hc_one]
  let χ : G →* K'ˣ :=
    { toFun := fun g => ⟨c g, c g⁻¹, hc_unit g, by rw [mul_comm]; exact hc_unit g⟩
      map_one' := Units.ext hc_one
      map_mul' := fun g h => Units.ext (hc_mul g h) }
  have hχN : N ≤ χ.ker := fun g hg => by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    show c g = 1
    symm
    refine hc_unique g 1 ?_
    rw [hφ, MonoidHom.comp_apply, hN₁ g hg, hN₂ g hg, map_one]
    simp
  have hχ : χ.ker = ⊤ :=
    top_le_iff.1 (hperf ▸ sup_le (Group.Abelianization.commutator_le_ker χ) hχN)
  intro g
  have hg : χ g = 1 := (MonoidHom.mem_ker).1 (hχ ▸ Subgroup.mem_top g)
  have h1 : c g = 1 := congrArg Units.val hg
  have := hcg g
  rw [h1, one_smul] at this
  rw [this]
  rfl

end Link

section NatIso

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

/-- The entrywise image of the inverse transpose of an invertible matrix. -/
theorem map_inv_transpose {K K' : Type*} [Field K] [Field K'] {m : ℕ} (σ : K →+* K')
    (u : GL (Fin m) K) :
    ((((u : Matrix (Fin m) (Fin m) K))⁻¹)ᵀ).map σ =
      ((((u : Matrix (Fin m) (Fin m) K)).map σ)⁻¹)ᵀ := by
  rw [Matrix.transpose_map]
  congr 1
  symm
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (Matrix.isUnits_det_units u),
    Matrix.map_one _ (map_zero σ) (map_one σ)]

/-- The natural module (`b = false`) or the dual module (`b = true`) of `π`. -/
noncomputable def natMat {K : Type*} [Field K] {m : ℕ} (b : Bool) (u : GL (Fin m) K) :
    Matrix (Fin m) (Fin m) K :=
  if b then (((u : Matrix (Fin m) (Fin m) K))⁻¹)ᵀ else (u : Matrix (Fin m) (Fin m) K)

/-- **Two natural modules of one quasisimple group over `F_p`** (`tensor:restriction-c-r`, with
Steinberg's isomorphism theorem as at `thm:large-component`). Let `G/O` be quasisimple, let
`π₁ : G → GL(m₁, K₁)` and `π₂ : G → GL(m₂, K₂)` be nontrivial homomorphisms, trivial on `O`, whose
images are classical groups in natural coordinates in dimension at least `64`, and let `F_p^d`
carry matrices `M(g)` that an additive isomorphism `e : F_p^d ≅ K₂^{m₂}` conjugates to `π₂(g)`
(`b₂ = false`) or to `(π₂(g)⁻¹)ᵀ` (`b₂ = true`). Then the representation `M` (`b = false`) or its
contragredient (`b = true`, `W19KerR.dualMat`) is isomorphic, by an additive bijection `Φ`, to the
natural module `K₁^{m₁}` of `π₁`.

Proof: the central kernels of `π₁` and `π₂` are both the preimage of `Z(G/O)`
(`mk_mem_center_iff`), so `Cited.steinberg60_iso_semilinear` with the scalars removed
(`link_core0`) gives `σ : K₂ ≅ K₁`, the alternative `dual` and a bijective `T` with
`π₁(g) T = T φ(π₂(g))`. The trace pairing (`W5Cubic.exists_trace_dual`) turns `e` into an additive
isomorphism conjugating the contragredient of `M` to the other alternative; choose the one
matching `dual`, apply `σ` entrywise (additive, so `F_p`-linear), then `T`. -/
theorem nat_iso (O : Subgroup G) [O.Normal] (hq : IsQuasisimple (G ⧸ O))
    {K₁ K₂ : Type} [Field K₁] [Fintype K₁] [Field K₂] [Fintype K₂] [CharP K₂ p] {m₁ m₂ d : ℕ}
    (π₁ : G →* GL (Fin m₁) K₁) (π₂ : G →* GL (Fin m₂) K₂)
    (h₁ : IsClassicalMatrixGroup 64 0 π₁.range) (h₂ : IsClassicalMatrixGroup 64 0 π₂.range)
    (hO₁ : ∀ o ∈ O, π₁ o = 1) (hO₂ : ∀ o ∈ O, π₂ o = 1) (hn₁ : ∃ g, π₁ g ≠ 1)
    (hn₂ : ∃ g, π₂ g ≠ 1)
    (M : G →* Matrix (Fin d) (Fin d) (ZMod p)) (e : (Fin d → ZMod p) ≃+ (Fin m₂ → K₂))
    (b₂ : Bool) (he : ∀ g v, e (M g *ᵥ v) = natMat b₂ (π₂ g) *ᵥ e v) :
    ∃ (b : Bool) (Φ : (Fin d → ZMod p) →+ (Fin m₁ → K₁)), Function.Bijective Φ ∧
      ∀ g v, Φ ((if b then GroupIso.W19KerR.dualMat M else M) g *ᵥ v) =
        ((π₁ g : GL (Fin m₁) K₁) : Matrix (Fin m₁) (Fin m₁) K₁) *ᵥ Φ v := by
  have hZ : ∀ g, (∀ h, π₂ g * π₂ h = π₂ h * π₂ g) ↔ (∀ h, π₁ g * π₁ h = π₁ h * π₁ g) :=
    fun g => (mk_mem_center_iff O hq π₂ hO₂ hn₂ g).trans
      (mk_mem_center_iff O hq π₁ hO₁ hn₁ g).symm
  obtain ⟨σ, dual, T, hT, hlink⟩ := link_core0 π₂ π₁ h₂ h₁ hZ O
    (commutator_sup_eq_top O hq) hO₂ hO₁
  -- the coordinates of the contragredient
  obtain ⟨e', he'⟩ := GroupIso.W5Cubic.exists_trace_dual e
  have hdual : ∀ g v, e' (GroupIso.W19KerR.dualMat M g *ᵥ v) = natMat (!b₂) (π₂ g) *ᵥ e' v := by
    intro g v
    rw [GroupIso.W19KerR.dualMat_apply]
    rw [he' (M g⁻¹) (natMat b₂ (π₂ g⁻¹)) (he g⁻¹) v]
    congr 1
    cases b₂
    · simp only [natMat, Bool.false_eq_true, ↓reduceIte, Bool.not_false, map_inv,
        Matrix.coe_units_inv]
    · simp only [natMat, ↓reduceIte, Bool.not_true, Bool.false_eq_true, map_inv,
        Matrix.coe_units_inv, Matrix.transpose_transpose, Matrix.nonsing_inv_nonsing_inv _
        (Matrix.isUnits_det_units _)]
  -- choose the coordinates matching `dual`
  obtain ⟨b, f, hf⟩ : ∃ (b : Bool) (f : (Fin d → ZMod p) ≃+ (Fin m₂ → K₂)),
      ∀ g v, f ((if b then GroupIso.W19KerR.dualMat M else M) g *ᵥ v) =
        natMat dual (π₂ g) *ᵥ f v := by
    by_cases hb : b₂ = dual
    · exact ⟨false, e, fun g v => by subst hb; exact he g v⟩
    · refine ⟨true, e', fun g v => ?_⟩
      have : (!b₂) = dual := by cases b₂ <;> cases dual <;> simp_all
      rw [← this]
      exact hdual g v
  -- `σ` entrywise
  let s : (Fin m₂ → K₂) →+ (Fin m₂ → K₁) :=
    { toFun := fun y i => σ (y i)
      map_zero' := by ext; simp
      map_add' := fun y z => by ext; simp }
  have hs : ∀ (A : Matrix (Fin m₂) (Fin m₂) K₂) y, s (A *ᵥ y) = A.map (σ : K₂ →+* K₁) *ᵥ s y := by
    intro A y
    ext i
    exact RingHom.map_mulVec (σ : K₂ →+* K₁) A y i
  have hsb : Function.Bijective s := by
    constructor
    · intro y z h
      ext i
      exact σ.injective (congrFun h i)
    · intro z
      exact ⟨fun i => σ.symm (z i), by ext i; simp [s]⟩
  let Tm : (Fin m₂ → K₁) →+ (Fin m₁ → K₁) := (Matrix.mulVecLin T).toAddMonoidHom
  refine ⟨b, (Tm.comp s).comp f.toAddMonoidHom, ?_, fun g v => ?_⟩
  · exact hT.comp (hsb.comp f.bijective)
  · simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [hf, hs]
    have htw : (natMat dual (π₂ g)).map (σ : K₂ →+* K₁) =
        ((twistHom (σ : K₂ →+* K₁) dual (π₂ g) : GL (Fin m₂) K₁) :
          Matrix (Fin m₂) (Fin m₂) K₁) := by
      rw [twistHom_val]
      cases dual
      · rfl
      · exact map_inv_transpose (σ : K₂ →+* K₁) (π₂ g)
    rw [htw]
    show T *ᵥ (_ *ᵥ s (f v)) = _ *ᵥ (T *ᵥ s (f v))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hlink g]

end NatIso

end GroupIso.W20KerR
