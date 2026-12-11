import GroupIso.Classical.Alg.Cogen.W12.SepAlg
import GroupIso.Classical.Alg.Cogen.W7.KerSimple
import GroupIso.Classical.W4SqR.CompDisj

/-!
# An element of the group algebra killing a natural module and its dual

A helper for `W11Cogen.twoEnvCover_alg_same` (`family:binary-images`: "Disjoint composition types
separate by the two-sided Chinese remainder argument"), namespace `GroupIso.W12Cogen`.

For a factor `b`, the natural module `V_b` and its dual are simple and nontrivial over `F_p`, so they
are composition-disjoint from the trivial line, and `family:joint-enveloping-splitting` puts the projection of `V_b ⊕ V_b^* ⊕ F_p` onto `F_p` into the span of the image of `D`. Moving
the coefficients to the factor `b` gives `x_b ∈ F_p[D]`, supported on elements acting only through
the factor `b`, with augmentation `1`, killing `V_b` and `V_b^*` (`exists_killer`).

* `OnlyB`, `exists_onlyB`: elements acting only through one factor.
* `two_le_d`: the natural modules have dimension at least two over `F_p`.
* `compDisjoint_top_of_simple`: a simple nontrivial module is composition-disjoint from a trivial
  one.
* `exists_killer`.
-/

namespace GroupIso.W12Cogen

open GroupIso.Classical GroupIso.W9Cogen GroupIso.W11Cogen Matrix

variable {I : ReprRedInst} [Fact I.p.Prime]

/-- **`h` acts only through the factor `b`**: every other natural module is fixed. -/
def OnlyB (b : ℕ) (h : I.grp) : Prop := ∀ i, i ≠ b → I.natGL i h = 1

omit [Fact I.p.Prime] in
theorem natGL_of_ge {i : ℕ} (hi : I.t ≤ i) (g : I.grp) : I.natGL i g = 1 := by
  unfold ReprRedInst.natGL
  rw [dite_eq_right (fun h => absurd h (by omega))]
  rfl

/-- **The part of `g` in the factor `a`**: an element acting only through the factor `a`, as `g`
does on `V_a`. -/
theorem exists_onlyB (hI : I.Valid) (a : ℕ) (g : I.grp) :
    ∃ g' : I.grp, OnlyB a g' ∧ I.natGL a g' = I.natGL a g := by
  by_cases ha : a < I.t
  · obtain ⟨Fs, Φ, hw⟩ := hI.classical
    obtain ⟨x, rfl⟩ := hw.2.2.1 g
    let x' : ClProd Fs := Pi.mulSingle (M := fun i => (Fs i).form.derived) (⟨a, ha⟩ : Fin I.t)
      (x ⟨a, ha⟩)
    refine ⟨Φ x', fun i hi => ?_, ?_⟩
    · by_cases hit : i < I.t
      · have := W4OddR.basic_eq_of_eval Fs (W11Cogen.isBasicOf_natGL I hw hit) (g := x') (g' := 1)
          (by
            show Pi.mulSingle (M := fun i => (Fs i).form.derived) (⟨a, ha⟩ : Fin I.t)
              (x ⟨a, ha⟩) ⟨i, hit⟩ = 1
            exact Pi.mulSingle_eq_of_ne (fun h => hi (congrArg Fin.val h)) _)
        simpa using this
      · exact natGL_of_ge (by omega) _
    · have := W4OddR.basic_eq_of_eval Fs (W11Cogen.isBasicOf_natGL I hw ha) (g := x') (g' := x)
        (by
          show Pi.mulSingle (M := fun i => (Fs i).form.derived) (⟨a, ha⟩ : Fin I.t)
            (x ⟨a, ha⟩) ⟨a, ha⟩ = x ⟨a, ha⟩
          exact Pi.mulSingle_eq_same _ _)
      simpa using this
  · exact ⟨1, fun i _ => map_one _, by rw [map_one, natGL_of_ge (by omega)]⟩

/-- The natural modules have dimension at least two over `F_p`. -/
theorem two_le_d (hI : I.Valid) {b : ℕ} (hb : b < I.t) : 2 ≤ I.d b := by
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  obtain ⟨hst, -, -, ψ, -⟩ := hw
  set F := Fs ⟨b, hb⟩
  have hn : 64 ≤ F.n := (hst ⟨b, hb⟩).2.1
  have hcardK : I.p ≤ Fintype.card F.K := by
    have h := Fintype.card_le_of_injective _ (ZMod.castHom (dvd_refl I.p) F.K).injective
    rwa [ZMod.card] at h
  have hc := Fintype.card_congr (ψ ⟨b, hb⟩).toEquiv
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card] at hc
  change Fintype.card F.K ^ F.n = I.p ^ I.d b at hc
  have hp : 2 ≤ I.p := (Fact.out : I.p.Prime).two_le
  by_contra h
  push Not at h
  have h1 : I.p ^ I.d b ≤ I.p ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : I.p ^ 2 ≤ Fintype.card F.K ^ F.n :=
    (Nat.pow_le_pow_left hcardK 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : I.p ^ 1 < I.p ^ 2 := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-! ### Composition-disjointness from the trivial line -/

/-- **A simple nontrivial module is composition-disjoint from a trivial one.** -/
theorem compDisjoint_top_of_simple {n : ℕ} (K : I.grp →* GL (Fin n) (ZMod I.p))
    (hs : ∀ W : AddSubgroup (Fin n → ZMod I.p),
      (∀ g : I.grp, ∀ w ∈ W, ((K g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnt : ∃ (g : I.grp) (v : Fin n → ZMod I.p), ((K g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ v ≠ v)
    {W' : Type} [AddCommGroup W'] [Module (ZMod I.p) W'] (ρ' : Representation (ZMod I.p) I.grp W')
    (U' : Submodule (ZMod I.p) W') (htriv : ∀ g, ∀ y ∈ U', ρ' g y = y) :
    CompDisjoint (matRep K) ⊤ ρ' U' := by
  intro N P N' P' _ hN' hsN hsN' ⟨f, hfN, hfP, _, hfe⟩
  have key : ∀ g, ∀ x ∈ N, matRep K g x - x ∈ P := by
    intro g x hx
    refine (hfP _ (N.sub_mem (hsN.invN g x hx) hx)).1 ?_
    have := hfe g x hx
    rw [htriv g _ (hN' (hfN x hx))] at this
    rwa [map_sub]
  have hNs := hs N.toAddSubgroup fun g w hw => hsN.invN g w hw
  have hPs := hs P.toAddSubgroup fun g w hw => hsN.invP g w hw
  have hN : N = ⊤ := by
    rcases hNs with h | h
    · have : N = ⊥ := Submodule.toAddSubgroup_injective (by rw [h]; rfl)
      exact absurd hsN.le (by rw [this]; exact not_lt_bot)
    · exact Submodule.toAddSubgroup_injective (by rw [h]; rfl)
  have hP : P = ⊥ := by
    rcases hPs with h | h
    · exact Submodule.toAddSubgroup_injective (by rw [h]; rfl)
    · have : P = ⊤ := Submodule.toAddSubgroup_injective (by rw [h]; rfl)
      exact absurd hsN.le (by rw [this, hN]; exact lt_irrefl _)
  obtain ⟨g, v, hv⟩ := hnt
  have := key g v (by rw [hN]; trivial)
  rw [hP, Submodule.mem_bot, sub_eq_zero, matRep_apply] at this
  exact hv this

/-- The kernel types of a factor are nontrivial. -/
theorem kerType_nontrivial (hI : I.Valid) {b : ℕ} (hb : b < I.t) (δ : Bool) :
    ∃ (g : I.grp) (v : Fin (I.udim (some (b, δ))) → ZMod I.p),
      ((I.kerTypeRep (some (b, δ)) g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ v ≠ v := by
  by_contra h
  push Not at h
  have hd := two_le_d hI hb
  have hd' : 2 ≤ I.udim (some (b, δ)) := hd
  let e0 : Fin (I.udim (some (b, δ))) → ZMod I.p := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin (I.udim (some (b, δ))) → ZMod I.p := Pi.single ⟨1, by omega⟩ 1
  rcases W7Cogen.kerType_simple I hI (some (b, δ)) (fun u hu => by cases hu; exact hb)
      (AddSubgroup.zmultiples e0) (fun g w hw => by rw [h g w]; exact hw) with h0 | h0
  · have : e0 ∈ AddSubgroup.zmultiples e0 := AddSubgroup.mem_zmultiples e0
    rw [h0, AddSubgroup.mem_bot] at this
    have := congrFun this ⟨0, by omega⟩
    simp [e0] at this
  · have : e1 ∈ AddSubgroup.zmultiples e0 := by rw [h0]; trivial
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    have := congrFun hk ⟨1, by omega⟩
    simp [e0, e1] at this

/-! ### The element `x_b` -/

section Killer

variable (I)

/-- `V_b ⊕ V_b^* ⊕ F_p` as a representation of `D`. -/
noncomputable def triRep (b : ℕ) : Representation (ZMod I.p) I.grp
    ((Fin (I.d b) → ZMod I.p) × (Fin (I.d b) → ZMod I.p) × ZMod I.p) where
  toFun g := LinearMap.prodMap (matRep (I.kerTypeRep (some (b, false))) g)
    (LinearMap.prodMap (matRep (I.kerTypeRep (some (b, true))) g) LinearMap.id)
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp

theorem triRep_apply (b : ℕ) (g : I.grp) (x : (Fin (I.d b) → ZMod I.p) × (Fin (I.d b) → ZMod I.p) ×
    ZMod I.p) : triRep I b g x =
      (((I.kerTypeRep (some (b, false)) g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x.1,
        ((I.kerTypeRep (some (b, true)) g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x.2.1, x.2.2) :=
  rfl

variable {I}

/-- **The killer of `V_b` and `V_b^*`** (`family:binary-images`): an element `x_b ∈ F_p[D]`
supported on elements acting only through the factor `b`, of augmentation `1`, acting as `0` on
the natural module of the factor `b` and on its dual. -/
theorem exists_killer (hI : I.Valid) {b : ℕ} (hb : b < I.t) :
    ∃ x : kD I, (∀ h ∈ x.coeff.support, OnlyB b h) ∧ augmentation (ZMod I.p) I.grp x = 1 ∧
      ∀ δ : Bool, actM I ((Units.coeHom _).comp (I.kerTypeRep (some (b, δ)))) x = 0 := by
  classical
  set V := Fin (I.d b) → ZMod I.p
  set ρ := triRep I b
  let U : Submodule (ZMod I.p) (V × V × ZMod I.p) := (⊤ : Submodule (ZMod I.p) V).prod
    ((⊤ : Submodule (ZMod I.p) V).prod ⊥)
  let W : Submodule (ZMod I.p) (V × V × ZMod I.p) := (⊥ : Submodule (ZMod I.p) V).prod
    ((⊥ : Submodule (ZMod I.p) V).prod ⊤)
  have hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U := by
    rintro g ⟨x₁, x₂, x₃⟩ ⟨-, -, h3⟩
    exact ⟨trivial, trivial, h3⟩
  have hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W := by
    rintro g ⟨x₁, x₂, x₃⟩ ⟨h1, h2, -⟩
    simp only [SetLike.mem_coe, Submodule.mem_bot] at h1 h2
    refine ⟨?_, ?_, trivial⟩ <;> simp [ρ, triRep_apply, h1, h2]
  have htriv : ∀ g, ∀ y ∈ W, ρ g y = y := by
    rintro g ⟨x₁, x₂, x₃⟩ ⟨h1, h2, -⟩
    simp only [SetLike.mem_coe, Submodule.mem_bot] at h1 h2
    simp [ρ, triRep_apply, h1, h2]
  have hUW : IsCompl U W := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro ⟨x₁, x₂, x₃⟩ ⟨-, -, h3⟩ ⟨h1, h2, -⟩
      simp only [SetLike.mem_coe, Submodule.mem_bot] at h1 h2 h3
      simp [h1, h2, h3]
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x₁, x₂, x₃⟩ -
      have e : ((x₁, x₂, x₃) : V × V × ZMod I.p) = (x₁, x₂, 0) + (0, 0, x₃) := by simp
      rw [e]
      exact Submodule.add_mem_sup ⟨trivial, trivial, rfl⟩ ⟨rfl, rfl, trivial⟩
  -- the two simple pieces of `U`
  let ι₁ : V →ₗ[ZMod I.p] V × V × ZMod I.p := LinearMap.inl _ _ _
  let ι₂ : V →ₗ[ZMod I.p] V × V × ZMod I.p := LinearMap.inr _ _ _ ∘ₗ LinearMap.inl _ _ _
  let e : Module.End (ZMod I.p) (V × V × ZMod I.p) := ι₁ ∘ₗ LinearMap.fst _ _ _
  have hdisj : CompDisjoint ρ U ρ W := by
    refine W4SqR.compDisjoint_split_left (U₁ := (⊤ : Submodule (ZMod I.p) V).map ι₁)
      (U₂ := (⊤ : Submodule (ZMod I.p) V).map ι₂) e (fun g x => ?_) (fun x _ => ⟨x.1, trivial, rfl⟩)
      (fun x hx h0 => ⟨x.2.1, trivial, ?_⟩) ?_ ?_
    · show ((ρ g x).1, (0 : V × ZMod I.p)) = ρ g (x.1, 0)
      rw [triRep_apply, triRep_apply]
      exact Prod.ext rfl (Prod.ext (by simp) rfl)
    · obtain ⟨-, -, h3⟩ := hx
      have h1 : x.1 = 0 := congrArg Prod.fst h0
      simp only [SetLike.mem_coe, Submodule.mem_bot] at h3
      simp [ι₂, Prod.ext_iff, h1, h3]
    · refine W4SqR.compDisjoint_map_left ι₁ (LinearMap.inl_injective) (fun g v => ?_)
        (compDisjoint_top_of_simple (I.kerTypeRep (some (b, false)))
          (W7Cogen.kerType_simple I hI _ (fun u hu => by cases hu; exact hb))
          (kerType_nontrivial hI hb false) ρ W htriv)
      show (matRep (I.kerTypeRep (some (b, false))) g v, (0 : V × ZMod I.p)) = ρ g (v, 0)
      rw [triRep_apply]
      exact Prod.ext rfl (Prod.ext (by simp) rfl)
    · refine W4SqR.compDisjoint_map_left ι₂ ?_ (fun g v => ?_)
        (compDisjoint_top_of_simple (I.kerTypeRep (some (b, true)))
          (W7Cogen.kerType_simple I hI _ (fun u hu => by cases hu; exact hb))
          (kerType_nontrivial hI hb true) ρ W htriv)
      · intro v v' h
        have := congrArg (fun z => z.2.1) h
        simpa [ι₂] using this
      · show ((0 : V), matRep (I.kerTypeRep (some (b, true))) g v, (0 : ZMod I.p)) = ρ g (0, v, 0)
        rw [triRep_apply]
        simp
  obtain ⟨-, hproj, -⟩ := family_joint_enveloping_splitting ρ U W hU hW hUW hdisj
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hproj
  have hcx : ∀ x, (c.sum fun g a => a • ρ g x) =
      (W.subtype ∘ₗ Submodule.projectionOnto W U hUW.symm) x := fun x => by
    simp only [← hc, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  -- the coefficients on the three pieces
  have h1 : ∀ δ : Bool, (c.sum fun g a =>
      a • ((I.kerTypeRep (some (b, δ)) g : GL (Fin (I.udim (some (b, δ)))) (ZMod I.p)) :
        Matrix (Fin (I.udim (some (b, δ)))) (Fin (I.udim (some (b, δ)))) (ZMod I.p))) = 0 := by
    intro δ
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    have hx : ∀ x ∈ U, (W.subtype ∘ₗ Submodule.projectionOnto W U hUW.symm) x = 0 := by
      intro x hx
      simp [(Submodule.projectionOnto_apply_eq_zero_iff hUW.symm).2 hx]
    cases δ
    · have := congrArg Prod.fst ((hcx (v, 0, 0)).trans (hx _ ⟨trivial, trivial, rfl⟩))
      simp only [Finsupp.sum, Prod.fst_sum, Prod.smul_fst, triRep_apply, ρ] at this
      simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, Matrix.toLin'_apply, Matrix.zero_mulVec]
      exact this
    · have := congrArg (fun z => z.2.1) ((hcx (0, v, 0)).trans (hx _ ⟨trivial, trivial, rfl⟩))
      simp only [Finsupp.sum, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst,
        triRep_apply, ρ] at this
      simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, Matrix.toLin'_apply, Matrix.zero_mulVec]
      exact this
  have h3 : (c.sum fun _ a => a) = 1 := by
    have := congrArg (fun z => z.2.2) (hcx (0, 0, 1))
    have hw : ((0, 0, 1) : V × V × ZMod I.p) ∈ W := ⟨rfl, rfl, trivial⟩
    rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left hUW.symm hw] at this
    simpa [Finsupp.sum, Prod.snd_sum, triRep_apply, ρ] using this
  -- move the coefficients to the factor `b`
  choose π hπ using exists_onlyB hI b
  have hKπ : ∀ (δ : Bool) (g : I.grp), I.kerTypeRep (some (b, δ)) (π g) =
      I.kerTypeRep (some (b, δ)) g := by
    intro δ g
    cases δ <;> simp [ReprRedInst.kerTypeRep, (hπ g).2]
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.mapDomain π c), fun h hh => ?_, ?_, fun δ => ?_⟩
  · rw [MonoidAlgebra.coeff_ofCoeff] at hh
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hh)
    exact (hπ g).1
  · rw [augmentation_apply, MonoidAlgebra.coeff_ofCoeff,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact h3
  · rw [actM_apply, MonoidAlgebra.coeff_ofCoeff, Finsupp.sum_mapDomain_index
      (h := fun g (r : ZMod I.p) => r • ((Units.coeHom _).comp (I.kerTypeRep (some (b, δ)))) g)
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, hKπ]
    exact h1 δ

end Killer

end GroupIso.W12Cogen
