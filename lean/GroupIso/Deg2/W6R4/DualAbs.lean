import GroupIso.Deg2.W6R4.Labels

/-!
# Step L2: dual coordinates, abstractly

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`: on the active factors the classical
product acts by natural and dual modules; "The solver uses the parent call's diagonal
identifications"), `def:explicit-classical-central-product` and `sec:deg2-classical` (the coordinates of the argument spaces). Not a
numbered environment; all proved.

* `dual_coords_exist`: if `X_r` is (through `e_r`) the natural or dual module of a stable
  classical factor `F'`, and `X_k` (through `e_k`) the other one, compatibly, and `X_r` has
  natural coordinates `c_r` for a stable classical factor `F` with `H` acting through
  `ψ : H → F.group`, then `X_k` has coordinates in which `H` acts by `(ψ h)^{-t}`
  (`dual_iso`: isomorphisms of natural modules are semilinear and dualize).
* `iotaF`: the map `F_p^{n f} → K^n` of the power-basis coordinates (as in
  `ClassicalFactor.coordMap`); `iotaF_expand`: the expanded matrix of `A` acts as `A`.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.R2bIndex GroupIso.MatrixGroup Matrix

/-! ### Existence of dual coordinates -/

section Exist

variable {P : ℕ} [Fact P.Prime] {G : Type*} [Group G] {nk nr : ℕ}

/-- **Dual coordinates exist** (abstract form). -/
theorem dual_coords_exist (Nk : G →* Matrix (Fin nk) (Fin nk) (ZMod P))
    (Nr : G →* Matrix (Fin nr) (Fin nr) (ZMod P)) (F' F : ClassicalFactor) (hF'v : F'.Valid)
    (hF's : F'.Stable) (hFv : F.Valid) (hFs : F.Stable) (d : Bool)
    (ek : (Fin nk → ZMod P) →+ (Fin F'.n → F'.K)) (hek : Function.Bijective ek)
    (er : (Fin nr → ZMod P) →+ (Fin F'.n → F'.K)) (her : Function.Bijective er)
    (hr1 : ∀ y : ↥F'.group, ∃ g, ∀ v, er (Nr g *ᵥ v) = natRep d y.1 *ᵥ er v)
    (hr2 : ∀ g, ∃ y : ↥F'.group, (∀ v, er (Nr g *ᵥ v) = natRep d y.1 *ᵥ er v) ∧
      ∀ v, ek (Nk g *ᵥ v) = natRep (!d) y.1 *ᵥ ek v)
    (ψ : G →* GL (Fin F.n) F.K)
    (hψsurj : ∀ t ∈ F.group, ∃ g, ψ g = t)
    (cr : (Fin nr → ZMod P) →+ (Fin F.n → F.K)) (hcr : Function.Bijective cr)
    (hcrψ : ∀ g v, cr (Nr g *ᵥ v) = (ψ g : Matrix (Fin F.n) (Fin F.n) F.K) *ᵥ cr v) :
    ∃ Z : (Fin nk → ZMod P) ≃+ (Fin F.n → F.K),
      ∀ g v, Z (Nk g *ᵥ v) =
        ((((ψ g)⁻¹ : GL (Fin F.n) F.K) : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ *ᵥ Z v := by
  -- the fields
  have : Fact F'.field.p.Prime := ⟨hF'v.field.prime⟩
  have : Fact (Irreducible F'.field.toPoly) := ⟨hF'v.field.irreducible⟩
  have : Module.Finite (ZMod F'.field.p) F'.K := Module.Finite.of_basis (FqLA.powBasis hF'v.field)
  have : Finite F'.K := Module.finite_of_finite (ZMod F'.field.p)
  let _ : Fintype F'.K := Fintype.ofFinite _
  have : Fact F.field.p.Prime := ⟨hFv.field.prime⟩
  have : Fact (Irreducible F.field.toPoly) := ⟨hFv.field.irreducible⟩
  have : Module.Finite (ZMod F.field.p) F.K := Module.Finite.of_basis (FqLA.powBasis hFv.field)
  have : Finite F.K := Module.finite_of_finite (ZMod F.field.p)
  let _ : Fintype F.K := Fintype.ofFinite _
  -- the groups
  have hT0 : IsClassicalMatrixGroup 64 32 F'.group := W3R4.isClassical_stable F' hF'v hF's
  have hTF : IsClassicalMatrixGroup 64 32 F.group := W3R4.isClassical_stable F hFv hFs
  let T : Subgroup (GL (Fin F'.n) F'.K) := if d then F'.group.map invT else F'.group
  have hT : IsClassicalMatrixGroup 64 32 T := by
    by_cases hd : d
    · simp only [T, hd, ite_true]; exact classical_dual hT0
    · simp only [T, hd]; exact hT0
  let tOf : GL (Fin F'.n) F'.K → GL (Fin F'.n) F'.K := fun y => if d then invT y else y
  have hmemT : ∀ y : ↥F'.group, tOf y.1 ∈ T := by
    intro y
    by_cases hd : d
    · simp only [T, tOf, hd, ite_true]; exact ⟨y.1, y.2, rfl⟩
    · simp only [T, tOf, hd]; exact y.2
  have hnatR : ∀ y : GL (Fin F'.n) F'.K, natRep d y = ((tOf y : GL (Fin F'.n) F'.K) :
      Matrix (Fin F'.n) (Fin F'.n) F'.K) := by
    intro y; cases d <;> rfl
  have hnatR' : ∀ y : GL (Fin F'.n) F'.K, natRep (!d) y = ((invT (tOf y) : GL (Fin F'.n) F'.K) :
      Matrix (Fin F'.n) (Fin F'.n) F'.K) := by
    intro y
    cases d
    · rfl
    · simp only [tOf, ite_true, invT_invT]; rfl
  have hofT : ∀ t ∈ T, ∃ y : ↥F'.group, t = tOf y.1 := by
    intro t ht
    by_cases hd : d
    · simp only [T, hd, ite_true] at ht
      obtain ⟨y, hy, rfl⟩ := ht
      exact ⟨⟨y, hy⟩, by simp [tOf, hd]⟩
    · simp only [T, hd] at ht
      exact ⟨⟨t, ht⟩, by simp [tOf, hd]⟩
  -- the isomorphism of natural modules
  let Er := AddEquiv.ofBijective er her
  let Cr := AddEquiv.ofBijective cr hcr
  let Ψ : (Fin F'.n → F'.K) ≃+ (Fin F.n → F.K) := Er.symm.trans Cr
  let Rel : GL (Fin F'.n) F'.K → GL (Fin F.n) F.K → Prop := fun t t' =>
    ∃ g, (∀ w, er (Nr g *ᵥ w) = (t : Matrix (Fin F'.n) (Fin F'.n) F'.K) *ᵥ er w) ∧ t' = ψ g
  have hΨ : ∀ t t', Rel t t' → ∀ w, Ψ ((t : Matrix (Fin F'.n) (Fin F'.n) F'.K) *ᵥ w) =
      (t' : Matrix (Fin F.n) (Fin F.n) F.K) *ᵥ Ψ w := by
    rintro t t' ⟨g, hg, rfl⟩ w
    obtain ⟨v, rfl⟩ := her.2 w
    have e1 : Er.symm (er v) = v := Er.symm_apply_apply v
    have e2 : Er.symm ((t : Matrix _ _ _) *ᵥ er v) = Nr g *ᵥ v := by
      rw [← hg]; exact Er.symm_apply_apply _
    show Cr (Er.symm _) = _ *ᵥ Cr (Er.symm _)
    rw [e1, e2]
    exact hcrψ g v
  have hrel1 : ∀ t ∈ T, ∃ t', Rel t t' := by
    intro t ht
    obtain ⟨y, rfl⟩ := hofT t ht
    obtain ⟨g, hg⟩ := hr1 y
    exact ⟨ψ g, g, fun w => by rw [hg, hnatR], rfl⟩
  have hrel2 : ∀ t' ∈ F.group, ∃ t, Rel t t' := by
    intro t' ht'
    obtain ⟨g, rfl⟩ := hψsurj t' ht'
    obtain ⟨y, hy, -⟩ := hr2 g
    exact ⟨tOf y.1, g, fun w => by rw [hy, hnatR], rfl⟩
  obtain ⟨Ψd, hΨd⟩ := dual_iso (p := F'.field.p) (p' := F.field.p) hT hTF Rel hrel1 hrel2 Ψ hΨ
  refine ⟨(AddEquiv.ofBijective ek hek).trans Ψd, fun g v => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := hr2 g
  show Ψd (ek _) = _ *ᵥ Ψd (ek v)
  rw [hy2, hnatR']
  exact hΨd (tOf y.1) (ψ g) ⟨g, fun w => by rw [hy1, hnatR], rfl⟩ (ek v)

end Exist

end GroupIso.W6R4
