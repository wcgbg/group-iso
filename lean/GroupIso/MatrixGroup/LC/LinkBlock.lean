import GroupIso.MatrixGroup.LC.LinkCore

/-!
# `thm:large-component`, item 4: the diagonal links on the blocks

`thm:large-component` (item 4) and `thm:large-component`. For blocks `s, s'` of one factor `Q_I` in natural
coordinates (`CoordSpec`):

* `IsNatRep`, `exists_natRep`: the natural representation `ρ_s : Ŝ_s → GL(a, K_s)` of the local
  component, with classical range, kernel the block kernel, and computing the natural matrices
  of every `CoordRep` homomorphism and of every matrix on the first copy of `X_s`.
* `Intertwines`: `T` intertwines `ρ_{s'}` with `φ ∘ ρ_s` on `Q_I`.
* `link_exists`: there are `σ : K_s ≅ K_{s'}`, the natural/dual alternative and a bijective `T`
  intertwining on `Q_I`, unique up to scalars (from `link_core`).
* `intertwines_of_gens`: intertwining on the listed generators of `Q_I` suffices.
* `linkSpec_of`: an intertwiner with the field homomorphism given by a root gives `LinkSpec`.

Everything here is proved, from the cited `Cited.steinberg60_iso_semilinear`.
-/

namespace GroupIso.MatrixGroup.LCLink

open Matrix GroupIso.MatrixGroup.LC

variable {p d : ℕ} {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

theorem localS_eq_of_getD {loc : List LocalOut} {s : ℕ} {sg : List FMat} {w : List (List FVec)}
    (h : loc.getD s none = some (sg, w)) :
    localS H o loc s = matGroup p d sg ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
  unfold localS; rw [h]

/-! ### The natural representation of a block -/

variable (H o) in
/-- `ρ` is the natural representation of the local component of block `s` in the natural
coordinates `(poly, a, ξ)` of `CoordSpec`, for the multiplicity coordinates `w`. -/
structure IsNatRep (loc : List LocalOut) (s : ℕ) (w : List (List FVec)) (poly : List ℕ) (a : ℕ)
    (ξ : FMat) (ρ : localS H o loc s →* GL (Fin a) (coordField p poly).K) : Prop where
  valid : (coordField p poly).Valid
  bij : Function.Bijective (coordMap (p := p) poly a (coordN w) ξ)
  classical : IsClassicalMatrixGroup 64 32 ρ.range
  ker : ∀ q, ρ q = 1 ↔
    (q : GLin (ZMod p) (Vec p d)) ∈ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)
  block : ∀ (q : localS H o loc s) (X : Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)),
    (∀ k : Fin (coordN w), ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)
      (coordVec (p := p) (d := d) w 0 k) - ∑ l, X l k • coordVec (p := p) (d := d) w 0 l ∈
        FlagOut.L p d o s) →
    ∀ y, coordMap poly a (coordN w) ξ (X *ᵥ y) =
      ((ρ q : GL (Fin a) (coordField p poly).K) : Matrix (Fin a) (Fin a) _) *ᵥ
        coordMap poly a (coordN w) ξ y
  pos : 0 < coordM w
  exists_block : ∀ q : localS H o loc s, ∃ X : Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p),
    ∀ k : Fin (coordN w), ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)
      (coordVec (p := p) (d := d) w 0 k) - ∑ l, X l k • coordVec (p := p) (d := d) w 0 l ∈
        FlagOut.L p d o s
  small : coordN w ≤ d

/-- The natural representation computes the natural matrices of every `CoordRep`
homomorphism. -/
theorem IsNatRep.spec {loc : List LocalOut} {s : ℕ} {w : List (List FVec)} {poly : List ℕ}
    {a : ℕ} {ξ : FMat} {ρ : localS H o loc s →* GL (Fin a) (coordField p poly).K}
    (hρ : IsNatRep H o loc s w poly a ξ ρ)
    {x : localS H o loc s →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)}
    (hx : CoordRep (FlagOut.L p d o s) (localS H o loc s) w x) (q : localS H o loc s) :
    ∀ y, coordMap poly a (coordN w) ξ (x q *ᵥ y) =
      ((ρ q : GL (Fin a) (coordField p poly).K) : Matrix (Fin a) (Fin a) _) *ᵥ
        coordMap poly a (coordN w) ξ y :=
  hρ.block q (x q) (hx q 0 hρ.pos)

/-- A matrix representing `x q` in the natural coordinates is `ρ q`. -/
theorem IsNatRep.eq {loc : List LocalOut} {s : ℕ} {w : List (List FVec)} {poly : List ℕ}
    {a : ℕ} {ξ : FMat} {ρ : localS H o loc s →* GL (Fin a) (coordField p poly).K}
    (hρ : IsNatRep H o loc s w poly a ξ ρ)
    {x : localS H o loc s →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)}
    (hx : CoordRep (FlagOut.L p d o s) (localS H o loc s) w x) (q : localS H o loc s)
    {g : Matrix (Fin a) (Fin a) (coordField p poly).K}
    (hg : ∀ y, coordMap poly a (coordN w) ξ (x q *ᵥ y) = g *ᵥ coordMap poly a (coordN w) ξ y) :
    g = ((ρ q : GL (Fin a) (coordField p poly).K) : Matrix (Fin a) (Fin a) _) :=
  mat_eq_of_mulVec_surj hρ.bij.2 fun y => by rw [← hg, hρ.spec hx]

/-- **The natural representation of a block in natural coordinates exists** (`thm:large-component`), from item 1 (`LocalSpec`) and the coordinates (`CoordSpec`). -/
theorem exists_natRep [Fact p.Prime] (hS : FlagOut.Spec p d o H) {c₀ : ℕ}
    {loc : List LocalOut} {s : ℕ} (hs : s < FlagOut.t o)
    (hloc : LocalSpec H o c₀ s (loc.getD s none)) {sg : List FMat} {w : List (List FVec)}
    (hl : loc.getD s none = some (sg, w)) {poly : List ℕ} {a : ℕ} {ξ : FMat} {nat : List FMat}
    (hC : CoordSpec H o loc s (some (poly, a, ξ, nat))) :
    ∃ ρ, IsNatRep H o loc s w poly a ξ ρ := by
  have hloc' := hloc
  obtain ⟨sg₁, w₁, hl₁, hF, hbij, hrest⟩ := hC
  obtain ⟨h1, h2⟩ : sg = sg₁ ∧ w = w₁ := by
    rw [hl] at hl₁; exact Prod.mk.inj (Option.some.inj hl₁)
  subst h1 h2
  rw [hl] at hloc
  obtain ⟨-, -, -, -, -, -, hco, hconst⟩ := hloc
  have heq := localS_eq_of_getD (H := H) (o := o) hl
  have hconst' : ConstituentIs (FlagOut.L p d o s) (localS H o loc s)
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) w (fun ρ => IsStandardModule ρ) := by
    rw [heq]; exact hconst
  obtain ⟨x₀, hx₀, -⟩ := hconst'
  obtain ⟨⟨T, hTc, hT1, hT2⟩, -⟩ := hrest x₀ hx₀
  have : Fact (Irreducible (coordField p poly).toPoly) := ⟨hF.irreducible⟩
  -- the first copy exists
  have hM : 0 < coordM w := by
    by_contra h0
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by unfold coordM at h0; omega)
    have hN : coordN w = 0 := by simp [coordN, hw]
    have ha : 0 < a := lt_of_lt_of_le (by norm_num) hTc.1
    obtain ⟨y, hy⟩ := hbij.2 (Pi.single ⟨0, ha⟩ 1)
    obtain ⟨y', hy'⟩ := hbij.2 0
    have : y = y' := funext fun i => absurd i.2 (by omega)
    rw [this, hy'] at hy
    have := congrFun hy ⟨0, ha⟩
    simp at this
  have hLU := (flag_U_le H o hS s hs).1.le
  have hb := allCoord_basOK hco hLU rfl
  have hA := (localS_blockKer H o hS c₀ loc s hs hloc').2.1
  have hLH : ∀ h ∈ H, (FlagOut.L p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) =
      FlagOut.L p d o s := fun h hh => flag_L_map H o hS s hs h hh
  have hsmall : coordN w ≤ d := by
    have h1 := hco.card
    have h2 : FlagOut.dim p d o s ≤ d := by
      unfold FlagOut.dim
      have := Submodule.finrank_le (FlagOut.U p d o s)
      rw [Module.finrank_fin_fun] at this
      omega
    calc coordN w ≤ coordM w * coordN w := Nat.le_mul_of_pos_left _ hM
      _ ≤ d := h1 ▸ h2
  refine ⟨natRep hbij.2 hT1, hF, hbij, (natRep_range hbij.2 hT1 hT2).symm ▸ hTc, fun q => ?_,
    fun q X hX y => ?_, hM, fun q => ⟨x₀ q, hx₀ q 0 hM⟩, hsmall⟩
  · rw [natRep_eq_one_iff hbij.2 hT1 hbij.1 q]
    exact coordRep_eq_one_iff hco hb hM hx₀ hA hLH q
  · rw [coordRep_unique hb hM hX (hx₀ q 0 hM)]
    exact natRep_spec hbij.2 hT1 q y

/-! ### Intertwiners on a factor -/

section Intertwine

variable {K K' : Type*} [CommRing K] [CommRing K'] {a a' : ℕ}

variable (H o) in
/-- `T` intertwines `ρ_{s'}` with `ψ ∘ ρ_s` on the factor `Q_I`. -/
def Intertwines {loc : List LocalOut} {s s' : ℕ} (ρ : localS H o loc s →* GL (Fin a) K)
    (ρ' : localS H o loc s' →* GL (Fin a') K') (f : FactorOut) (ψ : GL (Fin a) K →* GL (Fin a) K')
    (T : Matrix (Fin a') (Fin a) K') : Prop :=
  ∀ q (hq : q ∈ localS H o loc s) (hq' : q ∈ localS H o loc s'), q ∈ factorQ H f →
    ((ρ' ⟨q, hq'⟩ : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T =
      T * ((ψ (ρ ⟨q, hq⟩) : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')

/-- **Intertwining on the listed generators suffices**: `Q_I` is generated by its listed lifts
and `O_p(H)`, which acts trivially on every block. -/
theorem intertwines_of_gens [Fact p.Prime] (hS : FlagOut.Spec p d o H) {c₀ : ℕ}
    {loc : List LocalOut} {fac : List FactorOut} (hfac : FactorSpec H o c₀ loc fac)
    {f : FactorOut} (hf : f ∈ fac) {s s' : ℕ} (hs : s ∈ f.1) (hs' : s' ∈ f.1)
    (ρ : localS H o loc s →* GL (Fin a) K) (ρ' : localS H o loc s' →* GL (Fin a') K')
    (hker : ∀ q : localS H o loc s, (q : GLin (ZMod p) (Vec p d)) ∈
      blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) → ρ q = 1)
    (hker' : ∀ q : localS H o loc s', (q : GLin (ZMod p) (Vec p d)) ∈
      blockKer H (FlagOut.L p d o s') (FlagOut.U p d o s') → ρ' q = 1)
    (ψ : GL (Fin a) K →* GL (Fin a) K') (T : Matrix (Fin a') (Fin a) K')
    (hgen : ∀ M ∈ f.2.1, ∀ q (hq : q ∈ localS H o loc s) (hq' : q ∈ localS H o loc s'),
      (q : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d M →
      ((ρ' ⟨q, hq'⟩ : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T =
        T * ((ψ (ρ ⟨q, hq⟩) : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')) :
    Intertwines H o ρ ρ' f ψ T := by
  have hle : factorQ H f ≤ localS H o loc s := (hfac.image f hf s hs) ▸ le_sup_left
  have hle' : factorQ H f ≤ localS H o loc s' := (hfac.image f hf s' hs') ▸ le_sup_left
  let IS : Subgroup (factorQ H f) :=
    { carrier := {q | ((ρ' ⟨q, hle' q.2⟩ : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T =
        T * ((ψ (ρ ⟨q, hle q.2⟩) : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')}
      one_mem' := by
        show ((ρ' 1 : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T =
          T * ((ψ (ρ 1) : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')
        simp
      mul_mem' := fun {q r} hq hr => by
        show ((ρ' (⟨q, hle' q.2⟩ * ⟨r, hle' r.2⟩) : GL (Fin a') K') :
            Matrix (Fin a') (Fin a') K') * T =
          T * ((ψ (ρ (⟨q, hle q.2⟩ * ⟨r, hle r.2⟩)) : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')
        rw [map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.mul_assoc, hr,
          ← Matrix.mul_assoc, hq, Matrix.mul_assoc]
      inv_mem' := fun {q} hq => by
        show ((ρ' (⟨q, hle' q.2⟩)⁻¹ : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T =
          T * ((ψ (ρ (⟨q, hle q.2⟩)⁻¹) : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')
        have hq' : ((ρ' ⟨q, hle' q.2⟩ : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T =
            T * ((ψ (ρ ⟨q, hle q.2⟩) : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') := hq
        rw [map_inv, map_inv, map_inv]
        set A := ρ' ⟨q, hle' q.2⟩
        set B := ψ (ρ ⟨q, hle q.2⟩)
        calc ((A⁻¹ : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T
            = ((A⁻¹ : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T *
              ((B : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') *
              ((B⁻¹ : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') := by
                rw [Matrix.mul_assoc _ (B : Matrix (Fin a) (Fin a) K'), ← Units.val_mul,
                  mul_inv_cancel, Units.val_one, Matrix.mul_one]
          _ = T * ((B⁻¹ : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') := by
                rw [Matrix.mul_assoc _ T, ← hq', ← Matrix.mul_assoc, ← Units.val_mul,
                  inv_mul_cancel, Units.val_one, Matrix.one_mul] }
  have hopc : ∀ q (hq : q ∈ factorQ H f), q ∈ opc H → (⟨q, hq⟩ : factorQ H f) ∈ IS := by
    intro q hq hqo
    have hst := ((hfac.support f hf).2.2 s hs).1
    have hst' := ((hfac.support f hf).2.2 s' hs').1
    show ((ρ' ⟨q, hle' hq⟩ : GL (Fin a') K') : Matrix (Fin a') (Fin a') K') * T =
      T * ((ψ (ρ ⟨q, hle hq⟩) : GL (Fin a) K') : Matrix (Fin a) (Fin a) K')
    rw [hker' _ (flag_opc_le_blockKer H o hS s' hst' hqo),
      hker _ (flag_opc_le_blockKer H o hS s hst hqo)]
    simp
  have hmat : matGroup p d f.2.1 ≤ IS.map (factorQ H f).subtype := by
    rw [matGroup, Subgroup.closure_le]
    rintro q ⟨M, hM, hqM⟩
    have hq : q ∈ factorQ H f :=
      (show matGroup p d f.2.1 ≤ factorQ H f from le_sup_left)
        (Subgroup.subset_closure ⟨M, hM, hqM⟩)
    exact ⟨⟨q, hq⟩, hgen M hM q (hle hq) (hle' hq) hqM, rfl⟩
  have hopc' : opc H ≤ IS.map (factorQ H f).subtype := fun q hqo =>
    ⟨⟨q, (show opc H ≤ factorQ H f from le_sup_right) hqo⟩, hopc q _ hqo, rfl⟩
  have htop : factorQ H f ≤ IS.map (factorQ H f).subtype := sup_le hmat hopc'
  intro q hq hq' hqf
  obtain ⟨r, hr, hrq⟩ := htop hqf
  have : r = ⟨q, hqf⟩ := Subtype.ext hrq
  subst this
  exact hr

end Intertwine

/-! ### The link -/

/-- **The diagonal link of two blocks of a factor exists** (`thm:large-component`): a field
isomorphism `σ : K_s ≅ K_{s'}`, the natural/dual alternative and a bijective intertwiner `T`,
unique up to scalars. -/
theorem link_exists [Fact p.Prime] (hS : FlagOut.Spec p d o H) {c₀ : ℕ} {loc : List LocalOut}
    {fac : List FactorOut} (hfac : FactorSpec H o c₀ loc fac) {f : FactorOut} (hf : f ∈ fac)
    {s s' : ℕ} (hs : s ∈ f.1) (hs' : s' ∈ f.1)
    {K K' : Type} [Field K] [Fintype K] [Field K'] [Fintype K'] {a a' : ℕ}
    (ρ : localS H o loc s →* GL (Fin a) K) (ρ' : localS H o loc s' →* GL (Fin a') K')
    (hρ : IsClassicalMatrixGroup 64 32 ρ.range) (hρ' : IsClassicalMatrixGroup 64 32 ρ'.range)
    (hker : ∀ q, ρ q = 1 ↔
      (q : GLin (ZMod p) (Vec p d)) ∈ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))
    (hker' : ∀ q, ρ' q = 1 ↔
      (q : GLin (ZMod p) (Vec p d)) ∈ blockKer H (FlagOut.L p d o s') (FlagOut.U p d o s')) :
    ∃ (σ : K ≃+* K') (dual : Bool) (T : Matrix (Fin a') (Fin a) K'),
      Function.Bijective (fun y => T *ᵥ y) ∧
      Intertwines H o ρ ρ' f (twistHom (σ : K →+* K') dual) T ∧
      ∀ T₁, Intertwines H o ρ ρ' f (twistHom (σ : K →+* K') dual) T₁ → ∃ c : K', T₁ = c • T := by
  have hst := ((hfac.support f hf).2.2 s hs).1
  have hst' := ((hfac.support f hf).2.2 s' hs').1
  have hle : factorQ H f ≤ localS H o loc s := (hfac.image f hf s hs) ▸ le_sup_left
  have hle' : factorQ H f ≤ localS H o loc s' := (hfac.image f hf s' hs') ▸ le_sup_left
  have hkle : blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) ≤ localS H o loc s :=
    (hfac.image f hf s hs) ▸ le_sup_right
  have hkle' : blockKer H (FlagOut.L p d o s') (FlagOut.U p d o s') ≤ localS H o loc s' :=
    (hfac.image f hf s' hs') ▸ le_sup_right
  set π₁ : factorQ H f →* GL (Fin a) K := ρ.comp (Subgroup.inclusion hle) with hπ₁
  set π₂ : factorQ H f →* GL (Fin a') K' := ρ'.comp (Subgroup.inclusion hle') with hπ₂
  -- the ranges
  have hrange : ∀ {b : ℕ} {L : Type} [CommRing L] {t : ℕ}
      (ρ₀ : localS H o loc t →* GL (Fin b) L) (hle₀ : factorQ H f ≤ localS H o loc t)
      (hkle₀ : blockKer H (FlagOut.L p d o t) (FlagOut.U p d o t) ≤ localS H o loc t),
      factorQ H f ⊔ blockKer H (FlagOut.L p d o t) (FlagOut.U p d o t) = localS H o loc t →
      (∀ q : localS H o loc t, (q : GLin (ZMod p) (Vec p d)) ∈
        blockKer H (FlagOut.L p d o t) (FlagOut.U p d o t) → ρ₀ q = 1) →
      (ρ₀.comp (Subgroup.inclusion hle₀)).range = ρ₀.range := by
    intro b L _ t ρ₀ hle₀ hkle₀ himg hker₀
    apply le_antisymm
    · rintro _ ⟨q, rfl⟩; exact ⟨_, rfl⟩
    · have e : (factorQ H f ⊔ blockKer H (FlagOut.L p d o t) (FlagOut.U p d o t)).subgroupOf
          (localS H o loc t) = ⊤ := by
        rw [himg]; exact Subgroup.subgroupOf_self _
      have htop : (⊤ : Subgroup (localS H o loc t)) ≤
          (ρ₀.comp (Subgroup.inclusion hle₀)).range.comap ρ₀ := by
        rw [← e, Subgroup.subgroupOf_sup hle₀ hkle₀]
        refine sup_le (fun q hq => ?_) (fun q hq => ?_)
        · rw [Subgroup.mem_subgroupOf] at hq
          exact ⟨⟨q, hq⟩, rfl⟩
        · rw [Subgroup.mem_subgroupOf] at hq
          rw [Subgroup.mem_comap, hker₀ q hq]
          exact Subgroup.one_mem _
      rintro _ ⟨q, rfl⟩
      exact htop (Subgroup.mem_top q)
  have hr₁ : π₁.range = ρ.range :=
    hrange ρ hle hkle (hfac.image f hf s hs) fun q hq => (hker q).2 hq
  have hr₂ : π₂.range = ρ'.range :=
    hrange ρ' hle' hkle' (hfac.image f hf s' hs') fun q hq => (hker' q).2 hq
  -- central elements
  have hcent : ∀ {b : ℕ} {L : Type} [CommRing L] {t : ℕ}
      (ρ₀ : localS H o loc t →* GL (Fin b) L) (hle₀ : factorQ H f ≤ localS H o loc t),
      (∀ q, ρ₀ q = 1 ↔ (q : GLin (ZMod p) (Vec p d)) ∈
        blockKer H (FlagOut.L p d o t) (FlagOut.U p d o t)) →
      (ρ₀.comp (Subgroup.inclusion hle₀)).range = ρ₀.range →
      ∀ g : factorQ H f,
        (∀ h, (ρ₀.comp (Subgroup.inclusion hle₀)) g * (ρ₀.comp (Subgroup.inclusion hle₀)) h =
          (ρ₀.comp (Subgroup.inclusion hle₀)) h * (ρ₀.comp (Subgroup.inclusion hle₀)) g) ↔
        CentralMod (localS H o loc t) (blockKer H (FlagOut.L p d o t) (FlagOut.U p d o t))
          (g : GLin (ZMod p) (Vec p d)) := by
    intro b L _ t ρ₀ hle₀ hker₀ hr₀ g
    constructor
    · intro hc l hl
      obtain ⟨h, hh⟩ : ρ₀ ⟨l, hl⟩ ∈ (ρ₀.comp (Subgroup.inclusion hle₀)).range := by
        rw [hr₀]; exact ⟨_, rfl⟩
      have hmem : (g : GLin (ZMod p) (Vec p d)) * l * (g : GLin (ZMod p) (Vec p d))⁻¹ * l⁻¹ ∈
          localS H o loc t :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hle₀ g.2) hl)
          (Subgroup.inv_mem _ (hle₀ g.2))) (Subgroup.inv_mem _ hl)
      have := (hker₀ ⟨_, hmem⟩).1
      apply this
      have e : (⟨_, hmem⟩ : localS H o loc t) = Subgroup.inclusion hle₀ g * ⟨l, hl⟩ *
          (Subgroup.inclusion hle₀ g)⁻¹ * (⟨l, hl⟩)⁻¹ := rfl
      have hh' : ρ₀ ⟨l, hl⟩ = ρ₀ (Subgroup.inclusion hle₀ h) := hh.symm
      rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, hh']
      have hcg := hc h
      simp only [MonoidHom.comp_apply] at hcg
      rw [hcg]
      group
    · intro hc h
      have hmem := hc (h : GLin (ZMod p) (Vec p d)) (hle₀ h.2)
      have hmem' : (g : GLin (ZMod p) (Vec p d)) * h * (g : GLin (ZMod p) (Vec p d))⁻¹ *
          (h : GLin (ZMod p) (Vec p d))⁻¹ ∈ localS H o loc t :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hle₀ g.2) (hle₀ h.2))
          (Subgroup.inv_mem _ (hle₀ g.2))) (Subgroup.inv_mem _ (hle₀ h.2))
      have h1 := (hker₀ ⟨_, hmem'⟩).2 hmem
      have e : (⟨_, hmem'⟩ : localS H o loc t) = Subgroup.inclusion hle₀ g *
          Subgroup.inclusion hle₀ h * (Subgroup.inclusion hle₀ g)⁻¹ *
          (Subgroup.inclusion hle₀ h)⁻¹ := rfl
      rw [e, map_mul, map_mul, map_mul, map_inv, map_inv] at h1
      simp only [MonoidHom.comp_apply]
      exact commutatorElement_eq_one_iff_mul_comm.1 h1
  have hZ : ∀ g, (∀ h, π₁ g * π₁ h = π₁ h * π₁ g) ↔ (∀ h, π₂ g * π₂ h = π₂ h * π₂ g) :=
    fun g => (hcent ρ hle hker hr₁ g).trans
      ((hfac.diagonal f hf s hs s' hs' g g.2).trans (hcent ρ' hle' hker' hr₂ g).symm)
  -- perfectness modulo `O_p(H)`
  obtain ⟨hopc, hN, hqs⟩ := hfac.quasisimple f hf
  have hperf : commutator (factorQ H f) ⊔ (opc H).subgroupOf (factorQ H f) = ⊤ := by
    have h1 := hqs.1
    have h2 : (commutator (factorQ H f)).map (QuotientGroup.mk' ((opc H).subgroupOf
        (factorQ H f))) = ⊤ := by
      rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _
        (QuotientGroup.mk'_surjective _), ← commutator_def, h1]
    have h3 := congrArg (Subgroup.comap (QuotientGroup.mk' ((opc H).subgroupOf
      (factorQ H f)))) h2
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at h3
  have hN₁ : ∀ g ∈ (opc H).subgroupOf (factorQ H f), π₁ g = 1 := fun g hg =>
    (hker _).2 (flag_opc_le_blockKer H o hS s hst (Subgroup.mem_subgroupOf.1 hg))
  have hN₂ : ∀ g ∈ (opc H).subgroupOf (factorQ H f), π₂ g = 1 := fun g hg =>
    (hker' _).2 (flag_opc_le_blockKer H o hS s' hst' (Subgroup.mem_subgroupOf.1 hg))
  obtain ⟨σ, dual, T, hT, hint⟩ := link_core π₁ π₂ (hr₁ ▸ hρ) (hr₂ ▸ hρ') hZ _ hperf hN₁ hN₂
  have hint' : Intertwines H o ρ ρ' f (twistHom (σ : K →+* K') dual) T :=
    fun q hq hq' hqf => hint ⟨q, hqf⟩
  refine ⟨σ, dual, T, hT, hint', fun T₁ hT₁ => ?_⟩
  exact link_unique π₂ (hr₂ ▸ hρ') (fun g => ((twistHom (σ : K →+* K') dual (π₁ g) :
    GL (Fin a) K') : Matrix (Fin a) (Fin a) K')) hT hint (fun g => hT₁ g (hle g.2) (hle' g.2) g.2)

/-- **`LinkSpec` from an intertwiner** (`thm:large-component`): a root `θ'` of the defining
polynomial of `K_s` in `K_{s'}` giving a bijective field homomorphism `σ`, and a bijective
intertwiner of the natural representations of `Q_I`, twisted by `σ` and the alternative, give a
diagonal link. -/
theorem linkSpec_of {loc : List LocalOut} {coords : List CoordOut} {f : FactorOut} {s s' : ℕ}
    (hs : s ∈ f.1) (hs' : s' ∈ f.1) {sg sg' : List FMat} {w w' : List (List FVec)}
    (hl : loc.getD s none = some (sg, w)) (hl' : loc.getD s' none = some (sg', w'))
    {poly poly' : List ℕ} {a a' : ℕ} {ξ ξ' : FMat} {nat nat' : List FMat}
    (hc : coords.getD s none = some (poly, a, ξ, nat))
    (hc' : coords.getD s' none = some (poly', a', ξ', nat'))
    {ρ : localS H o loc s →* GL (Fin a) (coordField p poly).K}
    {ρ' : localS H o loc s' →* GL (Fin a') (coordField p poly').K}
    (hρ : IsNatRep H o loc s w poly a ξ ρ) (hρ' : IsNatRep H o loc s' w' poly' a' ξ' ρ')
    {θ' : FElt} {dual : Bool} {Tm : FMat}
    (hroot : (coordField p poly).toPoly.eval₂ (algebraMap (ZMod p) (coordField p poly').K)
      ((coordField p poly').dec θ') = 0)
    (hσ : Function.Bijective (AdjoinRoot.lift (algebraMap (ZMod p) (coordField p poly').K)
      ((coordField p poly').dec θ') hroot))
    (hT : Function.Bijective (fun y => decMat (coordField p poly').dec a' a Tm *ᵥ y))
    (hint : Intertwines H o ρ ρ' f (twistHom (AdjoinRoot.lift (algebraMap (ZMod p)
      (coordField p poly').K) ((coordField p poly').dec θ') hroot) dual)
      (decMat (coordField p poly').dec a' a Tm)) :
    LinkSpec H o loc coords f (s, s', θ', dual, Tm) := by
  refine ⟨hs, hs', sg, w, poly, a, ξ, nat, sg', w', poly', a', ξ', nat', hl, hl', hc, hc', hroot,
    hσ, hT, fun x hx x' hx' q hq hq' hqf g g' hg hg' => ?_⟩
  rw [hρ.eq hx ⟨q, hq⟩ hg, hρ'.eq hx' ⟨q, hq'⟩ hg', hint q hq hq' hqf, twistHom_val]

end GroupIso.MatrixGroup.LCLink
