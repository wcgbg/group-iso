import GroupIso.MatrixGroup.LC.SelGroup
import GroupIso.MatrixGroup.LC.SelNonalt

/-!
# `thm:large-component`, item 3: classical and alternating local components

The local facts used in the proof of item 3 of `thm:large-component`. All
proved, with no cited axiom.

* `mem_blockKer_of_coordRep`: the block group `S_s/Ker_s` acts faithfully on the constituent
  `X_s` (`W_s ≅ X_s^{⊕ m_s}` spans the block modulo `L_s`).
* `nonempty_mulEquiv_of_faithful`: a group acting faithfully on `X ≅ K^a` through exactly the
  matrices of `T ≤ GL(a, K)` is isomorphic to `T`.
* `cqNonalt_of_classical` (`matrix:local-structural-input-its-construction`, `thm:large-component`): if the local component of an
  unbounded block is classical, it is a classical group of natural dimension
  `a > c₀ - 5 ≥ 64` (`|S_s| > p^{(c₀-5) d_s}`, `|S_s| ≤ |K|^{a²}`, `[K : F_p]·a ≤ d_s`), so its
  simple central quotient is not alternating (`classical_nonalt_of_ge`).
* `isClassicalLocal_of_cqNonalt` (`thm:large-component`: "an alternating image would identify this
  large simple classical quotient with an alternating group"): the standard module of an
  unbounded block whose central quotient is not alternating is classical, because a fully
  deleted module makes `S_s ≅ Alt_m` and then `S_s/Z(S_s) ≅ Alt_m`.
-/

namespace GroupIso.MatrixGroup.LCSel

open Module GroupIso.MatrixGroup Matrix

/-! ### Faithful actions in natural coordinates -/

/-- Two invertible matrices with the same action on vectors are equal. -/
theorem glin_ext_mulVec {K : Type*} [CommRing K] {a : ℕ} {t t' : GL (Fin a) K}
    (h : ∀ y, (t : Matrix (Fin a) (Fin a) K) *ᵥ y = (t' : Matrix (Fin a) (Fin a) K) *ᵥ y) :
    t = t' :=
  Units.ext (Matrix.toLin'.injective (LinearMap.ext fun y => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h y]))

/-- **A faithful action through the matrices of `T`** is an isomorphism with `T`: if `ρ` is
injective and, in the coordinates `e : X ≅ K^a`, every `ρ g` is a matrix of `T` and every matrix
of `T` is some `ρ g`, then `Γ ≅ T`. -/
theorem nonempty_mulEquiv_of_faithful {p : ℕ} {Γ X K : Type*} [Group Γ] [AddCommGroup X]
    [Module (ZMod p) X] [Field K] [Module (ZMod p) K] {a : ℕ} (ρ : Γ →* (X →ₗ[ZMod p] X))
    (hρ : Function.Injective ρ) (e : X ≃ₗ[ZMod p] (Fin a → K)) (T : Subgroup (GL (Fin a) K))
    (h1 : ∀ g, ∃ t ∈ T, ∀ y, e (ρ g (e.symm y)) = (t : Matrix (Fin a) (Fin a) K) *ᵥ y)
    (h2 : ∀ t ∈ T, ∃ g, ∀ y, e (ρ g (e.symm y)) = (t : Matrix (Fin a) (Fin a) K) *ᵥ y) :
    Nonempty (Γ ≃* T) := by
  classical
  choose θ hθT hθ using h1
  have hmul : ∀ g h, θ (g * h) = θ g * θ h := by
    intro g h
    apply glin_ext_mulVec
    intro y
    rw [← hθ, Units.val_mul, ← Matrix.mulVec_mulVec, ← hθ, ← hθ, map_mul,
      mul_apply_eq_comp, LinearEquiv.symm_apply_apply]
  let θ' : Γ →* T :=
    { toFun := fun g => ⟨θ g, hθT g⟩
      map_one' := by
        apply Subtype.ext
        apply glin_ext_mulVec
        intro y
        rw [← hθ, map_one, one_apply_eq_self, LinearEquiv.apply_symm_apply]
        simp
      map_mul' := fun g h => Subtype.ext (hmul g h) }
  have hinj : Function.Injective θ' := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hg' : θ g = 1 := congrArg Subtype.val hg
    apply hρ
    rw [map_one]
    apply LinearMap.ext
    intro v
    have := hθ g (e v)
    rw [hg', LinearEquiv.symm_apply_apply, Units.val_one, Matrix.one_mulVec] at this
    rw [one_apply_eq_self]
    exact e.injective this
  have hsurj : Function.Surjective θ' := by
    rintro ⟨t, ht⟩
    obtain ⟨g, hg⟩ := h2 t ht
    refine ⟨g, Subtype.ext ?_⟩
    apply glin_ext_mulVec
    intro y
    show (θ g : Matrix (Fin a) (Fin a) K) *ᵥ y = _
    rw [← hθ, hg]
  exact ⟨MulEquiv.ofBijective θ' ⟨hinj, hsurj⟩⟩

section Blocks

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- **The block group acts faithfully on its constituent**: an element of a subgroup `A` of the
block stabiliser acting trivially on `X_s` (in the coordinates `w` of `W_s ≅ X_s^{⊕ m}`) acts
trivially on the block `W_s = U_s/L_s`, so it lies in the block kernel. -/
theorem mem_blockKer_of_coordRep (hS : FlagOut.Spec p d o H) {s : ℕ} (hs : s < FlagOut.t o)
    {A : Subgroup (GLin (ZMod p) (Vec p d))} (hA : A ≤ stabSub H (FlagOut.U p d o s))
    {ds : ℕ} {w : List (List FVec)}
    (hw : CoordsOK (FlagOut.L p d o s) (FlagOut.U p d o s) ds w)
    {x : A →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)}
    (hx : CoordRep (FlagOut.L p d o s) A w x) {q : A} (hq : x q = 1) :
    (q : GLin (ZMod p) (Vec p d)) ∈ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
  have hqS := hA q.2
  have hL := flag_L_map H o hS s hs _ hqS.1
  refine ⟨hqS.1, hqS.2, hL, ?_⟩
  -- the vectors moved into `L` by `q` form a subspace containing `L` and the coordinates
  let W : Submodule (ZMod p) (Vec p d) := (FlagOut.L p d o s).comap
    (((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) - LinearMap.id)
  have hLW : FlagOut.L p d o s ≤ W := by
    intro l hl
    show ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) l - l ∈ FlagOut.L p d o s
    have : ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) l ∈ FlagOut.L p d o s := by
      rw [← hL]; exact Submodule.mem_map_of_mem hl
    exact (FlagOut.L p d o s).sub_mem this hl
  have hspan : Submodule.span (ZMod p)
      {v | ∃ a < coordM w, ∃ k < coordN w, coordVec (p := p) w a k = v} ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, k, hk, rfl⟩
    have h1 := hx q a ha ⟨k, hk⟩
    rw [hq] at h1
    show ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (coordVec w a k) -
      coordVec w a k ∈ FlagOut.L p d o s
    convert h1 using 2
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      rw [Matrix.one_apply_ne hb, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hUW : FlagOut.U p d o s ≤ W := by
    rw [← hw.span]; exact sup_le hLW hspan
  intro u hu
  exact hUW hu

/-- The local component preimage of a block with `loc[s] = some (sg, w)`. -/
theorem localS_some {loc : List LocalOut} {s : ℕ} {sg : List FMat} {w : List (List FVec)}
    (hsw : loc.getD s none = some (sg, w)) :
    localS H o loc s = matGroup p d sg ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
  unfold localS; rw [hsw]

/-- **The classical local components are large classical groups, not alternating** (`matrix:local-structural-input-its-construction`, `thm:large-component`). For `c₀ ≥ 69`, if the constituent of the unbounded block `s` is a
natural classical module, then the local component is a classical group `T ≤ GL(a, K)` with
`a > c₀ - 5 ≥ 64`: `p^{c₀ d_s} < [P_s : 1] ≤ |S_s| p^{5 d_s}`, `|S_s| = |T| < |K|^{a²}` and
`[K : F_p]·a = dim X_s ≤ d_s`. Hence `S_s/Z(S_s)` is not alternating. -/
theorem cqNonalt_of_classical (hS : FlagOut.Spec p d o H) {c₀ : ℕ} (hc₀ : 69 ≤ c₀)
    {loc : List LocalOut} {s : ℕ} (hs : s < FlagOut.t o)
    (hloc : LocalSpec H o c₀ s (loc.getD s none)) (hcl : IsClassicalLocal H o loc s) :
    CQNonalt (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) := by
  classical
  obtain ⟨sg, w, hsw, x, hx, hN, ρ, hρ, hcn⟩ := hcl
  rw [hsw] at hloc
  obtain ⟨hunb, -, hSstab, -, hidx, -, hw, -⟩ := hloc
  have hA := localS_some (H := H) (o := o) hsw
  rw [← hA] at hSstab hidx
  set ds := FlagOut.dim p d o s with hds
  obtain ⟨Kf, fK, fiK, aK, a, e, T, hT, h1, h2⟩ := hcn
  -- the action on the constituent is faithful
  have hρinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro z hz
    induction z using QuotientGroup.induction_on with
    | H q =>
      rw [hρ] at hz
      have hxq : x q = 1 := Matrix.toLin'.injective (by rw [hz, Matrix.toLin'_one]; rfl)
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2
        (mem_blockKer_of_coordRep hS hs hSstab hw hx hxq))
  obtain ⟨eT⟩ := nonempty_mulEquiv_of_faithful ρ hρinj e T h1 h2
  -- the order estimate
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set f := finrank (ZMod p) Kf with hf
  have hKcard : Nat.card Kf = p ^ f := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hf1 : 1 ≤ f := Module.finrank_pos
  have hn : coordN w = a * f := by
    have := e.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at this
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  have hds1 : 1 ≤ ds := by
    have := Submodule.finrank_lt_finrank_of_lt (flag_U_le H o hS s hs).1
    simp only [hds, FlagOut.dim]
    omega
  have hnds : coordN w ≤ ds := by
    have := hw.card
    rcases Nat.eq_zero_or_pos (coordM w) with h0 | hpos
    · rw [h0, zero_mul] at this; omega
    · calc coordN w ≤ coordM w * coordN w := Nat.le_mul_of_pos_left _ hpos
        _ = ds := this
  have hcardA : (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).relIndex (localS H o loc s) ≤ p ^ (f * (a * a)) := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_congr eT.toEquiv]
    calc Nat.card T ≤ Nat.card (GL (Fin a) Kf) := Subgroup.card_le_card_group T
      _ ≤ Nat.card (Matrix (Fin a) (Fin a) Kf) :=
          Nat.card_le_card_of_injective _ Units.val_injective
      _ = p ^ (f * (a * a)) := by
          rw [Matrix, Nat.card_fun, Nat.card_fun, hKcard, Nat.card_eq_fintype_card,
            Fintype.card_fin, ← pow_mul, ← pow_mul]
  have hKA : blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) ≤ localS H o loc s := by
    rw [hA]; exact le_sup_right
  have hmul := Subgroup.relIndex_mul_relIndex (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))
    (localS H o loc s) (stabSub H (FlagOut.U p d o s)) hKA hSstab
  have hunb' : p ^ (c₀ * ds) < (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).relIndex (stabSub H (FlagOut.U p d o s)) :=
    lt_of_not_ge hunb
  have hlt : p ^ (c₀ * ds) < p ^ (f * (a * a) + 5 * ds) := by
    rw [pow_add]
    calc p ^ (c₀ * ds) < (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).relIndex (stabSub H (FlagOut.U p d o s)) := hunb'
      _ = (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).relIndex (localS H o loc s) * (localS H o loc s).relIndex (stabSub H (FlagOut.U p d o s)) := hmul.symm
      _ ≤ p ^ (f * (a * a)) * p ^ (5 * ds) := Nat.mul_le_mul hcardA hidx
  have hexp : c₀ * ds < f * (a * a) + 5 * ds := (Nat.pow_lt_pow_iff_right (by omega)).1 hlt
  have hfa : f * (a * a) ≤ ds * a := by
    calc f * (a * a) = (a * f) * a := by ring
      _ = coordN w * a := by rw [hn]
      _ ≤ ds * a := Nat.mul_le_mul_right _ hnds
  have ha : c₀ < a + 5 := by
    have : ds * c₀ < ds * (a + 5) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  have ha64 : 64 ≤ a := by omega
  exact cqNonalt_of_mulEquiv eT (classical_nonalt_of_ge (p := p) ha64 T hT)

/-- **The other blocks of a selected factor are classical** (`thm:large-component`). If the
central quotient of the local component of an unbounded block is not alternating, its standard
constituent is a natural classical module: a fully deleted module would make `S_s ≅ Alt_m`, and
then `S_s/Z(S_s) ≅ Alt_m` (`not_cqNonalt_of_alt`). -/
theorem isClassicalLocal_of_cqNonalt {c₀ : ℕ} {loc : List LocalOut} {s : ℕ}
    (hloc : LocalSpec H o c₀ s (loc.getD s none)) (hunb : ¬ IsBoundedBlock H o c₀ s)
    (hna : CQNonalt (localS H o loc s) (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s))) :
    IsClassicalLocal H o loc s := by
  cases hsw : loc.getD s none with
  | none => rw [hsw] at hloc; exact absurd hloc hunb
  | some sw =>
    obtain ⟨sg, w⟩ := sw
    rw [hsw] at hloc
    obtain ⟨-, -, -, -, -, hqs, -, hcon⟩ := hloc
    have hA := localS_some (H := H) (o := o) hsw
    rw [← hA] at hqs hcon
    obtain ⟨x, hx, hN, ρ, hρ, hstd⟩ := hcon
    rcases hstd with hcl | ⟨m, ι, -⟩
    · exact ⟨sg, w, hsw, x, hx, hN, ρ, hρ, hcl⟩
    · obtain ⟨-, hN', hq⟩ := hqs
      exact absurd hna (not_cqNonalt_of_alt hq ι)

end Blocks

end GroupIso.MatrixGroup.LCSel
