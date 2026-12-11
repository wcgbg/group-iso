import GroupIso.Classical.F2ClMod.NatFp

/-!
# The universal joint sum (wave F2, `ClMod`)

A helper for the polynomial-size cogenerator of `family:binary-images`:
the enveloping algebra of any joint sum `B = ⊕_j Hom_{L_j}(X_j, Y_j)` of basic modules is a
quotient of the enveloping algebra of one fixed joint sum `uniHS`, of `F_p`-dimension
`(2d + 1)²`, `d = Σ_i [K_i : F_p] n_i` ("identifying isomorphic occurrences", `family:binary-images`).

* Over `F_p` every basic module is a sum of copies of the trivial module `F_p`, or is isomorphic
  to the natural module `V_i` or its dual `V_i^*` of a factor (Frobenius twists are identified by
  the coordinatewise Frobenius, restriction of scalars forgets the field): `basic_equiv`.
* `uniHS`: the joint sum `⊕_{x, y} Hom_{F_p}(U_x, U_y)` over `U_x ∈ {F_p, V_i, V_i^*}`;
  `card_uniHS`: it has `p^{(2d+1)²}` elements.
* `rel_uniHS`: every relation `Σ_g c_g g = 0` holding on `uniHS` holds on every joint sum `B`
  (each `Hom_L(X, Y)` embeds in a sum of copies of some `Hom_{F_p}(U_x, U_y)`, block by block).

Proved, without axioms beyond Lean's core.
-/

namespace GroupIso.F2ClMod

open GroupIso.Classical Matrix

variable {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)

/-! ### Frobenius twists -/

section Twist

variable {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

omit [Fintype K] in
/-- A Frobenius twist is the entrywise Frobenius of the untwisted matrix. -/
theorem twistDualHom_eq_map (r : ℕ) (δ : Bool) (h : GL (Fin n) K) :
    ((twistDualHom p n r δ h : GL _ _) : Matrix (Fin n) (Fin n) K) =
      ((twistDualHom p n 0 δ h : GL _ _) : Matrix (Fin n) (Fin n) K).map
        (iterateFrobenius K p r) := by
  have hm : ∀ (r' : ℕ) (g : GL (Fin n) K), ((twistHom p n r' g : GL _ _) : Matrix _ _ K) =
      (g : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K p r') := fun _ _ => rfl
  have h0 : ∀ g : GL (Fin n) K, twistHom p n 0 g = g := by
    intro g
    ext i j
    rw [hm]
    simp
  cases δ
  · simp only [twistDualHom, Bool.false_eq_true, ite_false, h0]
    exact hm r h
  · simp only [twistDualHom, ite_true, MonoidHom.comp_apply, h0]
    have hd : ∀ x : GL (Fin n) K, ((dualHom n x : GL _ _) : Matrix (Fin n) (Fin n) K) =
        ((x⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := fun _ => rfl
    rw [hd, hd, ← map_inv, hm, Matrix.transpose_map]

/-- The Frobenius `x ↦ x^{p^r}` of a finite field, as a ring automorphism. -/
noncomputable def frobEquiv (r : ℕ) : K ≃+* K :=
  RingEquiv.ofBijective (iterateFrobenius K p r)
    (Finite.injective_iff_bijective.1 (iterateFrobenius K p r).injective)

end Twist

/-! ### The basic modules over `F_p` -/

/-- The index set `{F_p} ∪ {V_i} ∪ {V_i^*}` of the modules `U_x`. -/
abbrev UT (t : ℕ) : Type := Option (Fin t × Bool)

/-- `dim_{F_p} U_x`. -/
noncomputable def dimT : UT t → ℕ
  | none => 1
  | some x => natDim Fs x.1

/-- The action on `U_x`. -/
noncomputable def repT : (x : UT t) → ClProd Fs →* GL (Fin (dimT Fs x)) (ZMod p)
  | none => 1
  | some x => natRep Fs x.1 x.2

theorem isBasicRep_repT : ∀ x : UT t, IsBasicRep Fs (repT Fs x)
  | none => Or.inl fun _ => rfl
  | some x => isBasicRep_natRep Fs x.1 x.2

/-- **Basic modules over `F_p`.** Every basic module `ρ` on `L^a` is, as an `F_p[D]`-module, a sum
of `m` copies of one `U_x` (`m = 1` unless `ρ` is trivial). -/
theorem basic_equiv {L : Type} [Field L] [Fintype L] [CharP L p] {a : ℕ}
    (ρ : ClProd Fs →* GL (Fin a) L) (hρ : IsBasicRep Fs ρ) :
    ∃ (x : UT t) (m : ℕ) (ψ : (Fin a → L) ≃+ (Fin m → Fin (dimT Fs x) → ZMod p)),
      ∀ g c, ψ ((ρ g : Matrix (Fin a) (Fin a) L) *ᵥ c) =
        fun l => ((repT Fs x g : GL _ _) : Matrix _ _ (ZMod p)) *ᵥ ψ c l := by
  rcases hρ with htriv | ⟨i, e, r, δ, b, hb⟩
  · -- trivial: a sum of copies of `F_p`
    have hp : ∀ c : Fin a → L, p • c = 0 := by
      intro c; funext k; simp [nsmul_eq_mul, CharP.cast_eq_zero]
    let _ : Module (ZMod p) (Fin a → L) := zmodModuleOf hp
    have : Module.Finite (ZMod p) (Fin a → L) := Module.Finite.of_finite
    set m := Module.finrank (ZMod p) (Fin a → L)
    have hr : Module.finrank (ZMod p) (Fin a → L) =
        Module.finrank (ZMod p) (Fin m → Fin (dimT Fs none) → ZMod p) := by
      have hr2 : ∀ k, Module.finrank (ZMod p) (Fin m → Fin k → ZMod p) = m * k := by
        intro k; rw [Module.finrank_pi_fintype]; simp
      rw [hr2]; simp [dimT, m]
    refine ⟨none, m, (LinearEquiv.ofFinrankEq _ _ hr).toAddEquiv, fun g c => ?_⟩
    rw [htriv g]
    funext l
    simp [repT]
  · -- `V_i^{[r]}` or its dual: forget `L`, undo the twist, take `F_p`-coordinates
    let _ : Module L (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
    let φ := frobEquiv (p := p) (K := (Fs i).K) r
    let ψ₀ : (Fin a → L) ≃+ (Fin (natDim Fs i) → ZMod p) :=
      (b.equivFun.symm.toAddEquiv.trans
        (AddEquiv.piCongrRight fun _ => φ.symm.toAddEquiv)).trans (natCoord Fs i)
    have hψ₀ : ∀ c, ψ₀ c = natCoord Fs i (fun k => φ.symm (b.equivFun.symm c k)) := fun _ => rfl
    let ψ : (Fin a → L) ≃+ (Fin 1 → Fin (dimT Fs (some (i, δ))) → ZMod p) :=
      { toFun := fun c _ => ψ₀ c
        invFun := fun w => ψ₀.symm (w 0)
        left_inv := fun c => by simp
        right_inv := fun w => by
          funext l; rw [Fin.fin_one_eq_zero l]; exact ψ₀.apply_symm_apply _
        map_add' := fun c c' => by funext l; exact map_add ψ₀ c c' }
    refine ⟨some (i, δ), 1, ψ, fun g c => ?_⟩
    funext l
    change ψ₀ _ = ((natRep Fs i δ g : GL _ _) : Matrix _ _ (ZMod p)) *ᵥ ψ₀ c
    rw [natRep_mulVec, hψ₀, hψ₀, AddEquiv.symm_apply_apply]
    congr 1
    -- `φ⁻¹ (M^{[r]} v) = M (φ⁻¹ v)`
    have hv : b.equivFun.symm ((ρ g : Matrix (Fin a) (Fin a) L) *ᵥ c) =
        ((twistDualHom p (Fs i).n r δ (ClProd.nat Fs i g) : GL _ _) : Matrix _ _ (Fs i).K) *ᵥ
          b.equivFun.symm c := by
      simp only [Module.Basis.equivFun_symm_apply]
      exact hb g c
    rw [hv, twistDualHom_eq_map]
    set w : Fin (Fs i).n → (Fs i).K := fun k => φ.symm (b.equivFun.symm c k)
    have hw : b.equivFun.symm c = fun k => iterateFrobenius (Fs i).K p r (w k) := by
      funext k
      change _ = φ (φ.symm _)
      rw [RingEquiv.apply_symm_apply]
    rw [hw]
    funext k
    have := RingHom.map_mulVec (iterateFrobenius (Fs i).K p r) (natM Fs i δ g) w k
    rw [show (fun k => iterateFrobenius (Fs i).K p r (w k)) = iterateFrobenius (Fs i).K p r ∘ w
      from rfl, ← this]
    change φ.symm (φ _) = _
    rw [RingEquiv.symm_apply_apply]

/-! ### The universal joint sum -/

/-- The enumeration of the pairs `(x, y)`. -/
noncomputable abbrev uniEqv : UT t × UT t ≃ Fin (Fintype.card (UT t × UT t)) :=
  Fintype.equivFin _

/-- **The universal joint sum** `⊕_{x, y} Hom_{F_p}(U_x, U_y)`, over `U_x ∈ {F_p, V_i, V_i^*}`. -/
noncomputable def uniHS : HomSum Fs where
  s := Fintype.card (UT t × UT t)
  L := fun _ => ZMod p
  a := fun j => dimT Fs (uniEqv.symm j).2
  b := fun j => dimT Fs (uniEqv.symm j).1
  ρX := fun j => repT Fs (uniEqv.symm j).1
  ρY := fun j => repT Fs (uniEqv.symm j).2
  basicX := fun _ => isBasicRep_repT Fs _
  basicY := fun _ => isBasicRep_repT Fs _

omit [Fact p.Prime] in
theorem sum_dimT : ∑ x : UT t, dimT Fs x = 2 * ClProd.d Fs + 1 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [dimT, Fintype.sum_bool, ClProd.d]
  rw [add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The size of the universal joint sum**: `p^{(2d+1)²}` elements. -/
theorem card_uniHS : Nat.card (uniHS Fs).B = p ^ (2 * ClProd.d Fs + 1) ^ 2 := by
  have h : ∀ j, Nat.card (Matrix (Fin ((uniHS Fs).a j)) (Fin ((uniHS Fs).b j)) ((uniHS Fs).L j)) =
      p ^ (dimT Fs (uniEqv.symm j).2 * dimT Fs (uniEqv.symm j).1) := by
    intro j
    change Nat.card (Fin _ → Fin _ → ZMod p) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_zmod, ← pow_mul,
      mul_comm]
    rfl
  rw [HomSum.B, Nat.card_pi, Finset.prod_congr rfl fun j _ => h j, Finset.prod_pow_eq_pow_sum,
    ← sum_dimT, sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  congr 1
  exact Fintype.sum_equiv uniEqv.symm _ _ fun j => mul_comm _ _

/-! ### Relations of the universal joint sum hold on every joint sum -/

section Rel

variable {D : Type*} [Group D]

theorem mat_ext_mulVec {R : Type*} [CommRing R] {m n : ℕ} {M N : Matrix (Fin m) (Fin n) R}
    (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext h)

theorem dualHom_transpose {R : Type*} [Field R] {n : ℕ} (x : GL (Fin n) R) :
    ((dualHom n x : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ =
      ((x⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) :=
  Matrix.transpose_transpose _

/-- **Relations pass to a summand built from copies of `U_x`, `U_y`.** If `X ≅ U_x^{m_X}` and
`Y ≅ U_y^{m_Y}` (additively and equivariantly) and a relation `Σ_g c_g g` vanishes on
`Hom(U_x, U_y)`, it vanishes on `Hom_L(X, Y)`: the blocks of `ψ_Y A ψ_X⁻¹` are maps `U_x → U_y`. -/
theorem rel_transfer {L : Type} [Field L] {a b dx dy mX mY : ℕ}
    (ρY : D →* GL (Fin a) L) (ρX : D →* GL (Fin b) L)
    (ry : D →* GL (Fin dy) (ZMod p)) (rx : D →* GL (Fin dx) (ZMod p))
    (ψY : (Fin a → L) ≃+ (Fin mY → Fin dy → ZMod p))
    (ψX : (Fin b → L) ≃+ (Fin mX → Fin dx → ZMod p))
    (hY : ∀ g c, ψY ((ρY g : Matrix (Fin a) (Fin a) L) *ᵥ c) = fun l => (ry g : Matrix (Fin dy) (Fin dy) (ZMod p)) *ᵥ ψY c l)
    (hX : ∀ g c, ψX ((ρX g : Matrix (Fin b) (Fin b) L) *ᵥ c) = fun l => (rx g : Matrix (Fin dx) (Fin dx) (ZMod p)) *ᵥ ψX c l)
    (c : D →₀ ℤ)
    (hrel : ∀ M : Matrix (Fin dy) (Fin dx) (ZMod p),
      (c.sum fun g k => k • ((ry g : Matrix (Fin dy) (Fin dy) (ZMod p)) * M *
        ((dualHom dx (rx g) : GL (Fin dx) (ZMod p)) : Matrix (Fin dx) (Fin dx) (ZMod p))ᵀ)) = 0)
    (A : Matrix (Fin a) (Fin b) L) :
    (c.sum fun g k => k • ((ρY g : Matrix (Fin a) (Fin a) L) * A *
      ((dualHom b (ρX g) : GL (Fin b) L) : Matrix (Fin b) (Fin b) L)ᵀ)) = 0 := by
  classical
  -- the block of `A` at `(l, l')`, as an `F_p`-matrix
  let blk : Matrix (Fin a) (Fin b) L → Fin mY → Fin mX → Matrix (Fin dy) (Fin dx) (ZMod p) :=
    fun A l l' => LinearMap.toMatrix' (AddMonoidHom.toZModLinearMap p
      { toFun := fun v => ψY (A *ᵥ ψX.symm (Pi.single l' v)) l
        map_zero' := by simp
        map_add' := fun v w => by
          rw [Pi.single_add, map_add, Matrix.mulVec_add, map_add]; rfl })
  have hblk : ∀ A l l' v, blk A l l' *ᵥ v = ψY (A *ᵥ ψX.symm (Pi.single l' v)) l := by
    intro A l l' v
    exact LinearMap.toMatrix'_mulVec _ v
  -- inverses act blockwise
  have hXinv : ∀ g s, (((ρX g)⁻¹ : GL (Fin b) L) : Matrix (Fin b) (Fin b) L) *ᵥ ψX.symm s =
      ψX.symm fun l => (((rx g)⁻¹ : GL (Fin dx) (ZMod p)) : Matrix (Fin dx) (Fin dx) (ZMod p)) *ᵥ s l := by
    intro g s
    apply ψX.injective
    rw [AddEquiv.apply_symm_apply, ← map_inv, ← map_inv, hX, AddEquiv.apply_symm_apply]
  have hsingle : ∀ (N : Matrix (Fin dx) (Fin dx) (ZMod p)) (l' : Fin mX) v,
      (fun l => N *ᵥ (Pi.single l' v : Fin mX → Fin dx → ZMod p) l) = Pi.single l' (N *ᵥ v) := by
    intro N l' v
    funext l
    by_cases h : l = l'
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  -- the relation applied to the vector `ψ_X⁻¹(e_{l'} v)`, read in the block `l`
  have key : ∀ l l' v, ψY ((c.sum fun g k => k • ((ρY g : Matrix (Fin a) (Fin a) L) * A *
      ((dualHom b (ρX g) : GL (Fin b) L) : Matrix (Fin b) (Fin b) L)ᵀ)) *ᵥ ψX.symm (Pi.single l' v)) l = 0 := by
    intro l l' v
    let FA : Matrix (Fin a) (Fin b) L →+ (Fin dy → ZMod p) :=
      { toFun := fun A' => ψY (A' *ᵥ ψX.symm (Pi.single l' v)) l
        map_zero' := by simp
        map_add' := fun A₁ A₂ => by rw [Matrix.add_mulVec, map_add]; rfl }
    let FM : Matrix (Fin dy) (Fin dx) (ZMod p) →+ (Fin dy → ZMod p) :=
      { toFun := fun M => M *ᵥ v
        map_zero' := by simp
        map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁ M₂ v }
    have hstep : ∀ g, FA ((ρY g : Matrix (Fin a) (Fin a) L) * A * ((dualHom b (ρX g) : GL _ _) :
        Matrix _ _ L)ᵀ) = FM ((ry g : Matrix (Fin dy) (Fin dy) (ZMod p)) * blk A l l' *
        ((dualHom dx (rx g) : GL (Fin dx) (ZMod p)) : Matrix (Fin dx) (Fin dx) (ZMod p))ᵀ) := by
      intro g
      change ψY (((ρY g : Matrix (Fin a) (Fin a) L) * A * ((dualHom b (ρX g) : GL (Fin b) L) : Matrix (Fin b) (Fin b) L)ᵀ) *ᵥ
        ψX.symm (Pi.single l' v)) l = ((ry g : Matrix (Fin dy) (Fin dy) (ZMod p)) * blk A l l' *
          ((dualHom dx (rx g) : GL (Fin dx) (ZMod p)) : Matrix (Fin dx) (Fin dx) (ZMod p))ᵀ) *ᵥ v
      rw [dualHom_transpose, dualHom_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hXinv, hY, hsingle, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hblk]
    have h1 : FA (c.sum fun g k => k • ((ρY g : Matrix (Fin a) (Fin a) L) * A *
        ((dualHom b (ρX g) : GL (Fin b) L) : Matrix (Fin b) (Fin b) L)ᵀ)) =
        FM (c.sum fun g k => k • ((ry g : Matrix (Fin dy) (Fin dy) (ZMod p)) * blk A l l' *
          ((dualHom dx (rx g) : GL (Fin dx) (ZMod p)) : Matrix (Fin dx) (Fin dx) (ZMod p))ᵀ)) := by
      rw [map_finsuppSum, map_finsuppSum]
      refine Finsupp.sum_congr fun g _ => ?_
      rw [map_zsmul, map_zsmul, hstep]
    change FA _ = 0
    rw [h1, hrel]
    exact map_zero FM
  refine mat_ext_mulVec fun u => ?_
  rw [Matrix.zero_mulVec]
  apply ψY.injective
  rw [map_zero]
  have hu : u = ∑ l', ψX.symm (Pi.single l' (ψX u l')) := by
    rw [← map_sum, Finset.univ_sum_single, AddEquiv.symm_apply_apply]
  rw [hu, Matrix.mulVec_sum, map_sum]
  funext l
  rw [Finset.sum_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun l' _ => key l l' _

end Rel

/-- **The relations of the universal joint sum hold on every joint sum** (`family:binary-images`,
"identifying isomorphic occurrences"): if `Σ_g c_g g` vanishes on `uniHS`, it vanishes on every
joint sum `B` of basic modules. So the enveloping algebra of `B` is a quotient of that of
`uniHS`. -/
theorem rel_uniHS (Hs : HomSum Fs) (c : ClProd Fs →₀ ℤ)
    (hc : (c.sum fun g k => k • (uniHS Fs).rep g) = 0) : (c.sum fun g k => k • Hs.rep g) = 0 := by
  classical
  -- the relation on every pair `(U_x, U_y)`
  have hpair : ∀ jj : Fin (Fintype.card (UT t × UT t)),
      ∀ M : Matrix (Fin (dimT Fs (uniEqv.symm jj).2)) (Fin (dimT Fs (uniEqv.symm jj).1)) (ZMod p),
      (c.sum fun g k => k • ((repT Fs (uniEqv.symm jj).2 g :
          Matrix (Fin (dimT Fs (uniEqv.symm jj).2)) (Fin (dimT Fs (uniEqv.symm jj).2)) (ZMod p)) * M *
        ((dualHom _ (repT Fs (uniEqv.symm jj).1 g) : GL (Fin (dimT Fs (uniEqv.symm jj).1)) (ZMod p)) :
          Matrix (Fin (dimT Fs (uniEqv.symm jj).1)) (Fin (dimT Fs (uniEqv.symm jj).1)) (ZMod p))ᵀ)) = 0 := by
    intro jj M
    have hB : ∀ B : (uniHS Fs).B, (c.sum fun g k => k • ((repT Fs (uniEqv.symm jj).2 g :
        Matrix (Fin (dimT Fs (uniEqv.symm jj).2)) (Fin (dimT Fs (uniEqv.symm jj).2)) (ZMod p)) *
          (show Matrix (Fin (dimT Fs (uniEqv.symm jj).2)) (Fin (dimT Fs (uniEqv.symm jj).1))
            (ZMod p) from B jj) * ((dualHom _ (repT Fs (uniEqv.symm jj).1 g) :
            GL (Fin (dimT Fs (uniEqv.symm jj).1)) (ZMod p)) :
              Matrix (Fin (dimT Fs (uniEqv.symm jj).1)) (Fin (dimT Fs (uniEqv.symm jj).1))
                (ZMod p))ᵀ)) = 0 := by
      intro B
      have := congrArg (fun F : Module.End ℤ (uniHS Fs).B => F B jj) hc
      refine Eq.trans ?_ this
      rw [Finsupp.sum, Finsupp.sum, LinearMap.sum_apply]
      erw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [LinearMap.smul_apply]
      rfl
    obtain ⟨B, hBM⟩ : ∃ B : (uniHS Fs).B, B jj = M :=
      ⟨fun j' => if h : j' = jj then h ▸ M else 0, by
        simp only
        exact dite_eq_left_of_eq_true (eq_true rfl)⟩
    have := hB B
    rw [hBM] at this
    exact this
  have hpair' : ∀ x y : UT t, ∀ M : Matrix (Fin (dimT Fs y)) (Fin (dimT Fs x)) (ZMod p),
      (c.sum fun g k => k • ((repT Fs y g : Matrix (Fin (dimT Fs y)) (Fin (dimT Fs y)) (ZMod p)) * M *
        ((dualHom _ (repT Fs x g) : GL (Fin (dimT Fs x)) (ZMod p)) :
          Matrix (Fin (dimT Fs x)) (Fin (dimT Fs x)) (ZMod p))ᵀ)) = 0 := by
    intro x y
    have := hpair (uniEqv (x, y))
    rwa [Equiv.symm_apply_apply] at this
  refine LinearMap.ext fun B => funext fun j => ?_
  rw [LinearMap.zero_apply, Pi.zero_apply]
  obtain ⟨x, mX, ψX, hX⟩ := basic_equiv Fs (Hs.ρX j) (Hs.basicX j)
  obtain ⟨y, mY, ψY, hY⟩ := basic_equiv Fs (Hs.ρY j) (Hs.basicY j)
  have := rel_transfer (Hs.ρY j) (Hs.ρX j) (repT Fs y) (repT Fs x) ψY ψX hY hX c
    (hpair' x y) (B j)
  rw [← this, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply]
  erw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [LinearMap.smul_apply]
  rfl

end GroupIso.F2ClMod
