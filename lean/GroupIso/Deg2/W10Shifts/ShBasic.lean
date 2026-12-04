import GroupIso.Deg2.W10Shifts.ShScal
import GroupIso.Deg2.W6Cl.Bridge

/-!
# Basic modules of a stable classical product: irreducibility and fixed matrices

Consequences of `natural_scalar_span` for the basic modules of the target models
(`IsBasicRep`: natural, dual or twisted natural modules of a factor, restricted along a field
embedding `e : L → K_i` and written in an `L`-basis), used by the scalar-shift count in
characteristic two (`family:projected-equation-construction`):

* `basic_irr`: a natural-type basic module is irreducible over `L` (restriction of scalars does not
  create invariant subspaces, since the `F_p`-span of the group contains `K_i`);
* `basic_noFix`: it has no nonzero fixed vector;
* `fixed_isUnit`: a nonzero matrix `c` with `ρ₁(g) c ρ₂(g)ᵀ = c` for two natural-type basic modules
  is square and invertible; `fixed_zero_left`, `fixed_zero_right`: it vanishes if exactly one of the
  two modules is trivial;
* `comm_scalar`: an additive map of `K_i^{n_i}` commuting with the derived group is a scalar.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical

noncomputable section

variable {p t : ℕ} {Fs : Fin t → ClFactor p}

/-- The derived group of factor `i` inside the product, through `Pi.mulSingle`. -/
theorem nat_mulSingle (i : Fin t) (x : (Fs i).form.derived) :
    ClProd.nat Fs i (Pi.mulSingle i x : ClProd Fs) = x := by
  simp [ClProd.nat]

variable [Fact p.Prime]

section Basic

variable (hstab : ClProd.Stable Fs) {L : Type} [Field L] {a : ℕ}
include hstab

omit [Fact p.Prime] in
theorem two_le_n (i : Fin t) : 2 ≤ (Fs i).n := by
  have := (hstab i).2.1; omega

/-- **Natural-type basic modules are irreducible over `L`** (restriction of scalars). -/
theorem basic_irr (ρ : ClProd Fs →* GL (Fin a) L) (i : Fin t) (e : L →+* (Fs i).K) (r : ℕ)
    (dual : Bool)
    (hb : letI : Module L (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
      ∃ b : Module.Basis (Fin a) L (Fin (Fs i).n → (Fs i).K), ∀ (g : ClProd Fs) (c : Fin a → L),
        ∑ k, ((ρ g : Matrix (Fin a) (Fin a) L).mulVec c) k • b k =
          ((twistDualHom p (Fs i).n r dual (ClProd.nat Fs i g) : GL (Fin (Fs i).n) (Fs i).K) :
            Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K).mulVec (∑ k, c k • b k))
    (U : Submodule L (Fin a → L)) (hU : ∀ g, ∀ v ∈ U, (ρ g : Matrix (Fin a) (Fin a) L) *ᵥ v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  let _ : Module L (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
  obtain ⟨b, hb⟩ := hb
  set β : (Fin a → L) → (Fin (Fs i).n → (Fs i).K) := fun c => ∑ k, c k • b k with hβ
  have hβe : ∀ c, β c = b.equivFun.symm c := fun c => by simp [hβ, Module.Basis.equivFun_symm_apply]
  have hβinj : Function.Injective β := fun c c' h => by
    rw [hβe, hβe] at h; exact b.equivFun.symm.injective h
  have hβsurj : Function.Surjective β := fun w => ⟨b.equivFun w, by rw [hβe]; simp⟩
  have hβadd : ∀ c c', β (c + c') = β c + β c' := fun c c' => by
    simp only [hβ, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  -- the image of `U`
  let U' : AddSubgroup (Fin (Fs i).n → (Fs i).K) :=
    { carrier := β '' U
      add_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩
        exact ⟨u + u', U.add_mem hu hu', hβadd u u'⟩
      zero_mem' := ⟨0, U.zero_mem, by simp [hβ]⟩
      neg_mem' := by
        rintro _ ⟨u, hu, rfl⟩
        refine ⟨-u, U.neg_mem hu, ?_⟩
        have := hβadd u (-u)
        rw [add_neg_cancel, show β 0 = 0 by simp [hβ]] at this
        exact eq_neg_of_add_eq_zero_right this.symm }
  have hscal := scalSpan_twistDual (p := p) (Fs i).form (hstab i).1 (hstab i).2 r dual
  have hinv : ∀ M ∈ Set.range fun g : (Fs i).form.derived =>
      ((twistDualHom p (Fs i).n r dual (g : GL (Fin (Fs i).n) (Fs i).K) : GL _ _) :
        Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K), ∀ v ∈ U', M *ᵥ v ∈ U' := by
    rintro _ ⟨x, rfl⟩ _ ⟨u, hu, rfl⟩
    refine ⟨_, hU (Pi.mulSingle i x) u hu, ?_⟩
    show ∑ k, _ = _
    rw [hb, nat_mulSingle]
  -- `U'` is a `K`-subspace
  let W : Submodule (Fs i).K (Fin (Fs i).n → (Fs i).K) :=
    { carrier := U'
      add_mem' := U'.add_mem
      zero_mem' := U'.zero_mem
      smul_mem' := fun κ v hv => scalSpan_inv hscal U' hinv κ hv }
  obtain ⟨hIrr, -⟩ := W4OddR.clForm_twistDual_irr_cent (p := p) (Fs i).form (hstab i).1
    (two_le_n hstab i) (le_refl 4 |>.trans (by norm_num : 4 ≤ 32)) (hstab i).2.2 r dual
  rcases hIrr W (fun x v hv => hinv _ ⟨x, rfl⟩ v hv) with hW | hW
  · left
    refine (Submodule.eq_bot_iff U).2 fun u hu => hβinj ?_
    have : β u ∈ W := ⟨u, hu, rfl⟩
    rw [hW, Submodule.mem_bot] at this
    rw [this]; simp [hβ]
  · right
    refine Submodule.eq_top_iff'.2 fun u => ?_
    have : β u ∈ W := by rw [hW]; trivial
    obtain ⟨u', hu', he⟩ := this
    rwa [← hβinj he]

/-- **Natural-type basic modules have no nonzero fixed vector.** -/
theorem basic_noFix (ρ : ClProd Fs →* GL (Fin a) L) (i : Fin t) (e : L →+* (Fs i).K) (r : ℕ)
    (dual : Bool)
    (hb : letI : Module L (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
      ∃ b : Module.Basis (Fin a) L (Fin (Fs i).n → (Fs i).K), ∀ (g : ClProd Fs) (c : Fin a → L),
        ∑ k, ((ρ g : Matrix (Fin a) (Fin a) L).mulVec c) k • b k =
          ((twistDualHom p (Fs i).n r dual (ClProd.nat Fs i g) : GL (Fin (Fs i).n) (Fs i).K) :
            Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K).mulVec (∑ k, c k • b k))
    {w : Fin a → L} (hw : ∀ g, (ρ g : Matrix (Fin a) (Fin a) L) *ᵥ w = w) : w = 0 := by
  by_contra hw0
  have hspan := basic_irr hstab ρ i e r dual hb (Submodule.span L {w}) (fun g v hv => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [mulVec_smul, hw]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  rcases hspan with h | h
  · exact hw0 ((Submodule.span_singleton_eq_bot).1 h)
  -- every vector is fixed, so the factor acts trivially
  have hall : ∀ g (c : Fin a → L), (ρ g : Matrix (Fin a) (Fin a) L) *ᵥ c = c := by
    intro g c
    have : c ∈ Submodule.span L {w} := by rw [h]; trivial
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.1 this
    rw [mulVec_smul, hw]
  let _ : Module L (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
  obtain ⟨b, hb⟩ := hb
  obtain ⟨hIrr, -⟩ := W4OddR.clForm_twistDual_irr_cent (p := p) (Fs i).form (hstab i).1
    (two_le_n hstab i) (le_refl 4 |>.trans (by norm_num : 4 ≤ 32)) (hstab i).2.2 r dual
  obtain ⟨x, hx⟩ := W6Cl.exists_ne_one_of_irred hIrr (two_le_n hstab i)
  apply hx
  refine GroupIso.W5Cl.matrix_eq_of_mulVec fun v => ?_
  obtain ⟨c, rfl⟩ : ∃ c : Fin a → L, ∑ k, c k • b k = v :=
    ⟨b.equivFun v, by rw [← Module.Basis.equivFun_symm_apply, LinearEquiv.symm_apply_apply]⟩
  have := hb (Pi.mulSingle i x) c
  rw [hall, nat_mulSingle] at this
  rw [one_mulVec, ← this]

end Basic

/-! ### Fixed matrices of two basic modules -/

section Fixed

variable {G : Type*} [Group G] {L : Type*} [Field L] {a b : ℕ}

/-- Irreducibility over `L`. -/
def IrrL (ρ : G →* GL (Fin a) L) : Prop :=
  ∀ U : Submodule L (Fin a → L), (∀ g, ∀ v ∈ U, (ρ g : Matrix (Fin a) (Fin a) L) *ᵥ v ∈ U) →
    U = ⊥ ∨ U = ⊤

/-- No nonzero fixed vector. -/
def NoFix (ρ : G →* GL (Fin a) L) : Prop :=
  ∀ w : Fin a → L, (∀ g, (ρ g : Matrix (Fin a) (Fin a) L) *ᵥ w = w) → w = 0

/-- A fixed matrix `c` (`ρ₁(g) c ρ₂(g)ᵀ = c`) intertwines: `ρ₁(g) c = c ρ₂(g⁻¹)ᵀ`. -/
theorem fixed_intertwine (ρ₁ : G →* GL (Fin a) L) (ρ₂ : G →* GL (Fin b) L)
    {c : Matrix (Fin a) (Fin b) L}
    (hc : ∀ g, (ρ₁ g : Matrix (Fin a) (Fin a) L) * c * (ρ₂ g : Matrix (Fin b) (Fin b) L)ᵀ = c)
    (g : G) :
    (ρ₁ g : Matrix (Fin a) (Fin a) L) * c = c * (ρ₂ g⁻¹ : Matrix (Fin b) (Fin b) L)ᵀ := by
  have h := hc g⁻¹
  calc (ρ₁ g : Matrix (Fin a) (Fin a) L) * c
      = (ρ₁ g : Matrix (Fin a) (Fin a) L) *
          ((ρ₁ g⁻¹ : Matrix (Fin a) (Fin a) L) * c * (ρ₂ g⁻¹ : Matrix (Fin b) (Fin b) L)ᵀ) := by
        rw [h]
    _ = c * (ρ₂ g⁻¹ : Matrix (Fin b) (Fin b) L)ᵀ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel,
          map_one, Units.val_one, Matrix.one_mul]

/-- The range of a fixed matrix is invariant under `ρ₁`. -/
theorem fixed_range_inv (ρ₁ : G →* GL (Fin a) L) (ρ₂ : G →* GL (Fin b) L)
    {c : Matrix (Fin a) (Fin b) L}
    (hc : ∀ g, (ρ₁ g : Matrix (Fin a) (Fin a) L) * c * (ρ₂ g : Matrix (Fin b) (Fin b) L)ᵀ = c)
    (g : G) : ∀ v ∈ LinearMap.range c.mulVecLin, (ρ₁ g : Matrix (Fin a) (Fin a) L) *ᵥ v ∈
      LinearMap.range c.mulVecLin := by
  rintro _ ⟨w, rfl⟩
  refine ⟨(ρ₂ g⁻¹ : Matrix (Fin b) (Fin b) L)ᵀ *ᵥ w, ?_⟩
  simp only [Matrix.mulVecLin_apply, mulVec_mulVec, fixed_intertwine ρ₁ ρ₂ hc g]

theorem fixed_transpose (ρ₁ : G →* GL (Fin a) L) (ρ₂ : G →* GL (Fin b) L)
    {c : Matrix (Fin a) (Fin b) L}
    (hc : ∀ g, (ρ₁ g : Matrix (Fin a) (Fin a) L) * c * (ρ₂ g : Matrix (Fin b) (Fin b) L)ᵀ = c)
    (g : G) : (ρ₂ g : Matrix (Fin b) (Fin b) L) * cᵀ * (ρ₁ g : Matrix (Fin a) (Fin a) L)ᵀ = cᵀ := by
  have := congrArg Matrix.transpose (hc g)
  simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this

/-- A nonzero fixed matrix has full range. -/
theorem fixed_range_top (ρ₁ : G →* GL (Fin a) L) (ρ₂ : G →* GL (Fin b) L) (h₁ : IrrL ρ₁)
    {c : Matrix (Fin a) (Fin b) L}
    (hc : ∀ g, (ρ₁ g : Matrix (Fin a) (Fin a) L) * c * (ρ₂ g : Matrix (Fin b) (Fin b) L)ᵀ = c)
    (hc0 : c ≠ 0) : LinearMap.range c.mulVecLin = ⊤ := by
  rcases h₁ _ (fixed_range_inv ρ₁ ρ₂ hc) with h | h
  · exfalso
    apply hc0
    refine Matrix.ext fun r k => ?_
    have : c.mulVecLin (Pi.single k 1) ∈ LinearMap.range c.mulVecLin := ⟨_, rfl⟩
    rw [h, Submodule.mem_bot] at this
    have := congrFun this r
    simpa [Matrix.mulVecLin_apply, mulVec_single] using this
  · exact h

/-- **A nonzero fixed matrix of two irreducible modules is square and invertible.** -/
theorem fixed_isUnit (ρ₁ : G →* GL (Fin a) L) (ρ₂ : G →* GL (Fin b) L) (h₁ : IrrL ρ₁)
    (h₂ : IrrL ρ₂) {c : Matrix (Fin a) (Fin b) L}
    (hc : ∀ g, (ρ₁ g : Matrix (Fin a) (Fin a) L) * c * (ρ₂ g : Matrix (Fin b) (Fin b) L)ᵀ = c)
    (hc0 : c ≠ 0) : ∃ h : a = b, IsUnit (c.submatrix id (Fin.cast h)) := by
  have hr1 := fixed_range_top ρ₁ ρ₂ h₁ hc hc0
  have hr2 := fixed_range_top ρ₂ ρ₁ h₂ (fixed_transpose ρ₁ ρ₂ hc)
    (fun h => hc0 (by simpa using congrArg Matrix.transpose h))
  have hab : a ≤ b := by
    have := LinearMap.finrank_range_le c.mulVecLin
    rw [hr1, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at this
    exact this
  have hba : b ≤ a := by
    have := LinearMap.finrank_range_le cᵀ.mulVecLin
    rw [hr2, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at this
    exact this
  obtain rfl : a = b := le_antisymm hab hba
  refine ⟨rfl, ?_⟩
  have e : c.submatrix id (Fin.cast rfl) = c := by ext; simp
  rw [e]
  refine Matrix.mulVec_surjective_iff_isUnit.1 fun v => ?_
  have : v ∈ LinearMap.range c.mulVecLin := by rw [hr1]; trivial
  obtain ⟨w, hw⟩ := this
  exact ⟨w, hw⟩

/-- A fixed matrix vanishes when the second module is trivial and the first has no fixed vector. -/
theorem fixed_zero_right (ρ₁ : G →* GL (Fin a) L) (ρ₂ : G →* GL (Fin b) L) (h₁ : NoFix ρ₁)
    (h₂ : ∀ g, ρ₂ g = 1) {c : Matrix (Fin a) (Fin b) L}
    (hc : ∀ g, (ρ₁ g : Matrix (Fin a) (Fin a) L) * c * (ρ₂ g : Matrix (Fin b) (Fin b) L)ᵀ = c) :
    c = 0 := by
  refine Matrix.ext fun r k => ?_
  have hcol := h₁ (fun x => c x k) fun g => by
    funext x
    have := congrFun (congrFun (hc g) x) k
    simp only [h₂, Units.val_one, Matrix.transpose_one, Matrix.mul_one] at this
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using this
  simpa using congrFun hcol r

/-- A fixed matrix vanishes when the first module is trivial and the second has no fixed vector. -/
theorem fixed_zero_left (ρ₁ : G →* GL (Fin a) L) (ρ₂ : G →* GL (Fin b) L) (h₁ : ∀ g, ρ₁ g = 1)
    (h₂ : NoFix ρ₂) {c : Matrix (Fin a) (Fin b) L}
    (hc : ∀ g, (ρ₁ g : Matrix (Fin a) (Fin a) L) * c * (ρ₂ g : Matrix (Fin b) (Fin b) L)ᵀ = c) :
    c = 0 := by
  have := fixed_zero_right ρ₂ ρ₁ h₂ h₁ (fixed_transpose ρ₁ ρ₂ hc)
  simpa using congrArg Matrix.transpose this

end Fixed

/-! ### Basic modules -/

section Dich

variable (hstab : ClProd.Stable Fs) {L : Type} [Field L] {a : ℕ}
include hstab

/-- **A basic module is trivial, or irreducible over `L` without fixed vectors.** -/
theorem basic_dich (ρ : ClProd Fs →* GL (Fin a) L) (h : IsBasicRep Fs ρ) :
    (∀ g, ρ g = 1) ∨ (IrrL ρ ∧ NoFix ρ) := by
  rcases h with h | ⟨i, e, r, dual, hb⟩
  · exact Or.inl h
  · exact Or.inr ⟨fun U hU => basic_irr hstab ρ i e r dual hb U hU,
      fun w hw => basic_noFix hstab ρ i e r dual hb hw⟩

/-- The same through a surjection `Φ` onto the acting group. -/
theorem basic_dich_comp {D : Type*} [Group D] (Φ : ClProd Fs →* D) (hΦ : Function.Surjective Φ)
    (ρ : D →* GL (Fin a) L) (h : IsBasicRep Fs (ρ.comp Φ)) :
    (∀ g, ρ g = 1) ∨ (IrrL ρ ∧ NoFix ρ) := by
  rcases basic_dich hstab _ h with h | ⟨h1, h2⟩
  · left; intro g; obtain ⟨x, rfl⟩ := hΦ g; exact h x
  · right
    refine ⟨fun U hU => h1 U fun x v hv => hU (Φ x) v hv, fun w hw => h2 w fun x => hw (Φ x)⟩

end Dich

/-! ### Additive maps commuting with a classical group -/

section Comm

variable {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **An additive map of `K^n` commuting with the derived group of a stable classical form is a
scalar of `K`.** -/
theorem comm_scalar (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (f : (Fin n → K) →+ (Fin n → K))
    (hf : ∀ g : F.derived, ∀ v, f (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v) =
      ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ f v) :
    ∃ κ : K, ∀ v, f v = κ • v := by
  have hlin : ∀ (κ : K) v, f (κ • v) = κ • f v :=
    scalSpan_comm (natural_scalar_span F hV hS) f (by rintro _ ⟨g, rfl⟩ v; exact hf g v)
  have hn : 2 ≤ n := by have := hS.1; omega
  obtain ⟨-, hC⟩ := W4OddR.clForm_irr_cent F hV hn (le_refl 4 |>.trans (by norm_num : 4 ≤ 32)) hS.2
  obtain ⟨κ, hκ⟩ := hC (W6Cl.addMatK f) fun g => GroupIso.W5Cl.matrix_eq_of_mulVec fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, W6Cl.addMatK_mulVec hlin, W6Cl.addMatK_mulVec hlin, hf]
  refine ⟨κ, fun v => ?_⟩
  rw [← W6Cl.addMatK_mulVec hlin v, hκ, smul_mulVec, one_mulVec]

end Comm

end

end GroupIso.W10Shifts
