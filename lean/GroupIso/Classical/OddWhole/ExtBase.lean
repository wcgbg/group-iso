import GroupIso.Classical.OddWhole.Basic
import GroupIso.Classical.Alg.Cogen.Dual
import GroupIso.Classical.CohomTransfer
import GroupIso.Deg2.R2b.IndexIrred
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Basic modules over a subfield: coordinates, fixed vectors, retracts

Helpers for the two steps of `family:odd-whole-hom` in `OddWhole/External.lean` (`family:odd-whole-hom`).

* `isBasicOf_coords`: a basic module `ρ` of the factor `i` (`IsBasicOf`), restricted along
  `e : L → K_i` and written in an `L`-basis, comes with an additive `L`-coordinate isomorphism
  `ξ : K_i^{n_i} ≅ L^a` that is `e`-semilinear and intertwines the twisted natural action with `ρ`.
* `IrredFam`: a family of matrices leaves no subspace other than `0` and `K^n` invariant. The
  natural, dual and Frobenius-twisted modules of a stable derived classical group are irreducible
  (`clForm_irredFam`, from `GroupIso.Deg2.R2bIndex.classical_natural_irreducible` and
  `natRep_irreducible` through `isClassical_of_clForm`, and `irredFam_map` for the twist), so they
  have no nonzero fixed vector (`IrredFam.fixed_eq_zero`), and neither has a basic module over `L`
  (`h0Zero_matRep_of_isBasicOf`).
* `h1Zero_of_retract`: `H^1 = 0` passes to equivariant retracts.
* `h1Zero_sideRep_cols`, `h1Zero_sideRep_rows`: a two-sided matrix module with one side trivial is
  a direct sum of copies of the other side (its columns, resp. rows).
* `isBasicOf_dual`: the contragredient of a basic module of the factor `i` is a basic module of the
  same factor (the proof of `W3Cogen.isBasicRep_dual`, which records it for `IsBasicRep`).
* `tensorMat`: `L^a ⊗_L L^b ≅ Mat(a × b, L)`, `y ⊗ x ↦ y xᵀ`, under which the product action
  `(g₁, g₂)(y ⊗ x)` of `family:product-cocycles` is `A ↦ ρ₁(g₁) A ρ₂(g₂)ᵀ`
  (`tensorMat_prodTensorRep`).

The irreducibility of the natural modules (`thm:large-component`) is not cited: it is proved in
`Deg2/R2b/IndexIrred*.lean` from root elements. All proved.
-/

namespace GroupIso.Classical.P6Ext

open Matrix GroupIso.Classical

/-! ## Coordinates of basic modules -/

section Coords

variable {p t : ℕ} [Fact p.Prime]

/-- **Coordinates of a basic module.** If `ρ` is a basic module of the factor `i`, restricted along
`e : L → K_i` and written in the `L`-basis `b`, the coordinate map `ξ = b^*` is an additive
isomorphism `K_i^{n_i} ≅ L^a` with `ξ(e(c) x) = c ξ(x)` and `ξ(τ(g) x) = ρ(g) ξ(x)`, where `τ` is
the twisted natural (or dual) action. -/
theorem isBasicOf_coords {Fs : Fin t → ClFactor p} {i : Fin t} {L : Type} [Field L] {a : ℕ}
    {ρ : ClProd Fs →* GL (Fin a) L} (h : IsBasicOf Fs i ρ) :
    ∃ (e : L →+* (Fs i).K) (r : ℕ) (dual : Bool)
      (ξ : (Fin (Fs i).n → (Fs i).K) ≃+ (Fin a → L)),
      (∀ (c : L) (x : Fin (Fs i).n → (Fs i).K), ξ (e c • x) = c • ξ x) ∧
      ∀ (g : ClProd Fs) (x : Fin (Fs i).n → (Fs i).K),
        ξ (((twistDualHom p (Fs i).n r dual (ClProd.nat Fs i g) : GL (Fin (Fs i).n) (Fs i).K) :
          Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ x) =
          (ρ g : Matrix (Fin a) (Fin a) L) *ᵥ ξ x := by
  obtain ⟨e, r, dual, hb⟩ := h
  let _ : Module L (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
  obtain ⟨b, hb⟩ := hb
  refine ⟨e, r, dual, b.equivFun.toAddEquiv, fun c x => ?_, fun g x => ?_⟩
  · exact b.equivFun.map_smul c x
  · have h1 := hb g (b.equivFun x)
    rw [b.sum_equivFun] at h1
    rw [LinearEquiv.coe_toAddEquiv, ← h1, ← Module.Basis.equivFun_symm_apply]
    exact b.equivFun.apply_symm_apply _

omit [Fact p.Prime] in
/-- The `i`-th coordinate of `Pi.mulSingle i x` in the natural representation of the factor. -/
theorem nat_mulSingle {Fs : Fin t → ClFactor p} (i : Fin t) (x : (Fs i).form.derived) :
    ClProd.nat Fs i (Pi.mulSingle i x) = (x : GL (Fin (Fs i).n) (Fs i).K) := by
  simp [ClProd.nat]

end Coords

/-! ## Irreducible families of matrices -/

section Irred

variable {K : Type*} [Field K] {n : ℕ}

/-- The family `M` leaves no subspace of `K^n` other than `0` and `K^n` invariant. -/
def IrredFam {ι : Type*} (M : ι → Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ U : Submodule K (Fin n → K), (∀ i, ∀ v ∈ U, M i *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤

/-- Twisting by a bijective ring endomorphism preserves irreducibility. -/
theorem irredFam_map {ι : Type*} {M : ι → Matrix (Fin n) (Fin n) K} {φ : K →+* K}
    (hφ : Function.Bijective φ) (h : IrredFam M) : IrredFam fun i => (M i).map φ := by
  intro U hU
  let U' : Submodule K (Fin n → K) :=
    { carrier := {v | (fun k => φ (v k)) ∈ U}
      add_mem' := fun {v w} hv hw => by
        have : (fun k => φ ((v + w) k)) = (fun k => φ (v k)) + fun k => φ (w k) := by
          funext k; simp
        simp only [Set.mem_ofPred_eq] at hv hw ⊢
        rw [this]
        exact U.add_mem hv hw
      zero_mem' := by
        have : (fun k => φ ((0 : Fin n → K) k)) = 0 := by funext k; simp
        simp only [Set.mem_ofPred_eq]
        rw [this]
        exact U.zero_mem
      smul_mem' := fun c v hv => by
        have : (fun k => φ ((c • v) k)) = φ c • fun k => φ (v k) := by funext k; simp
        simp only [Set.mem_ofPred_eq] at hv ⊢
        rw [this]
        exact U.smul_mem _ hv }
  have hU' : ∀ i, ∀ v ∈ U', M i *ᵥ v ∈ U' := by
    intro i v hv
    have e : (fun k => φ ((M i *ᵥ v) k)) = (M i).map φ *ᵥ fun k => φ (v k) := by
      funext k
      rw [RingHom.map_mulVec]
      rfl
    show (fun k => φ ((M i *ᵥ v) k)) ∈ U
    rw [e]
    exact hU i _ hv
  -- every vector is `φ ∘ v` for some `v`
  have hsurj : ∀ u : Fin n → K, ∃ v : Fin n → K, (fun k => φ (v k)) = u := fun u =>
    ⟨fun k => (hφ.2 (u k)).choose, funext fun k => (hφ.2 (u k)).choose_spec⟩
  rcases h U' hU' with h0 | h1
  · left
    rw [eq_bot_iff]
    intro u hu
    obtain ⟨v, rfl⟩ := hsurj u
    have hv : v ∈ U' := hu
    rw [h0, Submodule.mem_bot] at hv
    subst hv
    rw [Submodule.mem_bot]
    funext k
    simp
  · right
    rw [eq_top_iff]
    intro u _
    obtain ⟨v, rfl⟩ := hsurj u
    have : v ∈ U' := h1 ▸ Submodule.mem_top
    exact this

/-- An irreducible family in dimension at least `2` fixes no nonzero vector. -/
theorem IrredFam.fixed_eq_zero {ι : Type*} {M : ι → Matrix (Fin n) (Fin n) K} (h : IrredFam M)
    (hn : 2 ≤ n) {v : Fin n → K} (hv : ∀ i, M i *ᵥ v = v) : v = 0 := by
  let U : Submodule K (Fin n → K) :=
    { carrier := {w | ∀ i, M i *ᵥ w = w}
      add_mem' := fun {w w'} hw hw' i => by
        simp only [Set.mem_ofPred_eq] at hw hw'
        rw [mulVec_add, hw, hw']
      zero_mem' := fun i => mulVec_zero _
      smul_mem' := fun c w hw i => by
        simp only [Set.mem_ofPred_eq] at hw
        rw [mulVec_smul, hw] }
  have hU : ∀ i, ∀ w ∈ U, M i *ᵥ w ∈ U := by
    intro i w hw
    have : M i *ᵥ w = w := hw i
    rw [this]
    exact hw
  rcases h U hU with h0 | h1
  · have : v ∈ U := hv
    rwa [h0, Submodule.mem_bot] at this
  · exfalso
    have hall : ∀ i (w : Fin n → K), M i *ᵥ w = w := fun i w => by
      have : w ∈ U := h1 ▸ Submodule.mem_top
      exact this i
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let ℓ : Submodule K (Fin n → K) := Submodule.span K {Pi.single i0 1}
    rcases h ℓ (fun i w hw => by rw [hall i w]; exact hw) with hb | ht
    · have : (Pi.single i0 1 : Fin n → K) ∈ ℓ := Submodule.subset_span rfl
      rw [hb, Submodule.mem_bot] at this
      have := congrFun this i0
      simp at this
    · have : (Pi.single i1 1 : Fin n → K) ∈ ℓ := ht ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
      have := congrFun hc i1
      have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
      simp [hne] at this

end Irred

/-! ## The natural modules of the stable derived classical groups -/

section Classical

/-- **A valid stable derived classical group is a classical matrix group in the stable range**
(`MatrixGroup.IsClassicalMatrixGroup 64 32`, `family:classical-groups-over-finite-fields`). For an orthogonal factor the
quadratic form is written `Q(x) = xᵀ M x` with the matrix of a bilinear form `B` with
`B(x, x) = Q(x)`, which exists on the free module `K^n`. -/
theorem isClassical_of_clForm {K : Type} [Field K] {n : ℕ} (F : ClForm K n) (hV : F.Valid)
    (hS : F.Stable) : GroupIso.MatrixGroup.IsClassicalMatrixGroup 64 32 F.derived := by
  obtain ⟨hn, hW⟩ := hS
  refine ⟨hn, ?_⟩
  cases F with
  | linear =>
    left
    ext g
    simp only [ClForm.derived, slG, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq]
    rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  | symplectic J =>
    obtain ⟨hskew, hdiag, hdet⟩ := hV
    obtain ⟨U, hU, hUJ⟩ := hW
    refine Or.inr (Or.inl ⟨J, hdet, hskew, hdiag, ⟨U, hU.ge, fun x hx y hy => hUJ x hx y hy⟩, ?_⟩)
    ext g
    have e : (g : Matrix (Fin n) (Fin n) K).map (RingHom.id K) = g := by ext; rfl
    change ((g : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J * g = J ↔ _
    rw [e]
    rfl
  | unitary σ H =>
    obtain ⟨hσ1, hσ2, hH, hdet⟩ := hV
    obtain ⟨U, hU, hUH⟩ := hW
    refine Or.inr (Or.inr (Or.inl ⟨σ, hσ1, RingEquiv.ext hσ2, H, hdet, hH,
      ⟨U, hU.ge, fun x hx y hy => hUH x hx y hy⟩, ?_⟩))
    ext g
    simp only [ClForm.derived, suG, uG, slG, SetLike.mem_coe, Subgroup.mem_inf, MonoidHom.mem_ker,
      Set.mem_ofPred_eq]
    rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, and_comm]
    rfl
  | orthogonal Q =>
    obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
    set M : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix₂' K B with hM
    have hBM : ∀ x y, x ⬝ᵥ M *ᵥ y = B x y := fun x y => by
      rw [← Matrix.toLinearMap₂'_apply', hM, Matrix.toLinearMap₂'_toMatrix']
    have hQ : ∀ x, GroupIso.MatrixGroup.quadForm M x = Q x := fun x => by
      rw [GroupIso.MatrixGroup.quadForm, hBM, ← hB]
      rfl
    have hpol : ∀ x y, QuadraticMap.polar Q x y = x ⬝ᵥ (M + Mᵀ) *ᵥ y := fun x y => by
      rw [QuadraticMap.polar, ← hQ, ← hQ, ← hQ]
      simp only [GroupIso.MatrixGroup.quadForm, add_mulVec, dotProduct_add, mulVec_add,
        add_dotProduct]
      have : x ⬝ᵥ Mᵀ *ᵥ y = y ⬝ᵥ M *ᵥ x := by
        rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
      rw [this]
      ring
    have hunit : IsUnit (M + Mᵀ).det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
      refine hv (hV.2 v fun w => ?_)
      change QuadraticMap.polar Q w v = 0
      rw [hpol, hMv, dotProduct_zero]
    obtain ⟨U, hU, hUQ⟩ := hW
    refine Or.inr (Or.inr (Or.inr ⟨M, hunit, ⟨U, hU.ge, fun x hx => by rw [hQ]; exact hUQ x hx⟩,
      ?_⟩))
    have horth : oG Q = GroupIso.MatrixGroup.orthSub M := by
      ext g
      change (∀ v, Q _ = Q v) ↔ ∀ x, GroupIso.MatrixGroup.quadForm M _ = GroupIso.MatrixGroup.quadForm M x
      simp only [hQ]
    simp only [ClForm.derived, omegaG, horth]

/-- **The basic modules of a stable derived classical group are irreducible**: the natural module
(`GroupIso.Deg2.R2bIndex.classical_natural_irreducible`), its dual
(`GroupIso.Deg2.R2bIndex.natRep_irreducible`), and their Frobenius twists (`irredFam_map`; the
Frobenius endomorphism of a finite field is bijective). -/
theorem clForm_irredFam {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}
    (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (r : ℕ) (d : Bool) :
    IrredFam fun g : F.derived =>
      ((twistDualHom p n r d (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  have hT := isClassical_of_clForm F hV hS
  have hnat : IrredFam fun g : F.derived => ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
    fun U hU => GroupIso.Deg2.R2bIndex.classical_natural_irreducible hT U
      fun g hg v hv => hU ⟨g, hg⟩ v hv
  have hdual : IrredFam fun g : F.derived =>
      ((((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ :=
    fun U hU => GroupIso.Deg2.R2bIndex.natRep_irreducible hT true U fun g hg v hv => by
      simp only [GroupIso.Deg2.R2bIndex.natRep_apply, ↓reduceIte]
      exact hU ⟨g, hg⟩ v hv
  have hφ : Function.Bijective (iterateFrobenius K p r) :=
    ⟨(iterateFrobenius K p r).injective,
      Finite.surjective_of_injective (iterateFrobenius K p r).injective⟩
  cases d with
  | false =>
    have e : (fun g : F.derived =>
        ((twistDualHom p n r false (g : GL (Fin n) K) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K)) =
        fun g : F.derived =>
          ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K p r) := by
      funext g
      rfl
    rw [e]
    exact irredFam_map hφ hnat
  | true =>
    have e : (fun g : F.derived =>
        ((twistDualHom p n r true (g : GL (Fin n) K) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K)) =
        fun g : F.derived => (((((g : GL (Fin n) K)⁻¹ : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K))ᵀ).map
          (iterateFrobenius K p r) := by
      funext g
      simp only [twistDualHom, ite_true, MonoidHom.coe_comp, Function.comp_apply, dualHom,
        MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk, ← map_inv]
      rw [Matrix.transpose_map]
      rfl
    rw [e]
    exact irredFam_map hφ hdual

end Classical

/-! ## Basic modules over a subfield have no fixed vectors -/

section Fixed

variable {p t : ℕ} [Fact p.Prime]

/-- **A basic module of a stable factor has no nonzero fixed vector**, also after restriction of
scalars to `L` (`family:odd-whole-hom`: "their respective nontrivial simple modules `X, Y` have zero
fixed spaces"): a fixed coordinate vector is the coordinate vector of a fixed vector of the
(irreducible, `n ≥ 64`) twisted natural or dual module, which is zero. -/
theorem h0Zero_matRep_of_isBasicOf {Fs : Fin t → ClFactor p} (hF : ClProd.Stable Fs) {i : Fin t}
    {L : Type} [Field L] {a : ℕ} {ρ : ClProd Fs →* GL (Fin a) L} (h : IsBasicOf Fs i ρ) :
    H0Zero (matRep ρ) := by
  obtain ⟨e, r, d, ξ, -, heq⟩ := isBasicOf_coords h
  intro x _ hx
  have hx' : ∀ g, (ρ g : Matrix (Fin a) (Fin a) L) *ᵥ x = x := fun g => by
    have := hx g
    rwa [AddSubgroup.mem_bot, sub_eq_zero, matRep_apply] at this
  have hw : ∀ y : (Fs i).form.derived,
      ((twistDualHom p (Fs i).n r d (y : GL (Fin (Fs i).n) (Fs i).K) : GL (Fin (Fs i).n) (Fs i).K) :
        Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ ξ.symm x = ξ.symm x := by
    intro y
    apply ξ.injective
    have := heq (Pi.mulSingle i y) (ξ.symm x)
    rw [nat_mulSingle] at this
    rw [this, AddEquiv.apply_symm_apply, hx']
  have hn : 2 ≤ (Fs i).n := by have := (hF i).2.1; omega
  have h0 := (clForm_irredFam (Fs i).form (hF i).1 (hF i).2 r d).fixed_eq_zero hn hw
  rw [AddSubgroup.mem_bot]
  have := congrArg ξ h0
  rwa [AddEquiv.apply_symm_apply, map_zero] at this

/-- **The contragredient of a basic module of the factor `i` is a basic module of the factor `i`.**
This is the proof of `GroupIso.Classical.W3Cogen.isBasicRep_dual`, which records the conclusion
only as `IsBasicRep`: the dual of `V` is written in the basis dual to `b` for the `L`-bilinear form
`(v, w) ↦ φ(v ⬝ w)`, `φ ≠ 0` an `L`-linear functional on `K_i`. -/
theorem isBasicOf_dual {Fs : Fin t → ClFactor p} {i : Fin t} {L : Type} [Field L] {a : ℕ}
    {ρ : ClProd Fs →* GL (Fin a) L} (h : IsBasicOf Fs i ρ) :
    IsBasicOf Fs i ((dualHom a).comp ρ) := by
  obtain ⟨e, r, dual, b, hb⟩ := h
  refine ⟨e, r, !dual, ?_⟩
  let _ : Module L (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
  let _ : Module L (Fs i).K := Module.compHom _ e
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero L (one_ne_zero : (1 : (Fs i).K) ≠ 0)
  let B : LinearMap.BilinForm L (Fin (Fs i).n → (Fs i).K) :=
    LinearMap.mk₂ L (fun (v w : Fin (Fs i).n → (Fs i).K) => φ (v ⬝ᵥ w))
      (fun v v' w => by rw [add_dotProduct, map_add])
      (fun c v w => by
        change φ ((e c • v) ⬝ᵥ w) = c • φ (v ⬝ᵥ w)
        rw [smul_dotProduct]
        exact φ.map_smul c (v ⬝ᵥ w))
      (fun v w w' => by rw [dotProduct_add, map_add])
      (fun c v w => by
        change φ (v ⬝ᵥ (e c • w)) = c • φ (v ⬝ᵥ w)
        rw [dotProduct_smul]
        exact φ.map_smul c (v ⬝ᵥ w))
  have hB : ∀ v w, B v w = φ (v ⬝ᵥ w) := fun _ _ => rfl
  have hsep : ∀ v : Fin (Fs i).n → (Fs i).K, (∀ w, φ (v ⬝ᵥ w) = 0) → v = 0 := by
    intro v hv
    funext k
    by_contra hk
    apply hφ
    have := hv (Pi.single k (v k)⁻¹)
    rwa [dotProduct_single, mul_inv_cancel₀ hk] at this
  have hnd : B.Nondegenerate := by
    refine ⟨fun v hv => hsep v fun w => hv w, fun w hw => hsep w fun v => ?_⟩
    rw [dotProduct_comm]
    exact hw v
  let b' := B.dualBasis hnd b
  have hb' : ∀ k l, B (b' k) (b l) = if l = k then 1 else 0 :=
    fun k l => LinearMap.BilinForm.apply_dualBasis_left hnd b k l
  refine ⟨b', fun g c => ?_⟩
  apply b'.repr.injective
  ext l
  rw [LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply]
  have hL : ∀ (x : Fin a → L) (l' : Fin a), B (∑ k, x k • b' k) (b l') = x l' := by
    intro x l'
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, hb', smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hL]
  set M : GL (Fin (Fs i).n) (Fs i).K := twistDualHom p (Fs i).n r dual (ClProd.nat Fs i g) with hM
  have hM' : twistDualHom p (Fs i).n r (!dual) (ClProd.nat Fs i g) = dualHom _ M := by
    rw [GroupIso.Classical.W3Cogen.twistDualHom_not]
  have hMinv : ((M⁻¹ : GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) =
      (↑(twistDualHom p (Fs i).n r dual (ClProd.nat Fs i g⁻¹)) :
        Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) := by
    rw [map_inv, map_inv]
  have hbl : b l = ∑ k, (Pi.single l (1 : L) : Fin a → L) k • b k := by
    rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have hmove : ∀ v : Fin (Fs i).n → (Fs i).K,
      B (((dualHom _ M : GL _ _) : Matrix _ _ (Fs i).K) *ᵥ v) (b l) =
        B v (((M⁻¹ : GL _ _) : Matrix _ _ (Fs i).K) *ᵥ b l) := by
    intro v
    rw [hB, hB]
    congr 1
    simp only [dualHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk]
    rw [mulVec_transpose, dotProduct_mulVec]
  rw [hM', hmove, hMinv, hbl, ← hb (g⁻¹) (Pi.single l 1), map_sum]
  simp only [map_smul, hL, smul_eq_mul]
  have hdual : (((dualHom a).comp ρ) g : Matrix (Fin a) (Fin a) L) =
      ((ρ g⁻¹ : GL (Fin a) L) : Matrix _ _ L)ᵀ := by
    simp [dualHom, map_inv]
  rw [hdual]
  simp only [mulVec, dotProduct, transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Fixed

/-! ## Retracts and one-sided matrix modules -/

section Retract

/-- **`H^1 = 0` passes to equivariant retracts**: if `i : W → W'` and `r : W' → W` are equivariant
additive maps with `r ∘ i = id` and `H^1(G, W') = 0`, then `H^1(G, W) = 0` (a cocycle `c` gives the
cocycle `i ∘ c = g b' - b'`, so `c = r ∘ i ∘ c = g (r b') - r b'`). -/
theorem h1Zero_of_retract {k k' G W W' : Type*} [CommRing k] [CommRing k'] [Group G]
    [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k' W']
    (ρ : Representation k G W) (ρ' : Representation k' G W') (i : W →+ W') (r : W' →+ W)
    (hi : ∀ g w, i (ρ g w) = ρ' g (i w)) (hr : ∀ g w', r (ρ' g w') = ρ g (r w'))
    (hri : ∀ w, r (i w) = w) (h : H1Zero ρ') : H1Zero ρ := by
  rw [h1Zero_iff] at h ⊢
  intro c hc
  obtain ⟨b, hb⟩ := h (fun g => i (c g)) fun g h' => by
    simp only
    rw [hc g h', map_add, hi]
  refine ⟨r b, fun g => ?_⟩
  have hbg := hb g
  simp only at hbg
  rw [← hri (c g), hbg, map_sub, hr]

variable {D : Type*} [Group D] {L : Type} [Field L] {a b : ℕ}

/-- **Columns**: if `ρ₂` is trivial, `Mat(a × b, L)` with `A ↦ ρ₁(g) A` is the direct sum of its
`b` columns, each the module `L^a` of `ρ₁`. -/
theorem h1Zero_sideRep_cols (ρ₁ : D →* GL (Fin a) L) (ρ₂ : D →* GL (Fin b) L)
    (h₂ : ∀ g, ρ₂ g = 1) (h : H1Zero (matRep ρ₁)) : H1Zero (sideRep ρ₁ ρ₂) := by
  rw [h1Zero_iff] at h ⊢
  intro c hc
  have hcol : ∀ l : Fin b, ∃ β : Fin a → L, ∀ g k,
      c g k l = ((ρ₁ g : Matrix (Fin a) (Fin a) L) *ᵥ β) k - β k := by
    intro l
    obtain ⟨β, hβ⟩ := h (fun g k => c g k l) fun g g' => by
      funext k
      have := congrFun (congrFun (hc g g') k) l
      simp only [sideRep_apply, h₂, Units.val_one, transpose_one, Matrix.mul_one] at this
      simp only [matRep_apply, Pi.add_apply]
      rw [this]
      simp [mulVec, dotProduct, Matrix.mul_apply]
    exact ⟨β, fun g k => by simpa [matRep_apply] using congrFun (hβ g) k⟩
  choose β hβ using hcol
  refine ⟨Matrix.of fun k l => β l k, fun g => ?_⟩
  ext k l
  simp [hβ l g k, mulVec, dotProduct, Matrix.mul_apply, h₂]

/-- **Rows**: if `ρ₁` is trivial, `Mat(a × b, L)` with `A ↦ A ρ₂(g)ᵀ` is the direct sum of its `a`
rows, each the module `L^b` of `ρ₂`. -/
theorem h1Zero_sideRep_rows (ρ₁ : D →* GL (Fin a) L) (ρ₂ : D →* GL (Fin b) L)
    (h₁ : ∀ g, ρ₁ g = 1) (h : H1Zero (matRep ρ₂)) : H1Zero (sideRep ρ₁ ρ₂) := by
  rw [h1Zero_iff] at h ⊢
  intro c hc
  have hrow : ∀ k : Fin a, ∃ β : Fin b → L, ∀ g l,
      c g k l = ((ρ₂ g : Matrix (Fin b) (Fin b) L) *ᵥ β) l - β l := by
    intro k
    obtain ⟨β, hβ⟩ := h (fun g l => c g k l) fun g g' => by
      funext l
      have := congrFun (congrFun (hc g g') k) l
      simp only [sideRep_apply, h₁, Units.val_one, Matrix.one_mul] at this
      simp only [matRep_apply, Pi.add_apply]
      rw [this]
      simp [mulVec, dotProduct, Matrix.mul_apply, mul_comm]
    exact ⟨β, fun g l => by simpa [matRep_apply] using congrFun (hβ g) l⟩
  choose β hβ using hrow
  refine ⟨Matrix.of fun k l => β k l, fun g => ?_⟩
  ext k l
  simp [hβ k g l, mulVec, dotProduct, Matrix.mul_apply, h₁, mul_comm]

end Retract

/-! ## `X ⊗ Y` in its tensor basis -/

section Tensor

open scoped TensorProduct

variable {L : Type} [Field L] {a b : ℕ}

/-- `L^a ⊗_L L^b ≅ Mat(a × b, L)`, `y ⊗ x ↦ y xᵀ` (coordinates in the tensor product basis). -/
noncomputable def tensorMat (L : Type) [Field L] (a b : ℕ) :
    (Fin a → L) ⊗[L] (Fin b → L) ≃+ Matrix (Fin a) (Fin b) L where
  toFun t := Matrix.of fun k l =>
    ((Pi.basisFun L (Fin a)).tensorProduct (Pi.basisFun L (Fin b))).equivFun t (k, l)
  invFun A := ((Pi.basisFun L (Fin a)).tensorProduct (Pi.basisFun L (Fin b))).equivFun.symm
    fun kl => A kl.1 kl.2
  left_inv t := by simp
  right_inv A := by ext k l; simp [Finsupp.single_apply]
  map_add' s t := by ext k l; simp

theorem tensorMat_tmul (y : Fin a → L) (x : Fin b → L) :
    tensorMat L a b (y ⊗ₜ x) = vecMulVec y x := by
  ext k l
  simp [tensorMat, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    vecMulVec_apply, mul_comm]

/-- The product action `(g₁, g₂)(y ⊗ x) = ρ₁(g₁) y ⊗ ρ₂(g₂) x` is `A ↦ ρ₁(g₁) A ρ₂(g₂)ᵀ` in the
tensor basis. -/
theorem tensorMat_prodTensorRep {G₁ G₂ : Type*} [Group G₁] [Group G₂] (ρ₁ : G₁ →* GL (Fin a) L)
    (ρ₂ : G₂ →* GL (Fin b) L) (g : G₁ × G₂) (t : (Fin a → L) ⊗[L] (Fin b → L)) :
    tensorMat L a b (prodTensorRep (matRep ρ₁) (matRep ρ₂) g t) =
      (ρ₁ g.1 : Matrix (Fin a) (Fin a) L) * tensorMat L a b t * (ρ₂ g.2 : Matrix (Fin b) (Fin b) L)ᵀ := by
  induction t using TensorProduct.inductionOn with
  | tmul y x =>
    rw [prodTensorRep_apply, TensorProduct.map_tmul, tensorMat_tmul, tensorMat_tmul, matRep_apply,
      matRep_apply]
    ext k l
    simp only [vecMulVec_apply, mulVec, dotProduct, Matrix.mul_apply, transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | add s t hs ht => simp only [map_add, hs, ht, Matrix.mul_add, Matrix.add_mul]

end Tensor

end GroupIso.Classical.P6Ext
