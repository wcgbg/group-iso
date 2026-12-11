import GroupIso.MatrixGroup.AltReal.Genuine

/-!
# `app:matrix-alternating-realization`: changing a presentation

`app:matrix-alternating-realization`. Two changes of a presentation `ε` of `S ≅ Alt_a` on
`W ≅ U_a ⊗ M` (`GenPres`) give presentations again:

* `genPres_relabel`: relabelling the letters by `λ`, with the letter action `λ ι(s) λ⁻¹`
  (`conjAlt`); the letters of the genuine candidate come in the order of the computed stars;
* `genPres_mulZ`: changing the basis of `M` by an invertible matrix `Z`; the computed coordinate
  maps form some basis of `M`.

Also `pres_of_gens`: an equivariance on `P_aug` checked on generators of `S` holds on `S`.
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup Matrix

variable {p : ℕ} [Fact p.Prime]

/-- Conjugation by `λ` on the alternating group. -/
def conjAlt {a : ℕ} (l : Equiv.Perm (Fin a)) :
    alternatingGroup (Fin a) ≃* alternatingGroup (Fin a) where
  toFun x := ⟨l * x * l⁻¹, (alternatingGroup.normal (α := Fin a)).conj_mem _ x.2 l⟩
  invFun x := ⟨l⁻¹ * x * l, by
    simpa using (alternatingGroup.normal (α := Fin a)).conj_mem _ x.2 l⁻¹⟩
  left_inv x := by ext; simp [mul_assoc]
  right_inv x := by ext; simp [mul_assoc]
  map_mul' x y := by ext; simp [mul_assoc]

theorem conjAlt_apply {a : ℕ} (l : Equiv.Perm (Fin a)) (x : alternatingGroup (Fin a)) :
    ((conjAlt l x : alternatingGroup (Fin a)) : Equiv.Perm (Fin a)) = l * x * l⁻¹ := rfl

section Change

variable {d a m : ℕ} {S : Subgroup (GLin (ZMod p) (Vec p d))}
  {ι : S ≃* alternatingGroup (Fin a)} {ε : Tens p a m →ₗ[ZMod p] Vec p d}

theorem isConstT_permTens_iff (π : Equiv.Perm (Fin a)) {Y : Tens p a m} :
    IsConstT (permTens π 1 Y) ↔ IsConstT Y := by
  constructor
  · intro h r j j'
    have := h r (π j) (π j')
    simpa [permTens] using this
  · intro h r j j'
    simp only [permTens, one_mulVec]
    exact h r _ _

/-- **Relabelling the letters** of a presentation by `λ`. -/
theorem genPres_relabel (h : GenPres S ι ε) (l : Equiv.Perm (Fin a)) :
    GenPres S (ι.trans (conjAlt l)) (ε ∘ₗ permTensL l⁻¹ 1) := by
  have hε := h.kerConst
  refine ⟨fun _ _ => Submodule.mem_top, fun u _ => ?_, fun Y hY => ?_, fun s Y hY => ?_⟩
  · obtain ⟨Y, hY, he⟩ := h.surj u
    refine ⟨permTens l 1 Y, inAug_permTens _ _ hY, ?_⟩
    change u - ε (permTens l⁻¹ 1 (permTens l 1 Y)) ∈ ⊥
    rw [permTens_mul, inv_mul_cancel, mul_one, permTens_one, he, sub_self]
    exact Submodule.zero_mem _
  · rw [Submodule.mem_bot]
    change ε (permTens l⁻¹ 1 Y) = 0 ↔ _
    rw [hε _ (inAug_permTens _ _ hY), isConstT_permTens_iff]
  · rw [Submodule.mem_bot, sub_eq_zero]
    change _ = ε (permTens l⁻¹ 1 (permTens ((ι.trans (conjAlt l)) s : Equiv.Perm (Fin a)) 1 Y))
    change ((s : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)
      (ε (permTens l⁻¹ 1 Y)) = _
    rw [h.eqv s (inAug_permTens _ _ hY), permTens_mul, permTens_mul]
    simp only [MulEquiv.trans_apply, conjAlt_apply, mul_one]
    congr 2
    group

/-- **Changing the basis of `M`** by an invertible matrix `Z`. -/
theorem genPres_mulZ (h : GenPres S ι ε) {Z : Matrix (Fin m) (Fin m) (ZMod p)} (hZ : IsUnit Z)
    {ε₂ : Tens p a m →ₗ[ZMod p] Vec p d} (he : ∀ Y, InAug Y → ε₂ Y = ε (permTens 1 Z Y)) :
    GenPres S ι ε₂ := by
  have hε := h.kerConst
  set Zi : Matrix (Fin m) (Fin m) (ZMod p) := Z⁻¹
  have hZi : Zi * Z = 1 := Matrix.nonsing_inv_mul Z ((Matrix.isUnit_iff_isUnit_det Z).1 hZ)
  have hZi' : Z * Zi = 1 := Matrix.mul_nonsing_inv Z ((Matrix.isUnit_iff_isUnit_det Z).1 hZ)
  have hconst : ∀ (μ : Matrix (Fin m) (Fin m) (ZMod p)) {Y : Tens p a m}, IsConstT Y →
      IsConstT (permTens 1 μ Y) := fun μ Y hY r j j' => by
    show (μ *ᵥ Y j) r = (μ *ᵥ Y j') r
    rw [show Y j = Y j' from funext fun k => hY k j j']
  refine ⟨fun _ _ => Submodule.mem_top, fun u _ => ?_, fun Y hY => ?_, fun s Y hY => ?_⟩
  · obtain ⟨Y, hY, hu⟩ := h.surj u
    refine ⟨permTens 1 Zi Y, inAug_permTens _ _ hY, ?_⟩
    rw [he _ (inAug_permTens _ _ hY), permTens_mul, mul_one, hZi', permTens_one, hu, sub_self]
    exact Submodule.zero_mem _
  · rw [Submodule.mem_bot, he Y hY, hε _ (inAug_permTens _ _ hY)]
    constructor
    · intro hc
      have := hconst Zi hc
      rwa [permTens_mul, mul_one, hZi, permTens_one] at this
    · exact hconst Z
  · rw [Submodule.mem_bot, sub_eq_zero]
    have hY' := inAug_permTens (ι s : Equiv.Perm (Fin a)) (1 : Matrix (Fin m) (Fin m) (ZMod p)) hY
    change _ = ε₂ (permTens (ι s : Equiv.Perm (Fin a)) 1 Y)
    rw [he Y hY, he _ hY', h.eqv s (inAug_permTens _ _ hY), permTens_mul, permTens_mul]
    simp

/-- **Equivariance on generators**: if `Φ : F_p^a → W` satisfies `g Φ(y) = Φ(ι(g) y)` on
`P_aug` for the generators `g` of `S = ⟨gS⟩`, then for all `s ∈ S`. -/
theorem pres_of_gens {gS : List FMat} {ι : matGroup p d gS ≃* alternatingGroup (Fin a)}
    (Φ : (Fin a → ZMod p) →ₗ[ZMod p] Vec p d)
    (hgen : ∀ (s : matGroup p d gS), (∃ M ∈ gS, ((s : GLin (ZMod p) (Vec p d)) :
        Vec p d →ₗ[ZMod p] Vec p d) = matLin p d M) →
      ∀ y : Fin a → ZMod p, ∑ j, y j = 0 →
        ((s : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (Φ y) =
          Φ (fun i => y ((ι s : Equiv.Perm (Fin a)).symm i)))
    (s : matGroup p d gS) (y : Fin a → ZMod p) (hy : ∑ j, y j = 0) :
    ((s : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (Φ y) =
      Φ (fun i => y ((ι s : Equiv.Perm (Fin a)).symm i)) := by
  -- the elements of `S` with the property form a subgroup
  let T : Subgroup (matGroup p d gS) :=
    { carrier := {s | ∀ y : Fin a → ZMod p, ∑ j, y j = 0 →
        ((s : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (Φ y) =
          Φ (fun i => y ((ι s : Equiv.Perm (Fin a)).symm i))}
      one_mem' := fun y _ => by simp; rfl
      mul_mem' := fun {s t} hs ht y hy => by
        have hy' : ∑ j, y ((ι t : Equiv.Perm (Fin a)).symm j) = 0 := by
          rw [Equiv.sum_comp (ι t : Equiv.Perm (Fin a)).symm y]; exact hy
        change ((s : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)
          (((t : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (Φ y)) = _
        rw [ht y hy, hs _ hy']
        simp [Equiv.Perm.mul_def]
      inv_mem' := fun {s} hs y hy => by
        have hy' : ∑ j, y ((ι s⁻¹ : Equiv.Perm (Fin a)).symm j) = 0 := by
          rw [Equiv.sum_comp (ι s⁻¹ : Equiv.Perm (Fin a)).symm y]; exact hy
        have h1 := hs _ hy'
        have h2 : (fun i => y ((ι s⁻¹ : Equiv.Perm (Fin a)).symm
            ((ι s : Equiv.Perm (Fin a)).symm i))) = y := by
          funext i
          rw [map_inv, Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm,
            Equiv.apply_symm_apply]
        rw [h2] at h1
        rw [← h1]
        change (((s⁻¹ * s : matGroup p d gS) : GLin (ZMod p) (Vec p d)) :
          Vec p d →ₗ[ZMod p] Vec p d) _ = _
        rw [inv_mul_cancel]; rfl }
  have hT : T.map (matGroup p d gS).subtype = matGroup p d gS := by
    refine le_antisymm (fun g hg => ?_) ((Subgroup.closure_le _).2 fun g hg => ?_)
    · obtain ⟨s, -, rfl⟩ := hg; exact s.2
    · exact ⟨⟨g, Subgroup.subset_closure hg⟩, hgen _ hg, rfl⟩
  have hs : (s : GLin (ZMod p) (Vec p d)) ∈ T.map (matGroup p d gS).subtype := by
    rw [hT]; exact s.2
  obtain ⟨s', hs', he⟩ := hs
  have : s' = s := Subtype.ext he
  rw [← this]
  exact hs' y hy

end Change

end GroupIso.W4AltDom
