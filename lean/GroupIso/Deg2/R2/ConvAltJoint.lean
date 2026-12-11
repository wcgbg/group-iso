import GroupIso.Deg2.R2.ConvJointGens

/-!
# The conversion: the homomorphism from the group of a call to its joint matrix image

`rewrite:step-evaluate` (step R2(a), the joint image `ρ_U : H → GL(⊕_a U_a)`, display
`quadratic:value-action`). On a call with a representation `ρ_f` of its group `H`, the element
`h ∈ H` acts on the joint module `⊕_a U_a ⊕ F_p^{d - v}` by `diag(ρ_a(h))_a ⊕ 1`, an element of the
joint matrix image `H_J`; this is a homomorphism `φ : H → H_J` sending the listed generators to
the listed joint generator matrices.

* `pad_fix`: every element of `H_J` fixes the padding coordinates.
* `joint_ext`: an element of `H_J` is determined by its action on the active blocks.
* `joint_hom`: the homomorphism `φ`.

Everything here is proved.
-/

namespace GroupIso.W4Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Matrix GroupIso.Deg2.R2bStruct

variable {f : CallSt} [hp : Fact f.1.field.p.Prime]

theorem entry_padcol (x : JP) (j : ℕ) {k l : ℕ} (hl : JP.vv x ≤ l) (hp0 : 0 < x.1) :
    (JP.entry x j k l : ZMod x.1) = if k = l then 1 else 0 := by
  by_cases hk : JP.vv x ≤ k
  · exact JPL.entry_pad x j hk hp0
  · unfold JP.entry
    rw [ite_eq_left (by omega)]
    have : (decide (l < JP.vv x) && (JP.owner x l == JP.owner x k)) = false := by
      simp; omega
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
    rw [ite_eq_right (by omega)]

/-- **Every element of the joint image fixes the padding coordinates.** -/
theorem pad_fix : ∀ g ∈ HJ f, ∀ k : Fin (origDim f), vOf f ≤ k →
    (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
      (Pi.single k 1) = Pi.single k 1 := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨j, -, hj⟩ := joint_gens_cases hg
    intro k hk
    rw [hj, matLin, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    funext r
    rw [Matrix.col_apply]
    erw [JPL.decMat_mat (p := f.1.field.p) (d := origDim f) (jpOf f) rfl j r k]
    have := entry_padcol (jpOf f) j (k := r) (l := k) (by rw [vv_eq]; exact hk)
      (show 0 < f.1.field.p from hp.out.pos)
    rw [show (jpOf f).1 = f.1.field.p from rfl] at this
    rw [this, Pi.single_apply]
    by_cases h : r = k
    · simp [h]
    · simp [h, Fin.val_eq_val]
  | one => intro k _; rfl
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    intro k hk
    change (g₁ : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
      ((g₂ : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
        (Pi.single k 1)) = _
    rw [ih₂ k hk, ih₁ k hk]
  | inv g _ ih =>
    intro k hk
    have h1 := glin_inv_apply_apply (K := ZMod f.1.field.p) g (Pi.single k 1)
    rw [ih k hk] at h1
    exact h1

/-- Every unit vector lies in an active block or in the padding. -/
theorem single_cases (hvd : vOf f ≤ origDim f) (k : Fin (origDim f)) (hk : (k : ℕ) < vOf f) :
    ∃ a < nmod f, kindOf f a = 0 ∧ ∃ t : Fin (f.1.d a),
      (Pi.single k 1 : Vec f.1.field.p (origDim f)) = emb f a (f.1.d a) (Pi.single t 1) := by
  have hk' : (k : ℕ) < JP.vv (jpOf f) := by rw [vv_eq]; exact hk
  obtain ⟨hlen, h1, h2⟩ := JPL.owner_block (jpOf f) hk'
  set a := JP.owner (jpOf f) k
  have ha : a < nmod f := hlen
  rw [JPL.off_succ, jp_adim] at h2
  have hka : kindOf f a = 0 := by
    by_contra h
    rw [ite_eq_right h] at h2
    omega
  rw [ite_eq_left hka] at h2
  refine ⟨a, ha, hka, ⟨k - JP.off (jpOf f) a, by omega⟩, ?_⟩
  have hoe := off_add_le hvd ha hka
  rw [emb, GroupIso.W4Convert.embed_single (p := f.1.field.p) hoe]
  congr 1
  ext
  simp
  omega

/-- **An element of the joint image is determined by its action on the active blocks.** -/
theorem joint_ext (hvd : vOf f ≤ origDim f) {g g' : GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))}
    (hg : g ∈ HJ f) (hg' : g' ∈ HJ f)
    (h : ∀ a < nmod f, kindOf f a = 0 → ∀ v,
      (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
          (emb f a (f.1.d a) v) =
        (g' : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
          (emb f a (f.1.d a) v)) : g = g' := by
  apply Units.ext
  refine LinearMap.pi_ext fun k c => ?_
  rw [show (Pi.single k c : Vec f.1.field.p (origDim f)) = c • Pi.single k 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul]
  congr 1
  by_cases hk : (k : ℕ) < vOf f
  · obtain ⟨a, ha, hka, t, ht⟩ := single_cases hvd k hk
    rw [ht]
    exact h a ha hka _
  · rw [pad_fix g hg k (by omega), pad_fix g' hg' k (by omega)]

/-- **The homomorphism from the group of a call to its joint matrix image** (`rewrite:step-evaluate`): `h ↦ diag(ρ_a(h))_a ⊕ 1`. -/
theorem joint_hom (hvd : vOf f ≤ origDim f)
    {ρf : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
    (hρf : f.1.RepOK (decFp f.1.field.p) ρf) (hperm : PermsOK f.1.m f.1.gens)
    (hlen : f.1.reps.length = f.1.gens.length) :
    ∃ φ : f.1.H →* HJ f,
      (∀ h, ∀ a < nmod f, kindOf f a = 0 → ∀ v,
        emb f a (f.1.d a) (ρf a h *ᵥ v) =
          ((φ h : GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :
            Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
            (emb f a (f.1.d a) v)) ∧
      ∀ (j : ℕ) (hj : j < f.1.gens.length) (σ : Equiv.Perm (Fin f.1.m))
        (hσ : PermRep f.1.m f.1.gens[j] σ),
        ((φ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ :
            GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :
          Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) =
          matLin f.1.field.p (origDim f) (JP.mat (jpOf f) j) := by
  have hex := call_to_joint (κ := fun i => i) hvd
    (fun i' hi' hk' => ⟨hi', hk', rfl, fun _ _ => rfl⟩) rfl hρf hlen hρf hperm hlen
  choose φ0 hφ0 hφ0s using hex
  have huniq : ∀ (h : f.1.H) (g : GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))),
      g ∈ HJ f → (∀ a < nmod f, kindOf f a = 0 → ∀ v,
        emb f a (f.1.d a) (ρf a h *ᵥ v) =
          (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
            (emb f a (f.1.d a) v)) → g = φ0 h := by
    intro h g hg hgs
    refine joint_ext hvd hg (hφ0 h) fun a ha hka v => ?_
    rw [← hgs a ha hka v, hφ0s h a ha hka v]
  let φ : f.1.H →* HJ f :=
    { toFun := fun h => ⟨φ0 h, hφ0 h⟩
      map_one' := by
        apply Subtype.ext
        refine (huniq 1 1 (Subgroup.one_mem _) fun a _ _ v => ?_).symm
        rw [map_one, Matrix.one_mulVec]; rfl
      map_mul' := fun h₁ h₂ => by
        apply Subtype.ext
        refine (huniq (h₁ * h₂) (φ0 h₁ * φ0 h₂) (Subgroup.mul_mem _ (hφ0 h₁) (hφ0 h₂))
          fun a ha hka v => ?_).symm
        rw [map_mul, ← Matrix.mulVec_mulVec, hφ0s h₁ a ha hka, hφ0s h₂ a ha hka]
        rfl }
  refine ⟨φ, fun h a ha hka v => hφ0s h a ha hka v, fun j hj σ hσ => ?_⟩
  obtain ⟨g, hgH, hg⟩ := gen_mem hvd hρf hperm hlen hj
  have hσH := mem_genGroup_of_permRep (List.getElem_mem hj) hσ
  have := huniq ⟨σ, hσH⟩ g hgH fun a ha hka v => by
    rw [hg, emb_gen hvd ha hka j rfl, rep_gen hρf hlen ha hj hσ hσH]
  show ((φ0 ⟨σ, hσH⟩ : GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :
    Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) = _
  rw [← this, hg]

end GroupIso.W4Convert
