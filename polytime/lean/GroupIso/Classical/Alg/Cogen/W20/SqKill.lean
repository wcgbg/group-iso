import GroupIso.Classical.Alg.Cogen.W20.SqCoord

/-!
# One square component: no fixed vectors and no natural, dual or trivial submodules

A helper for `W17Cogen.envCoverK_fqOut_square` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`. For the square component `V^δ ⊗ V^δ` of a special linear factor `a`
(instance `sqJ`, field data `SqData`):

* `sq_fix_zero`: `M^D = 0`;
* `sq_hom_zero`: every equivariant additive map from the trivial line, from the natural module of
  a factor or from its dual to `M` is zero. For the factor `a` this is `psi_hom_zero` (the image of
  `D` is `SL_n(L)`, which contains the transvections); for another factor `b`, the elements of `D`
  acting only through `b` act trivially on `M` but not on `V_b`, which is simple.

So the type images of `D(A_ρ)` are killed by every equivariant map to `M`.

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen

section Trv

variable {L : Type} [Field L] {n : ℕ}

theorem trv_mul_self (h2 : (2 : L) = 0) {i j : Fin n} (h : i ≠ j) :
    trv (K := L) i j * trv i j = 1 := by
  have hE : Matrix.single i j (1 : L) * Matrix.single i j 1 = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h1 h3 <;> simp_all
  have hEE : Matrix.single i j (1 : L) + Matrix.single i j 1 = 0 := by
    rw [← two_smul L, h2, zero_smul]
  simp only [trv, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, add_assoc]
  rw [hE, add_zero, hEE, add_zero]

/-- The transvection as an element of `SL_n`. -/
def trvGL (h2 : (2 : L) = 0) {i j : Fin n} (h : i ≠ j) : GL (Fin n) L :=
  ⟨trv i j, trv i j, trv_mul_self h2 h, trv_mul_self h2 h⟩

theorem trvGL_mem (h2 : (2 : L) = 0) {i j : Fin n} (h : i ≠ j) : trvGL h2 h ∈ slG L n := by
  refine MonoidHom.mem_ker.2 (Units.ext ?_)
  change (trv (K := L) i j).det = 1
  exact Matrix.det_transvection_of_ne i j h 1

theorem dualHom_trvGL (h2 : (2 : L) = 0) {i j : Fin n} (h : i ≠ j) :
    ((dualHom n (trvGL h2 h) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = trv j i := by
  change (((trvGL h2 h)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)ᵀ = _
  change (trv (K := L) i j)ᵀ = _
  simp [trv, Matrix.transpose_single]

end Trv

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (sqJ I a δ t₁ t₂).p]

local notation "𝒥" => sqJ I a δ t₁ t₂

omit hcI in
/-- **The transvections lie in the image**, for the natural module and for its dual. -/
theorem exists_trv (h2 : (2 : L) = 0) (S : SqData 𝒥 a L) {i j : Fin S.n} (hij : i ≠ j) (e : Bool) :
    ∃ g, rhoM 𝒥 S.ρ e g = trv i j ∧ rhoM 𝒥 S.ρ (!e) g = trv j i := by
  cases e
  · obtain ⟨g, hg⟩ := S.hsurj _ (trvGL_mem h2 hij)
    refine ⟨g, ?_, ?_⟩
    · simp [rhoM, hg, trvGL]
    · simp only [rhoM, Bool.not_false, ↓reduceIte, hg]
      exact dualHom_trvGL h2 hij
  · obtain ⟨g, hg⟩ := S.hsurj _ (trvGL_mem h2 hij.symm)
    refine ⟨g, ?_, ?_⟩
    · simp only [rhoM, ↓reduceIte, hg]
      exact dualHom_trvGL h2 hij.symm
    · simp [rhoM, hg, trvGL]

omit hcI in
/-- **No fixed vectors** in the square component. -/
theorem sq_fix_zero (h2 : (2 : L) = 0) (S : SqData 𝒥 a L) (v : Fin (𝒥).D → ZMod I.p)
    (hv : v ∈ fixM 𝒥) :
    v = 0 := by
  obtain ⟨X, rfl⟩ := (flatJ I a δ t₁ t₂).surjective v
  have hX : X = 0 := by
    refine psi_fixed_zero (f := S.f) S.hf (S.hU δ) (natMat 𝒥 a δ) (rhoM 𝒥 S.ρ δ) (S.hint δ)
      (by have := S.hn; omega) (fun i j hij => ?_) X fun g => ?_
    · obtain ⟨g, hg, -⟩ := exists_trv h2 S hij δ
      exact ⟨g, hg⟩
    · apply (flatJ I a δ t₁ t₂).injective
      have := hv g
      rwa [sqJ_repM] at this
  rw [hX, map_zero]

omit hcI in
/-- **No equivariant maps from the types** to the square component: the trivial line, the
natural modules of the factors and their duals. -/
theorem sq_hom_zero (h2 : (2 : L) = 0) (S : SqData 𝒥 a L) (hJ : (𝒥).Valid) (τ : Option (ℕ × Bool))
    (hτ : ∀ u, τ = some u → u.1 < (𝒥).t)
    (Y : (Fin ((𝒥).udim τ) → ZMod I.p) →+ (Fin (𝒥).D → ZMod I.p))
    (hY : ∀ (g : (𝒥).grp) x, Y ((((𝒥).kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
      (𝒥).repM g (Y x)) : Y = 0 := by
  rcases τ with _ | ⟨b, e⟩
  · -- the trivial line: the image consists of fixed vectors
    refine AddMonoidHom.ext fun x => ?_
    refine sq_fix_zero h2 S _ fun g => ?_
    rw [← hY]
    congr 1
    change ((1 : GL (Fin 1) (ZMod I.p)) : Matrix _ _ (ZMod I.p)) *ᵥ x = x
    simp
  by_cases hb : b = a
  · -- the factor `a`
    have hb' := hb.symm
    subst hb'
    let Y' : (Fin ((𝒥).d a) → ZMod I.p) →+ Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) :=
      (flatJ I a δ t₁ t₂).symm.toAddMonoidHom.comp Y
    have hY' : Y' = 0 := by
      refine psi_hom_zero (f := S.f) S.hf (S.hU δ) (S.hU e) (natMat 𝒥 a δ) (natMat 𝒥 a e)
        (rhoM 𝒥 S.ρ δ) (rhoM 𝒥 S.ρ e) (S.hint δ) (S.hint e) (by have := S.hn; omega)
        (xor e δ) (fun i j hij => ?_) Y' fun g x => ?_
      · obtain ⟨g, hg, hg'⟩ := exists_trv h2 S hij e
        refine ⟨g, hg, ?_⟩
        cases e <;> cases δ <;> first | simpa using hg | simpa using hg'
      · change (flatJ I a δ t₁ t₂).symm (Y _) = _
        rw [← kerTypeRep_eq_natMat, hY]
        obtain ⟨X, hX⟩ := (flatJ I a δ t₁ t₂).surjective (Y x)
        rw [← hX, sqJ_repM, AddEquiv.symm_apply_apply]
        change _ = natMat 𝒥 a δ g * (flatJ I a δ t₁ t₂).symm (Y x) * _
        rw [← hX, AddEquiv.symm_apply_apply]
    refine AddMonoidHom.ext fun x => ?_
    have := congrArg (fun F => F x) hY'
    simp only [Y', AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] at this
    have h0 : (flatJ I a δ t₁ t₂).symm (Y x) = 0 := this
    rw [AddMonoidHom.zero_apply]
    simpa using congrArg (flatJ I a δ t₁ t₂) h0
  · -- another factor: the elements acting only through `b` act trivially on `M`
    have hbt : b < (𝒥).t := hτ _ rfl
    have hfix : ∀ (g : (𝒥).grp) x, Y ((((𝒥).kerTypeRep (some (b, e)) g : GL _ _) :
        Matrix _ _ (ZMod I.p)) *ᵥ x) = Y x := by
      intro g x
      obtain ⟨g', hg', hgg'⟩ := exists_onlyB hJ b g
      rw [← kerTypeRep_congr e hgg', hY]
      obtain ⟨X, hX⟩ := (flatJ I a δ t₁ t₂).surjective (Y x)
      have h1 : natMat 𝒥 a δ g' = 1 := by
        have := hg' a (Ne.symm hb)
        simp [natMat, this]
      rw [← hX, sqJ_repM, h1]
      simp
    rcases W7Cogen.kerType_simple (𝒥) hJ (some (b, e)) hτ Y.ker (fun g w hw => by
        rw [AddMonoidHom.mem_ker] at hw ⊢
        rw [hfix, hw]) with h0 | h0
    · -- `Y` is injective: then `D` acts trivially on `V_b`, a contradiction
      obtain ⟨g, v, hv⟩ := kerType_nontrivial hJ hbt e
      refine absurd ?_ hv
      have : Y (((((𝒥).kerTypeRep (some (b, e)) g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ v) - v)
          = 0 := by rw [map_sub, hfix, sub_self]
      have h2 : _ ∈ Y.ker := this
      rw [h0, AddSubgroup.mem_bot, sub_eq_zero] at h2
      exact h2
    · exact AddMonoidHom.ext fun x => by
        have : x ∈ Y.ker := by rw [h0]; trivial
        exact this

end GroupIso.W20CogenSL
