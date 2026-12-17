import GroupIso.Classical.Alg.Cogen.W20.SymH1
import GroupIso.Classical.Alg.Cogen.W20.SymSpan

/-!
# The representation on the flattened coordinates, and `H^1` on the natural square

Helpers for `W19CogenTy.twoTargetFacts_symOut` (`family:binary-acyclic`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSpO`:

* `conjGL`: a representation by additive endomorphisms of `A`, transported to `F_p^N` along an
  additive bijection `U : F_p^N ≃ A`, as a matrix representation;
* `sqActEnd`: `g ↦ (A ↦ ρ(g) A ρ(g)ᵀ)` on both copies, as a homomorphism to `AddMonoid.End`;
* `conjRepZ_nat_h1`: `H^1(D, T/A) = 0` for the natural module of a symplectic factor of
  `D = ∏ D_i` (inflation from the factor, `sp_TA_h1`).
-/

namespace GroupIso.W20CogenSpO

open Matrix GroupIso.Classical

section ConjGL

variable {G : Type*} [Group G] {p N : ℕ} {A : Type*} [AddCommGroup A]

/-- The linear map `U⁻¹ ∘ σ(g) ∘ U`. -/
noncomputable def conjLin (U : (Fin N → ZMod p) ≃+ A) (σ : G →* AddMonoid.End A) (g : G) :
    (Fin N → ZMod p) →ₗ[ZMod p] (Fin N → ZMod p) :=
  (U.symm.toAddMonoidHom.comp ((σ g).comp U.toAddMonoidHom)).toZModLinearMap p

theorem conjLin_apply (U : (Fin N → ZMod p) ≃+ A) (σ : G →* AddMonoid.End A) (g : G)
    (v : Fin N → ZMod p) : conjLin U σ g v = U.symm (σ g (U v)) := rfl

theorem conjLin_mul (U : (Fin N → ZMod p) ≃+ A) (σ : G →* AddMonoid.End A) (g h : G) :
    conjLin U σ (g * h) = conjLin U σ g ∘ₗ conjLin U σ h := by
  refine LinearMap.ext fun v => ?_
  show U.symm (σ (g * h) (U v)) = U.symm (σ g (U (U.symm (σ h (U v)))))
  rw [AddEquiv.apply_symm_apply, map_mul]
  rfl

theorem conjLin_one (U : (Fin N → ZMod p) ≃+ A) (σ : G →* AddMonoid.End A) :
    conjLin U σ 1 = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  show U.symm (σ 1 (U v)) = v
  rw [map_one]
  exact U.symm_apply_apply v

/-- **The transported matrix representation** `g ↦ U⁻¹ σ(g) U`. -/
noncomputable def conjGL (U : (Fin N → ZMod p) ≃+ A) (σ : G →* AddMonoid.End A) :
    G →* GL (Fin N) (ZMod p) where
  toFun g := ⟨LinearMap.toMatrix' (conjLin U σ g), LinearMap.toMatrix' (conjLin U σ g⁻¹),
    by rw [← LinearMap.toMatrix'_comp, ← conjLin_mul, mul_inv_cancel, conjLin_one,
      LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, ← conjLin_mul, inv_mul_cancel, conjLin_one,
      LinearMap.toMatrix'_id]⟩
  map_one' := by
    ext1
    simp only [conjLin_one, LinearMap.toMatrix'_id, Units.val_one]
  map_mul' g h := by
    ext1
    simp only [Units.val_mul, conjLin_mul, LinearMap.toMatrix'_comp]

theorem conjGL_mulVec (U : (Fin N → ZMod p) ≃+ A) (σ : G →* AddMonoid.End A) (g : G)
    (v : Fin N → ZMod p) :
    ((conjGL U σ g : GL _ _) : Matrix (Fin N) (Fin N) (ZMod p)) *ᵥ v = U.symm (σ g (U v)) := by
  change LinearMap.toMatrix' (conjLin U σ g) *ᵥ v = _
  rw [LinearMap.toMatrix'_mulVec, conjLin_apply]

theorem conjGL_apply (U : (Fin N → ZMod p) ≃+ A) (σ : G →* AddMonoid.End A) (g : G)
    (v : Fin N → ZMod p) :
    U (((conjGL U σ g : GL _ _) : Matrix (Fin N) (Fin N) (ZMod p)) *ᵥ v) = σ g (U v) := by
  rw [conjGL_mulVec, AddEquiv.apply_symm_apply]

end ConjGL

/-- `g ↦ (A ↦ ρ(g) A ρ(g)ᵀ)` on both copies. -/
noncomputable def sqActEnd {G L : Type*} [Group G] [CommRing L] {n : ℕ}
    (ρ : G →* GL (Fin n) L) :
    G →* AddMonoid.End (Matrix (Fin n) (Fin n) L × Matrix (Fin n) (Fin n) L) where
  toFun g := sqActHom ((ρ g : GL _ _) : Matrix _ _ L)
  map_one' := by
    refine AddMonoidHom.ext fun A => ?_
    show sqActHom _ A = A
    simp [sqActHom]
  map_mul' g h := by
    refine AddMonoidHom.ext fun A => ?_
    show sqActHom _ A = sqActHom _ (sqActHom _ A)
    simp [sqActHom, Matrix.mul_assoc, Matrix.transpose_mul]

/-- **`H^1(D, T/A) = 0` for the natural module of a symplectic factor** of `D = ∏_j D_j`
(`sp_TA_h1`, inflated from the factor `i` by `h1QuotZero_of_actsThrough'`). -/
theorem conjRepZ_nat_h1 {p t : ℕ} [Fact p.Prime] (hp : p = 2) (Fs : Fin t → ClFactor p)
    (hst : ClProd.Stable Fs) (i : Fin t) (J : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)
    (hJ : (Fs i).form = .symplectic J) :
    H1QuotZero (conjRepZ (ClProd.nat Fs i)) ⊤
      (altSub : Submodule (Fs i).K (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)).toAddSubgroup := by
  subst hp
  have hperf : IsPerfect (ClProd Fs) := isPerfect_pi fun j =>
    (Cited.steinberg81_derived_perfect_centralExt_split (Fs j).form (hst j).1 (Or.inl (hst j).2)).1
  refine h1QuotZero_of_actsThrough' Fs i hperf _ (fun g hg => ?_) (fun g x hx => ?_) ?_
  · refine LinearMap.ext fun X => ?_
    simp [conjRepZ, ClProd.nat, hg]
  · rw [conjRepZ_apply]
    exact P6bC2BA.sqRep_altSub_le (Fs i).form.derived (g i) hx
  · refine h1QuotZero_congr_ring (sqRep (Fs i).form.derived) _ (fun g X => ?_) ?_
    · simp [conjRepZ, ClProd.nat, sqRep]
    · have hV : (ClForm.symplectic J).Valid := hJ ▸ (hst i).1
      have hS : (ClForm.symplectic J).Stable := hJ ▸ (hst i).2
      rw [hJ]
      exact sp_TA_h1 J hV hS

end GroupIso.W20CogenSpO
