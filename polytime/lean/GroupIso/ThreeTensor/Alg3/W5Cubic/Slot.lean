import GroupIso.ThreeTensor.Alg3.CubicTgtValid
import GroupIso.ThreeTensor.Alg3.W5Cubic.TraceDual
import GroupIso.ThreeTensor.Alg3.W5Cubic.SlotBase

/-!
# The argument spaces of a target as natural modules of the cover

For `cubic:detection`: by `HeadInst.Valid.classical` (`tensor:removing-translations-action-kernel`, `tensor:cubic-targets-semisimple-comparison`) the natural modules `X_k` of a head instance are, through additive isomorphisms
`e_k`, the natural or dual modules of the factors of an explicit central product, with the same
transformations for `Ĥ` and for the cover `∏ G_i`. The argument `X_s^*` of a target slot `s`
(the dual of the slot module, on which `Ĥ` acts by the contragredient `contra (slotHom s)`) is
then a natural or dual module of the cover (`slot_cover`): for a dual slot it is `X_k` itself,
and for a natural slot it is the prime-field dual of `X_k`, identified with the dual (resp.
natural) module through the trace pairing (`exists_trace_dual`).

The natural action of the cover (`natActD_mul`, `natActD_one`, `natActD_not`), `mat_ext` and
`factor_field` are in `ThreeTensor/Alg3/W5Cubic/SlotBase.lean` (moved unchanged, so that
`FpStep.lean` does not import the head instances).
-/

namespace GroupIso.W5Cubic

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.W4Cubic GroupIso.Deg2

variable {y : HeadInst}

/-- The matrices over `F_p` of the action of the cover on `X_k`, transported through `e`. -/
noncomputable def coverMat (cp : CentralProductPres) {n : ℕ} (j : cp.ι) (d : Bool)
    (e : (Fin n → ZMod y.p) ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)) :
    cp.Cover →* Matrix (Fin n) (Fin n) (ZMod y.p) where
  toFun x := LinearMap.toMatrix' ((e.symm.toAddMonoidHom.comp
    ((Matrix.mulVecLin (Alg.natActD cp j d x)).toAddMonoidHom.comp e.toAddMonoidHom)).toZModLinearMap
      y.p)
  map_one' := by
    apply mat_ext
    intro v
    simp [LinearMap.toMatrix'_mulVec, natActD_one]
  map_mul' x x' := by
    apply mat_ext
    intro v
    simp [LinearMap.toMatrix'_mulVec, natActD_mul, ← Matrix.mulVec_mulVec]

theorem coverMat_mulVec (cp : CentralProductPres) {n : ℕ} (j : cp.ι) (d : Bool)
    (e : (Fin n → ZMod y.p) ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)) (x : cp.Cover)
    (v : Fin n → ZMod y.p) :
    e (coverMat (y := y) cp j d e x *ᵥ v) = Alg.natActD cp j d x *ᵥ e v := by
  simp [coverMat, LinearMap.toMatrix'_mulVec]

/-- **The argument `X_s^*` of a target slot is a natural or dual module of the cover.** For a
slot `s = (k, b)` there are matrices `N(x)` of the cover on `F_p^{dim X_k}`, a factor `j`, a bit
`b'` and an additive isomorphism `e'` onto `K_j^{n_j}` carrying `N(x)` to the natural (`b' =
false`) or dual action of `x`, such that the contragredient `contra (slotHom s)` of every `g ∈ Ĥ`
related to `x` on `X_k` is `N(x)`. -/
theorem slot_cover [Fact y.p.Prime] (cp : CentralProductPres) (hcp : cp.Valid y.p)
    {ρN : NatRep y}
    (fac : Fin y.natDims.length → cp.ι) (dual : Fin y.natDims.length → Bool)
    (e : ∀ k : Fin y.natDims.length,
      (Fin (y.nd k) → ZMod y.p) ≃+ (Fin (cp.factors[fac k]).n → (cp.factors[fac k]).K))
    (s : Slot) (hs : s.1 < y.natDims.length) :
    ∃ (N : cp.Cover →* Matrix (Fin (y.nd s.1)) (Fin (y.nd s.1)) (ZMod y.p)) (j : cp.ι) (b : Bool)
      (e' : (Fin (y.nd s.1) → ZMod y.p) ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)),
      (∀ x v, e' (N x *ᵥ v) = Alg.natActD cp j b x *ᵥ e' v) ∧
      ∀ g x, (∀ v, e ⟨s.1, hs⟩ (ρN s.1 g *ᵥ v) =
          ThreeTensor.Alg.LocInst.natAct cp (fac ⟨s.1, hs⟩) (dual ⟨s.1, hs⟩) x *ᵥ e ⟨s.1, hs⟩ v) →
        contra (slotHom y ρN s) g = N x := by
  set k : Fin y.natDims.length := ⟨s.1, hs⟩
  set Nk := coverMat (y := y) cp (fac k) (dual k) (e k)
  have hrel : ∀ g x, (∀ v, e k (ρN s.1 g *ᵥ v) =
      ThreeTensor.Alg.LocInst.natAct cp (fac k) (dual k) x *ᵥ e k v) → ρN s.1 g = Nk x := by
    intro g x h
    apply mat_ext
    intro v
    apply (e k).injective
    rw [h v]
    exact (coverMat_mulVec cp (fac k) (dual k) (e k) x v).symm
  obtain ⟨s₁, b⟩ := s
  cases b with
  | true =>
    refine ⟨Nk, fac k, dual k, e k, coverMat_mulVec cp (fac k) (dual k) (e k), fun g x h => ?_⟩
    rw [slotHom]
    simp only [↓reduceIte, contra_apply, inv_inv, Matrix.transpose_transpose]
    exact hrel g x h
  | false =>
    obtain ⟨hfin, hchar⟩ := factor_field cp hcp (fac k)
    obtain ⟨hFv, -⟩ := hcp.factors _ (List.getElem_mem (fac k).2)
    have : Fact (cp.factors[fac k]).field.p.Prime := ⟨hFv.field.prime⟩
    have : Fact (Irreducible (cp.factors[fac k]).field.toPoly) := ⟨hFv.field.irreducible⟩
    let _ : Fintype (cp.factors[fac k]).K := Fintype.ofFinite _
    obtain ⟨e', he'⟩ := exists_trace_dual (p := y.p) (K := (cp.factors[fac k]).K) (e k)
    refine ⟨contra Nk, fac k, !dual k, e', fun x w => ?_, fun g x h => ?_⟩
    · rw [contra_apply, natActD_not]
      exact he' _ _ (coverMat_mulVec cp (fac k) (dual k) (e k) x⁻¹) w
    · rw [slotHom]
      simp only [Bool.false_eq_true, ↓reduceIte, contra_apply]
      rw [← rho_inv_eq, ← rho_inv_eq Nk, hrel g x h]

end GroupIso.W5Cubic
