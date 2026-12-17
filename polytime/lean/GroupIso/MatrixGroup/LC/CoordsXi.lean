import GroupIso.MatrixGroup.LC.CoordsBasis

/-!
# `thm:large-component`, item 4: the coordinate matrix

`matrix:local-structural-input-its-construction`. After the greedy fold (`kBasis_final`: `a' = a` vectors `b_j` with `e b_j` a
`K'`-basis, and the `n` listed vectors `θ^i b_j` an `F_p`-basis of `X`), the coordinate matrix
`ξ = xiOf …` satisfies `B τ(ξ y) = e y` (`xi_key`), where `B` has the columns `e b_j` and
`τ : K → K'` is the field map `X ↦ ℓ`: the coordinates `ξ y` are the `K'`-coordinates of `e y` in
the basis `e b_j`, carried to `K` by `τ⁻¹`.
-/

namespace GroupIso.MatrixGroup.W3Coords

open Matrix Module GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

variable {n : ℕ} {K' : Type} [Field K'] [Algebra (ZMod p) K'] {a' : ℕ}
  {e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin a' → K')} {θ : FMat} {ℓ : K'} {f : ℕ}

/-- **The greedy basis**: `a' = a` vectors `b_j`, with `e b_j` a basis of `K'^{a'}` over `K'`,
and the `n` listed vectors `θ^i b_j` spanning `X`. -/
theorem kBasis_final (hθ : (M[n] θ) = scalM e ℓ)
    (hspan : Submodule.span (ZMod p) (Set.range fun i : Fin f => ℓ ^ (i : ℕ)) = ⊤)
    (hf : 0 < f) (hn : n = a' * f) :
    (kBasis p n f θ).1 = a' ∧ (kBasis p n f θ).2.length = n ∧
      spanVecs (decFp p) n (kBasis p n f θ).2 = ⊤ ∧
      ∃ b : Fin (kBasis p n f θ).1 → (Fin n → ZMod p),
        (∀ (j : Fin (kBasis p n f θ).1) (i : ℕ), i < f →
          (V[n] ((kBasis p n f θ).2.getD (j * f + i) [])) = (M[n] θ) ^ i *ᵥ b j) ∧
        LinearIndependent K' (fun j => e (b j)) ∧
        Submodule.span K' (Set.range fun j => e (b j)) = ⊤ := by
  obtain ⟨hlen, ⟨b, hb, hind⟩, hsp⟩ := kBasis_inv (e := e) hθ hspan hf
  have hsp' : spanVecs (decFp p) n (kBasis p n f θ).2 = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    rw [pi_eq_sum_univ y]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    have := hsp l l.2 l.2
    convert this using 2
    simp [Pi.single_apply, eq_comm]
  have htop : Submodule.span K' (Set.range fun j => e (b j)) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    have := (span_eq_comap hθ hspan hlen hb (e.symm v)).1 (hsp' ▸ Submodule.mem_top)
    rwa [LinearEquiv.apply_symm_apply] at this
  have hcard := (linearIndependent_iff_card_eq_finrank_span.1 hind)
  rw [Set.finrank, htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at hcard
  refine ⟨hcard, by rw [hlen, hcard, hn], hsp', b, hb, hind, htop⟩

/-- A matrix whose columns span `F_p^n` is invertible. -/
theorem isUnit_colsMatR {Sv : List FVec} (hlen : Sv.length = n)
    (hsp : spanVecs (decFp p) n Sv = ⊤) : IsUnit (M[n] (colsMatR n Sv)) := by
  refine Matrix.mulVec_surjective_iff_isUnit.1 fun y => ?_
  have hy : y ∈ LinearMap.range (M[n] (colsMatR n Sv)).mulVecLin := by
    have hle : spanVecs (decFp p) n Sv ≤ LinearMap.range (M[n] (colsMatR n Sv)).mulVecLin := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      refine ⟨Pi.single ⟨k, hlen ▸ hk⟩ 1, ?_⟩
      funext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]
      rw [decMat_colsMatR_apply]
      show (V[n] (Sv.getD k [])) i = (V[n] Sv[k]) i
      rw [List.getD_eq_getElem _ _ hk]
    exact hle (hsp ▸ Submodule.mem_top)
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, hx⟩

/-- A sum over `k < a f` as a double sum over `j < a`, `i < f`, with `k = j f + i`. -/
theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (a f : ℕ) (G : ℕ → M) :
    ∑ k ∈ Finset.range (a * f), G k = ∑ j : Fin a, ∑ i : Fin f, G (j * f + i) := by
  rw [← Fin.sum_univ_eq_sum_range G, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [finProdFinEquiv_apply_val]
  congr 1
  ring

/-- The coordinates of a unit vector in the basis `Sv` (an invertible matrix of columns). -/
theorem unitCoords_spec {Sv : List FVec} (hU : IsUnit (M[n] (colsMatR n Sv))) (l : Fin n) :
    (M[n] (colsMatR n Sv)) *ᵥ (V[n] ((unitCoords p n Sv).getD l [])) = Pi.single l 1 ∧
      WellFormedVec p 1 n ((unitCoords p n Sv).getD l []) := by
  rw [unitCoords, getD_map_range _ _ _ l.2, solveUnit]
  obtain ⟨z, hz⟩ : ∃ z, FpLA.solve p n n (colsMatR n Sv) (unitVec n l) = some z := by
    cases hs : FpLA.solve p n n (colsMatR n Sv) (unitVec n l) with
    | none =>
      refine absurd ?_ ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
      obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hU (V[n] (unitVec n l))
      exact ⟨x, hx⟩
    | some z => exact ⟨z, rfl⟩
  rw [hz, Option.getD_some]
  obtain ⟨h1, h2⟩ := FpLA.solve_some hz
  exact ⟨h1.trans (decVec_unitVec' n l), h2⟩

theorem colsMatR_mulVec_eq {Sv : List FVec} (v : Fin n → ZMod p) :
    (M[n] (colsMatR n Sv)) *ᵥ v = ∑ k : Fin n, v k • (V[n] (Sv.getD k [])) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [decMat_colsMatR_apply, mul_comm]

section Key

variable {poly : List ℕ} (τ : (coordField p poly).K →ₐ[ZMod p] K')

/-- The image under `τ` of a field element listed by coefficients. -/
theorem tau_dec (hτ : τ (AdjoinRoot.root (coordField p poly).toPoly) = ℓ) (c : FElt) {N : ℕ}
    (hN : c.length ≤ N) :
    τ ((coordField p poly).dec c) = ∑ i ∈ Finset.range N, ((c.getD i 0 : ℕ) : K') * ℓ ^ i := by
  rw [FqLA.dec_eq_sum_range c hN, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_natCast, map_pow, hτ]

/-- **The coordinate matrix on a unit vector.** -/
theorem xi_col (hθ : (M[n] θ) = scalM e ℓ)
    (hτ : τ (AdjoinRoot.root (coordField p poly).toPoly) = ℓ) {Sv : List FVec} {a : ℕ}
    (hn : n = a * f) (hU : IsUnit (M[n] (colsMatR n Sv))) {b : Fin a → (Fin n → ZMod p)}
    (hb : ∀ (j : Fin a) (i : ℕ), i < f →
      (V[n] (Sv.getD (j * f + i) [])) = (M[n] θ) ^ i *ᵥ b j) (l : Fin n) :
    ∑ j : Fin a, τ ((coordField p poly).dec (((xiOf p n f a Sv).getD j []).getD l [])) • e (b j) =
      e (Pi.single l 1) := by
  obtain ⟨hz, hwf⟩ := unitCoords_spec hU l
  set z := (unitCoords p n Sv).getD l []
  have hzN : ∀ k : Fin n, ((velt z k : ℕ) : ZMod p) = (V[n] z) k := fun _ => rfl
  have hentry : ∀ j : Fin a, (((xiOf p n f a Sv).getD j []).getD l []) =
      (List.range f).map fun i => velt z (j * f + i) := by
    intro j
    rw [xiOf, getD_map_range _ _ _ j.2, getD_map_range _ _ _ l.2]
  have hz' : z = (unitCoords p n Sv).getD l [] := rfl
  calc ∑ j : Fin a, τ ((coordField p poly).dec (((xiOf p n f a Sv).getD j []).getD l [])) • e (b j)
      = ∑ j : Fin a, ∑ i : Fin f, ((velt z (j * f + i) : ℕ) : ZMod p) • e ((M[n] θ) ^ (i : ℕ) *ᵥ b j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hentry, tau_dec τ hτ _ (N := f) (by simp), ← Fin.sum_univ_eq_sum_range,
          Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [getD_map_range _ _ _ i.2, hθ, ← scalM_pow, e_scalM_mulVec, mul_smul,
          Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    _ = e (∑ k ∈ Finset.range (a * f), ((velt z k : ℕ) : ZMod p) • (V[n] (Sv.getD k []))) := by
        rw [sum_range_mul_split, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb j i i.2, map_smul]
    _ = e ((M[n] (colsMatR n Sv)) *ᵥ (V[n] z)) := by
        rw [colsMatR_mulVec_eq, ← hn, ← Fin.sum_univ_eq_sum_range
          (fun k => ((velt z k : ℕ) : ZMod p) • (V[n] (Sv.getD k [])))]
        rfl
    _ = e (Pi.single l 1) := by rw [hz]

/-- **The coordinates in the basis `e b_j`.** `Σ_j τ((ξ y)_j) e b_j = e y`. -/
theorem xi_key (hθ : (M[n] θ) = scalM e ℓ)
    (hτ : τ (AdjoinRoot.root (coordField p poly).toPoly) = ℓ) {Sv : List FVec} {a : ℕ}
    (hn : n = a * f) (hU : IsUnit (M[n] (colsMatR n Sv))) {b : Fin a → (Fin n → ZMod p)}
    (hb : ∀ (j : Fin a) (i : ℕ), i < f →
      (V[n] (Sv.getD (j * f + i) [])) = (M[n] θ) ^ i *ᵥ b j) (y : Fin n → ZMod p) :
    ∑ j : Fin a, τ (coordMap (p := p) poly a n (xiOf p n f a Sv) y j) • e (b j) = e y := by
  have hcm : ∀ j : Fin a, coordMap (p := p) poly a n (xiOf p n f a Sv) y j =
      ∑ l : Fin n, (coordField p poly).dec (((xiOf p n f a Sv).getD j []).getD l []) *
        algebraMap (ZMod p) _ (y l) := fun j => rfl
  calc ∑ j : Fin a, τ (coordMap (p := p) poly a n (xiOf p n f a Sv) y j) • e (b j)
      = ∑ l : Fin n, y l • ∑ j : Fin a,
          τ ((coordField p poly).dec (((xiOf p n f a Sv).getD j []).getD l [])) • e (b j) := by
        simp only [hcm, map_sum, map_mul, AlgHom.commutes, Finset.sum_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm, mul_smul, algebraMap_smul]
    _ = ∑ l : Fin n, y l • e (Pi.single l 1) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [xi_col τ hθ hτ hn hU hb l]
    _ = e y := by
        simp_rw [← map_smul]
        rw [← map_sum]
        congr 1
        conv_rhs => rw [pi_eq_sum_univ y]
        refine Finset.sum_congr rfl fun l _ => ?_
        funext i
        simp [Pi.single_apply, eq_comm]

end Key

end GroupIso.MatrixGroup.W3Coords
