import GroupIso.MatrixGroup.LC.LinkDec

/-!
# The natural matrices are well formed

`LCLink.natMat_spec` decodes the natural matrices computed by `LCLink.natMat`; here
`natMat_rows` (the first half of that proof: every row solves its system) gives that they are
well-formed matrices over the presented field (`natMat_wf`), as `ClassicalFactor.Valid` requires
of the listed generators. Not a numbered environment; all proved.
-/

namespace GroupIso.W6R4

open Matrix GroupIso.MatrixGroup GroupIso.MatrixGroup.LC GroupIso.MatrixGroup.LCLink
  GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg
open GroupIso.MTC.Alg (rd addE scaleE mulE dotE entry colL)

variable {p : ℕ} {poly : List ℕ}

/-- Every row of the natural matrix solves its system (from the proof of `LCLink.natMat_spec`). -/
theorem natMat_rows (hF : (coordField p poly).Valid) {a N : ℕ} {ξ X : FMat}
    (hX : ∀ i j, ((X.getD i []).getD j []).length ≤ 1)
    {g : Matrix (Fin a) (Fin a) (coordField p poly).K}
    (hg : ∀ y, coordMap poly a N ξ (decMat (decFp p) N N X *ᵥ y) = g *ᵥ coordMap poly a N ξ y) :
    ∀ r : Fin a, ∃ v, FqLA.solve (coordField p poly) N a (transposeL a N ξ)
      ((xiMul (coordField p poly) a N ξ X).getD r []) = some v := by
  have hX' : decMat (coordField p poly).dec N N X =
      (decMat (decFp p) N N X).map (algebraMap (ZMod p) (coordField p poly).K) := by
    ext i j
    simp only [decMat, Matrix.map_apply]
    exact dec_of_length_le_one _ (hX i j)
  -- `Ξ X' = g Ξ`
  have hmat : decMat (coordField p poly).dec a N ξ * decMat (coordField p poly).dec N N X =
      g * decMat (coordField p poly).dec a N ξ := by
    ext r l
    have h := congrFun (hg (Pi.single l 1)) r
    simp only [coordMap] at h
    have h1 : (fun k => algebraMap (ZMod p) (coordField p poly).K
        ((decMat (decFp p) N N X *ᵥ Pi.single l 1) k)) =
        decMat (coordField p poly).dec N N X *ᵥ Pi.single l 1 := by
      rw [hX', Matrix.mulVec_single_one, Matrix.mulVec_single_one]
      rfl
    have h2 : (fun k => algebraMap (ZMod p) (coordField p poly).K
        ((Pi.single l (1 : ZMod p) : Fin N → ZMod p) k)) = Pi.single l 1 := by
      funext k
      by_cases hk : k = l
      · subst hk; simp
      · simp [hk]
    rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at h
    exact h
  have hxi := decMat_xiMul hF a N ξ X
  -- each row is solved
  intro r
  cases h : FqLA.solve (coordField p poly) N a (transposeL a N ξ)
      ((xiMul (coordField p poly) a N ξ X).getD r []) with
  | none =>
    exfalso
    refine (FqLA.solve_eq_none_iff hF _ _ _ _).1 h ⟨fun r' => g r r', ?_⟩
    funext l
    rw [decMat_transposeL]
    have := congrFun (congrFun hmat r) l
    rw [← hxi] at this
    simp only [decVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [show (decMat (coordField p poly).dec a N (xiMul (coordField p poly) a N ξ X)) r l =
      (coordField p poly).dec (((xiMul (coordField p poly) a N ξ X).getD r []).getD l [])
      from rfl] at this
    rw [this, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r' _ => mul_comm _ _
  | some v => exact ⟨v, rfl⟩

/-- **The natural matrices are well formed.** -/
theorem natMat_wf (hF : (coordField p poly).Valid) {a N : ℕ} {ξ X : FMat}
    (hX : ∀ i j, ((X.getD i []).getD j []).length ≤ 1)
    {g : Matrix (Fin a) (Fin a) (coordField p poly).K}
    (hg : ∀ y, coordMap poly a N ξ (decMat (decFp p) N N X *ᵥ y) = g *ᵥ coordMap poly a N ξ y) :
    WellFormedMat p (coordField p poly).deg a a (natMat (coordField p poly) a N ξ X) := by
  have hrow := natMat_rows hF hX hg
  refine ⟨by simp [natMat], fun r hr => ?_⟩
  simp only [natMat, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  obtain ⟨v, hv⟩ := hrow ⟨i, hi⟩
  rw [hv, Option.getD_some]
  unfold FqLA.solve at hv
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 hv
  exact FqLA.wellFormed_collapse hF a u

end GroupIso.W6R4
