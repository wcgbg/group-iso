import GroupIso.MatrixGroup.Nonalt.Family

/-!
# The symplectic groups modulo their centres are not alternating

`sp_nonalt`: for a nondegenerate alternating matrix `B` of size `a ≥ 64` over a finite field,
`Sp_a(K, B)/Z` is not alternating. The form `h(x, y) = xᵀ B y` has `ε = -1` and every vector is
isotropic, so a maximal totally isotropic subspace has dimension `a/2` (`exists_witt_hf` with
`d₀ = 1`), and the radicals of a hyperbolic family are isometries (`radX_isometry_mat`).
-/

namespace GroupIso.Deg2.R2b

open Matrix Module

variable {K : Type*} [Field K] {a : ℕ}

theorem cv_id (x : Fin a → K) : cv (RingHom.id K) x = x := rfl

theorem hf_id (B : Matrix (Fin a) (Fin a) K) (x y : Fin a → K) :
    hf (RingHom.id K) B x y = x ⬝ᵥ B *ᵥ y := rfl

/-- An alternating matrix (skew-symmetric with zero diagonal) gives an alternating form. -/
theorem dot_self_alt {B : Matrix (Fin a) (Fin a) K} (hskew : Bᵀ = -B) (hdiag : ∀ i, B i i = 0)
    (v : Fin a → K) : v ⬝ᵥ B *ᵥ v = 0 := by
  have hf : ∀ i j, v i * (B i j * v j) + v j * (B j i * v i) = 0 := by
    intro i j
    have : B j i = -B i j := by
      have := congrFun (congrFun hskew i) j
      simpa [transpose_apply] using this
    rw [this]; ring
  have h1 : v ⬝ᵥ B *ᵥ v = ∑ i, ∑ j, v i * (B i j * v j) := by
    simp [dotProduct, mulVec, Finset.mul_sum]
  rw [h1]
  have h2 : ∀ i j, v i * (B i j * v j) =
      (if i < j then v i * (B i j * v j) else 0) + (if j < i then v i * (B i j * v j) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp [hdiag]
    · simp [h, h.not_gt]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then v i * (B i j * v j) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact hf i j
  · simp

theorem sp_hsym {B : Matrix (Fin a) (Fin a) K} (hskew : Bᵀ = -B) (x y : Fin a → K) :
    hf (RingHom.id K) B y x = -1 * (RingHom.id K) (hf (RingHom.id K) B x y) := by
  rw [hf_id, hf_id, RingHom.id_apply, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose,
    hskew, neg_mulVec, dotProduct_neg]
  ring

theorem map_id_eq (M : Matrix (Fin a) (Fin a) K) : M.map (RingHom.id K) = M := by
  ext i j; rfl

/-- **The symplectic groups in dimension at least `64` are not alternating modulo their
centres.** -/
theorem sp_nonalt [Fintype K] {p f : ℕ} [Fact p.Prime] (hK : Fintype.card K = p ^ f)
    (hf1 : 1 ≤ f) (ha : 64 ≤ a) (B : Matrix (Fin a) (Fin a) K) (hBu : IsUnit B.det)
    (hskew : Bᵀ = -B) (hdiag : ∀ i, B i i = 0) (T : Subgroup (GL (Fin a) K))
    (hT : (T : Set (GL (Fin a) K)) =
      {g : GL (Fin a) K | (g : Matrix (Fin a) (Fin a) K)ᵀ * B * g = B}) :
    GroupIso.Deg2.IsNonalternating (↥T ⧸ Subgroup.center ↥T) := by
  have hε : (-1 : K) * -1 = 1 := by ring
  have hσε : (RingHom.id K) (-1) = -1 := rfl
  have hσ : ∀ c : K, (RingHom.id K) ((RingHom.id K) c) = c := fun _ => rfl
  have hsym := sp_hsym hskew
  have halt : ∀ v, hf (RingHom.id K) B v v = 0 := fun v => by
    rw [hf_id]; exact dot_self_alt hskew hdiag v
  -- a totally isotropic subspace of dimension `a/2`
  obtain ⟨W, hW, hWa⟩ := exists_witt_hf hsym 1 fun U hU => by
    have : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU; exact zero_ne_one hU
    obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    exact ⟨u, huU, hu0, halt u⟩
  obtain ⟨e, f', he, hfi, hd⟩ := exists_hyp_family hσ hBu hε hσε hsym
    (fun v => ⟨0, by rw [halt v]; simp⟩) W hW
  have hmem : ∀ {w : ℕ} (e : Fin w → Fin a → K) (he : IsoFam (RingHom.id K) B e)
      (S : Matrix (Fin w) (Fin w) K), IsSkew (RingHom.id K) (-1) S →
      radX (RingHom.id K) B e he S ∈ T := fun e he S hS => by
    rw [← SetLike.mem_coe, hT]
    have := radX_isometry_mat hε hsym he hS
    rwa [map_id_eq] at this
  obtain ⟨hw1, hw2⟩ := pairs_bounds ha (w := finrank K W) (by omega)
  exact nonalt_of_family hK hf1 hε hσε hσ hsym he hfi hd T (fun S hS _ => hmem e he S hS)
    (fun S hS _ => hmem f' hfi S hS) hw1 hw2

end GroupIso.Deg2.R2b
