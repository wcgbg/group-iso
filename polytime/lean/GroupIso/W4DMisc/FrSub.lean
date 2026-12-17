import GroupIso.Deg2.Controlled

/-!
# Maps into a subspace

Linear algebra for the numerator and denominator of the instance of `transport:frames`
(`transport:actions-exact-quotient-changes`, `transport:frames`): `homSub S` is the subspace `Hom(E, S)` of matrices whose
columns lie in `S`; for `S = V ⊗ span(us)` it is spanned by the matrices with one column
`e_i ⊗ u` (`homSub_tensorLeft_span`). It is stable under right multiplication
(`mul_mem_homSub`) and under left multiplication by matrices preserving `S`
(`mul_mem_homSub_left`).
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 Matrix

variable {K : Type*} [Field K]

/-- `Hom(E, S)`: the matrices with columns in `S`. -/
def homSub {n : ℕ} (S : Submodule K (Fin n → K)) (e : ℕ) : Submodule K (Matrix (Fin n) (Fin e) K) where
  carrier := {X | ∀ j, (fun r => X r j) ∈ S}
  add_mem' hX hY j := S.add_mem (hX j) (hY j)
  zero_mem' _ := S.zero_mem
  smul_mem' k _ hX j := S.smul_mem k (hX j)

/-- The matrix with column `j` equal to `w` and the other columns zero. -/
def colX {n e : ℕ} (j : Fin e) : (Fin n → K) →ₗ[K] Matrix (Fin n) (Fin e) K where
  toFun w := Matrix.of fun r j' => if j' = j then w r else 0
  map_add' w w' := by ext r j'; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
  map_smul' k w := by
    ext r j'; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem eq_sum_colX {n e : ℕ} (X : Matrix (Fin n) (Fin e) K) :
    X = ∑ j, colX j (fun r => X r j) := by
  ext r j'
  simp [colX, Matrix.sum_apply]

theorem mul_mem_homSub {n e e' : ℕ} {S : Submodule K (Fin n → K)} {X : Matrix (Fin n) (Fin e) K}
    (hX : X ∈ homSub S e) (Y : Matrix (Fin e) (Fin e') K) : X * Y ∈ homSub S e' := by
  intro j
  have : (fun r => (X * Y) r j) = ∑ l, Y l j • fun r => X r l := by
    funext r; simp [Matrix.mul_apply, mul_comm]
  rw [this]
  exact S.sum_mem fun l _ => S.smul_mem _ (hX l)

theorem mul_mem_homSub_left {n e : ℕ} {S : Submodule K (Fin n → K)} {X : Matrix (Fin n) (Fin e) K}
    (hX : X ∈ homSub S e) (A : Matrix (Fin n) (Fin n) K) (hA : S.map (Matrix.toLin' A) ≤ S) :
    A * X ∈ homSub S e := by
  intro j
  have : (fun r => (A * X) r j) = A *ᵥ fun r => X r j := by
    funext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [this]
  exact hA ⟨_, hX j, by simp [Matrix.toLin'_apply]⟩

/-- `v ⊗ u` in Kronecker coordinates. -/
def pureT {a D : ℕ} (v : Fin a → K) (u : Fin D → K) : Fin (a * D) → K :=
  fun k => v (finProdFinEquiv.symm k).1 * u (finProdFinEquiv.symm k).2

/-- `u ↦ e_i ⊗ u`, linear. -/
def pureL {a D : ℕ} (i : Fin a) : (Fin D → K) →ₗ[K] (Fin (a * D) → K) where
  toFun u := pureT (Pi.single i 1) u
  map_add' u u' := by funext k; simp [pureT, mul_add]
  map_smul' t u := by funext k; simp [pureT]; ring

theorem pureT_eq_sum {a D : ℕ} (v : Fin a → K) (u : Fin D → K) :
    pureT v u = ∑ i, v i • pureL i u := by
  funext k
  simp only [pureT, pureL, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (finProdFinEquiv.symm k).1]
  · simp
  · intro b _ hb
    have : b ≠ k.divNat := by simpa using hb
    simp [this]
  · simp

/-- **`Hom(E, V ⊗ span(us))` is spanned by the matrices with one column `e_i ⊗ u`.** -/
theorem homSub_tensorLeft_span {a D e : ℕ} (us : Set (Fin D → K)) :
    homSub (tensorLeft a (Submodule.span K us)) e = Submodule.span K
      {X | ∃ (i : Fin a) (u : Fin D → K) (j : Fin e), u ∈ us ∧ X = colX j (pureL i u)} := by
  refine le_antisymm ?_ ?_
  · intro X hX
    rw [eq_sum_colX X]
    refine Submodule.sum_mem _ fun j _ => ?_
    have key : ∀ w ∈ tensorLeft a (Submodule.span K us), colX j w ∈ Submodule.span K
        {X | ∃ (i : Fin a) (u : Fin D → K) (j : Fin e), u ∈ us ∧ X = colX j (pureL i u)} := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨v, u, hu, rfl⟩ := hw
        have hpure : (fun k => v (finProdFinEquiv.symm k).1 * u (finProdFinEquiv.symm k).2) =
            pureT v u := rfl
        rw [hpure, pureT_eq_sum, map_sum]
        clear hpure
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul]
        refine Submodule.smul_mem _ _ ?_
        induction hu using Submodule.span_induction with
        | mem u hu => exact Submodule.subset_span ⟨i, u, j, hu, rfl⟩
        | zero => simp
        | add x y _ _ hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
        | smul t x _ hx => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hx
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul t x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    exact key _ (hX j)
  · rw [Submodule.span_le]
    rintro X ⟨i, u, j, hu, rfl⟩ j'
    by_cases hj : j' = j
    · subst hj
      have : (fun r => colX j' (pureL i u) r j') = pureL i u := by
        funext r; simp [colX]
      rw [this]
      exact Submodule.subset_span ⟨Pi.single i 1, u, Submodule.subset_span hu, rfl⟩
    · have : (fun r => colX j (pureL i u) r j') = 0 := by
        funext r; simp [colX, hj]
      rw [this]
      exact Submodule.zero_mem _

end GroupIso.W4DMisc
