import GroupIso.GroupIsoSec.ModuleTransport.Mult

/-!
# At most `|Q|` isomorphism types of simple modules

`group:matching-sums-simple-modules`, in the proof of `group:module-transport`: "Every simple is a quotient of the
regular module, via `x ↦ xv` for any nonzero `v` in that simple. In any fixed composition series
of the regular module, the first term with nonzero image maps onto this quotient through its
simple grade. The series has length at most `|Q|`, which bounds the number of types."

We prove the bound without composition series. Let `S_1, …, S_N` be pairwise non-isomorphic
simple modules of a finite group `G` (simple summands of matrix representations, `SimpleProj`),
and `v_k ∈ S_k` nonzero. The map `Φ : K^G → S_1 × ⋯ × S_N`, `c ↦ (Σ_g c_g g v_k)_k`, is onto
(`exists_evalCoord_eq`): by induction on the set of coordinates, the kernel of the projection to
all coordinates but `j` either maps onto `S_j`, or `Φ_j` factors through the other coordinates and
gives a nonzero map `S_k → S_j` for some `k ≠ j`, which Schur's lemma makes an isomorphism. The
vectors `(0, …, v_k, …, 0)` are independent, so `N ≤ dim K^G = |G|`.
-/

namespace GroupIso.GroupIsoSec.ModAlg2

open GroupIso.GroupIsoSec.ModAlg Matrix Module

/-! ### The evaluation map -/

section Eval

variable {K : Type*} [Field K] {G : Type*} [Group G] [Fintype G] {a N : ℕ}
  (ψ : Fin N → (G →* Matrix (Fin a) (Fin a) K)) (v : Fin N → Fin a → K)

/-- The `k`-th coordinate of the evaluation map: `c ↦ Σ_g c_g ψ_k(g) v_k`. -/
def evalCoord (k : Fin N) : (G → K) →ₗ[K] (Fin a → K) where
  toFun c := ∑ g, c g • (ψ k g *ᵥ v k)
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

theorem evalCoord_apply (k : Fin N) (c : G → K) :
    evalCoord ψ v k c = ∑ g, c g • (ψ k g *ᵥ v k) := rfl

/-- Translating the coefficients by `h` multiplies the value by `ψ_k(h)`. -/
theorem evalCoord_shift (k : Fin N) (h : G) (c : G → K) :
    evalCoord ψ v k (fun g => c (h⁻¹ * g)) = ψ k h *ᵥ evalCoord ψ v k c := by
  rw [evalCoord_apply, evalCoord_apply, ← Equiv.sum_comp (Equiv.mulLeft h), Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec]

/-- The coefficients of the identity give `v_k`. -/
theorem evalCoord_single [DecidableEq G] (k : Fin N) :
    evalCoord ψ v k (Pi.single 1 1) = v k := by
  rw [evalCoord_apply, Finset.sum_eq_single (1 : G)]
  · simp
  · intro g _ hg
    simp [hg]
  · simp

/-- The values lie in any invariant subspace containing `v_k`. -/
theorem evalCoord_mem {S : Submodule K (Fin a → K)} (k : Fin N) (hS : Invariant (ψ k) S)
    (hv : v k ∈ S) (c : G → K) : evalCoord ψ v k c ∈ S :=
  Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hS g _ hv)

end Eval

/-- A projection acts as the identity on its range. -/
theorem mulVec_of_mem_range {K : Type*} [Field K] {a : ℕ} {E : Matrix (Fin a) (Fin a) K}
    (hE : E * E = E) {w : Fin a → K} (hw : w ∈ LinearMap.range (Matrix.toLin' E)) :
    E *ᵥ w = w := by
  obtain ⟨u, rfl⟩ := hw
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hE]

/-- Over a field, a linear map vanishing on the kernel of `f` factors through `f`. -/
theorem exists_comp_eq_of_ker_le {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] (f : V →ₗ[K] W)
    (g : V →ₗ[K] U) (hle : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ h : W →ₗ[K] U, ∀ x, h (f x) = g x := by
  obtain ⟨h, hh⟩ := LinearMap.exists_extend
    (((LinearMap.ker f).liftQ g hle).comp f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨h, fun x => ?_⟩
  have := LinearMap.congr_fun hh ⟨f x, LinearMap.mem_range_self f x⟩
  simpa using this

/-! ### The evaluation map is onto -/

section Onto

variable {K : Type*} [Field K] {G : Type*} [Group G] [Fintype G] {a N : ℕ}
  (ψ : Fin N → (G →* Matrix (Fin a) (Fin a) K)) (v : Fin N → Fin a → K)

/-- **The evaluation map is onto the product of the summands**, on any set `T` of coordinates:
by induction on `T`. -/
theorem exists_evalCoord_eq {E : Fin N → Matrix (Fin a) (Fin a) K}
    (hE : ∀ k, SimpleProj (ψ k) (E k))
    (hne : ∀ k l, k ≠ l → ¬ IsoSum (ψ k) (ψ l) (E k) (E l))
    (hv : ∀ k, v k ∈ LinearMap.range (Matrix.toLin' (E k))) (hv0 : ∀ k, v k ≠ 0)
    (T : Finset (Fin N)) :
    ∀ x : Fin N → Fin a → K, (∀ k ∈ T, x k ∈ LinearMap.range (Matrix.toLin' (E k))) →
      ∃ c, ∀ k ∈ T, evalCoord ψ v k c = x k := by
  classical
  induction T using Finset.induction_on with
  | empty => exact fun x _ => ⟨0, by simp⟩
  | @insert j T hj ih =>
  intro x hx
  -- the left ideal of the coefficients vanishing on `T`
  let L : Submodule K (G → K) :=
    { carrier := {c | ∀ k ∈ T, evalCoord ψ v k c = 0}
      add_mem' := fun {c d} hc hd k hk => by rw [map_add, hc k hk, hd k hk, add_zero]
      zero_mem' := fun k _ => map_zero _
      smul_mem' := fun r c hc k hk => by rw [map_smul, hc k hk, smul_zero] }
  let W := L.map (evalCoord ψ v j)
  have hWle : W ≤ LinearMap.range (Matrix.toLin' (E j)) := by
    rintro _ ⟨c, -, rfl⟩
    exact evalCoord_mem ψ v j (hE j).simple.1 (hv j) c
  have hWinv : Invariant (ψ j) W := by
    rintro q _ ⟨c, hc, rfl⟩
    refine ⟨fun g => c (q⁻¹ * g), fun k hk => ?_, evalCoord_shift ψ v j q c⟩
    rw [evalCoord_shift, hc k hk, Matrix.mulVec_zero]
  rcases (hE j).simple.2.2 W hWinv hWle with hW | hW
  · exfalso
    -- the coordinates in `T`
    let F : (G → K) →ₗ[K] (Fin N → Fin a → K) :=
      LinearMap.pi fun k => if k ∈ T then evalCoord ψ v k else 0
    have hF : ∀ c k, F c k = if k ∈ T then evalCoord ψ v k c else 0 := fun c k => by
      simp only [F, LinearMap.pi_apply]
      split_ifs <;> rfl
    have hle : LinearMap.ker F ≤ LinearMap.ker (evalCoord ψ v j) := by
      intro c hc
      have hcL : c ∈ L := fun k hk => by
        have := congrFun (LinearMap.mem_ker.1 hc) k
        simpa [hF, hk] using this
      have : evalCoord ψ v j c ∈ W := ⟨c, hcL, rfl⟩
      rw [hW] at this
      exact (Submodule.mem_bot K).1 this
    obtain ⟨h, hh⟩ := exists_comp_eq_of_ker_le F (evalCoord ψ v j) hle
    have hsingle : ∀ k ∈ T, ∀ w ∈ LinearMap.range (Matrix.toLin' (E k)),
        ∃ c, F c = Pi.single k w := by
      intro k hk w hw
      obtain ⟨c, hc⟩ := ih (Pi.single k w) fun k' _ => by
        rw [Pi.single_apply]
        split_ifs with h'
        · subst h'; exact hw
        · exact Submodule.zero_mem _
      refine ⟨c, funext fun k' => ?_⟩
      rw [hF]
      split_ifs with hk'
      · exact hc k' hk'
      · have hkk : k' ≠ k := fun h' => hk' (h' ▸ hk)
        rw [Pi.single_apply]
        simp [hkk]
    have hshift : ∀ (q : G) c, F (fun g => c (q⁻¹ * g)) = fun k => ψ k q *ᵥ F c k := by
      intro q c
      funext k
      rw [hF, hF]
      split_ifs
      · exact evalCoord_shift ψ v k q c
      · rw [Matrix.mulVec_zero]
    -- the maps from the summands in `T` to the summand `j`
    let X : Fin N → Matrix (Fin a) (Fin a) K := fun k =>
      LinearMap.toMatrix' (h ∘ₗ LinearMap.single K (fun _ : Fin N => Fin a → K) k ∘ₗ
        Matrix.toLin' (E k))
    have hX : ∀ k u, X k *ᵥ u = h (Pi.single k (E k *ᵥ u)) := fun k u => by
      simp only [X, LinearMap.toMatrix'_mulVec, LinearMap.coe_comp, Function.comp_apply,
        Matrix.toLin'_apply, LinearMap.single_apply]
    have hEw : ∀ k u, E k *ᵥ u ∈ LinearMap.range (Matrix.toLin' (E k)) := fun k u => ⟨u, rfl⟩
    have hmem : ∀ k ∈ T, X k ∈ HomP (ψ k) (ψ j) (E k) (E j) := by
      intro k hk
      have hXE : X k * E k = X k := matrix_eq_of_mulVec fun u => by
        rw [← Matrix.mulVec_mulVec, hX, hX, Matrix.mulVec_mulVec, (hE k).idem]
      have hEX : E j * X k = X k := matrix_eq_of_mulVec fun u => by
        rw [← Matrix.mulVec_mulVec]
        obtain ⟨c, hc⟩ := hsingle k hk _ (hEw k u)
        rw [hX, ← hc, hh]
        exact mulVec_of_mem_range (hE j).idem (evalCoord_mem ψ v j (hE j).simple.1 (hv j) c)
      refine ⟨by rw [hEX, hXE], fun q => matrix_eq_of_mulVec fun u => ?_⟩
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, hX, Matrix.mulVec_mulVec,
        (hE k).comm q, ← Matrix.mulVec_mulVec]
      obtain ⟨c, hc⟩ := hsingle k hk _ (hEw k u)
      have h1 : F (fun g => c (q⁻¹ * g)) = Pi.single k (ψ k q *ᵥ (E k *ᵥ u)) := by
        rw [hshift, hc]
        funext k'
        rw [Pi.single_apply, Pi.single_apply]
        split_ifs with h'
        · subst h'; rfl
        · exact Matrix.mulVec_zero _
      rw [← h1, hh, evalCoord_shift, ← hh, hc]
    -- one of them is nonzero
    have hδ : F (Pi.single 1 1) = ∑ k ∈ T, Pi.single k (v k) := by
      funext k
      rw [hF, Finset.sum_apply, evalCoord_single]
      simp only [Pi.single_apply, Finset.sum_ite_eq]
    have hsum : ∑ k ∈ T, X k *ᵥ v k = v j := by
      rw [← evalCoord_single ψ v j, ← hh, hδ, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hX, mulVec_of_mem_range (hE k).idem (hv k)]
    have hne0 : ∑ k ∈ T, X k *ᵥ v k ≠ 0 := by
      rw [hsum]
      exact hv0 j
    obtain ⟨k, hk, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have hkj : k ≠ j := fun h' => hj (h' ▸ hk)
    exact hne k j hkj ⟨X k, hmem k hk, fun h0 => hk0 (by rw [h0, Matrix.zero_mulVec])⟩
  · obtain ⟨c₁, hc₁⟩ := ih x fun k hk => hx k (Finset.mem_insert_of_mem hk)
    have hd : x j - evalCoord ψ v j c₁ ∈ W := by
      rw [hW]
      exact Submodule.sub_mem _ (hx j (Finset.mem_insert_self _ _))
        (evalCoord_mem ψ v j (hE j).simple.1 (hv j) c₁)
    obtain ⟨c₂, hc₂, he₂⟩ := hd
    refine ⟨c₁ + c₂, fun k hk => ?_⟩
    rw [map_add]
    rcases Finset.mem_insert.1 hk with rfl | hk
    · rw [he₂, add_sub_cancel]
    · rw [hc₁ k hk, hc₂ k hk, add_zero]

end Onto

/-- **At most `|G|` types** (`group:matching-sums-simple-modules`). Pairwise non-isomorphic simple summands of
representations of a finite group `G` number at most `|G|`. -/
theorem card_le_of_pairwise_not_isoSum {K : Type*} [Field K] {G : Type*} [Group G] [Fintype G]
    {a N : ℕ} (ψ : Fin N → (G →* Matrix (Fin a) (Fin a) K)) (E : Fin N → Matrix (Fin a) (Fin a) K)
    (hE : ∀ k, SimpleProj (ψ k) (E k))
    (hne : ∀ k l, k ≠ l → ¬ IsoSum (ψ k) (ψ l) (E k) (E l)) :
    N ≤ Fintype.card G := by
  classical
  have hex : ∀ k, ∃ w, w ∈ LinearMap.range (Matrix.toLin' (E k)) ∧ w ≠ 0 := fun k =>
    Submodule.exists_mem_ne_zero_of_ne_bot (hE k).simple.2.1
  choose v hv hv0 using hex
  let Φ : (G → K) →ₗ[K] (Fin N → Fin a → K) := LinearMap.pi fun k => evalCoord ψ v k
  let w : Fin N → (Fin N → Fin a → K) := fun k => Pi.single k (v k)
  have hw : ∀ k, w k ∈ LinearMap.range Φ := by
    intro k
    obtain ⟨c, hc⟩ := exists_evalCoord_eq ψ v hE hne hv hv0 Finset.univ (w k) fun k' _ => by
      simp only [w, Pi.single_apply]
      split_ifs with h'
      · subst h'; exact hv _
      · exact Submodule.zero_mem _
    exact ⟨c, funext fun k' => hc k' (Finset.mem_univ _)⟩
  have hli : LinearIndependent K w := Pi.linearIndependent_single_of_ne_zero hv0
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h1
  rw [← h1]
  calc finrank K (Submodule.span K (Set.range w)) ≤ finrank K (LinearMap.range Φ) :=
        Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hw))
    _ ≤ finrank K (G → K) := LinearMap.finrank_range_le Φ
    _ = Fintype.card G := Module.finrank_fintype_fun_eq_card K

end GroupIso.GroupIsoSec.ModAlg2
