import GroupIso.ThreeTensor.Alg4.LowShape
import GroupIso.ThreeTensor.Alg3.W7Cubic.Shape

/-!
# The annihilator of `W₂` kills a semisimple `M` whose types are composition factors of `W₂`

`cubic:low-presentation` (proof of `cubic:low-presentation`): "An element of the group algebra
annihilating `W₂` annihilates all its composition factors, and hence annihilates the semisimple
module `M`." Here for matrix representations `X_M`, `X_W` of a group `G` on `F^a` and `F^b`, in the
framework of `GroupIso.W7Cubic.SQ`:

* `gsum_mapDomain_mul`: `Σ_h c_h X(h g) = (Σ_h c_h X(h)) X(g)`;
* `gsum_eq_zero_of_factors`: if `M = F^a` is semisimple (every invariant subspace has an invariant
  complement) and every nonzero simple submodule of `M` is isomorphic to a simple subquotient of
  `W = F^b`, then `Σ_g c_g X_W(g) = 0` implies `Σ_g c_g X_M(g) = 0`. Proof: the vectors killed by
  every annihilator of `W` form an invariant subspace `Q`; a minimal nonzero invariant subspace of
  a complement of `Q` would be simple, isomorphic to a subquotient of `W`, hence killed
  (`W7Cubic.gact_sqIso`), so the complement is zero.
-/

namespace GroupIso.F4Cubic

open Matrix GroupIso.W7Cubic GroupIso.ThreeTensor.Alg4

variable {K G : Type*} [Field K] [Group G] {a b : ℕ}

/-- `Σ_h c_h X(h g) = (Σ_h c_h X(h)) X(g)` for a multiplicative `X`. -/
theorem gsum_mapDomain_mul (c : G →₀ K) (X : G → Matrix (Fin a) (Fin a) K)
    (hX : ∀ g h, X (g * h) = X g * X h) (g : G) :
    gsum (c.mapDomain (· * g)) X = gsum c X * X g := by
  unfold gsum
  rw [Finsupp.sum_mapDomain_index (h := fun g a => a • X g) (fun _ => zero_smul _ _)
    (fun _ _ _ => add_smul _ _ _)]
  simp only [hX, Finsupp.sum, Finset.sum_mul, smul_mul_assoc]

/-- **The annihilator of `W` kills a semisimple `M` whose simple submodules are composition
factors of `W`** (`cubic:low-presentation`). -/
theorem gsum_eq_zero_of_factors (Xm : G → Matrix (Fin a) (Fin a) K)
    (Xw : G → Matrix (Fin b) (Fin b) K) (hXm : ∀ g h, Xm (g * h) = Xm g * Xm h)
    (hXw : ∀ g h, Xw (g * h) = Xw g * Xw h)
    (hss : ∀ U : Submodule K (Fin a → K), Inv (fun g => Matrix.toLin' (Xm g)) U →
      ∃ U' : Submodule K (Fin a → K), Inv (fun g => Matrix.toLin' (Xm g)) U' ∧
        U ⊓ U' = ⊥ ∧ U ⊔ U' = ⊤)
    (hfac : ∀ S : Submodule K (Fin a → K), SQ (fun g => Matrix.toLin' (Xm g)) S ⊥ → S ≠ ⊥ →
      ∃ N P : Submodule K (Fin b → K), SQ (fun g => Matrix.toLin' (Xw g)) N P ∧
        SQIso (fun g => Matrix.toLin' (Xm g)) S ⊥ (fun g => Matrix.toLin' (Xw g)) N P)
    (c : G →₀ K) (hc : gsum c Xw = 0) : gsum c Xm = 0 := by
  classical
  let A : G → (Fin a → K) →ₗ[K] (Fin a → K) := fun g => Matrix.toLin' (Xm g)
  let Q : Submodule K (Fin a → K) :=
    { carrier := {v | ∀ c' : G →₀ K, gsum c' Xw = 0 → gsum c' Xm *ᵥ v = 0}
      add_mem' := fun {v w} hv hw c' hc' => by rw [mulVec_add, hv c' hc', hw c' hc', add_zero]
      zero_mem' := fun c' _ => mulVec_zero _
      smul_mem' := fun r v hv c' hc' => by rw [mulVec_smul, hv c' hc', smul_zero] }
  have hmemQ : ∀ v, v ∈ Q ↔ ∀ c' : G →₀ K, gsum c' Xw = 0 → gsum c' Xm *ᵥ v = 0 :=
    fun _ => Iff.rfl
  have hQinv : Inv A Q := by
    intro g v hv
    rw [hmemQ] at hv ⊢
    intro c' hc'
    show gsum c' Xm *ᵥ (Matrix.toLin' (Xm g) v) = 0
    rw [Matrix.toLin'_apply, mulVec_mulVec, ← gsum_mapDomain_mul c' Xm hXm g]
    exact hv _ (by rw [gsum_mapDomain_mul c' Xw hXw, hc', zero_mul])
  obtain ⟨Q', hQ'inv, hinf, hsup⟩ := hss Q hQinv
  have hQ' : Q' = ⊥ := by
    by_contra hne
    let T : Set (Submodule K (Fin a → K)) := {S | Inv A S ∧ S ≠ ⊥ ∧ S ≤ Q'}
    obtain ⟨S, ⟨hSinv, hSne, hSQ'⟩, hmin⟩ :=
      (wellFounded_lt (α := Submodule K (Fin a → K))).has_min T ⟨Q', hQ'inv, hne, le_rfl⟩
    have hsq : SQ A S ⊥ := by
      refine ⟨bot_le, hSinv, fun g x hx => ?_, fun X _ hXS hX => ?_⟩
      · rw [Submodule.mem_bot] at hx ⊢
        rw [hx, map_zero]
      · by_cases hX0 : X = ⊥
        · exact Or.inl hX0
        · right
          by_contra hXS'
          exact hmin X ⟨hX, hX0, hXS.trans hSQ'⟩ (lt_of_le_of_ne hXS hXS')
    obtain ⟨N, P, hNP, hiso⟩ := hfac S hsq hSne
    have hSQ : S ≤ Q := by
      intro v hv
      rw [hmemQ]
      intro c' hc'
      by_contra hcv
      obtain ⟨y, -, hyP⟩ := gact_sqIso hSinv hiso c' ⟨v, hv, by
        rw [gact_toLin', Submodule.mem_bot]
        exact hcv⟩
      apply hyP
      rw [gact_toLin']
      have e : (c'.sum fun g a => a • Xw g) = 0 := hc'
      rw [e, zero_mulVec]
      exact P.zero_mem
    apply hSne
    rw [eq_bot_iff, ← hinf]
    exact le_inf hSQ hSQ'
  have hQtop : Q = ⊤ := by
    rw [hQ', sup_bot_eq] at hsup
    exact hsup
  ext i j
  have h := (hmemQ (Pi.single j 1)).1 (hQtop ▸ Submodule.mem_top) c hc
  have h2 := congrFun h i
  rw [mulVec_single_one] at h2
  simpa using h2

end GroupIso.F4Cubic
