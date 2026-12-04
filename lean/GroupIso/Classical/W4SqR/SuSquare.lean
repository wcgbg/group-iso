import GroupIso.Classical.W4SqR.USquare

/-!
# The unitary group contains the special linear tensor square

Helper (wave 4, key `SqR`) for `GroupIso.Classical.su_square_contains_sl` (`family:su-square`).
`su_sl_le` is that statement with `LeviSquareDisjoint K (n / 2) c ⊤` unfolded.

Proof (the paper's argument, performed over `K`): `σ = Frob^c` with `c = log₂|K| / 2`
(`P6bDerTr.invol_eq_pow`), so the conjugate dual `E^{\bar *}` is `twistDualHom 2 m c true`. Choose
hyperbolic coordinates `V = E ⊕ E' ⊕ Z`, `m = ⌊n/2⌋`, `dim Z = n mod 2` (`exists_uCoords`). The
Levi `GL(m, K) × U_1` and the composition-disjointness of the Levi components put the class
projectors of `T`, hence the Levi torus `ρ(diag(α, β, γ))`, in `𝓔 = Span_K{g ⊗ g : g ∈ U}`
(`u_torus_mem`). The torus conjugates of the Hermitian block unipotents give every block unipotent
`1 + Q_a B P_b`, `1 + Q_b B P_a` (`UCoords.up_mem`; Hermitian matrices span `Mat(m, K)`), and those
of the root element `1 + nm (θ e_{kk}) e_{ks} e_{sk}` give the elementary matrices through `Z`
(`UCoords.z_mem`). These generate `SL_n(K)` (`UCoords.sl_mem`), so `g ⊗ g ∈ 𝓔` for all
`g ∈ SL_n(K)`.

All proved.
-/

namespace GroupIso.W4SqR

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- The involution of `F_{2^{2c}}` is `Frob^c`, `c = log₂|K| / 2`. -/
theorem invol_eq_frob {σ : K ≃+* K} (h1 : σ ≠ RingEquiv.refl K) (h2 : ∀ x, σ (σ x) = x) :
    ∀ x, σ x = x ^ 2 ^ (Nat.log 2 (Fintype.card K) / 2) := by
  let _ := ZMod.algebra K 2
  obtain ⟨-, hσp⟩ := P6bDerTr.invol_eq_pow (p := 2) σ h1 h2
  have hcard : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    rw [@Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rw [hcard, Nat.log_pow (by norm_num)]
  exact hσp

/-- **`envAlg_K(SL_n(K)) ≤ envAlg_K(U(σ, H))` on `T`** (`family:su-square`), with the Levi
composition-disjointness for `GL(⌊n/2⌋, K)` and the twist `c = log₂|K| / 2` unfolded. -/
theorem su_sl_le {n : ℕ} (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K)
    (hV : (ClForm.unitary σ H).Valid) (hS : (ClForm.unitary σ H).Stable)
    (hL : CompDisjoint (matRep (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype) ⊤
        (matRep ((twistDualHom 2 (n / 2) (Nat.log 2 (Fintype.card K) / 2) true).comp
          (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype
          (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype) ⊤
        (Cited.matPairRep (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype
          ((twistDualHom 2 (n / 2) (Nat.log 2 (Fintype.card K) / 2) true).comp
            (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype
          (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype) ⊤
        (Cited.matPairRep ((twistDualHom 2 (n / 2) (Nat.log 2 (Fintype.card K) / 2) true).comp
            (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype)
          ((twistDualHom 2 (n / 2) (Nat.log 2 (Fintype.card K) / 2) true).comp
            (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype
          ((twistDualHom 2 (n / 2) (Nat.log 2 (Fintype.card K) / 2) true).comp
            (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype)) ⊤
        (Cited.matPairRep ((twistDualHom 2 (n / 2) (Nat.log 2 (Fintype.card K) / 2) true).comp
            (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype)
          ((twistDualHom 2 (n / 2) (Nat.log 2 (Fintype.card K) / 2) true).comp
            (⊤ : Subgroup (GL (Fin (n / 2)) K)).subtype)) ⊤) :
    envAlg (sqRep (slG K n)) ≤ envAlg (sqRep (uG σ H)) := by
  have hn : 64 ≤ n := hS.1
  obtain ⟨X⟩ := exists_uCoords (m := n / 2) (r := n % 2) hV (by omega)
  obtain ⟨hσ1, hσ2, -, hdet⟩ := hV
  have hσ := invol_eq_frob hσ1 hσ2
  -- a moved element `μ`, the norm-one `λ = μ / σ(μ) ≠ 1`, and `θ` with `θ + σ(θ) = 1`
  obtain ⟨μ, hμ⟩ : ∃ μ : K, σ μ ≠ μ := by
    by_contra h
    push Not at h
    exact hσ1 (RingEquiv.ext h)
  have hμ0 : μ ≠ 0 := fun h => hμ (by rw [h, map_zero])
  have hσμ0 : σ μ ≠ 0 := fun h => hμ0 (by rw [← hσ2 μ, h, map_zero])
  have hμ1 : μ ≠ 1 := fun h => hμ (by rw [h, map_one])
  have hl : μ / σ μ * σ (μ / σ μ) = 1 := by
    rw [map_div₀, hσ2]; field_simp
  have hl1 : μ / σ μ ≠ 1 := fun h => hμ ((div_eq_one_iff_eq hσμ0).1 h).symm
  obtain ⟨d, hd⟩ := P6bDerTr.exists_trace_ne hσ1
  have hθ : d / (d + σ d) + σ (d / (d + σ d)) = 1 := by
    rw [map_div₀, map_add, hσ2, add_comm (σ d) d, ← add_div, div_self hd]
  -- the Levi torus, the block unipotents and the elementary matrices through `Z`
  have hT := u_torus_mem X hσ hσ2 hdet hl hl1 hL
  have hT' : ∀ α β γ : K, biMap (X.swap.blk (α • 1) (β • 1) (γ • 1))
      (X.swap.blk (α • 1) (β • 1) (γ • 1)) ∈ envAlg (sqRep (uG σ H)) := fun α β γ => by
    rw [X.swap_blk]; exact hT β α γ
  have hk₀ : 0 < n / 2 := by omega
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, rfl⟩
  have hg : ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
    have := (MonoidHom.mem_ker).1 g.2
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val this
  exact X.sl_mem (by omega) (uMon σ H) ⟨0, hk₀⟩ (X.up_mem hdet hσ2 hθ hT)
    (X.swap.up_mem hdet hσ2 hθ hT')
    (fun s c => (X.z_mem hdet hσ2 hθ hμ0 hμ1 hT ⟨0, hk₀⟩ s c).1)
    (fun s c => (X.z_mem hdet hσ2 hθ hμ0 hμ1 hT ⟨0, hk₀⟩ s c).2) _ hg

end GroupIso.W4SqR
