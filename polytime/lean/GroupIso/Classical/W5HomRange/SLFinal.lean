import GroupIso.Classical.W5HomRange.SLTrans

/-!
# Maps from a basic module into a cubic module of one special linear factor

The special linear case of `GroupIso.Classical.odd_same_factor_hom_range` (`tensor:insertion-support`),
namespace `GroupIso.W5HomRange`: `same_factor_hom_range_linear`.

Let `D_k = SL_n(K)`, `p` odd, `n ≥ 5`, and `φ : S → T₁ ⊗ T₂ ⊗ T₃` a `D`-map, all four modules
natural, dual or twisted modules of the factor `k`. The coordinates `F a i j l` of `φ(e_a)` satisfy
the equations of the sign elements, signed swaps and transvections of `SL_n(K)`. Hence
(`SLCoef.lean`, `SLTrans.lean`) `F = α F_A + β F_B + γ F_C`, and a nonzero coefficient forces the
corresponding positions to carry a natural and a dual module with equal Frobenius twists, so that
`Σ_b e_b ⊗ e_b` is an invariant pairing tensor. Then `φ = α ι_A + β ι_B + γ ι_C` with
`ι_A(x) = x ⊗ P`, `ι_B(x) = κ₂(P ⊗ x)`, `ι_C(x) = κ₃(P ⊗ x)`, whose ranges lie in `J(T)`.

This is a coordinate computation in place of the paper's currying argument (`tensor:insertion-support`,
which reduces to the degree-two intertwiners of `family:finite-gl` and `family:odd-image`); it
uses no citation. It divides only by two, as the paper's argument does.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- A slot module acts through the matrix of its factor coordinate. -/
theorem sRep_apply_toLin' (k : Fin t) (r : ℕ) (d : Bool) (g : KProd K ns Fm) :
    sRep (Fm := Fm) p (k, r, d) g =
      Matrix.toLin' (tw p r d ((g k : (Fm k).derived) : GL (Fin (ns k)) K)) := by
  refine LinearMap.ext fun v => ?_
  rw [Matrix.toLin'_apply]
  rfl

/-- The pairing tensor is invariant for a natural and a dual module with the same twist. -/
theorem pairT_mem_invariants (k : Fin t) {r r' : ℕ} {d d' : Bool} (hd : d ≠ d')
    (hφ : ∀ c, iterateFrobenius K p r c = iterateFrobenius K p r' c) :
    pairT K (ns k) ∈ ((sRep (Fm := Fm) p (k, r, d)).tprod (sRep (Fm := Fm) p (k, r', d'))).invariants := by
  intro g
  rw [Representation.tprod_apply, sRep_apply_toLin', sRep_apply_toLin']
  exact map_pairT _ _ (tw_mul_transpose (Ne.symm hd) (fun c => (hφ c).symm) _)

theorem two_ne_zero_of_ne (hp : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K p] at this
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)

/-- **The special linear case of `odd_same_factor_hom_range`.** -/
theorem same_factor_hom_range_linear (hp : p ≠ 2) (k : Fin t) (hn : 5 ≤ ns k)
    (hL : Fm k = .linear) (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (φ : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K))))
    (hφ : ∀ g, φ ∘ₗ sRep (Fm := Fm) p (k, r₀, d₀) g =
      cubeRep (sRep (Fm := Fm) p (k, r₁, d₁)) (sRep (Fm := Fm) p (k, r₂, d₂))
        (sRep (Fm := Fm) p (k, r₃, d₃)) g ∘ₗ φ) :
    LinearMap.range φ ≤ pairingSub (sRep (Fm := Fm) p (k, r₁, d₁))
      (sRep (Fm := Fm) p (k, r₂, d₂)) (sRep (Fm := Fm) p (k, r₃, d₃)) := by
  have h2 := two_ne_zero_of_ne (K := K) hp
  -- the coordinate equations at every element of `SL_n(K)`
  set F : Fin (ns k) → Fin (ns k) → Fin (ns k) → Fin (ns k) → K := fun a i j l => cf i j l (φ (ev a)) with hFdef
  have hE : ∀ M : GL (Fin (ns k)) K, M ∈ slG K (ns k) → CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F M := by
    intro M hM
    have hMk : M ∈ (Fm k).derived := by rw [hL]; exact hM
    set g : KProd K ns Fm := Pi.mulSingle k ⟨M, hMk⟩
    have hgk : ((g k : (Fm k).derived) : GL (Fin (ns k)) K) = M := by simp [g]
    refine coef_eq _ _ _ _ φ (fun x => ?_)
    have := congrArg (fun f => f x) (hφ g)
    simp only [LinearMap.comp_apply, cubeRep, Representation.tprod_apply, sRep_apply_toLin',
      hgk] at this
    rw [Matrix.toLin'_apply] at this
    exact this
  have hS : ∀ x y : Fin (ns k), CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (sGL x y) :=
    fun x y => hE _ (sGL_mem x y)
  have hW : ∀ (x y : Fin (ns k)) (hxy : x ≠ y), CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (wGL hxy) :=
    fun x y hxy => hE _ (wGL_mem hxy)
  have hT : ∀ {x y : Fin (ns k)} (hxy : x ≠ y) (c : K),
      CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ F (tGL hxy c) := fun hxy c => hE _ (tGL_mem hxy c)
  -- three distinct indices
  set x₀ : Fin (ns k) := ⟨0, by omega⟩
  set y₀ : Fin (ns k) := ⟨1, by omega⟩
  set z₀ : Fin (ns k) := ⟨2, by omega⟩
  have hxy : x₀ ≠ y₀ := by simp [x₀, y₀, Fin.ext_iff]
  have hxz : x₀ ≠ z₀ := by simp [x₀, z₀, Fin.ext_iff]
  have hyz : y₀ ≠ z₀ := by simp [y₀, z₀, Fin.ext_iff]
  -- the closed form
  set α := F x₀ x₀ y₀ y₀
  set β := F x₀ y₀ x₀ y₀
  set γ := F x₀ y₀ y₀ x₀
  set δ' := F x₀ x₀ x₀ x₀ - α - β - γ
  have hcf : ∀ a i j l, F a i j l = model α β γ δ' a i j l :=
    closed_form h2 hn hS hW hxy
  have hα := alpha_cond hcf hxy hxz hyz (hT hxy)
  have hβ := beta_cond hcf hxy hxz hyz (hT hxy)
  have hγ := gamma_cond hcf hxy hxz hyz (hT hxy)
  -- the diagonal term vanishes
  have hG : CoefEq p r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃
      (fun a i j l => F a i j l - α * model 1 0 0 0 a i j l - β * model 0 1 0 0 a i j l -
        γ * model 0 0 1 0 a i j l) (tGL hxy 1) := by
    refine CoefEq.sub_smul (F' := model 0 0 1 0) γ (CoefEq.sub_smul (F' := model 0 1 0 0) β
      (CoefEq.sub_smul (F' := model 1 0 0 0) α (hT hxy 1) fun h => ?_) fun h => ?_) fun h => ?_
    · exact coefEq_FA (hα h).2 (hα h).1 _
    · exact coefEq_FB (hβ h).2 (hβ h).1 _
    · exact coefEq_FC (hγ h).2 (hγ h).1 _
  have hδ : δ' = 0 := delta_zero hxy (coefEq_congr (fun a i j l => by
    simp only [hcf, model]; split_ifs <;> ring) hG)
  have hF : ∀ a i j l, F a i j l = α * model 1 0 0 0 a i j l + β * model 0 1 0 0 a i j l +
      γ * model 0 0 1 0 a i j l := fun a i j l => by
    rw [hcf, hδ]; simp only [model]; split_ifs <;> ring
  -- hence `φ = α ι_A + β ι_B + γ ι_C`
  have hφeq : φ = α • insA K (ns k) + β • insB K (ns k) + γ • insC K (ns k) := by
    refine (Pi.basisFun K (Fin (ns k))).ext fun a => ?_
    rw [Pi.basisFun_apply]
    refine cf_ext fun i j l => ?_
    have := hF a i j l
    simp only [hFdef] at this
    rw [this]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul,
      insA_apply, insB_apply, insC_apply, cf_tmul_pairT, cf_kappa₂_pairT, cf_kappa₃_pairT,
      model]
    simp
  have hA : α ≠ 0 → LinearMap.range (insA K (ns k)) ≤ pairingSub (sRep (Fm := Fm) p (k, r₁, d₁))
      (sRep (Fm := Fm) p (k, r₂, d₂)) (sRep (Fm := Fm) p (k, r₃, d₃)) := fun h =>
    range_insA_le (sRep (Fm := Fm) p (k, r₁, d₁)) (sRep (Fm := Fm) p (k, r₂, d₂))
      (sRep (Fm := Fm) p (k, r₃, d₃)) (pairT_mem_invariants k (hα h).1.1 (hα h).1.2)
  have hB : β ≠ 0 → LinearMap.range (insB K (ns k)) ≤ pairingSub (sRep (Fm := Fm) p (k, r₁, d₁))
      (sRep (Fm := Fm) p (k, r₂, d₂)) (sRep (Fm := Fm) p (k, r₃, d₃)) := fun h =>
    range_insB_le (sRep (Fm := Fm) p (k, r₁, d₁)) (sRep (Fm := Fm) p (k, r₂, d₂))
      (sRep (Fm := Fm) p (k, r₃, d₃)) (pairT_mem_invariants k (hβ h).1.1 (hβ h).1.2)
  have hC : γ ≠ 0 → LinearMap.range (insC K (ns k)) ≤ pairingSub (sRep (Fm := Fm) p (k, r₁, d₁))
      (sRep (Fm := Fm) p (k, r₂, d₂)) (sRep (Fm := Fm) p (k, r₃, d₃)) := fun h =>
    range_insC_le (sRep (Fm := Fm) p (k, r₁, d₁)) (sRep (Fm := Fm) p (k, r₂, d₂))
      (sRep (Fm := Fm) p (k, r₃, d₃))
      (pairT_mem_invariants k (Ne.symm (hγ h).1.1) (fun c => ((hγ h).1.2 c).symm))
  rintro _ ⟨v, rfl⟩
  rw [hφeq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · by_cases h : α = 0
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hA h ⟨v, rfl⟩)
  · by_cases h : β = 0
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hB h ⟨v, rfl⟩)
  · by_cases h : γ = 0
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hC h ⟨v, rfl⟩)

end GroupIso.W5HomRange
