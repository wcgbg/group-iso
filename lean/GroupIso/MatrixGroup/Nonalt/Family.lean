import GroupIso.MatrixGroup.Nonalt.Witt
import GroupIso.MatrixGroup.Nonalt.NonaltCrit

/-!
# Hyperbolic families and the nonalternating criterion

Elementary tools for `classical_nonalternating` (`transport:structural-guarantees-recursive-data`), for the form
`h(x, y) = σ(x)ᵀ G y` of `Hyp.lean`.

* `exists_hyp_family`: a totally isotropic subspace `W` with basis `e_1, …, e_w` has a dual
  family `f_1, …, f_w` (`h(e_i, f_j) = δ_ij`) that is itself totally isotropic, provided every
  value `h(v, v)` has the form `ε c + σ(c)`.
* `nonalt_of_family`: if the radicals `X_S` (`S` skew with zero diagonal) of `e` and of `f` lie
  in `T ≤ GL(a, K)`, and `10 w (w-1)/2 ≥ a² + 2`, `w (w-1)/2 ≥ 324`, then `T/Z(T)` is not
  alternating: `S ↦ X_S` embeds the elementary abelian group of the entries above the diagonal
  in `T`, meeting `Z(T)` trivially because `X_S` does not commute with a suitable `Y_R`
  (`radX_comm`).
-/

namespace GroupIso.Deg2.R2b

open Matrix Module

variable {K : Type*} [Field K] {a : ℕ} {σ : K →+* K} {G : Matrix (Fin a) (Fin a) K}

/-- **Hyperbolic families from totally isotropic subspaces.** -/
theorem exists_hyp_family (hσ : ∀ c, σ (σ c) = c) (hG : IsUnit G.det) {ε : K}
    (hε : ε * ε = 1) (hσε : σ ε = ε) (hsym : ∀ x y, hf σ G y x = ε * σ (hf σ G x y))
    (hdiag : ∀ v, ∃ c, hf σ G v v = ε * c + σ c)
    (W : Submodule K (Fin a → K)) (hW : ∀ x ∈ W, ∀ y ∈ W, hf σ G x y = 0) :
    ∃ e f : Fin (finrank K W) → Fin a → K, IsoFam σ G e ∧ IsoFam σ G f ∧ IsDual σ G e f := by
  let b := Module.finBasis K W
  let e : Fin (finrank K W) → Fin a → K := fun i => (b i : Fin a → K)
  have he : IsoFam σ G e := fun i j => hW _ (b i).2 _ (b j).2
  have hli : LinearIndependent K e := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  obtain ⟨f, hd⟩ := exists_dual hσ hG hli
  choose c hc using fun k => hdiag (f k)
  refine ⟨e, adjF σ G ε e f c, he, fun j k => ?_, adjF_dual he hd c⟩
  by_cases hjk : j = k
  · subst hjk
    rw [hf_adjF_self hsym he hd, hc j]
    ring
  · exact hf_adjF_ne hε hσε hsym he hd c hjk

/-- Extending a totally isotropic subspace by an isotropic vector of its orthogonal. -/
theorem ts_sup_span {ε : K} (hsym : ∀ x y, hf σ G y x = ε * σ (hf σ G x y))
    {W : Submodule K (Fin a → K)} (hW : ∀ x ∈ W, ∀ y ∈ W, hf σ G x y = 0) {u : Fin a → K}
    (hu : u ∈ orth σ G W) (huu : hf σ G u u = 0) :
    ∀ x ∈ W ⊔ K ∙ u, ∀ y ∈ W ⊔ K ∙ u, hf σ G x y = 0 := by
  have hu' : ∀ x ∈ W, hf σ G u x = 0 := fun x hx => by
    rw [hsym x u, mem_orth.1 hu x hx, map_zero, mul_zero]
  intro x hx y hy
  obtain ⟨x₁, hx₁, z₁, hz₁, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨y₁, hy₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 hz₁
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hz₂
  simp [hW x₁ hx₁ y₁ hy₁, mem_orth.1 hu x₁ hx₁, hu' y₁ hy₁, huu]

/-- **Witt index bound for a form `h`**: if every `d₀`-dimensional subspace contains an isotropic
vector `u ≠ 0`, some totally isotropic `W` has `a < 2 dim W + d₀`. -/
theorem exists_witt_hf {ε : K} (hsym : ∀ x y, hf σ G y x = ε * σ (hf σ G x y)) (d₀ : ℕ)
    (hext : ∀ U : Submodule K (Fin a → K), finrank K U = d₀ → ∃ u ∈ U, u ≠ 0 ∧ hf σ G u u = 0) :
    ∃ W : Submodule K (Fin a → K), (∀ x ∈ W, ∀ y ∈ W, hf σ G x y = 0) ∧
      a < 2 * finrank K W + d₀ := by
  have := exists_large_ts (K := K) (V := Fin a → K)
    (fun W => ∀ x ∈ W, ∀ y ∈ W, hf σ G x y = 0) (orth σ G) d₀
    (fun x hx y _ => by rw [(Submodule.mem_bot K).1 hx, hf_zero_left])
    (fun W _ => by rw [finrank_fin_fun]; exact finrank_orth W)
    (fun W hW U hU _ hd => by
      obtain ⟨u, huU, hu0, huu⟩ := hext U hd
      exact ⟨u, huU, hu0, ts_sup_span hsym hW (hU huU) huu⟩)
  simpa [finrank_fin_fun] using this

/-- The counting bounds for `w (w - 1)/2` pairs when `a ≤ 2 w + 2` and `a ≥ 64`. -/
theorem pairs_bounds {a w : ℕ} (ha : 64 ≤ a) (hw : a ≤ 2 * w + 2) :
    324 ≤ Fintype.card (Pairs w) ∧ a ^ 2 + 2 ≤ 10 * Fintype.card (Pairs w) := by
  have hc := two_mul_card_pairs w
  have hw31 : 31 ≤ w := by omega
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hc
  constructor
  · nlinarith
  · have : a ^ 2 ≤ (2 * (v + 1) + 2) ^ 2 := Nat.pow_le_pow_left hw 2
    nlinarith

/-- The witness matrix `R = E_ji - ε E_ij` (`i ≠ j`). -/
def witR (ε : K) {w : ℕ} (i j : Fin w) : Matrix (Fin w) (Fin w) K := fun r c =>
  if r = j ∧ c = i then 1 else if r = i ∧ c = j then -ε else 0

theorem witR_isSkew {ε : K} (hε : ε * ε = 1) (hσε : σ ε = ε) {w : ℕ} {i j : Fin w} (hij : i ≠ j) :
    IsSkew σ ε (witR ε i j) := by
  intro r c
  simp only [witR]
  split_ifs <;> simp_all

theorem witR_diag {ε : K} {w : ℕ} {i j : Fin w} (hij : i ≠ j) (r : Fin w) : witR ε i j r r = 0 := by
  simp only [witR]
  split_ifs with h1 h2
  · exact absurd (h1.2.symm.trans h1.1) hij
  · exact absurd (h2.1.symm.trans h2.2) hij
  · rfl

theorem witR_mul {ε : K} {w : ℕ} {i j : Fin w} (hij : i ≠ j) (S : Matrix (Fin w) (Fin w) K) :
    (witR ε i j * S) j j = S i j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · simp [witR]
  · intro b _ hb
    simp [witR, hb, hij.symm]
  · simp

variable [Fintype K]

/-- **The nonalternating criterion for a hyperbolic family.** -/
theorem nonalt_of_family {p f : ℕ} [Fact p.Prime] (hK : Fintype.card K = p ^ f) (hf1 : 1 ≤ f)
    {ε : K} (hε : ε * ε = 1) (hσε : σ ε = ε) (hσ : ∀ c, σ (σ c) = c)
    (hsym : ∀ x y, hf σ G y x = ε * σ (hf σ G x y)) {w : ℕ}
    {e f' : Fin w → Fin a → K} (he : IsoFam σ G e) (hfi : IsoFam σ G f')
    (hd : IsDual σ G e f') (T : Subgroup (GL (Fin a) K))
    (hmemE : ∀ S, IsSkew σ ε S → (∀ i, S i i = 0) → radX σ G e he S ∈ T)
    (hmemF : ∀ S, IsSkew σ ε S → (∀ i, S i i = 0) → radX σ G f' hfi S ∈ T)
    (hw : 324 ≤ Fintype.card (Pairs w)) (hwa : a ^ 2 + 2 ≤ 10 * Fintype.card (Pairs w)) :
    GroupIso.Deg2.IsNonalternating (↥T ⧸ Subgroup.center ↥T) := by
  classical
  let ι : Multiplicative (Pairs w → K) →* T :=
    { toFun := fun U => ⟨radX σ G e he (skewS σ ε (Multiplicative.toAdd U)),
        hmemE _ (skewS_isSkew hσε hε hσ _) (skewS_diag _)⟩
      map_one' := by
        apply Subtype.ext
        simp only [toAdd_one, skewS_zero, radX_zero, OneMemClass.coe_one]
      map_mul' := fun U V => by
        apply Subtype.ext
        simp only [toAdd_mul, skewS_add, Subgroup.coe_mul, radX_mul] }
  refine nonalternating_of_embedding hK hf1 T ι (fun U hU => ?_) hw hwa
  by_contra hne
  have hU0 : Multiplicative.toAdd U ≠ 0 := fun h => hne (by
    rw [← ofAdd_toAdd U, h, ofAdd_zero])
  obtain ⟨⟨⟨i, j⟩, hij⟩, hUp⟩ : ∃ q, Multiplicative.toAdd U q ≠ 0 := by
    by_contra h
    push Not at h
    exact hU0 (funext h)
  have hij' : i ≠ j := ne_of_lt hij
  set S := skewS σ ε (Multiplicative.toAdd U) with hS
  have hSij : S i j ≠ 0 := by rw [hS, skewS_apply_lt _ hij]; exact hUp
  let Y : T := ⟨radX σ G f' hfi (witR ε i j),
    hmemF _ (witR_isSkew hε hσε hij') (witR_diag hij')⟩
  have hcomm := Subgroup.mem_center_iff.1 hU Y
  have hc : radX σ G e he S * radX σ G f' hfi (witR ε i j) =
      radX σ G f' hfi (witR ε i j) * radX σ G e he S := by
    have := congrArg Subtype.val hcomm
    simp only [Subgroup.coe_mul] at this
    exact this.symm
  have hRS := radX_comm hε hsym he hfi hd hc
  have := witR_mul (ε := ε) hij' S
  rw [hRS, Matrix.zero_apply] at this
  exact hSij this.symm

end GroupIso.Deg2.R2b
