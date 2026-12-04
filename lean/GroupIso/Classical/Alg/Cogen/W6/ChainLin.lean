import GroupIso.Classical.Alg.Cogen.W4.FieldInst

/-!
# The chain injectives in the universal model: linear algebra of the coordinates

Helpers for `W5Cogen.univEmb_chain` (`family:representation-reduction`, with the chain injectives of
`family:chain-injectives`), namespace `GroupIso.W6Cogen`.

For an `F_p`-linear identification `e : F_p^d ≅ K^n` (the natural coordinates of a factor given by
a classical witness, `W4Cogen.witness_key`):

* `cM e Y`: the matrix over `F_p` of `Y ∈ Mat(n, K)`, `y ↦ e⁻¹ (Y e y)`; it is additive,
  multiplicative, injective, sends `c I` to `scalM e c`, and transports conjugation
  (`cM_conj`);
* `exists_trace_rep`: the functional `c ↦ (scalM e c)_{00}` is `Tr_{K/F_p}(μ c)` for some
  `μ ≠ 0` (nondegeneracy of the trace form);
* `hfac`, `trDef_eq`: `trDef F c = Tr_{K/F_p}(h_F c)` with `h_F = 1`, or `h_F = θ` with
  `θ + σθ = 1` for unitary factors; `h_F ≠ 0` in odd characteristic;
* `thSpan`, `factor_data`: for a valid instance and a classical witness, the span of the powers
  `θ_i^s`, `s < d_i`, of the computed primitive element is exactly the set of the `scalM e c`.
-/

namespace GroupIso.W6Cogen

open Matrix Module GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Coords GroupIso.Classical
  GroupIso.W4Cogen

/-! ### Matrices over `K` in the coordinates `e` -/

section Conj

variable {p : ℕ} [Fact p.Prime] {d n : ℕ} {K : Type} [Field K] [Algebra (ZMod p) K]
  (e : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin n → K))

/-- `Y ∈ Mat(n, K)` acting on `K^n`, as an `F_p`-linear map. -/
def mulVecL (Y : Matrix (Fin n) (Fin n) K) : (Fin n → K) →ₗ[ZMod p] (Fin n → K) where
  toFun v := Y *ᵥ v
  map_add' v w := Matrix.mulVec_add Y v w
  map_smul' r v := Matrix.mulVec_smul Y r v

/-- The matrix over `F_p` of `Y ∈ Mat(n, K)` in the coordinates `e`: `y ↦ e⁻¹ (Y e y)`. -/
noncomputable def cM (Y : Matrix (Fin n) (Fin n) K) : Matrix (Fin d) (Fin d) (ZMod p) :=
  LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ mulVecL Y ∘ₗ e.toLinearMap)

theorem cM_mulVec (Y : Matrix (Fin n) (Fin n) K) (y : Fin d → ZMod p) :
    cM e Y *ᵥ y = e.symm (Y *ᵥ e y) := by
  rw [← Matrix.toLin'_apply, cM, Matrix.toLin'_toMatrix']
  rfl

theorem e_cM_mulVec (Y : Matrix (Fin n) (Fin n) K) (y : Fin d → ZMod p) :
    e (cM e Y *ᵥ y) = Y *ᵥ e y := by
  rw [cM_mulVec, LinearEquiv.apply_symm_apply]

theorem cM_eq_of {Y : Matrix (Fin n) (Fin n) K} {M : Matrix (Fin d) (Fin d) (ZMod p)}
    (h : ∀ y, e (M *ᵥ y) = Y *ᵥ e y) : M = cM e Y :=
  mat_ext_mulVec' fun y => e.injective (by rw [h, e_cM_mulVec])

theorem cM_add (Y Z : Matrix (Fin n) (Fin n) K) : cM e (Y + Z) = cM e Y + cM e Z :=
  (cM_eq_of e fun y => by rw [add_mulVec, map_add, e_cM_mulVec, e_cM_mulVec, add_mulVec]).symm

theorem cM_zero : cM e (0 : Matrix (Fin n) (Fin n) K) = 0 :=
  (cM_eq_of e fun y => by rw [zero_mulVec, zero_mulVec, map_zero]).symm

theorem cM_mul (Y Z : Matrix (Fin n) (Fin n) K) : cM e (Y * Z) = cM e Y * cM e Z :=
  (cM_eq_of e fun y => by rw [← mulVec_mulVec, e_cM_mulVec, e_cM_mulVec, mulVec_mulVec]).symm

theorem cM_smul_one (c : K) : cM e (c • (1 : Matrix (Fin n) (Fin n) K)) = scalM e c :=
  scalM_eq_of e fun y => by
    rw [e_cM_mulVec, smul_one_eq_diagonal]
    funext k
    simp [mulVec_diagonal]

theorem cM_injective : Function.Injective (cM e : Matrix (Fin n) (Fin n) K → _) := by
  intro Y Z h
  refine mat_ext_mulVec' fun w => ?_
  obtain ⟨y, rfl⟩ := e.surjective w
  rw [← e_cM_mulVec, h, e_cM_mulVec]

/-- **Conjugation in coordinates**: if `A`, `B` act as `G`, `G'` in the coordinates `e`, then
`cM (G Y G') = A cM(Y) B`. -/
theorem cM_conj {A B : Matrix (Fin d) (Fin d) (ZMod p)} {G G' : Matrix (Fin n) (Fin n) K}
    (hA : ∀ y, e (A *ᵥ y) = G *ᵥ e y) (hB : ∀ y, e (B *ᵥ y) = G' *ᵥ e y)
    (Y : Matrix (Fin n) (Fin n) K) : cM e (G * Y * G') = A * cM e Y * B :=
  (cM_eq_of e fun y => by
    simp only [← Matrix.mulVec_mulVec, hA, e_cM_mulVec, hB]).symm

/-- `cM` as an additive map. -/
noncomputable def cMHom : Matrix (Fin n) (Fin n) K →+ Matrix (Fin d) (Fin d) (ZMod p) where
  toFun := cM e
  map_zero' := cM_zero e
  map_add' := cM_add e

/-- `cM` commutes with every scalar matrix `scalM e c`. -/
theorem cM_comm_scalM (Y : Matrix (Fin n) (Fin n) K) (c : K) :
    scalM e c * cM e Y = cM e Y * scalM e c := by
  rw [← cM_smul_one, ← cM_mul, ← cM_mul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-! ### The trace functional -/

variable [Finite K]

/-- `c ↦ (scalM e c)_{00}`, an `F_p`-linear functional on `K`. -/
noncomputable def f00 (hd : 0 < d) : K →ₗ[ZMod p] ZMod p where
  toFun c := scalM e c ⟨0, hd⟩ ⟨0, hd⟩
  map_add' c c' := by rw [scalM_add]; rfl
  map_smul' r c := by rw [scalM_smul]; rfl

/-- **The functional `(scalM e c)_{00}` is a twisted trace**: `(scalM e c)_{00} = Tr(μ c)` with
`μ ≠ 0`, by the nondegeneracy of the trace form of `K/F_p`. -/
theorem exists_trace_rep (hd : 0 < d) : ∃ μ : K, μ ≠ 0 ∧
    ∀ c : K, scalM e c ⟨0, hd⟩ ⟨0, hd⟩ = Algebra.trace (ZMod p) K (μ * c) := by
  have : Fintype K := Fintype.ofFinite K
  have : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  let B := Algebra.traceForm (ZMod p) K
  have hB : B.Nondegenerate := traceForm_nondegenerate (ZMod p) K
  let μ := (B.toDual hB).symm (f00 e hd)
  have hμ : ∀ c, Algebra.trace (ZMod p) K (μ * c) = f00 e hd c := fun c => by
    have := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) (f00 e hd) c
    rw [← this]
    rfl
  refine ⟨μ, fun h0 => ?_, fun c => (hμ c).symm⟩
  have h1 := hμ 1
  rw [h0, zero_mul, map_zero] at h1
  have h2 : f00 e hd 1 = 1 := by
    change scalM e (1 : K) ⟨0, hd⟩ ⟨0, hd⟩ = 1
    rw [scalM_one, Matrix.one_apply_eq]
  exact zero_ne_one (h1.trans h2)

end Conj

/-! ### The trace of the defining field -/

section Tr

variable {p : ℕ} [Fact p.Prime]

/-- The factor `h_F` of `trDef F c = Tr_{K/F_p}(h_F c)`: `θ` with `θ + σθ = 1` for unitary
factors, `1` otherwise. -/
noncomputable def hfac (F : ClFactor p) : F.K :=
  match F.form with
  | .unitary σ _ => halfElt σ
  | _ => 1

theorem trDef_eq (F : ClFactor p) (c : F.K) : trDef F c = trZ p F.K (hfac F * c) := by
  cases F with
  | mk K n form => cases form <;> simp [trDef, hfac]

theorem hfac_ne_zero (hp : p ≠ 2) (F : ClFactor p) : hfac F ≠ 0 := by
  cases F with
  | mk K n form =>
  cases form with
  | unitary σ H =>
    have h2 : (2 : K) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
      rw [CharP.cast_eq_zero_iff K p] at this
      have hp2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 this
      exact hp hp2
    intro h0
    have := P6bOddImg.halfElt_spec h2 σ
    simp only [hfac] at h0
    rw [h0, map_zero, add_zero] at this
    exact zero_ne_one this
  | _ => exact one_ne_zero

end Tr

/-! ### The span of the powers of `θ_i` -/

section Data

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The span of `θ_i^s`, `s < d_i`, for the computed primitive element `θ_i`. -/
noncomputable def thSpan (i : ℕ) : Submodule (ZMod I.p) (Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) :=
  Submodule.span (ZMod I.p)
    (Set.range fun s : Fin (I.d i) => decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) ^ (s : ℕ))

/-- **The data of a factor from a classical witness**: the natural coordinates `e` intertwine the
action, `d_i > 0`, `θ_i` is a scalar of `K_i` in the coordinates `e`, and the span of the powers of
`θ_i` is exactly the set of the scalars `scalM e c`, `c ∈ K_i`. -/
theorem factor_data (hI : I.Valid) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) (i : Fin I.t) :
    letI := ZMod.algebra (Fs i).K I.p
    ∃ e : (Fin (I.d i) → ZMod I.p) ≃ₗ[ZMod I.p] (Fin (Fs i).n → (Fs i).K),
      (∀ (g : ClProd Fs) (y : Fin (I.d i) → ZMod I.p),
        e (((I.natGL i (Φ g) : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ y) =
          ((ClProd.nat Fs i g : GL _ _) : Matrix _ _ _) *ᵥ e y) ∧
      0 < I.d i ∧ 0 < (Fs i).n ∧
      (∃ ℓ : (Fs i).K, decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) = scalM e ℓ) ∧
      (∀ c : (Fs i).K, scalM e c ∈ thSpan I i) ∧
      (∀ X ∈ thSpan I i, ∃ c : (Fs i).K, X = scalM e c) := by
  let _ := ZMod.algebra (Fs i).K I.p
  obtain ⟨e, hC, hint, hV, hn, hd, -, ℓ, τ, -, hθ, hτ, -, -⟩ := witness_key I hI hw i.2
  have hdpos : 0 < I.d i := hC.n_pos
  have hnpos : 0 < (Fs i).n := hC.pos
  refine ⟨e, hint, hdpos, hnpos, ⟨ℓ, hθ⟩, ?_, ?_⟩
  · -- every scalar is a polynomial in `ℓ` of degree `< deg L_i ≤ d_i`
    intro c
    have : Fact (Irreducible (coordField I.p (iPoly I i)).toPoly) := ⟨hV.irreducible⟩
    set F := coordField I.p (iPoly I i)
    have hrankL : Module.finrank (ZMod I.p) F.K = F.deg := by
      rw [Module.finrank_eq_card_basis (GroupIso.FqLA.powBasis hV), Fintype.card_fin]
    have hrankK : Module.finrank (ZMod I.p) (Fs i).K = F.deg := by
      have h1 := hC.n_eq
      rw [hd, hn] at h1
      exact (Nat.eq_of_mul_eq_mul_left hnpos h1).symm
    have hτi : Function.Injective τ.toLinearMap := τ.toRingHom.injective
    have : FiniteDimensional (ZMod I.p) F.K := Module.finite_of_finrank_pos (by
      rw [hrankL]; exact hV.deg_pos)
    have : FiniteDimensional (ZMod I.p) (Fs i).K := Module.Finite.of_finite
    have hτs : Function.Surjective τ.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hrankL.trans hrankK.symm)).1 hτi
    obtain ⟨x, rfl⟩ := hτs c
    have hdeg : F.deg ≤ I.d i := by
      rw [hd, hn]; exact Nat.le_mul_of_pos_left _ hnpos
    have hx := (GroupIso.FqLA.powBasis hV).sum_repr x
    rw [← hx]
    simp only [AlgHom.toLinearMap_apply, map_sum, map_smul, GroupIso.FqLA.powBasis_apply, map_pow]
    have hsum : ∀ (s : Finset (Fin F.deg)) (f : Fin F.deg → (Fs i).K),
        scalM e (∑ k ∈ s, f k) = ∑ k ∈ s, scalM e (f k) := fun s f => map_sum (scalLin e) f s
    rw [hτ, hsum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [scalM_smul, scalM_pow, ← hθ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, lt_of_lt_of_le k.2 hdeg⟩, rfl⟩)
  · intro X hX
    have hle : thSpan I i ≤ LinearMap.range (scalLin e) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, rfl⟩
      exact ⟨ℓ ^ (s : ℕ), by rw [hθ]; exact scalM_pow e ℓ s⟩
    obtain ⟨c, hc⟩ := hle hX
    exact ⟨c, hc.symm⟩

end Data

end GroupIso.W6Cogen
