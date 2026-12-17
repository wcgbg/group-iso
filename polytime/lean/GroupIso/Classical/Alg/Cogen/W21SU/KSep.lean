import GroupIso.Classical.Alg.Cogen.W21SU.SqNontriv
import GroupIso.Classical.Alg.Cogen.W21SU.BlockGlue
import GroupIso.Classical.Alg.Cogen.W20.SqSep
import GroupIso.Classical.C2BA.TwistAdj
import GroupIso.Classical.P6bDerTr.UnitFrame

/-!
# Separating the square, adjoint and twisted slots of the standard model

A helper for `W21CogenSU.su_std_models` (`family:binary-images`: relative twists of `SU` modulo
`2f`, "difference `f` gives an adjoint and difference zero gives an ordinary square"; `family:binary-images`: "Disjoint composition types separate by the two-sided Chinese remainder argument
[...] That construction separates their full defining-field augmentation ideals"), namespace
`GroupIso.W21CogenSU`.

Let `SU(σ, H)` be a stable special unitary group in characteristic two, `|K| = 2^e`, `e = 2f`,
`σ = Frob^f`. Over `K`, `D = SU(σ, H)` acts on `Mat(n, K)` by the twisted products
`P(i, k) = V^{[i]} ⊗ V^{[k]}` (`pairD`, `X ↦ g^{[i]} X (g^{[k]})ᵀ`). For `i ≢ k (mod f)` these are
absolutely irreducible (`Cited.steinberg_twistProduct_absIrred`); for `k ≡ i + f (mod e)` they are
isomorphic to the adjoints `V^{[i]} ⊗ V^{[i]*}` (`X ↦ X Qᵀ`, from `g^{[i]*} = P g^{[i+f]} Q`); for
`k = i` they are the twisted squares. So:

* the untwisted square `P(0, 0)` is composition-disjoint from every other `P(i, k)`, `i, k < e`
  (`cd_T`: `Cited.steinberg_eqTwist_disjoint` with `sq_nontriv` for the squares and adjoints,
  `W20CogenSL.compDisjoint_of_full_le` for the twisted products);
* the twisted products `P(i, k)`, `i ≢ k (mod f)`, are composition-disjoint from the squares and
  adjoints (`cd_Tw`, `W20CogenSL.compDisjoint_of_full_le`).

By `exists_sep_family` some `z ∈ K[D]` acts as `1` on the first family and `0` on the second, and
the trace descent (`W20CogenSL.descent_Y`) turns it into an element of `ℤ[G]` acting on the
standard model `⊕_{j < e} V ⊗ V^{[j]}` as the projection onto the slot `0`, resp. onto the slots
`j ≢ 0 (mod f)` (`exists_slotIdem_T`, `exists_slotIdem_Tw`).

All proved; the cited inputs are `Cited.steinberg_twistProduct_absIrred`,
`Cited.steinberg_eqTwist_disjoint` and those of `family_su_square`.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical Matrix

/-- Residues modulo `f` of numbers below `2f`. -/
theorem mod_cases {f i k : ℕ} (hi : i < 2 * f) (hk : k < 2 * f) (h : i % f = k % f) :
    i = k ∨ k = i + f ∨ i = k + f := by
  have h1 := Nat.mod_add_div i f
  have h2 := Nat.mod_add_div k f
  have h3 : i / f < 2 := Nat.div_lt_of_lt_mul (by omega)
  have h4 : k / f < 2 := Nat.div_lt_of_lt_mul (by omega)
  generalize i % f = a at *
  generalize k % f = b at *
  generalize i / f = c at *
  generalize k / f = d at *
  subst h
  interval_cases c <;> interval_cases d <;> omega

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ} {σ : K ≃+* K}
  {H : Matrix (Fin n) (Fin n) K}

/-- **The arithmetic of a unitary field**: `|K| = 2^{2f}` with `f ≥ 1` and `σ = Frob^f`. -/
theorem unitary_data (hV : (ClForm.unitary σ H).Valid) {e : ℕ} (he : Fintype.card K = 2 ^ e) :
    ∃ f, e = 2 * f ∧ 1 ≤ f ∧ Nat.log 2 (Fintype.card K) = e ∧ ∀ x, σ x = x ^ 2 ^ f := by
  let _ := ZMod.algebra K 2
  obtain ⟨hev, hσ⟩ := P6bDerTr.invol_eq_pow (p := 2) σ hV.1 hV.2.1
  have hcard : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    rw [@Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hfe : Module.finrank (ZMod 2) K = e :=
    Nat.pow_right_injective le_rfl (hcard.symm.trans he)
  obtain ⟨f, hf⟩ := hev
  have hlog : Nat.log 2 (Fintype.card K) = e := by rw [he, Nat.log_pow (by norm_num)]
  refine ⟨f, by omega, ?_, hlog, fun x => by rw [hσ, hfe]; congr 2; omega⟩
  by_contra h0
  have : e = 0 := by omega
  rw [this, pow_zero] at he
  exact absurd he (Fintype.one_lt_card).ne'

local notation "UF" => ClForm.unitary σ H

variable (σ H) in
/-- The twisted product `V^{[i]} ⊗ V^{[k]}` of `SU(σ, H)` on `Mat(n, K)`. -/
noncomputable abbrev pairD (i k : ℕ) : Representation K (UF).derived (Matrix (Fin n) (Fin n) K) :=
  Cited.clPairRep 2 (UF) i false k false

omit [Fintype K] in
theorem pairD_apply (i k : ℕ) (g : (UF).derived) (Y : Matrix (Fin n) (Fin n) K) :
    pairD σ H i k g Y = ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (fun z => z ^ 2 ^ i) *
      Y * (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (fun z => z ^ 2 ^ k))ᵀ := by
  change ((twistHom 2 n i (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Y *
      ((twistHom 2 n k (g : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = _
  rw [twistHom_val, twistHom_val]

/-- The twisted products with `i ≢ k (mod f)` are absolutely irreducible. -/
theorem pairD_full (hV : (UF).Valid) (hS : (UF).Stable) {f : ℕ}
    (hlog : Nat.log 2 (Fintype.card K) = 2 * f) {i k : ℕ} (h : ¬i ≡ k [MOD f]) :
    envAlg (pairD σ H i k) = ⊤ :=
  Cited.steinberg_twistProduct_absIrred (UF) hV hS i k false false (by
    change ¬i ≡ k [MOD Nat.log 2 (Fintype.card K) / 2]
    rwa [hlog, Nat.mul_div_cancel_left _ two_pos])

omit [Fintype K] in
/-- The squares preserve the symmetric matrices. -/
theorem pairD_sym (i : ℕ) (g : (UF).derived) :
    ∀ X ∈ W20CogenSL.symSub K n, pairD σ H i i g X ∈ W20CogenSL.symSub K n := by
  intro X hX
  change ((twistDualHom 2 n i false (g : GL (Fin n) K) : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) * X * (twistDualHom 2 n i false (g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)ᵀ ∈ W20CogenSL.symSub K n
  change (_ * X * _)ᵀ = _
  rw [transpose_mul, transpose_mul, transpose_transpose, show Xᵀ = X from hX, Matrix.mul_assoc]

omit [Fintype K] in
/-- The adjoints `V^{[i]} ⊗ V^{[i]*}` preserve the scalars. -/
theorem dualPair_scal (i : ℕ) (g : (UF).derived) :
    ∀ X ∈ W20CogenSL.scalSub K n, Cited.clPairRep 2 (UF) i false i true g X ∈
      W20CogenSL.scalSub K n := by
  intro X hX
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hX
  rw [map_smul]
  refine Submodule.smul_mem _ c (Submodule.subset_span ?_)
  show Cited.clPairRep 2 (UF) i false i true g 1 = 1
  set u := twistHom 2 n i (g : GL (Fin n) K)
  show (u : Matrix (Fin n) (Fin n) K) * 1 * ((u⁻¹ : GL (Fin n) K) : Matrix _ _ K)ᵀᵀ = 1
  rw [mul_one, transpose_transpose, ← Units.val_mul, mul_inv_cancel, Units.val_one]

omit [Fintype K] in
/-- **The dual of a twisted natural module of a unitary group** (`family:binary-images`), with the
twist exponent explicit: for `σ = Frob^f` and `g ∈ U(σ, H)`,
`(g^{[r]})^{-t} = (Hᵀ)^{[r]} g^{[r+f]} (H^{-t})^{[r]}`. -/
theorem twistDual_true_eq (hHu : IsUnit H.det) {f : ℕ} (hσf : ∀ x : K, σ x = x ^ 2 ^ f) (r : ℕ)
    {g : GL (Fin n) K} (hg : g ∈ uG σ H) :
    ((twistDualHom 2 n r true g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Hᵀ.map (iterateFrobenius K 2 r) * ((twistHom 2 n (r + f) g : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) * (H⁻¹)ᵀ.map (iterateFrobenius K 2 r) := by
  set φ : K →+* K := iterateFrobenius K 2 r
  have h1 := P6bC2BA.uG_inv_mul_inv σ H hHu hg
  set G := (g : Matrix (Fin n) (Fin n) K)
  set Gi := ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have h2 : Giᵀ = Hᵀ * G.map σ * (H⁻¹)ᵀ := by
    have := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at this
    calc Giᵀ = Hᵀ * ((H⁻¹)ᵀ * Giᵀ) := by
          rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hHu,
            Matrix.transpose_one, Matrix.one_mul]
      _ = Hᵀ * G.map σ * (H⁻¹)ᵀ := by rw [this, Matrix.mul_assoc]
  have hd : ((twistDualHom 2 n r true g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      Giᵀ.map φ := by
    show ((((twistHom 2 n r g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ = _
    rw [← map_inv]
    rfl
  have hs : ((twistHom 2 n (r + f) g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (G.map σ).map φ := by
    ext i j
    show iterateFrobenius K 2 (r + f) (G i j) = φ (σ (G i j))
    rw [hσf, iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, add_comm]
  rw [hd, hs, h2, Matrix.map_mul, Matrix.map_mul]

/-- **Transport from the adjoint `V^{[i]} ⊗ V^{[i]*}` to the twisted product `V^{[i]} ⊗ V^{[k]}`,
`k ≡ i + f (mod e)`.** -/
theorem cd_adj_transfer (hV : (UF).Valid) {e f : ℕ} (he : Fintype.card K = 2 ^ e)
    (hσf : ∀ x : K, σ x = x ^ 2 ^ f) {W' : Type*} [AddCommGroup W'] [Module K W']
    {ρ' : Representation K (UF).derived W'} {U' : Submodule K W'} (i k : ℕ)
    (hk : k % e = (i + f) % e)
    (h : CompDisjoint ρ' U' (Cited.clPairRep 2 (UF) i false i true) ⊤) :
    CompDisjoint ρ' U' (pairD σ H i k) ⊤ := by
  have hHu : IsUnit H.det := hV.2.2.2
  set φr : K →+* K := iterateFrobenius K 2 i
  set P := Hᵀ.map φr with hPdef
  set Q := (H⁻¹)ᵀ.map φr with hQdef
  have hPQ : P * Q = 1 := by
    rw [hPdef, hQdef, ← Matrix.map_mul, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hHu,
      Matrix.transpose_one, Matrix.map_one _ (map_zero φr) (map_one φr)]
  have hQP : Q * P = 1 := by
    rw [hPdef, hQdef, ← Matrix.map_mul, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hHu,
      Matrix.transpose_one, Matrix.map_one _ (map_zero φr) (map_one φr)]
  let φ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K := LinearMap.mulRight K Qᵀ
  have hφ : ∀ Y, φ Y = Y * Qᵀ := fun _ => rfl
  have hinj : Function.Injective φ := by
    intro Y Y' hYY'
    rw [hφ, hφ] at hYY'
    have := congrArg (· * Pᵀ) hYY'
    simp only [Matrix.mul_assoc, ← Matrix.transpose_mul, hPQ, Matrix.transpose_one,
      Matrix.mul_one] at this
    exact this
  have hsurj : Function.Surjective φ := fun Y => ⟨Y * Pᵀ, by
    rw [hφ, Matrix.mul_assoc, ← Matrix.transpose_mul, hQP, Matrix.transpose_one, Matrix.mul_one]⟩
  have heq : ∀ g Y, φ (Cited.clPairRep 2 (UF) i false i true g Y) = pairD σ H i k g (φ Y) := by
    intro g Y
    have hg : (g : GL (Fin n) K) ∈ uG σ H := g.2.1
    have hd := twistDual_true_eq hHu hσf i hg
    have hk' : ((twistHom 2 n (i + f) (g : GL (Fin n) K) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) = ((twistHom 2 n k (g : GL (Fin n) K) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) := by
      rw [twistHom_val, twistHom_val, W20CogenSL.map_pow_mod he (i + f),
        W20CogenSL.map_pow_mod he k, hk]
    change (((twistDualHom 2 n i false (g : GL (Fin n) K)) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) * Y * (((twistDualHom 2 n i true (g : GL (Fin n) K)) :
          GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * Qᵀ =
      (((twistDualHom 2 n i false (g : GL (Fin n) K)) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) * (Y * Qᵀ) * (((twistDualHom 2 n k false (g : GL (Fin n) K)) :
          GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ
    rw [hd, hk']
    change _ * Y * (P * _ * Q)ᵀ * Qᵀ = _ * (Y * Qᵀ) * _
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.transpose_mul Q P, hQP, Matrix.transpose_one, Matrix.mul_one]
    rfl
  have := W4SqR.compDisjoint_map_right φ hinj heq h
  rwa [Submodule.map_top, LinearMap.range_eq_top.2 hsurj] at this

/-- The untwisted square against a twisted square. -/
theorem cd_sq_sq (hV : (UF).Valid) (hS : (UF).Stable) {e : ℕ}
    (hlog : Nat.log 2 (Fintype.card K) = e) {i : ℕ} (hi0 : 0 < i) (hie : i < e) :
    CompDisjoint (pairD σ H 0 0) ⊤ (pairD σ H i i) ⊤ := by
  intro N P N' P' _ _ hs hs' hiso
  refine Cited.steinberg_eqTwist_disjoint (UF) hV hS 0 false false i false false ?_ N P N' P' hs
    (sq_nontriv hV hS hs) hs' hiso
  intro hl
  have h2 := hl.2
  simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] at h2
  rw [hlog] at h2
  have : i % e = 0 := by
    have h3 : 0 % e = i % e := h2
    rw [Nat.zero_mod] at h3
    exact h3.symm
  rw [Nat.mod_eq_of_lt hie] at this
  omega

/-- The untwisted square against an adjoint. -/
theorem cd_sq_dual (hV : (UF).Valid) (hS : (UF).Stable) (i : ℕ) :
    CompDisjoint (pairD σ H 0 0) ⊤ (Cited.clPairRep 2 (UF) i false i true) ⊤ := by
  intro N P N' P' _ _ hs hs' hiso
  refine Cited.steinberg_eqTwist_disjoint (UF) hV hS 0 false false i false true ?_ N P N' P' hs
    (sq_nontriv hV hS hs) hs' hiso
  intro hl
  have h1 := hl.1
  simp at h1

/-- **The untwisted square is composition-disjoint from every other twisted product.** -/
theorem cd_T (hV : (UF).Valid) (hS : (UF).Stable) {e f : ℕ} (he : Fintype.card K = 2 ^ e)
    (hef : e = 2 * f) (hlog : Nat.log 2 (Fintype.card K) = e) (hσf : ∀ x : K, σ x = x ^ 2 ^ f)
    {i k : ℕ} (hi : i < e) (hk : k < e) (h : ¬(i = 0 ∧ k = 0)) :
    CompDisjoint (pairD σ H 0 0) ⊤ (pairD σ H i k) ⊤ := by
  have hn : 64 ≤ n := hS.1
  by_cases hik : i % f = k % f
  · rcases mod_cases (hef ▸ hi) (hef ▸ hk) hik with h1 | h1 | h1
    · subst h1
      exact cd_sq_sq hV hS hlog (Nat.pos_of_ne_zero fun h0 => h ⟨h0, h0⟩) hi
    · exact cd_adj_transfer hV he hσf i k (by rw [h1]) (cd_sq_dual hV hS i)
    · refine cd_adj_transfer hV he hσf i k ?_ (cd_sq_dual hV hS i)
      rw [h1, show k + f + f = k + e by omega, Nat.add_mod_right]
  · exact W4SqR.compDisjoint_symm (W20CogenSL.compDisjoint_of_full_le
      (pairD_full hV hS (hlog.trans hef) hik) le_rfl (W20CogenSL.symSub K n) (pairD_sym 0)
      ((W20CogenSL.symSub_ne_bot).resolve_right (by omega))
      (W20CogenSL.symSub_ne_top (by omega)))

/-- **The twisted products are composition-disjoint from the squares and adjoints.** -/
theorem cd_Tw (hV : (UF).Valid) (hS : (UF).Stable) {e f : ℕ} (he : Fintype.card K = 2 ^ e)
    (hef : e = 2 * f) (hlog : Nat.log 2 (Fintype.card K) = e) (hσf : ∀ x : K, σ x = x ^ 2 ^ f)
    {i k i' k' : ℕ} (hik : ¬i % f = k % f) (hi' : i' < e) (hk' : k' < e) (h' : i' % f = k' % f) :
    CompDisjoint (pairD σ H i k) ⊤ (pairD σ H i' k') ⊤ := by
  have hn : 64 ≤ n := hS.1
  have hfull := pairD_full hV hS (hlog.trans hef) hik (σ := σ) (H := H)
  rcases mod_cases (hef ▸ hi') (hef ▸ hk') h' with h1 | h1 | h1
  · subst h1
    exact W20CogenSL.compDisjoint_of_full_le hfull le_rfl (W20CogenSL.symSub K n) (pairD_sym i')
      ((W20CogenSL.symSub_ne_bot).resolve_right (by omega))
      (W20CogenSL.symSub_ne_top (by omega))
  all_goals
    refine cd_adj_transfer hV he hσf i' k' ?_ (W20CogenSL.compDisjoint_of_full_le hfull le_rfl
      (W20CogenSL.scalSub K n) (dualPair_scal i') (W20CogenSL.scalSub_ne_bot (by omega))
      (W20CogenSL.scalSub_ne_top (by omega)))
  · rw [h1]
  · rw [h1, show k' + f + f = k' + e by omega, Nat.add_mod_right]

omit [Fintype K] in
/-- The action of `z ∈ K[D]` on a twisted product, in matrix form. -/
theorem asAlg_pairD (z : MonoidAlgebra K (UF).derived) (i k : ℕ) (Y : Matrix (Fin n) (Fin n) K) :
    (pairD σ H i k).asAlgebraHom z Y = ∑ g ∈ z.coeff.support, z.coeff g •
      (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (W20CogenSL.fr (p := 2) i) * Y *
        (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (W20CogenSL.fr (p := 2) k))ᵀ) := by
  rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [pairD_apply]
  rfl

/-- **The descent to the standard model**: an element `z ∈ K[D]` acting on every twisted product
`P(i, k)` as a scalar `κ(i, k)` gives, for every `μ ∈ K`, an element of `ℤ[G]` acting on the slot
`j` of the standard model as `Σ_{l < e} Fr^l(μ κ(e - l, j + e - l))`. -/
theorem exists_slotIdem_of_sep {G : Type} [Group G] (ρ : G →* GL (Fin n) K)
    (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) {e : ℕ} (he : Fintype.card K = 2 ^ e)
    (z : MonoidAlgebra K (UF).derived) (κ : ℕ → ℕ → K)
    (hz : ∀ i k : ℕ, ∀ Y : Matrix (Fin n) (Fin n) K, (pairD σ H i k).asAlgebraHom z Y = κ i k • Y)
    (μ : K) (S : Fin e → Prop) [DecidablePred S]
    (hS : ∀ j : Fin e, ∑ l ∈ Finset.range e, W20CogenSL.fr (p := 2) l (μ * κ (e - l) (j + (e - l)))
      = if S j then 1 else 0) :
    ∃ x : MonoidAlgebra ℤ G, IsSlotIdem (stdRep 2 ρ e) x S := by
  classical
  let lift : (UF).derived → G := fun g => Classical.choose (hρs (g : GL (Fin n) K) g.2)
  have hlift : ∀ g, ρ (lift g) = g := fun g => Classical.choose_spec (hρs (g : GL (Fin n) K) g.2)
  let _ := ZMod.algebra K 2
  let t : (UF).derived → ZMod 2 := fun g => Algebra.trace (ZMod 2) K (μ * z.coeff g)
  refine ⟨∑ g ∈ z.coeff.support, ((t g).val : ℤ) • MonoidAlgebra.of ℤ G (lift g), fun w => ?_⟩
  funext j
  have hc : ∀ i k : ℕ, ∀ Y : Matrix (Fin n) (Fin n) K, ∑ g ∈ z.coeff.support, z.coeff g •
      (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (W20CogenSL.fr (p := 2) i) * Y *
        (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map (W20CogenSL.fr (p := 2) k))ᵀ) =
      κ i k • Y := by
    intro i k Y
    rw [← asAlg_pairD, hz]
  have hd := W20CogenSL.descent_Y (p := 2) he (fun g : (UF).derived =>
    ((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) z.coeff.support z.coeff κ hc μ (w j) j
  rw [hS j] at hd
  rw [projS_apply]
  simp only [map_sum, map_zsmul, Representation.asAlgebraHom_of]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply]
  have hterm : ∀ g ∈ z.coeff.support, ((t g).val : ℤ) • stdRep 2 ρ e (lift g) w j =
      W15Cogen.cL (p := 2) (L := K) (Algebra.trace (ZMod 2) K (μ * z.coeff g)) •
        (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * w j *
          ((((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).map
            (W20CogenSL.fr (p := 2) (j : ℕ)))ᵀ) := by
    intro g _
    rw [stdRep_apply, hlift, ← Int.cast_smul_eq_zsmul K]
    congr 1
    simp [t, ZMod.natCast_val]
  rw [Finset.sum_congr rfl hterm, hd]
  split_ifs <;> simp

end GroupIso.W21CogenSU
