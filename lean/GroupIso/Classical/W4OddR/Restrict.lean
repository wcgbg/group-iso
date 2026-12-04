import GroupIso.Classical.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Restriction of scalars of a same-factor tensor product

Helpers for `GroupIso.Classical.odd_image_sameFactor` (`family:odd-image`: "the general
finite-restriction argument"), namespace `GroupIso.Classical.W4OddR`.

Let `e : L → K` be an embedding of finite fields, `m = [K : e(L)]`, and let `B_X`, `B_Y` be the
`n × a` and `n × b` matrices of `L`-bases (via `e`) of `K^n`. Then `a = b = m n`, and
`A ↦ (B_X A^e (B_Y^{ψ_j})ᵀ)_{j < m}`, `ψ_j = (x ↦ x^{|L|^j})` the elements of `Gal(K/e(L))`, is an
additive isomorphism `Mat(a × b, L) ≅ Mat(n, K)^m` (`exists_restrict`): it is the isomorphism
`K^n ⊗_L K^n ≅ ⊕_{ψ} K^n ⊗_K (K^n)^ψ` from `K ⊗_L K ≅ ∏_ψ K`. Injectivity is Dedekind's
independence of characters (`ded_zero`, `ded_rows`); bijectivity follows by counting.

Two embeddings `L → K` differ by a power of the Frobenius (`exists_frob_eq`), and Frobenius
twists are periodic (`twistDualHom_add_period`) and compose (`twistDual_map_frob`).
-/

namespace GroupIso.Classical.W4OddR

open Matrix Polynomial

section Restrict

variable {L K : Type} [Field L] [Fintype L] [Field K] [Fintype K]

omit [Fintype L] [Fintype K] in
/-- **Dedekind's independence of characters**, for distinct field endomorphisms. -/
theorem ded_zero {m : ℕ} (ψ : Fin m → K →+* K) (hψ : Function.Injective ψ) (z : Fin m → K)
    (h : ∀ x, ∑ j, z j * ψ j x = 0) : z = 0 := by
  have hinj : Function.Injective fun j => (ψ j : K →* K) := fun i j hij =>
    hψ (RingHom.ext fun x => by simpa using congrArg (fun f : K →* K => f x) hij)
  have hli := (linearIndependent_monoidHom K K).comp _ hinj
  funext j
  refine Fintype.linearIndependent_iff.1 hli z ?_ j
  funext x
  simpa [Finset.sum_apply] using h x

/-- Injectivity and equal cardinality give a spanning family. -/
theorem surj_of_inj_card (e : L →+* K) {n b : ℕ} (B : Matrix (Fin n) (Fin b) K)
    (hinj : ∀ c : Fin b → L, B *ᵥ (e ∘ c) = 0 → c = 0)
    (hcard : Fintype.card K ^ n = Fintype.card L ^ b) (w : Fin n → K) :
    ∃ c : Fin b → L, B *ᵥ (e ∘ c) = w := by
  let F : (Fin b → L) → (Fin n → K) := fun c => B *ᵥ (e ∘ c)
  have hF : Function.Injective F := by
    intro c c' h
    have : c - c' = 0 := hinj _ (by
      have e1 : (e ∘ (c - c')) = e ∘ c - e ∘ c' := by funext k; simp
      rw [e1, Matrix.mulVec_sub]
      exact sub_eq_zero.2 h)
    exact sub_eq_zero.1 this
  have hb := (Fintype.bijective_iff_injective_and_card F).2
    ⟨hF, by simp [hcard]⟩
  exact hb.2 w

omit [Fintype L] [Fintype K] in
/-- **Independence of the twisted coefficient rows**: if `B` spans `K^n` over `e(L)` with
`b = m n` columns and `ψ_j` (`j < m`) are distinct endomorphisms fixing `e(L)`, then
`Σ_l c_l ψ_j(B_{v l}) = 0` for all `j, v` forces `c = 0`. -/
theorem ded_rows (e : L →+* K) {n b m : ℕ} (ψ : Fin m → K →+* K) (hψ : Function.Injective ψ)
    (hψe : ∀ j x, ψ j (e x) = e x) (B : Matrix (Fin n) (Fin b) K)
    (hspan : ∀ w, ∃ c : Fin b → L, B *ᵥ (e ∘ c) = w) (hb : b = m * n)
    (c : Fin b → K) (h : ∀ j v, ∑ l, c l * ψ j (B v l) = 0) : c = 0 := by
  let Λ : Matrix (Fin m × Fin n) (Fin b) K := Matrix.of fun jv l => ψ jv.1 (B jv.2 l)
  have hT : ∀ z, Λᵀ *ᵥ z = 0 → z = 0 := by
    intro z hz
    have hl : ∀ l, ∑ jv : Fin m × Fin n, z jv * ψ jv.1 (B jv.2 l) = 0 := fun l => by
      have := congrFun hz l
      simpa [Matrix.mulVec, dotProduct, Λ, mul_comm] using this
    have hw : ∀ w : Fin n → K, ∑ jv : Fin m × Fin n, z jv * ψ jv.1 (w jv.2) = 0 := by
      intro w
      obtain ⟨μ, rfl⟩ := hspan w
      have : ∀ jv : Fin m × Fin n, z jv * ψ jv.1 ((B *ᵥ (e ∘ μ)) jv.2) =
          ∑ l, e (μ l) * (z jv * ψ jv.1 (B jv.2 l)) := fun jv => by
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply, map_sum, map_mul, hψe,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [Finset.sum_congr rfl fun jv _ => this jv, Finset.sum_comm]
      simp [← Finset.mul_sum, hl]
    funext ⟨j, v₀⟩
    have hj : (fun j => z (j, v₀)) = 0 := ded_zero ψ hψ _ fun x => by
      have := hw (Pi.single v₀ x)
      rw [Fintype.sum_prod_type] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single v₀]
      · simp
      · intro v _ hv
        simp [hv]
      · simp
    exact congrFun hj j
  have hrankT : Λᵀ.rank = m * n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj]
    · simp
    · intro z z' hzz'
      have := hT (z - z') (by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hzz')
      exact sub_eq_zero.1 this
  rw [Matrix.rank_transpose] at hrankT
  have hrn := LinearMap.finrank_range_add_finrank_ker Λ.mulVecLin
  rw [← Matrix.rank, hrankT, Module.finrank_fin_fun, ← hb] at hrn
  have hker : LinearMap.ker Λ.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.1 (by omega)
  have hc : c ∈ LinearMap.ker Λ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext ⟨j, v⟩
    simpa [Matrix.mulVec, dotProduct, Λ, mul_comm] using h j v
  rw [hker] at hc
  exact (Submodule.mem_bot K).1 hc

/-- **Restriction of scalars** (`family:odd-image`): with `m = [K : e(L)]` and
`ψ_j = (x ↦ x^{|L|^j})`, `A ↦ (B_X A^e (B_Y^{ψ_j})ᵀ)_j` is an additive isomorphism
`Mat(a × b, L) ≅ Mat(n, K)^m`. -/
theorem exists_restrict (e : L →+* K) {n a b : ℕ} (BX : Matrix (Fin n) (Fin a) K)
    (BY : Matrix (Fin n) (Fin b) K)
    (hX : ∀ c : Fin a → L, BX *ᵥ (e ∘ c) = 0 → c = 0)
    (hXc : Fintype.card K ^ n = Fintype.card L ^ a)
    (hY : ∀ c : Fin b → L, BY *ᵥ (e ∘ c) = 0 → c = 0)
    (hYc : Fintype.card K ^ n = Fintype.card L ^ b) :
    ∃ (m : ℕ) (ψ : Fin m → K →+* K)
      (Ξ : Matrix (Fin a) (Fin b) L ≃+ (Fin m → Matrix (Fin n) (Fin n) K)),
      (∀ j x, ψ j x = x ^ (Fintype.card L ^ (j : ℕ))) ∧ (∀ j x, ψ j (e x) = e x) ∧
      ∀ A j, Ξ A j = BX * A.map e * (BY.map (ψ j))ᵀ := by
  let _ : Algebra L K := e.toAlgebra
  set m := Module.finrank L K
  let ψ : Fin m → K →+* K := fun j => (FiniteField.frobeniusAlgHom L K ^ (j : ℕ)).toRingHom
  have hψ_apply : ∀ j x, ψ j x = x ^ (Fintype.card L ^ (j : ℕ)) := fun j x => by
    change (FiniteField.frobeniusAlgHom L K ^ (j : ℕ)) x = _
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  have hψinj : Function.Injective ψ := fun i j hij =>
    (FiniteField.bijective_frobeniusAlgHom_pow L K).1
      (AlgHom.ext fun x => by simpa [ψ] using congrArg (fun f : K →+* K => f x) hij)
  have hψe : ∀ j x, ψ j (e x) = e x := fun j x => by
    change (FiniteField.frobeniusAlgHom L K ^ (j : ℕ)) (algebraMap L K x) = algebraMap L K x
    exact AlgHom.commutes _ x
  have hcardK : Fintype.card K = Fintype.card L ^ m := Module.card_eq_pow_finrank
  have hL2 : 2 ≤ Fintype.card L := Fintype.one_lt_card
  have hab : ∀ c, Fintype.card K ^ n = Fintype.card L ^ c → c = m * n := fun c h => by
    rw [hcardK, ← pow_mul] at h
    exact (Nat.pow_right_injective hL2 h).symm
  have ha := hab a hXc
  have hb := hab b hYc
  have hspanY := surj_of_inj_card e BY hY hYc
  let Φ : Matrix (Fin a) (Fin b) L →+ (Fin m → Matrix (Fin n) (Fin n) K) :=
    { toFun := fun A j => BX * A.map e * (BY.map (ψ j))ᵀ
      map_zero' := by funext j; simp
      map_add' := fun A A' => by
        funext j
        simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul] }
  have hΦinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro A hA
    have hrow : ∀ u l, (BX * A.map e) u l = 0 := by
      intro u
      have := ded_rows e ψ hψinj hψe BY hspanY hb (fun l => (BX * A.map e) u l) fun j v => by
        have h1 := congrFun (congrFun (congrFun hA j) u) v
        simpa [Φ, Matrix.mul_apply] using h1
      exact fun l => congrFun this l
    ext k l
    have hcol := hX (fun k => A k l) (by
      funext u
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hrow u l)
    exact congrFun hcol k
  have hcard : Fintype.card (Matrix (Fin a) (Fin b) L) =
      Fintype.card (Fin m → Matrix (Fin n) (Fin n) K) := by
    change Fintype.card (Fin a → Fin b → L) = Fintype.card (Fin m → Fin n → Fin n → K)
    simp only [Fintype.card_fun, Fintype.card_fin, hcardK, ha, hb, ← pow_mul]
    congr 1
    ring
  let Ξ := AddEquiv.ofBijective Φ ((Fintype.bijective_iff_injective_and_card Φ).2 ⟨hΦinj, hcard⟩)
  exact ⟨m, ψ, Ξ, hψ_apply, hψe, fun A j => rfl⟩

end Restrict

section Frob

variable {p : ℕ} [Fact p.Prime] {L K : Type} [Field L] [Fintype L] [Field K] [Fintype K]
  [CharP K p]

omit [Fintype K] in
/-- **Two embeddings of a finite field differ by a Frobenius power**: `e' = Frob^j ∘ e`. -/
theorem exists_frob_eq (e e' : L →+* K) : ∃ j : ℕ, ∀ x, e' x = e x ^ (p ^ j) := by
  classical
  set q := Fintype.card L
  have hrange : ∀ x, ∃ y, e y = e' x := by
    intro x
    by_contra hne
    push Not at hne
    let Z : Finset K := insert (e' x) (Finset.univ.image e)
    have hZ : Z.val ⊆ (X ^ q - X : K[X]).roots := by
      intro z hz
      have hz' : z ∈ Z := hz
      have hq : z ^ q = z := by
        rcases Finset.mem_insert.1 hz' with rfl | hz''
        · rw [← map_pow, FiniteField.pow_card]
        · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hz''
          rw [← map_pow, FiniteField.pow_card]
      have hne0 : (X ^ q - X : K[X]) ≠ 0 := Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card
      rw [Polynomial.mem_roots hne0, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, hq, sub_self]
    have hcardZ : Z.card = q + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ e.injective,
        Finset.card_univ]
      intro hmem
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hmem
      exact hne y hy
    have hdeg := Polynomial.card_le_degree_of_subset_roots hZ
    rw [Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card, hcardZ] at hdeg
    omega
  choose τf hτf using hrange
  have hτ_mul : ∀ x y, τf (x * y) = τf x * τf y := fun x y =>
    e.injective (by rw [hτf, map_mul, map_mul, hτf, hτf])
  have hτ_add : ∀ x y, τf (x + y) = τf x + τf y := fun x y =>
    e.injective (by rw [hτf, map_add, map_add, hτf, hτf])
  have hτ_one : τf 1 = 1 := e.injective (by rw [hτf, map_one, map_one])
  have hτ_zero : τf 0 = 0 := e.injective (by rw [hτf, map_zero, map_zero])
  let τ : L →+* L := ⟨⟨⟨τf, hτ_one⟩, hτ_mul⟩, hτ_zero, hτ_add⟩
  have : CharP L p := e.charP e.injective p
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  let τa : L →ₐ[ZMod p] L :=
    { toRingHom := τ
      commutes' := fun r => congrArg (fun f : ZMod p →+* L => f r)
        (RingHom.ext_zmod (τ.comp (algebraMap (ZMod p) L)) (algebraMap (ZMod p) L)) }
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) L).2 τa
  refine ⟨j, fun x => ?_⟩
  have hx : τf x = x ^ (p ^ (j : ℕ)) := by
    have := congrArg (fun f : L →ₐ[ZMod p] L => f x) hj
    simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card] at this
    exact this.symm
  rw [← hτf x, hx, map_pow]

omit [Fintype K] in
theorem iterateFrobenius_apply' (s : ℕ) (x : K) : iterateFrobenius K p s x = x ^ p ^ s := rfl

/-- The Frobenius `x ↦ x^{p^{N c}}` is the identity when `|K| = p^N`. -/
theorem iterateFrobenius_period {N : ℕ} (hN : Fintype.card K = p ^ N) (c : ℕ) :
    iterateFrobenius K p (N * c) = RingHom.id K := by
  ext x
  rw [iterateFrobenius_apply', pow_mul, ← hN, FiniteField.pow_card_pow, RingHom.id_apply]

omit [Fintype K] in
theorem twistHom_val (n r : ℕ) (g : GL (Fin n) K) :
    ((twistHom p n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (g : Matrix (Fin n) (Fin n) K).map (iterateFrobenius K p r) := rfl

omit [Fintype K] in
theorem iterateFrobenius_comp (r s : ℕ) :
    (iterateFrobenius K p s).comp (iterateFrobenius K p r) = iterateFrobenius K p (r + s) := by
  ext x
  simp only [RingHom.comp_apply, iterateFrobenius_apply', ← pow_mul, ← pow_add]

omit [Fintype K] in
/-- Frobenius twists compose: `(V_d^{[r]})^{[s]} = V_d^{[r+s]}`. -/
theorem twistDual_map_frob (n r s : ℕ) (d : Bool) (g : GL (Fin n) K) :
    ((twistDualHom p n r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
        (iterateFrobenius K p s) =
      ((twistDualHom p n (r + s) d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  cases d
  · simp only [twistDualHom, Bool.false_eq_true, ↓reduceIte, twistHom_val, Matrix.map_map]
    rw [← RingHom.coe_comp, iterateFrobenius_comp]
  · simp only [twistDualHom, ↓reduceIte, MonoidHom.comp_apply]
    change ((((twistHom p n r g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ.map _ =
      ((((twistHom p n (r + s) g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))ᵀ
    rw [← map_inv, ← map_inv, twistHom_val, twistHom_val, Matrix.transpose_map, Matrix.map_map,
      ← RingHom.coe_comp, iterateFrobenius_comp]

/-- Twists are periodic modulo the degree: `V_d^{[r + N c]} = V_d^{[r]}` when `|K| = p^N`. -/
theorem twistDualHom_add_period {N : ℕ} (hN : Fintype.card K = p ^ N) (n r c : ℕ) (d : Bool) :
    twistDualHom p n (r + N * c) d = (twistDualHom p n r d : GL (Fin n) K →* GL (Fin n) K) := by
  have ht : twistHom p n (r + N * c) = (twistHom p n r : GL (Fin n) K →* GL (Fin n) K) := by
    ext g i j
    rw [twistHom_val, twistHom_val, ← iterateFrobenius_comp, iterateFrobenius_period hN]
    rfl
  cases d <;> simp [twistDualHom, ht]

end Frob

end GroupIso.Classical.W4OddR
