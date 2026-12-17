import GroupIso.ThreeTensor.TTI2.Deep.W17FMaps.Rank

/-!
# Conjugacy of the contraction algebras under a tensor solution: `(tensor:T3-covariance)`

The proof of `tensor:ordinary-tuples` and of `(tensor:T3-covariance)`
(`tensor:ordinary-field-maps`): for a tensor solution `h`, write `q = h_{A₂}`. "Normality of `D` gives
`q 𝔽 q^{-1} = 𝔽` and `h_{A₃^*} ι q^{-1} = ι β_h` with `β_h ∈ 𝔽^×`. Thus
`O'(h_{A₁} v) = β_h q O(v) q^{-1}`. Since the algebra contains `𝔽`, conjugation by `q` identifies
`𝓑_S` with `𝓑'_{hS}`." Then the conjugacies take the unique quotient kernels to each other, and
the uniqueness of the compatible embeddings gives `λ_{T'}(h v) = β_h θ_h(λ_T(v))`.

Abstract part (operators `O`, `O'` with `O'(a v) = β q O(v) q^{-1}`, `β ∈ 𝔽`, `q 𝔽 q^{-1} = 𝔽`):

* `conj_le`, `conj_le'`: conjugation by `q` maps `𝓑_S` into `𝓑'_{aS}` and back;
* `passes_conj`: a field quotient of `𝓑_S` with a large annihilator gives one of `𝓑'_{aS}`;
* `compSys_conj`: a compatible system for `O'` gives one for `O` (`v ↦ ε(β^{-1}) λ'(a v)`).

At a call (`h` a tensor solution, `q = (ρ₁(h)^{-1})ᵀ`, `β = O(h·N)` for the recorded pairing `N`):

* `opO_actC`: `O'(h v) = β q O(v) q^{-1}`;
* `opO_mem_endD`: `β ∈ 𝔽` (the pairing `h·N` is again `D`-invariant, `D` being normal);
* `passes_of_solution`: if a tensor solution exists, every triple passing for `T` gives a triple
  passing for `T'`, so `T'` passes every test when `T` does (`tensor:ordinary-tuples`);
* `covariance`: `(tensor:T3-covariance)`: `λ_{T'}(h v) = ε(β) λ_T(v)^{p^j}` with `β ∈ 𝔽^×`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W17FMaps

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (contr actA actC contr_actA)
open GroupIso.W12Glue (TIn)
open GroupIso.W13T (sameType)
open GroupIso.W14T23 (endD actA2 opO algB Passes fDeg aDim rDef annKer pairN dT dT' sqM)

/-! ### Conjugation of the algebras of triples -/

section Abstract

theorem conj_mul {p n : ℕ} {q qi : Matrix (Fin n) (Fin n) (ZMod p)} (hqi : qi * q = 1)
    (y z : Matrix (Fin n) (Fin n) (ZMod p)) : q * (y * z) * qi = (q * y * qi) * (q * z * qi) := by
  calc q * (y * z) * qi = q * y * (qi * q) * z * qi := by
        rw [hqi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

variable {p : ℕ} [Fact p.Prime] {n L : ℕ} {Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
  {V : Type*} {O O' : V → Matrix (Fin n) (Fin n) (ZMod p)} {a : V → V}
  {q qi β βi : Matrix (Fin n) (Fin n) (ZMod p)}

/-- **Conjugation maps the algebra of a triple into the algebra of the image triple**: if
`qi q = 1`, `q 𝔽 qi ⊆ 𝔽` and `q O(v) qi = βi O'(a v)` with `βi ∈ 𝔽`, then `q 𝓑_S qi ⊆ 𝓑'_{aS}`. -/
theorem conj_le (hqi : qi * q = 1) (hFd : ∀ x ∈ Fd, q * x * qi ∈ Fd) (hβi : βi ∈ Fd)
    (hO : ∀ v, q * O v * qi = βi * O' (a v)) (S : Fin 3 → V) :
    ∀ b ∈ bAlg Fd O S, q * b * qi ∈ bAlg Fd O' (a ∘ S) := by
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨i, rfl⟩
    · exact fd_le_bAlg _ (hFd y hy)
    · rw [hO]
      exact Subalgebra.mul_mem _ (fd_le_bAlg _ hβi) (op_mem_bAlg (O := O') (a ∘ S) i)
  | algebraMap r => exact fd_le_bAlg _ (hFd _ (Fd.algebraMap_mem r))
  | add y z _ _ ihy ihz =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact Subalgebra.add_mem _ ihy ihz
  | mul y z _ _ ihy ihz =>
    rw [conj_mul hqi]
    exact Subalgebra.mul_mem _ ihy ihz

/-- The ring map `𝓑_S → 𝓑'_{S'}`, `b ↦ q b qi`, for `q 𝓑_S qi ⊆ 𝓑'_{S'}` and `qi q = 1`. -/
def conjHom {B B' : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))} (hq : q * qi = 1)
    (hqi : qi * q = 1) (h : ∀ b ∈ B, q * b * qi ∈ B') : B →+* B' where
  toFun b := ⟨q * b * qi, h b b.2⟩
  map_one' := Subtype.ext (by
    show q * (1 : Matrix (Fin n) (Fin n) (ZMod p)) * qi = 1
    rw [Matrix.mul_one, hq])
  map_mul' x y := Subtype.ext (conj_mul hqi x y)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by
    show q * ((x : Matrix (Fin n) (Fin n) (ZMod p)) + y) * qi = q * x * qi + q * y * qi
    rw [Matrix.mul_add, Matrix.add_mul])

/-- **The annihilator of a conjugated field quotient**: if `ψ : 𝓑' → R` and `Φ(b) = q b qi`,
then `qi` maps the annihilator of `ker ψ` into the annihilator of `ker (ψ ∘ Φ)`; it is injective,
so the dimension does not drop. -/
theorem finrank_annKer_comp {B B' : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
    {R : Type*} [Semiring R] (hq : q * qi = 1) (hqi : qi * q = 1)
    (h : ∀ b ∈ B, q * b * qi ∈ B') (ψ : B' →+* R) :
    finrank (ZMod p) (annKer B' ψ) ≤ finrank (ZMod p) (annKer B (ψ.comp (conjHom hq hqi h))) := by
  have hle : (annKer B' ψ).map (Matrix.toLin' qi) ≤ annKer B (ψ.comp (conjHom hq hqi h)) := by
    rintro _ ⟨u, hu, rfl⟩ x hx
    have := hu _ hx
    change (q * (x : Matrix (Fin n) (Fin n) (ZMod p)) * qi) *ᵥ u = 0 at this
    show (x : Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ (Matrix.toLin' qi u) = 0
    rw [Matrix.toLin'_apply, mulVec_mulVec]
    set X : Matrix (Fin n) (Fin n) (ZMod p) := (x : Matrix (Fin n) (Fin n) (ZMod p))
    calc (X * qi) *ᵥ u = qi *ᵥ ((q * X * qi) *ᵥ u) := by
          rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hqi, Matrix.one_mul]
      _ = 0 := by rw [this, mulVec_zero]
  have hinj : Function.Injective (Matrix.toLin' qi) := fun u w e => by
    have := congrArg (Matrix.toLin' q) e
    simpa [Matrix.toLin'_apply, mulVec_mulVec, hq] using this
  calc finrank (ZMod p) (annKer B' ψ) = finrank (ZMod p) ((annKer B' ψ).map (Matrix.toLin' qi)) :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _))
    _ ≤ _ := Submodule.finrank_mono hle

/-- **Passing triples are transported** (`tensor:ordinary-tuples`): a field quotient of `𝓑_S` whose
kernel annihilates at least `c` dimensions gives one of `𝓑'_{aS}`. -/
theorem passes_conj (hq : q * qi = 1) (hqi : qi * q = 1) (hFd : ∀ x ∈ Fd, qi * x * q ∈ Fd)
    (hβ : β ∈ Fd) (hO : ∀ v, qi * O' (a v) * q = β * O v) (S : Fin 3 → V) {c : ℕ}
    (h : ∃ (K : Type) (_ : Field K) (φ : bAlg Fd O S →+* K),
      c ≤ finrank (ZMod p) (annKer (bAlg Fd O S) φ)) :
    ∃ (K : Type) (_ : Field K) (φ : bAlg Fd O' (a ∘ S) →+* K),
      c ≤ finrank (ZMod p) (annKer (bAlg Fd O' (a ∘ S)) φ) := by
  obtain ⟨K, _, φ, hc⟩ := h
  -- conjugation by `qi` maps `𝓑'_{aS}` into `𝓑_S`
  have hle : ∀ b ∈ bAlg Fd O' (a ∘ S), qi * b * q ∈ bAlg Fd O S := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨i, rfl⟩
      · exact fd_le_bAlg _ (hFd y hy)
      · show qi * O' (a (S i)) * q ∈ _
        rw [hO]
        exact Subalgebra.mul_mem _ (fd_le_bAlg _ hβ) (op_mem_bAlg (O := O) S i)
    | algebraMap r => exact fd_le_bAlg _ (hFd _ (Fd.algebraMap_mem r))
    | add y z _ _ ihy ihz =>
      rw [Matrix.mul_add, Matrix.add_mul]
      exact Subalgebra.add_mem _ ihy ihz
    | mul y z _ _ ihy ihz =>
      rw [conj_mul hq]
      exact Subalgebra.mul_mem _ ihy ihz
  exact ⟨K, inferInstance, φ.comp (conjHom hqi hq hle), hc.trans (finrank_annKer_comp hqi hq hle φ)⟩

variable [Zero V] {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))}

/-- Conjugation by `q` restricted to `𝔽`. -/
def conjFd (hq : q * qi = 1) (hqi : qi * q = 1) (hFd : ∀ x ∈ Fd, q * x * qi ∈ Fd) : Fd →+* Fd :=
  conjHom hq hqi hFd

/-- **A compatible system for `O'` gives one for `O`** (`tensor:ordinary-field-maps`): with
`q O(v) qi = βi O'(a v)` and `βi ∈ 𝔽`, the maps `ψ'_{aS}(q · qi)` form a compatible system for `O`
with the embedding `x ↦ ε(q x qi)` of `𝔽` and the values `v ↦ ε(βi) λ'(a v)`. -/
theorem compSys_conj {c : ℕ} (hq : q * qi = 1) (hqi : qi * q = 1)
    (hFd : ∀ x ∈ Fd, q * x * qi ∈ Fd) (hβi : βi ∈ Fd) (hO : ∀ v, q * O v * qi = βi * O' (a v))
    (ha : ∀ v, v ≠ 0 → a v ≠ 0) {ε : Fd →+* K} {lam' : V → Matrix (Fin L) (Fin L) (ZMod p)}
    (h : CompSys Fd O' c K ε lam') :
    CompSys Fd O c K (ε.comp (conjFd hq hqi hFd))
      (fun v => ((ε ⟨βi, hβi⟩ : K) : Matrix (Fin L) (Fin L) (ZMod p)) * lam' (a v)) := by
  intro S ⟨i, hi⟩
  obtain ⟨ψ, hF, hOp, hc⟩ := h (a ∘ S) ⟨i, ha _ hi⟩
  have hle := conj_le hqi hFd hβi hO S
  refine ⟨ψ.comp (conjHom hq hqi hle), fun x hx => ?_, fun x j hx => ?_,
    hc.trans (finrank_annKer_comp hq hqi hle ψ)⟩
  · rw [RingHom.comp_apply, hF _ (hFd _ hx)]
    rfl
  · rw [RingHom.comp_apply]
    have e : (conjHom hq hqi hle x : bAlg Fd O' (a ∘ S)) =
        ⟨βi, fd_le_bAlg _ hβi⟩ * ⟨O' (a (S j)), op_mem_bAlg (O := O') (a ∘ S) j⟩ := by
      apply Subtype.ext
      show q * x * qi = βi * O' (a (S j))
      rw [hx, hO]
    rw [e, map_mul, Subalgebra.coe_mul, hF _ hβi, hOp _ j rfl]
    rfl

end Abstract

/-! ### The operators under a tensor solution -/

section Op

variable {K : Type*} [Field K]

/-- **`O'(h v) = β q O(v) q^{-1}`** in matrix form: for the pairing `N` (of full rank), the
contraction `R₁ C R₂ᵀ` of `h·T` at `h v` gives
`O(R₁ C R₂ᵀ) = O(R₁ N R₂ᵀ) · (R₁^{-1})ᵀ O(C) R₁ᵀ`. -/
theorem opO_actC {n m : ℕ} (hnm : n = m) (N : Matrix (Fin n) (Fin m) K) (hN : N.rank = n)
    (R1 R1i : Matrix (Fin n) (Fin n) K) (h1 : R1i * R1 = 1) (R2 : Matrix (Fin m) (Fin m) K)
    (Cv : Matrix (Fin n) (Fin m) K) :
    opO N (R1 * Cv * R2ᵀ) = opO N (R1 * N * R2ᵀ) * (R1iᵀ * opO N Cv * R1ᵀ) := by
  subst hnm
  simp only [opO, sqM_rfl, dite_true]
  have hu : IsUnit Nᵀ.det := isUnit_det_of_rank _ (by rw [Matrix.rank_transpose, hN])
  have e1 : R1ᵀ * R1iᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  have e2 : Nᵀ * (Nᵀ)⁻¹ = 1 := mul_nonsing_inv _ hu
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R1ᵀ R1iᵀ, e1, Matrix.one_mul, ← Matrix.mul_assoc Nᵀ (Nᵀ)⁻¹, e2,
    Matrix.one_mul]

/-- **The operator of an invariant pairing commutes with the action**: if `P₁ N P₂ᵀ = N` and
`P₁ M P₂ᵀ = M`, then `O(M) = (Nᵀ)^{-1} Mᵀ` commutes with `(P₁^{-1})ᵀ`. -/
theorem opO_comm {n m : ℕ} (hnm : n = m) (N M : Matrix (Fin n) (Fin m) K) (hN : N.rank = n)
    (P1 P1i : Matrix (Fin n) (Fin n) K) (h1 : P1i * P1 = 1) (P2 : Matrix (Fin m) (Fin m) K)
    (hNi : P1 * N * P2ᵀ = N) (hMi : P1 * M * P2ᵀ = M) :
    P1iᵀ * opO N M = opO N M * P1iᵀ := by
  subst hnm
  simp only [opO, sqM_rfl, dite_true]
  have hu : IsUnit Nᵀ.det := isUnit_det_of_rank _ (by rw [Matrix.rank_transpose, hN])
  have e1 : P1ᵀ * P1iᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  have hA : P2 * Nᵀ * P1ᵀ = Nᵀ := by
    have := congrArg transpose hNi
    simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using this
  have hM : P2 * Mᵀ * P1ᵀ = Mᵀ := by
    have := congrArg transpose hMi
    simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using this
  have hNQ : Nᵀ * P1iᵀ = P2 * Nᵀ := by
    calc Nᵀ * P1iᵀ = P2 * Nᵀ * P1ᵀ * P1iᵀ := by rw [hA]
      _ = P2 * Nᵀ := by rw [Matrix.mul_assoc, e1, Matrix.mul_one]
  have hMQ : Mᵀ * P1iᵀ = P2 * Mᵀ := by
    calc Mᵀ * P1iᵀ = P2 * Mᵀ * P1ᵀ * P1iᵀ := by rw [hM]
      _ = P2 * Mᵀ := by rw [Matrix.mul_assoc, e1, Matrix.mul_one]
  have key : Nᵀ * (P1iᵀ * ((Nᵀ)⁻¹ * Mᵀ)) = Nᵀ * ((Nᵀ)⁻¹ * Mᵀ * P1iᵀ) := by
    rw [← Matrix.mul_assoc, hNQ, Matrix.mul_assoc, ← Matrix.mul_assoc Nᵀ, mul_nonsing_inv _ hu,
      Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul,
      hMQ]
  have := congrArg ((Nᵀ)⁻¹ * ·) key
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul] at this
  simpa only [Matrix.mul_assoc] using this

end Op

/-! ### At a call -/

section Call

variable {R : TRoot} {C : ℕ} {g : CallSt} [Fact (pOf g).Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}

theorem actA2_eq (a : g.1.H) : actA2 g ρ a = (ρ 1 a⁻¹)ᵀ := by
  rw [actA2, inv_rho']

theorem actA2_mul (a b : g.1.H) : actA2 g ρ (a * b) = actA2 g ρ a * actA2 g ρ b := by
  rw [actA2_eq, actA2_eq, actA2_eq, _root_.mul_inv_rev, map_mul, transpose_mul]

theorem actA2_mul_inv (a : g.1.H) : actA2 g ρ a * actA2 g ρ a⁻¹ = 1 := by
  rw [← actA2_mul, mul_inv_cancel, actA2_eq, inv_one, map_one, transpose_one]

/-- **`𝔽` is normalized by the action of `H` on `A₂`** (`D` is normal in `H`). -/
theorem conj_endD (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) (k : g.1.H) {X : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1))
    (ZMod (pOf g))} (hX : X ∈ endD g ρ C) : actA2 g ρ k * X * actA2 g ρ k⁻¹ ∈ endD g ρ C := by
  rw [endD, Subalgebra.mem_centralizer_iff] at hX ⊢
  rintro _ ⟨x, hx, rfl⟩
  have hn : k⁻¹ * x * k ∈ GroupIso.W12Cubic.Dh C g ρ := by
    have hf := hT.tinv
    have hv := hf.ok.1.2.2
    have hxG := GroupIso.W10Deep.rhoJ_mem hρ hv.reps_len hv.perms (GroupIso.W10Deep.dims3 hf) k⁻¹
    have hn := GroupIso.W10Deep.dG_normal hf hC _ hxG _ hx
    rw [GroupIso.W12Cubic.mem_Dh, map_mul, map_mul]
    rwa [map_inv, inv_inv] at hn
  have e := hX _ ⟨_, hn, rfl⟩
  have ex : actA2 g ρ x * actA2 g ρ k = actA2 g ρ k * actA2 g ρ (k⁻¹ * x * k) := by
    rw [← actA2_mul, ← actA2_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have ex' : actA2 g ρ k⁻¹ * actA2 g ρ x = actA2 g ρ (k⁻¹ * x * k) * actA2 g ρ k⁻¹ := by
    rw [← actA2_mul, ← actA2_mul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  calc actA2 g ρ x * (actA2 g ρ k * X * actA2 g ρ k⁻¹)
      = actA2 g ρ k * (actA2 g ρ (k⁻¹ * x * k) * X) * actA2 g ρ k⁻¹ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ex, Matrix.mul_assoc (actA2 g ρ k)]
    _ = actA2 g ρ k * (X * actA2 g ρ (k⁻¹ * x * k)) * actA2 g ρ k⁻¹ := by rw [e]
    _ = actA2 g ρ k * X * actA2 g ρ k⁻¹ * actA2 g ρ x := by
        rw [Matrix.mul_assoc (actA2 g ρ k * X), ex', ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Matrix.mul_assoc (actA2 g ρ k)]

/-- `𝔽` is closed under inverses of its invertible elements. -/
theorem inv_mem_endD {X : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))}
    (hX : X ∈ endD g ρ C) (hdet : IsUnit X.det) : X⁻¹ ∈ endD g ρ C := by
  rw [endD, Subalgebra.mem_centralizer_iff] at hX ⊢
  intro Y hY
  have e := hX Y hY
  calc Y * X⁻¹ = X⁻¹ * (X * Y) * X⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul X hdet, Matrix.one_mul]
    _ = X⁻¹ * (Y * X) * X⁻¹ := by rw [e]
    _ = X⁻¹ * Y := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv X hdet, Matrix.mul_one]

theorem actA_ne_zero {v : Fin (g.1.d 0) → ZMod (pOf g)} (k : g.1.H) (hv : v ≠ 0) :
    actA ρ k v ≠ 0 := fun e => hv (GroupIso.W11DeepT.actA_inj ρ k (by
  rw [e, GroupIso.W11DeepT.actA, mulVec_zero]))

variable (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C) (hs : sameType C g.1 ≠ none)
  (hρ : g.1.RepOK (decFp (pOf g)) ρ) (h : g.1.H)
  (hTh : shapeMat (pOf g) g.1.d (fun i => ρ i h) rootShape *ᵥ dT g = dT' g)
include hT hC hs hρ

/-- **`β_h ∈ 𝔽^×`** (`tensor:ordinary-tuples`): the operator `β = O(h·N)` of the transported pairing
lies in `𝔽` (the pairing `h·N` is again `D`-invariant, `D` being normal) and is invertible. -/
theorem beta_facts :
    opO (pairN C g) (actC ρ h (pairN C g)) ∈ endD g ρ C ∧
      IsUnit (opO (pairN C g) (actC ρ h (pairN C g))).det := by
  obtain ⟨hd, hN, hinv⟩ := pairN_facts hT hC hs hρ
  constructor
  · rw [endD, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨x, hx, rfl⟩
    have hn : h⁻¹ * x * h ∈ GroupIso.W12Cubic.Dh C g ρ := by
      have hf := hT.tinv
      have hv := hf.ok.1.2.2
      have hxG := GroupIso.W10Deep.rhoJ_mem hρ hv.reps_len hv.perms (GroupIso.W10Deep.dims3 hf) h⁻¹
      have hn := GroupIso.W10Deep.dG_normal hf hC _ hxG _ hx
      rw [GroupIso.W12Cubic.mem_Dh, map_mul, map_mul]
      rwa [map_inv, inv_inv] at hn
    have hM : ρ 1 x * actC ρ h (pairN C g) * (ρ 2 x)ᵀ = actC ρ h (pairN C g) := by
      have e1 : ρ 1 x * ρ 1 h = ρ 1 h * ρ 1 (h⁻¹ * x * h) := by
        rw [← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      have e2 : ρ 2 x * ρ 2 h = ρ 2 h * ρ 2 (h⁻¹ * x * h) := by
        rw [← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      have := hinv _ hn
      simp only [GroupIso.W11DeepT.actC]
      calc ρ 1 x * (ρ 1 h * pairN C g * (ρ 2 h)ᵀ) * (ρ 2 x)ᵀ
          = (ρ 1 x * ρ 1 h) * pairN C g * (ρ 2 x * ρ 2 h)ᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = ρ 1 h * (ρ 1 (h⁻¹ * x * h) * pairN C g * (ρ 2 (h⁻¹ * x * h))ᵀ) * (ρ 2 h)ᵀ := by
            rw [e1, e2]; simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [this]
    have hc := opO_comm hd (pairN C g) (actC ρ h (pairN C g)) hN (ρ 1 x) (ρ 1 x)⁻¹
      (by rw [inv_rho', ← map_mul, inv_mul_cancel, map_one]) (ρ 2 x) (hinv x hx) hM
    rw [actA2]
    exact hc
  · refine isUnit_det_of_rank _ ?_
    rw [rank_opO hd _ _ hN, GroupIso.W11DeepT.rank_actC, hN]

include hTh in
/-- **`O'(h v) = β q O(v) q^{-1}`** (`tensor:ordinary-tuples`), with `q = (ρ₁(h)^{-1})ᵀ` and
`q^{-1} = ρ₁(h)ᵀ`. -/
theorem op_cov (v : Fin (g.1.d 0) → ZMod (pOf g)) :
    opO (pairN C g) (contr g.1.d (actA ρ h v) (dT' g)) =
      opO (pairN C g) (actC ρ h (pairN C g)) *
        (actA2 g ρ h * opO (pairN C g) (contr g.1.d v (dT g)) * actA2 g ρ h⁻¹) := by
  obtain ⟨hd, hN, -⟩ := pairN_facts hT hC hs hρ
  rw [contr_actA ρ h hTh, GroupIso.W11DeepT.actC, GroupIso.W11DeepT.actC, actA2_eq, actA2_eq,
    inv_inv]
  exact opO_actC hd _ hN (ρ 1 h) (ρ 1 h⁻¹) (by rw [← map_mul, inv_mul_cancel, map_one]) _ _

include hTh in
/-- **`T'` passes every test when `T` does and a tensor solution exists** (`tensor:ordinary-tuples`: conjugation by `q` identifies `𝓑_S` with `𝓑'_{hS}` and preserves the dimensions of
annihilators). -/
theorem passes_of_solution
    (hall : ∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
      Passes g ρ C (pairN C g) (dT g) S) :
    ∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
      Passes g ρ C (pairN C g) (dT' g) S := by
  intro S' ⟨i, hi⟩
  obtain ⟨hB, -⟩ := beta_facts hT hC hs hρ h
  let S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g) := fun j => actA ρ h⁻¹ (S' j)
  have hS : ∃ j, S j ≠ 0 := ⟨i, actA_ne_zero h⁻¹ hi⟩
  have hqi : actA2 g ρ h⁻¹ * actA2 g ρ h = 1 := by
    have := actA2_mul_inv (ρ := ρ) h⁻¹; rwa [inv_inv] at this
  have key := passes_conj (O := fun v => opO (pairN C g) (contr g.1.d v (dT g)))
    (O' := fun v => opO (pairN C g) (contr g.1.d v (dT' g))) (a := actA ρ h)
    (q := actA2 g ρ h) (qi := actA2 g ρ h⁻¹)
    (β := actA2 g ρ h⁻¹ * opO (pairN C g) (actC ρ h (pairN C g)) * actA2 g ρ h)
    (actA2_mul_inv h) hqi
    (fun x hx => by
      have := conj_endD hT hC hρ h⁻¹ hx; rwa [inv_inv] at this)
    (by have := conj_endD hT hC hρ h⁻¹ hB; rwa [inv_inv] at this)
    (fun v => by
      show actA2 g ρ h⁻¹ * opO (pairN C g) (contr g.1.d (actA ρ h v) (dT' g)) * actA2 g ρ h = _
      rw [op_cov hT hC hs hρ h hTh]
      simp only [Matrix.mul_assoc]
      rw [hqi, Matrix.mul_one]) S (hall S hS)
  have e : actA ρ h ∘ S = S' := funext fun j => by
    show actA ρ h (actA ρ h⁻¹ (S' j)) = S' j
    rw [← GroupIso.W11DeepT.actA_mul, mul_inv_cancel, GroupIso.W11DeepT.actA_one]
  rw [e] at key
  exact key

include hTh in
/-- **`(tensor:T3-covariance)`** (`tensor:ordinary-field-maps`): for compatible field-value systems `λ_T`,
`λ_{T'}` (with the same embedding `ε` of `𝔽` into the same field `K`) and a tensor solution `h`,
there are `β ∈ 𝔽^×` and `j < L²` with `λ_{T'}(h v) = ε(β) λ_T(v)^{p^j}` for all `v ∈ A₁`. -/
theorem covariance {L : ℕ} {K : Subalgebra (ZMod (pOf g)) (Matrix (Fin L) (Fin L) (ZMod (pOf g)))}
    (hK : IsField K) {ε : endD g ρ C →+* K}
    {lam lam' : (Fin (g.1.d 0) → ZMod (pOf g)) → Matrix (Fin L) (Fin L) (ZMod (pOf g))}
    (h0 : lam 0 = 0) (h0' : lam' 0 = 0)
    (hsys : CompSys (endD g ρ C) (fun v => opO (pairN C g) (contr g.1.d v (dT g)))
      (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) K ε lam)
    (hsys' : CompSys (endD g ρ C) (fun v => opO (pairN C g) (contr g.1.d v (dT' g)))
      (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) K ε lam') :
    ∃ x, ∃ hx : x ∈ endD g ρ C, x ≠ 0 ∧ ∃ j < L * L, ∀ v,
      lam' (actA ρ h v) = ((ε ⟨x, hx⟩ : K) : Matrix (Fin L) (Fin L) (ZMod (pOf g))) *
        lam v ^ (pOf g ^ j) := by
  classical
  obtain ⟨hB, hBu⟩ := beta_facts hT hC hs hρ h
  set B := opO (pairN C g) (actC ρ h (pairN C g)) with hBdef
  have hBi : B⁻¹ ∈ endD g ρ C := inv_mem_endD hB hBu
  have hqi : actA2 g ρ h⁻¹ * actA2 g ρ h = 1 := by
    have := actA2_mul_inv (ρ := ρ) h⁻¹; rwa [inv_inv] at this
  have hsys'' := compSys_conj (O := fun v => opO (pairN C g) (contr g.1.d v (dT g)))
    (O' := fun v => opO (pairN C g) (contr g.1.d v (dT' g))) (a := actA ρ h)
    (actA2_mul_inv h) hqi (fun x hx => conj_endD hT hC hρ h hx) hBi
    (fun v => by
      show _ = B⁻¹ * opO (pairN C g) (contr g.1.d (actA ρ h v) (dT' g))
      rw [op_cov hT hC hs hρ h hTh, ← hBdef, ← Matrix.mul_assoc, nonsing_inv_mul _ hBu,
        Matrix.one_mul])
    (fun v hv => actA_ne_zero h hv) hsys'
  obtain ⟨j, hj, hjv⟩ := compSys_unique (two_c hT hC hρ) hK hsys hsys''
  have hpos := hT.pos 1 (by norm_num)
  have hB0 : B ≠ 0 := by
    intro e
    have : Nonempty (Fin (g.1.d 1)) := ⟨⟨0, hpos⟩⟩
    rw [e, Matrix.det_zero] at hBu
    exact not_isUnit_zero hBu
  have hone : ((ε ⟨B, hB⟩ : K) : Matrix (Fin L) (Fin L) (ZMod (pOf g))) *
      ((ε ⟨B⁻¹, hBi⟩ : K) : Matrix (Fin L) (Fin L) (ZMod (pOf g))) = 1 := by
    rw [← Subalgebra.coe_mul, ← map_mul]
    have : (⟨B, hB⟩ * ⟨B⁻¹, hBi⟩ : endD g ρ C) = 1 := Subtype.ext (mul_nonsing_inv _ hBu)
    rw [this, map_one]; rfl
  refine ⟨B, hB, hB0, j, hj, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv
    rw [h0, zero_pow (pow_ne_zero _ (Fact.out : (pOf g).Prime).ne_zero), Matrix.mul_zero,
      GroupIso.W11DeepT.actA, mulVec_zero, h0']
  · rw [← hjv v hv, ← Matrix.mul_assoc, hone, Matrix.one_mul]

end Call

end GroupIso.W17FMaps
