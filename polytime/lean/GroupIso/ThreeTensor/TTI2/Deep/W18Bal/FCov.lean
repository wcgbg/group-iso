import GroupIso.ThreeTensor.TTI2.Deep.W17FMaps.Conj
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.ZMath

/-!
# The balanced one-pair pattern: covariance of the compatible field-value maps

The covariance `λ_y ∘ h = κ θ λ_x` modulo `𝕂` used in the injective case of
`tensor:g7-field-value-exits` (hypothesis `tensor:g7-field-value-exits`, proof of `tensor:g7-field-value-exits`) for the
balanced one-pair pattern of `tensor:affine-reduction`: conjugation by
`A(h)` identifies the tuple algebras of the source with those of the target
(`tensor:balanced-pairing-contractions`), the pairing translations move the
operators by elements of `𝕂` ("Modulo the original defining field these maps are unchanged by all
pairing translations", `tensor:affine-reduction`), and the uniqueness of compatible embeddings up to one
common Frobenius automorphism (`tensor:compatible-field-quotients`,
`W17FMaps.compSys_unique`) gives one `θ`.

Abstract part (operators `O`, `O'` with `q⁻¹ O'(a v) q = O(v) β + t(v)`, `β, t(v) ∈ 𝔽`):

* `pull_le`: conjugation by `q⁻¹` maps `𝓑'_{aS}` into `𝓑_S`;
* `compSys_pull`: a compatible system `λ` for `O` gives one for `O'`, with the values
  `w ↦ λ(a⁻¹ w) ε(β) + ε(t(a⁻¹ w))`;
* `cov_abs`: if `λ'` is any compatible system for `O'` in the same field, then
  `λ'(a v) = ε(β') λ(v)^{p^j} + ε(s_v)` with `β', s_v ∈ 𝔽` and `j < L²`.

In the setting of `TTI2/Deep/W17Bal/Math.lean` (operators `O_T(ξ) = T(ξ) N₀^{-1}`):

* `op_rel`: for `T' = h·T + J`, `J` in the pairing submodule,
  `A(h)^{-1} O_{T'}(Cm(h⁻¹)ᵀ ξ) A(h) = O_T(ξ) β + t(ξ)` with `β, t(ξ) ∈ 𝕂`;
* `good_of_lam`: a nonzero mark whose value under a compatible system lies in `ε(𝕂)` has a
  scalar (`W17Bal.Good`), so it lies in `W18Bal.zSet`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Bal

open Matrix Module
open GroupIso.W17FMaps (bAlg CompSys fd_le_bAlg op_mem_bAlg conjHom finrank_annKer_comp
  compSys_unique conj_mul s1 s1_ne)

/-! ### Transport of compatible systems -/

section Abstract

variable {p : ℕ} [Fact p.Prime] {n L : ℕ}
  {Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
  {V : Type*} {O O' : V → Matrix (Fin n) (Fin n) (ZMod p)} {a ainv : V → V}
  {q qi β : Matrix (Fin n) (Fin n) (ZMod p)} {t : V → Matrix (Fin n) (Fin n) (ZMod p)}

/-- **Conjugation by `q⁻¹` maps the algebra of the image triple into the algebra of the triple**:
if `q qi = 1`, `qi 𝔽 q ⊆ 𝔽` and `qi O'(a v) q = O(v) β + t(v)` with `β, t(v) ∈ 𝔽`, then
`qi 𝓑'_{aS} q ⊆ 𝓑_S`. -/
theorem pull_le (hq : q * qi = 1) (hFd : ∀ x ∈ Fd, qi * x * q ∈ Fd) (hβ : β ∈ Fd)
    (ht : ∀ v, t v ∈ Fd) (hO : ∀ v, qi * O' (a v) * q = O v * β + t v) (S : Fin 3 → V) :
    ∀ b ∈ bAlg Fd O' (a ∘ S), qi * b * q ∈ bAlg Fd O S := by
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨i, rfl⟩
    · exact fd_le_bAlg _ (hFd y hy)
    · show qi * O' (a (S i)) * q ∈ _
      rw [hO]
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (op_mem_bAlg (O := O) S i)
        (fd_le_bAlg _ hβ)) (fd_le_bAlg _ (ht _))
  | algebraMap r => exact fd_le_bAlg _ (hFd _ (Fd.algebraMap_mem r))
  | add y z _ _ ihy ihz =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact Subalgebra.add_mem _ ihy ihz
  | mul y z _ _ ihy ihz =>
    rw [conj_mul hq]
    exact Subalgebra.mul_mem _ ihy ihz

variable [Zero V] {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))}

/-- **A compatible system for `O` gives one for `O'`** (`tensor:balanced-pairing-contractions` with `tensor:affine-reduction`):
with `qi O'(a v) q = O(v) β + t(v)`, the maps `ψ_{a⁻¹ S'}(qi · q)` form a compatible system for
`O'` with the embedding `x ↦ ε(qi x q)` of `𝔽` and the values `w ↦ λ(a⁻¹ w) ε(β) + ε(t(a⁻¹ w))`. -/
theorem compSys_pull {c : ℕ} (hq : q * qi = 1) (hqi : qi * q = 1)
    (hFd : ∀ x ∈ Fd, qi * x * q ∈ Fd) (hβ : β ∈ Fd) (ht : ∀ v, t v ∈ Fd)
    (hO : ∀ v, qi * O' (a v) * q = O v * β + t v) (ha : ∀ w, a (ainv w) = w)
    (hainv : ∀ w, w ≠ 0 → ainv w ≠ 0) {ε : Fd →+* K}
    {lam : V → Matrix (Fin L) (Fin L) (ZMod p)} (h : CompSys Fd O c K ε lam) :
    CompSys Fd O' c K (ε.comp (conjHom hqi hq hFd))
      (fun w => lam (ainv w) * ((ε ⟨β, hβ⟩ : K) : Matrix (Fin L) (Fin L) (ZMod p)) +
        ((ε ⟨t (ainv w), ht _⟩ : K) : Matrix (Fin L) (Fin L) (ZMod p))) := by
  intro S' ⟨k, hk⟩
  have hS' : a ∘ (ainv ∘ S') = S' := funext fun i => ha (S' i)
  obtain ⟨ψ, hF, hOp, hc⟩ := h (ainv ∘ S') ⟨k, hainv _ hk⟩
  have hle := pull_le hq hFd hβ ht hO (ainv ∘ S')
  rw [hS'] at hle
  refine ⟨ψ.comp (conjHom hqi hq hle), fun x hx => ?_, fun x j hx => ?_,
    hc.trans (finrank_annKer_comp hqi hq hle ψ)⟩
  · rw [RingHom.comp_apply, hF _ (hFd _ hx)]
    rfl
  · rw [RingHom.comp_apply]
    have e : (conjHom hqi hq hle x : bAlg Fd O (ainv ∘ S')) =
        ⟨O (ainv (S' j)), op_mem_bAlg (O := O) (ainv ∘ S') j⟩ * ⟨β, fd_le_bAlg _ hβ⟩ +
          ⟨t (ainv (S' j)), fd_le_bAlg _ (ht _)⟩ := by
      apply Subtype.ext
      show qi * x * q = O (ainv (S' j)) * β + t (ainv (S' j))
      rw [hx, ← hO, ha]
    rw [e, RingHom.map_add, RingHom.map_mul, Subalgebra.coe_add, Subalgebra.coe_mul, hOp _ j rfl,
      hF _ hβ, hF _ (ht _)]
    rfl

/-- **The covariance of compatible systems** (`tensor:g7-field-value-exits`, `tensor:compatible-field-quotients`): if `n < 2c`,
`qi O'(a v) q = O(v) β + t(v)` with `β, t(v) ∈ 𝔽`, `a` is a bijection fixing only `0` at `0`,
and `λ`, `λ'` are compatible systems for `O`, `O'` in the same field `K` with the same embedding
`ε` of `𝔽`, then there are `β' ∈ 𝔽` and `j < L²` such that every nonzero `v` has
`λ'(a v) = ε(β') λ(v)^{p^j} + ε(s_v)` for some `s_v ∈ 𝔽`. -/
theorem cov_abs [Fintype V] [DecidableEq V] {c : ℕ} (hc : n < 2 * c) (hK : IsField K)
    (hq : q * qi = 1) (hqi : qi * q = 1)
    (hFd : ∀ x ∈ Fd, qi * x * q ∈ Fd) (hβ : β ∈ Fd) (ht : ∀ v, t v ∈ Fd)
    (hO : ∀ v, qi * O' (a v) * q = O v * β + t v) (ha : ∀ w, a (ainv w) = w)
    (ha' : ∀ v, ainv (a v) = v) (hainv : ∀ w, w ≠ 0 → ainv w ≠ 0)
    (ha0 : ∀ v, v ≠ 0 → a v ≠ 0) {ε : Fd →+* K}
    {lam lam' : V → Matrix (Fin L) (Fin L) (ZMod p)}
    (h : CompSys Fd O c K ε lam) (h' : CompSys Fd O' c K ε lam') :
    ∃ β' : Fd, ∃ j < L * L, ∀ v, v ≠ 0 → ∃ s : Fd,
      lam' (a v) = ((ε β' : K) : Matrix (Fin L) (Fin L) (ZMod p)) * lam v ^ (p ^ j) +
        ((ε s : K) : Matrix (Fin L) (Fin L) (ZMod p)) := by
  let _ : Field K := hK.toField
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  obtain ⟨j, hj, hu⟩ := compSys_unique hc hK
    (compSys_pull hq hqi hFd hβ ht hO ha hainv h) h'
  refine ⟨⟨β, hβ⟩ ^ (p ^ j), j, hj, fun v hv => ⟨⟨t v, ht v⟩ ^ (p ^ j), ?_⟩⟩
  rw [hu (a v) (ha0 v hv)]
  simp only [ha']
  -- the value of `λ` at `v` lies in `K`
  obtain ⟨ψ, -, hOp, -⟩ := h (s1 v) (s1_ne hv)
  have hlv : lam v = ((ψ ⟨O v, op_mem_bAlg (O := O) (s1 v) 0⟩ : K) :
      Matrix (Fin L) (Fin L) (ZMod p)) := (hOp _ 0 rfl).symm
  rw [hlv, map_pow, map_pow]
  set X : K := ψ ⟨O v, op_mem_bAlg (O := O) (s1 v) 0⟩
  set B : K := ε ⟨β, hβ⟩
  set T : K := ε ⟨t v, ht v⟩
  have e : (X * B + T) ^ (p ^ j) = B ^ (p ^ j) * X ^ (p ^ j) + T ^ (p ^ j) := by
    rw [add_pow_char_pow, mul_pow, mul_comm]
  have e' := congrArg (fun z : K => (z : Matrix (Fin L) (Fin L) (ZMod p))) e
  simp only [Subalgebra.coe_pow, Subalgebra.coe_add, Subalgebra.coe_mul] at e'
  exact e'

end Abstract

/-! ### The operators of the balanced one-pair pattern -/

section Op

open GroupIso.W16Jz GroupIso.W17Bal

variable {K : Type*} [Field K] {G : Type*} [Group G] {m a b : ℕ}
  {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) K} {B : G →* Matrix (Fin b) (Fin b) K}
  {N₀ : Matrix (Fin a) (Fin b) K} {Cm : G →* Matrix (Fin m) (Fin m) K}

/-- **The operators under the action and the pairing translations** (`tensor:balanced-pairing-contractions`): for `T' = h·T + J` with `J` in the pairing submodule and `N'` the inverse of `N₀`,
`A(h)^{-1} O_{T'}(Cm(h⁻¹)ᵀ ξ) A(h) = O_T(ξ) β + t(ξ)`, where `O_T(ξ) = T(ξ) N'`,
`β = A(h)^{-1} κ_h A(h)` and `t(ξ) = A(h)^{-1} J(Cm(h⁻¹)ᵀ ξ) N' A(h)` lie in `𝕂`. -/
theorem op_rel (hS : Setting D A B N₀) {N' : Matrix (Fin b) (Fin a) K} (hN : N₀ * N' = 1)
    (hN' : N' * N₀ = 1) (h : G) (T j : Ten K m a b) (hj : InJ A B D j) :
    ∃ β ∈ commSub D A,
      (∀ ξ, A h⁻¹ * (con j ((Cm h⁻¹)ᵀ *ᵥ ξ) * N') * A h ∈ commSub D A) ∧
      ∀ ξ, A h⁻¹ * (con (act Cm A B h T + j) ((Cm h⁻¹)ᵀ *ᵥ ξ) * N') * A h =
        con T ξ * N' * β + A h⁻¹ * (con j ((Cm h⁻¹)ᵀ *ᵥ ξ) * N') * A h := by
  obtain ⟨κ, hκ, e⟩ := exists_kappa hS h
  have hAA : A h⁻¹ * A h = 1 := inv_mul_hom A h
  have hAA' : A h * A h⁻¹ = 1 := mul_inv_hom A h
  refine ⟨A h⁻¹ * κ * A h, by simpa using conj_mem_comm hS h⁻¹ hκ, fun ξ => ?_, fun ξ => ?_⟩
  · obtain ⟨s, hs, es⟩ := exists_scalar hS (con_mem_pair hj ((Cm h⁻¹)ᵀ *ᵥ ξ))
    rw [es, Matrix.mul_assoc s N₀ N', hN, Matrix.mul_one]
    simpa using conj_mem_comm hS h⁻¹ hs
  · -- `N₀ B(h)ᵀ N' = A(h)⁻¹ κ`
    have e1 : (B h)ᵀ * N' = N' * (A h⁻¹ * κ) := by
      have e2 : N₀ * (B h)ᵀ = A h⁻¹ * κ * N₀ := by
        calc N₀ * (B h)ᵀ = A h⁻¹ * (A h * N₀ * (B h)ᵀ) := by
              simp only [← Matrix.mul_assoc, hAA, Matrix.one_mul]
          _ = A h⁻¹ * κ * N₀ := by rw [e, Matrix.mul_assoc]
      calc (B h)ᵀ * N' = N' * (N₀ * (B h)ᵀ) * N' := by
            rw [← Matrix.mul_assoc, hN', Matrix.one_mul]
        _ = N' * (A h⁻¹ * κ) := by
            rw [e2, Matrix.mul_assoc N' (A h⁻¹ * κ * N₀) N', Matrix.mul_assoc (A h⁻¹ * κ) N₀ N',
              hN, Matrix.mul_one]
    rw [con_add, con_act, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
    congr 1
    calc A h⁻¹ * (A h * con T ξ * (B h)ᵀ * N') * A h =
          (A h⁻¹ * A h) * con T ξ * ((B h)ᵀ * N') * A h := by simp only [Matrix.mul_assoc]
      _ = con T ξ * N' * (A h⁻¹ * κ * A h) := by
          rw [hAA, Matrix.one_mul, e1]; simp only [Matrix.mul_assoc]

end Op

/-! ### Field values in the embedded scalars -/

section Lam

open GroupIso.W16Jz GroupIso.W17Bal

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {m a b L : ℕ}
  {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) (ZMod p)}
  {N₀ : Matrix (Fin a) (Fin b) (ZMod p)}

/-- **A value in the embedded scalars gives a scalar up to small rank** (`tensor:compatible-field-quotients`):
for a compatible system `λ` of the operators `O_T(ξ) = T(ξ) N'` with annihilators of dimension at
least `need`, `3 (a - need) < a`, a nonzero mark `u` with `λ(u) = ε(c)`, `c ∈ 𝕂`, satisfies
`3 rank(T(u) - c N₀) < a`. -/
theorem good_of_lam {N' : Matrix (Fin b) (Fin a) (ZMod p)} (hN' : N' * N₀ = 1) {need : ℕ}
    (hneed : 3 * (a - need) < a) {T : Ten (ZMod p) m a b}
    {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))} {ε : commSub D A →+* K}
    {lam : (Fin m → ZMod p) → Matrix (Fin L) (Fin L) (ZMod p)}
    (hsys : CompSys (commSub D A) (fun ξ => con T ξ * N') need K ε lam) {u : Fin m → ZMod p}
    (hu : u ≠ 0) (c : commSub D A) (he : lam u = ((ε c : K) : Matrix (Fin L) (Fin L) (ZMod p))) :
    Good N₀ T u (c : Matrix (Fin a) (Fin a) (ZMod p)) := by
  obtain ⟨ψ, hF, hO, hc⟩ := hsys (s1 u) (s1_ne hu)
  set M : bAlg (commSub D A) (fun ξ => con T ξ * N') (s1 u) :=
    ⟨con T u * N', op_mem_bAlg (O := fun ξ => con T ξ * N') (s1 u) 0⟩
  set cc : bAlg (commSub D A) (fun ξ => con T ξ * N') (s1 u) := ⟨c, fd_le_bAlg _ c.2⟩
  have h1 : ψ M = ψ cc := Subtype.ext (by
    rw [hO M 0 rfl, hF cc c.2]
    exact he)
  have h0 : ψ (M - cc) = 0 := by rw [RingHom.map_sub, h1, sub_self]
  have hr : ((M - cc : bAlg (commSub D A) (fun ξ => con T ξ * N') (s1 u)) :
      Matrix (Fin a) (Fin a) (ZMod p)).rank ≤ a - need :=
    rank_le_of_ann (W := GroupIso.W14T23.annKer _ ψ) (fun w hw => hw (M - cc) h0) hc
  have hxN : ((M - cc : bAlg (commSub D A) (fun ξ => con T ξ * N') (s1 u)) :
      Matrix (Fin a) (Fin a) (ZMod p)) * N₀ = con T u - (c : Matrix (Fin a) (Fin a) (ZMod p)) * N₀ := by
    show (con T u * N' - (c : Matrix (Fin a) (Fin a) (ZMod p))) * N₀ = _
    rw [Matrix.sub_mul, Matrix.mul_assoc, hN', Matrix.mul_one]
  have h2 := Matrix.rank_mul_le_left ((M - cc : bAlg (commSub D A) (fun ξ => con T ξ * N') (s1 u)) :
    Matrix (Fin a) (Fin a) (ZMod p)) N₀
  rw [hxN] at h2
  unfold Good
  omega

end Lam

end GroupIso.W18Bal
