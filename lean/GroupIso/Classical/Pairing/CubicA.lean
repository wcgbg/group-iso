import GroupIso.Classical.Pairing.Steps
import GroupIso.Classical.P6bPrCubA.SpCoordC
import GroupIso.Classical.W4PrA.LinAssembly
import GroupIso.Classical.W4PrA.OrthCoord
import GroupIso.Classical.W4PrA.TwoFac
import GroupIso.Classical.W4PrA.PairOrth
import GroupIso.Classical.W4PrA.PairLin
import GroupIso.Classical.W4PrA.UnitPair
import GroupIso.Classical.W4PrA.UnitTriAsm

/-!
# Pairing submodules and the cubic cohomology (Appendix C.5): part CubicA

Split verbatim from `GroupIso/Classical/Pairing.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.

Status of the case steps of `tensor:binary-insertion-support`:

* `binary_distinct_factors` is proved (helpers in `GroupIso/Classical/P6bPrCubA/`).
* The weight-space step (`tensor:binary-insertion-support`) is proved once for the other five case steps
  (`P6bPrCubA.triKilled_of_weightKilled`); each is proved from its coordinate argument, whose
  hypothesis `P6bPrCubA.TriKilled` replaces `WeightKilled`.
* `binary_same_symplectic` is proved: its coordinate argument `binary_same_symplectic_tri` is
  proved (`P6bPrCubA.same_symplectic_coord`, helpers in `GroupIso/Classical/P6bPrCubA/Sp*.lean`
  and `Coord.lean`).
* `binary_same_linear` and `binary_same_orthogonal` are proved: their coordinate arguments
  `binary_same_linear_tri` and `binary_same_orthogonal_tri` are proved
  (`W4PrA.same_linear_coord`, `W4PrA.same_orthogonal_coord`, helpers in
  `GroupIso/Classical/W4PrA/Lin*.lean` and `Orth*.lean`).
* `binary_two_factors` is proved: its coordinate argument `binary_two_factors_tri` follows
  (free-factor separation and slices, `W4PrA.two_factors_12`, `_13`, `_23`) from the
  two-position statement `binary_pair_inv` for the repeated factor, proved for special linear,
  symplectic, orthogonal and special unitary factors (`W4PrA.pair_inv_lin`, `pair_inv_sp`,
  `pair_inv_orth`, and `binary_two_factors_unitary_pair` from `W4PrA.pair_inv_unit`).
* `binary_same_unitary` is proved: its coordinate argument `binary_same_unitary_tri` is proved
  (`W4PrA.same_unitary_coord`, helpers in `GroupIso/Classical/W4PrA/UnitTri*.lean`).
-/

namespace GroupIso.Classical

open Matrix
open scoped TensorProduct

section CharTwoCubic

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- The factors are special linear, special unitary, symplectic or even orthogonal (in
characteristic 2 every nondegenerate quadratic space has even dimension). -/
def KProd.Types (Fm : ∀ i, ClForm K (ns i)) : Prop := ∀ i, Even (ns i) ∨ ¬(Fm i).IsOrthogonal

/-- Witt's extension theorem for the formed space `F` (the conclusion of
`Cited.taylor92_witt_extension`): an injective form-preserving linear map from a subspace extends
to an element of the full isometry group. -/
def WittExt {K : Type} [Field K] {n : ℕ} (F : ClForm K n) : Prop :=
  ∀ (U : Submodule K (Fin n → K)) (f : U →ₗ[K] (Fin n → K)), Function.Injective f →
    (match F with
      | .linear => False
      | .symplectic J => ∀ u v : U,
          f u ⬝ᵥ J *ᵥ f v = (u : Fin n → K) ⬝ᵥ J *ᵥ (v : Fin n → K)
      | .unitary σ H => ∀ u v : U,
          (fun i => σ (f u i)) ⬝ᵥ H *ᵥ f v =
            (fun i => σ ((u : Fin n → K) i)) ⬝ᵥ H *ᵥ (v : Fin n → K)
      | .orthogonal Q => ∀ u : U, Q (f u) = Q u) →
    ∃ g ∈ F.full, ∀ u : U, (g : Matrix (Fin n) (Fin n) K) *ᵥ (u : Fin n → K) = f u

omit [CharP K 2] in
/-- Witt extension for every valid formed space over a finite field: the cited theorem
[Taylor92, Thm 7.4] (`Cited.taylor92_witt_extension`). -/
theorem wittExt_of_valid {n : ℕ} (F : ClForm K n) (hF : F.Valid) : WittExt F := by
  intro U f hf hiso
  cases F with
  | linear => exact hiso.elim
  | symplectic J => exact Cited.taylor92_witt_extension _ hF U f hf hiso
  | unitary σ H => exact Cited.taylor92_witt_extension _ hF U f hf hiso
  | orthogonal Q => exact Cited.taylor92_witt_extension _ hF U f hf hiso

/-- **Step: three different factors** (`tensor:binary-insertion-support`: "Three independent factors give
zero immediately by support three"). If the three positions belong to three different factors,
an invariant subspace `P` killed by the weight projectors (`WeightKilled`) is zero (and `J(T) = 0`).

Proof (`P6bPrCubA.distinct_factors_of_rich`): for elements `g_k` of order dividing three of the
three factors, the product of the group-algebra elements `g_k + g_k²` (the complements
`1 - e_{⟨g_k⟩}` of the averaging idempotents, characteristic 2) acts on `T` as the idempotent
`π₁ ⊗ π₂ ⊗ π₃`, `π_k` the projection along the fixed space of `g_k` on the `k`-th position, and
as zero in degree at most two (two positions miss one of the three factors). So these elements
kill `P`. Every factor contains, for each nonzero vector of each natural, dual or twisted module,
such an element moving it (`P6bPrCubA.rich_of_inRange`: products of two transvections,
symplectic transvections, unitary transvections along a hyperbolic pair, or orthogonal
reflections), hence `P = 0`. No citation is needed. -/
theorem binary_distinct_factors (hF : KProd.InRange Fm 36 12) (s₁ s₂ s₃ : Slot t)
    (h12 : s₁.1 ≠ s₂.1) (h13 : s₁.1 ≠ s₃.1) (h23 : s₂.1 ≠ s₃.1) (P : Submodule K _)
    (hW : WeightKilled (Fm := Fm) 2
      (cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃)) P) :
    P = ⊥ :=
  P6bPrCubA.distinct_factors_of_rich (fun i => P6bPrCubA.rich_of_inRange hF i) s₁ s₂ s₃ h12 h13
    h23 P hW

/-- **Step: two positions in one special unitary factor** (`tensor:binary-insertion-support`).
For a factor `SU(σ, H)` in the range of `tensor:binary-insertion-support`, a subspace `S` of
`V_A ⊗ V_B` (two positions of this factor: natural, dual or twisted) that is invariant under the
factor and killed by its admissible pairs (`W4PrA.PairKilled`: `E_A(g₀) ⊗ E_B(g₁)` kills `S` for
elements `g₀, g₁` of order dividing three with `(g₀ - 1)(g₁ - 1) = (g₁ - 1)(g₀ - 1) = 0`) consists
of invariants.

Proof (`W4PrA.pair_inv_unit`): read `v ∈ S` as a form `G(y, z)` through the Hermitian slot
functionals (`W4PrA.slotU`). In an orthonormal basis (`P6bDerTr.unit_frame`) the span of two basis
vectors contains a hyperbolic pair, so it represents every Hermitian norm (by the trace), and the
product of the unitary transvections along the pair lies in `SU`, has order three and moves the
whole plane; Hermitian Witt extension (`hWitt`) moves an independent orthogonal pair into two such
planes, and the conjugated elements stay in `SU` (`SU` is normal in `U`), so `G` vanishes on
orthogonal pairs (`tensor:binary-insertion-support`). With additive replacements for repeated isotropic
arguments, `G` is `c` times the identity in the orthonormal basis ("its second functional is
proportional to `b(x, -)`, and comparison at independent `x` makes the scalar constant",
`tensor:binary-insertion-support`), and for `c ≠ 0` the vanishing on `(p₀ + s p₁, p₀ + σ(s)⁻¹ p₁)` gives
`ψ_A = ψ_B ∘ σ` (the Hermitian dual-twist condition of `tensor:binary-insertion-support`). Hence
`G(y, z) = c ψ_B(h(y, z))`, which is invariant under `U(σ, H)`, and `G` determines `v`. -/
theorem binary_two_factors_unitary_pair (hF : KProd.InRange Fm 36 12) (i : Fin t) (σ : K ≃+* K)
    (H : Matrix (Fin (ns i)) (Fin (ns i)) K) (hH : Fm i = .unitary σ H) (hWitt : WittExt (Fm i))
    (rA : ℕ) (dA : Bool) (rB : ℕ) (dB : Bool) : W4PrA.PairInvStmt (Fm := Fm) i rA dA rB dB := by
  refine W4PrA.pair_inv_unit hF i σ H hH (fun U φ hinj hpres => ?_) rA dA rB dB
  rw [hH] at hWitt
  exact hWitt U φ hinj hpres

/-- **The two-position statement** for every factor in the range of
`tensor:binary-insertion-support`: `W4PrA.pair_inv_lin`,
`W4PrA.pair_inv_sp`, `W4PrA.pair_inv_orth` and `binary_two_factors_unitary_pair`. -/
theorem binary_pair_inv (hF : KProd.InRange Fm 36 12) (hWitt : ∀ i, WittExt (Fm i)) (i : Fin t)
    (rA : ℕ) (dA : Bool) (rB : ℕ) (dB : Bool) : W4PrA.PairInvStmt (Fm := Fm) i rA dA rB dB := by
  have hW := hWitt i
  cases hFi : Fm i with
  | linear => exact W4PrA.pair_inv_lin hF i hFi rA dA rB dB
  | symplectic J => exact W4PrA.pair_inv_sp hF i J hFi rA dA rB dB
  | unitary σ H => exact binary_two_factors_unitary_pair hF i σ H hFi hW rA dA rB dB
  | orthogonal Q =>
    refine W4PrA.pair_inv_orth hF i Q hFi (fun U φ hinj hpres => ?_) rA dA rB dB
    rw [hFi] at hW
    exact hW U φ hinj hpres

/-- **Step: two positions in one factor, coordinate argument** (`tensor:binary-insertion-support`). If
exactly two of the three positions belong to the same factor and every admissible triple kills the
invariant subspace `P` (`P6bPrCubA.TriKilled`), then `P ≤ J(T)`.

Proof (`W4PrA.two_factors_12`, `_13`, `_23`, one for each placement of the free position):
admissible triples made of two elements of the repeated factor and one element of order three of
the free factor kill `P` (`W4PrA.adm3_mix`). The free factor has no nonzero vector fixed by all its
elements of order three (`P6bPrCubA.rich_of_inRange`: "conjugating its torus tests every free
coordinate", `tensor:binary-insertion-support`), so the free position can be dropped (`W4PrA.sep_slot`): the slices
of `u ∈ P` along the standard basis of the free position are killed by the admissible pairs of the
repeated factor (`W4PrA.PairKilled`), and they span a subspace invariant under that factor. By the
two-position statement `binary_pair_inv` ("the repeated-factor bilinear form must vanish on all
orthogonal pairs, hence be a multiple of the pairing", `tensor:binary-insertion-support`) the slices are
invariant pairings, so `u` is a sum of insertions `κ(η ⊗ e_c)` with `η ∈ B` (`W4PrA.recon₁`,
`recon₂`, `recon₃`). The type hypothesis `hT` is not needed. -/
theorem binary_two_factors_tri (hF : KProd.InRange Fm 36 12) (hT : KProd.Types Fm)
    (hWitt : ∀ i, WittExt (Fm i)) (s₁ s₂ s₃ : Slot t)
    (hshare : s₁.1 = s₂.1 ∨ s₁.1 = s₃.1 ∨ s₂.1 = s₃.1) (hnot : ¬(s₁.1 = s₂.1 ∧ s₂.1 = s₃.1))
    (P : Submodule K _)
    (hP : ∀ g, ∀ x ∈ P,
      cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) g x ∈ P)
    (hW : P6bPrCubA.TriKilled (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂)
      (sRep (Fm := Fm) 2 s₃) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) := by
  -- The type hypothesis is not needed.
  let _ := hT
  have hR := fun i => P6bPrCubA.rich_of_inRange hF i
  obtain ⟨i₁, r₁, d₁⟩ := s₁
  obtain ⟨i₂, r₂, d₂⟩ := s₂
  obtain ⟨i₃, r₃, d₃⟩ := s₃
  simp only at hshare hnot ⊢
  by_cases h12 : i₁ = i₂
  · subst h12
    have h13 : i₁ ≠ i₃ := fun h => hnot ⟨rfl, h⟩
    exact W4PrA.two_factors_12 hR h13 r₁ d₁ r₂ d₂ r₃ d₃ P hP hW
      (binary_pair_inv hF hWitt i₁ r₁ d₁ r₂ d₂)
  · by_cases h13 : i₁ = i₃
    · subst h13
      exact W4PrA.two_factors_13 hR h12 r₁ d₁ r₂ d₂ r₃ d₃ P hP hW
        (binary_pair_inv hF hWitt i₁ r₁ d₁ r₃ d₃)
    · have h23 : i₂ = i₃ := by
        rcases hshare with h | h | h
        · exact absurd h h12
        · exact absurd h h13
        · exact h
      subst h23
      exact W4PrA.two_factors_23 hR (Ne.symm h12) r₁ d₁ r₂ d₂ r₃ d₃ P hP hW
        (binary_pair_inv hF hWitt i₂ r₂ d₂ r₃ d₃)

/-- **Step: two positions in one factor** (`tensor:binary-insertion-support`). If exactly two of the three
positions belong to the same factor, an invariant `P` killed by the weight projectors lies in
`J(T)`.

Proof: the weight-space step `P6bPrCubA.triKilled_of_weightKilled` (`tensor:binary-insertion-support`: the
characters of the torus on a module of degree at most two are supported on at most two blocks,
and weight spaces are exact) turns `WeightKilled` into `P6bPrCubA.TriKilled`; the rest is the
coordinate argument `binary_two_factors_tri`. -/
theorem binary_two_factors (hF : KProd.InRange Fm 36 12) (hT : KProd.Types Fm)
    (hWitt : ∀ i, WittExt (Fm i)) (s₁ s₂ s₃ : Slot t)
    (hshare : s₁.1 = s₂.1 ∨ s₁.1 = s₃.1 ∨ s₂.1 = s₃.1) (hnot : ¬(s₁.1 = s₂.1 ∧ s₂.1 = s₃.1))
    (P : Submodule K _)
    (hP : ∀ g, ∀ x ∈ P,
      cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) g x ∈ P)
    (hW : WeightKilled (Fm := Fm) 2
      (cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃)) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) :=
  binary_two_factors_tri hF hT hWitt s₁ s₂ s₃ hshare hnot P hP
    (P6bPrCubA.triKilled_of_weightKilled s₁ s₂ s₃ P hW)

/-- **Step: one symplectic factor, coordinate argument** (`tensor:binary-insertion-support`). If the three
positions belong to one symplectic factor `Sp(J)` and every admissible triple kills the invariant
subspace `P` (`P6bPrCubA.TriKilled`), then `P ≤ J(T)`.

Proof (`P6bPrCubA.same_symplectic_coord`): products of two symplectic transvections on three
mutually orthogonal hyperbolic planes form admissible triples, so for `u ∈ P` the form
`F_u(x, y, z)` on the three twisted positions (through the polar identifications; additive and
semilinear) vanishes whenever `x, y, z` lie in three mutually orthogonal hyperbolic planes
(`P6bPrCubA.sp_planes_vanish`). The test triples of the zero-one coordinate proof of
`tensor:isotropic-trilinear` all lie in such explicit planes, and repeated arguments are removed
by additive replacements with a spare plane, so on a hyperbolic basis `F_u` is the sum of three
pairing terms (`P6bPrCubA.pt_coord`). These values are the coordinates of `u` in the bases dual
to the polar identifications (`P6bPrCubA.sep_coord3`). The scalings `e_j ↦ t e_j`,
`f_j ↦ t⁻¹ f_j` (`t ∈ K^×`) multiply a pairing coefficient by `t^{±(2^a - 2^b)}` and fix the
coefficients in other planes, so a nonzero pairing term forces equal Frobenius twists on `K`
(`P6bPrCubA.twist_core`), for which the pairing tensor is invariant (`P6bPrCubA.pairT_mem`).
Witt extension (`hWitt`) is not needed: the planes are chosen explicitly. No citation is used. -/
theorem binary_same_symplectic_tri (hF : KProd.InRange Fm 36 12) (s₁ s₂ s₃ : Slot t)
    (h12 : s₁.1 = s₂.1) (h23 : s₂.1 = s₃.1) (J : Matrix (Fin (ns s₁.1)) (Fin (ns s₁.1)) K)
    (hJ : Fm s₁.1 = .symplectic J) (hWitt : WittExt (Fm s₁.1)) (P : Submodule K _)
    (hP : ∀ g, ∀ x ∈ P,
      cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) g x ∈ P)
    (hW : P6bPrCubA.TriKilled (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂)
      (sRep (Fm := Fm) 2 s₃) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) := by
  obtain ⟨i, r₁, d₁⟩ := s₁
  obtain ⟨i₂, r₂, d₂⟩ := s₂
  obtain ⟨i₃, r₃, d₃⟩ := s₃
  simp only at h12 h23
  subst h12 h23
  exact P6bPrCubA.same_symplectic_coord hF i r₁ d₁ r₂ d₂ r₃ d₃ J hJ P hP hW

/-- **Step: one symplectic factor** (`tensor:binary-insertion-support`). If the three positions belong to one
symplectic factor `Sp(J)`, an invariant `P` killed by the weight projectors lies in `J(T)`.

Proof: the weight-space step `P6bPrCubA.triKilled_of_weightKilled` (`tensor:binary-insertion-support`: the
characters of the torus on a module of degree at most two are supported on at most two blocks,
and weight spaces are exact) turns `WeightKilled` into `P6bPrCubA.TriKilled`; the rest is the
coordinate argument `binary_same_symplectic_tri`. -/
theorem binary_same_symplectic (hF : KProd.InRange Fm 36 12) (s₁ s₂ s₃ : Slot t)
    (h12 : s₁.1 = s₂.1) (h23 : s₂.1 = s₃.1) (J : Matrix (Fin (ns s₁.1)) (Fin (ns s₁.1)) K)
    (hJ : Fm s₁.1 = .symplectic J) (hWitt : WittExt (Fm s₁.1)) (P : Submodule K _)
    (hP : ∀ g, ∀ x ∈ P,
      cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) g x ∈ P)
    (hW : WeightKilled (Fm := Fm) 2
      (cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃)) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) :=
  binary_same_symplectic_tri hF s₁ s₂ s₃ h12 h23 J hJ hWitt P hP
    (P6bPrCubA.triKilled_of_weightKilled s₁ s₂ s₃ P hW)

/-- **Step: one even orthogonal factor, coordinate argument** (`tensor:binary-insertion-support`), both
signs. If the three positions belong to one orthogonal factor `Ω(Q)` (even dimension) and every
admissible triple kills the invariant subspace `P` (`P6bPrCubA.TriKilled`), then `P ≤ J(T)`.

Proof (`W4PrA.same_orthogonal_coord`): `Ω(Q) ≤ O(Q) ≤ Sp(J)` for the polar Gram matrix `J`, so
the form `F_u(x, y, z)` of `u ∈ P` through the polar identifications is defined as in the
symplectic case. It vanishes on every independent triple with zero mutual polar products
(`W4PrA.orth_triple`): Witt extension (`hWitt`) moves the triple into three blocks of a frame of
singular hyperbolic pairs (each block represents every quadratic value; a singular vector is the
sum of two anisotropic ones), where products of two reflections `r_v r_w`, `Q(v) = Q(w) =
b_Q(v, w) ≠ 0`, of order three lie in `Ω(Q)`; conjugated back by the extending isometry they form
an admissible triple, `Ω(Q)` being normal in `O(Q)`, so no Dickson correction is needed. In a
symplectic basis of the polar form (also in the nonsplit case) the zero-one coordinate proof
(`P6bPrCubA.pt_coord`) gives three pairing terms; a nonzero pairing term forces equal twists
(`W4PrA.twist_rep`: `F_u(e_a, y, y) = (ψ(s) + ψ'(s)) ℓ(a)` for `y = s e_j + f_j`, while
`F_u(e_a, y, y) = 0` by two orthogonal triples; this coefficientwise comparison replaces the
hyperbolic scalings), and then the pairing tensors are invariant (`W4PrA.pairT_mem_orth`). The
type hypothesis `hT` and the invariance `hP` are not needed. No citation is used beyond `hWitt`. -/
theorem binary_same_orthogonal_tri (hF : KProd.InRange Fm 36 12) (hT : KProd.Types Fm)
    (s₁ s₂ s₃ : Slot t) (h12 : s₁.1 = s₂.1) (h23 : s₂.1 = s₃.1)
    (Q : QuadraticForm K (Fin (ns s₁.1) → K)) (hQ : Fm s₁.1 = .orthogonal Q)
    (hWitt : WittExt (Fm s₁.1)) (P : Submodule K _)
    (hP : ∀ g, ∀ x ∈ P,
      cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) g x ∈ P)
    (hW : P6bPrCubA.TriKilled (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂)
      (sRep (Fm := Fm) 2 s₃) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) := by
  -- The type hypothesis and the invariance of `P` are not needed.
  let _ := hT
  let _ := hP
  obtain ⟨i, r₁, d₁⟩ := s₁
  obtain ⟨i₂, r₂, d₂⟩ := s₂
  obtain ⟨i₃, r₃, d₃⟩ := s₃
  simp only at h12 h23
  subst h12 h23
  refine W4PrA.same_orthogonal_coord hF i r₁ d₁ r₂ d₂ r₃ d₃ Q hQ (fun U φ hinj hpres => ?_) P hW
  rw [hQ] at hWitt
  exact hWitt U φ hinj hpres

/-- **Step: one even orthogonal factor** (`tensor:binary-insertion-support`), both signs. If the three
positions belong to one orthogonal factor `Ω(Q)` (even dimension), an invariant `P` killed by the
weight projectors lies in `J(T)`.

Proof: the weight-space step `P6bPrCubA.triKilled_of_weightKilled` (`tensor:binary-insertion-support`: the
characters of the torus on a module of degree at most two are supported on at most two blocks,
and weight spaces are exact) turns `WeightKilled` into `P6bPrCubA.TriKilled`; the rest is the
coordinate argument `binary_same_orthogonal_tri`. -/
theorem binary_same_orthogonal (hF : KProd.InRange Fm 36 12) (hT : KProd.Types Fm)
    (s₁ s₂ s₃ : Slot t) (h12 : s₁.1 = s₂.1) (h23 : s₂.1 = s₃.1)
    (Q : QuadraticForm K (Fin (ns s₁.1) → K)) (hQ : Fm s₁.1 = .orthogonal Q)
    (hWitt : WittExt (Fm s₁.1)) (P : Submodule K _)
    (hP : ∀ g, ∀ x ∈ P,
      cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) g x ∈ P)
    (hW : WeightKilled (Fm := Fm) 2
      (cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃)) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) :=
  binary_same_orthogonal_tri hF hT s₁ s₂ s₃ h12 h23 Q hQ hWitt P hP
    (P6bPrCubA.triKilled_of_weightKilled s₁ s₂ s₃ P hW)

/-- **Step: one special unitary factor, coordinate argument** (`tensor:binary-insertion-support`). If the
three positions belong to one unitary factor `SU(σ, H)` and every admissible triple kills the
invariant subspace `P` (`P6bPrCubA.TriKilled`), then `P ≤ J(T)`.

Proof (`W4PrA.same_unitary_coord`): read `u ∈ P` as a form `F_u(x, y, z)` through the Hermitian
slot functionals (`W4PrA.uF`, additive and semilinear). It vanishes on every independent mutually
orthogonal triple (`W4PrA.unit_triple`): Hermitian Witt extension (`hWitt`) moves the triple into
three planes spanned by pairs of orthonormal vectors, each representing every Hermitian norm
("since `t + t^σ` maps the defining field onto its fixed field", `tensor:binary-insertion-support`), where the
products of the unitary transvections along a hyperbolic pair lie in `SU`, have order three and
move the whole plane; conjugated back by the extending isometry they stay in `SU` (normal in `U`),
so the spare line correcting the determinant (`tensor:binary-insertion-support`) is not needed. In an
orthonormal basis the zero-one coordinate calculation is the dot-product part of
`tensor:isotropic-trilinear` (`W4PrA.u_coord`), with repeated isotropic
arguments removed by the replacement `(x, x + w, z)`, `(x, w, z)` of `tensor:binary-insertion-support`
(`W4PrA.u_rep12`): `F_u` is a sum of three pairing terms. A nonzero pairing term between positions `A` and `B` forces
`ψ_A = ψ_B ∘ σ`, the Hermitian dual-twist condition of `tensor:binary-insertion-support` (`W4PrA.u_twist12`:
the vanishing on `(p_j + s p_k, p_j + σ(s)⁻¹ p_k, p_c)` replaces the norm-one diagonal elements),
and then the Hermitian pairing tensors are invariant (`W4PrA.pairTU_mem`). The invariance `hP`
is not needed. No citation is used beyond `hWitt`. -/
theorem binary_same_unitary_tri (hF : KProd.InRange Fm 36 12) (s₁ s₂ s₃ : Slot t)
    (h12 : s₁.1 = s₂.1) (h23 : s₂.1 = s₃.1) (σ : K ≃+* K)
    (H : Matrix (Fin (ns s₁.1)) (Fin (ns s₁.1)) K) (hH : Fm s₁.1 = .unitary σ H)
    (hWitt : WittExt (Fm s₁.1)) (P : Submodule K _)
    (hP : ∀ g, ∀ x ∈ P,
      cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) g x ∈ P)
    (hW : P6bPrCubA.TriKilled (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂)
      (sRep (Fm := Fm) 2 s₃) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) := by
  -- The invariance of `P` is not needed.
  let _ := hP
  obtain ⟨i, r₁, d₁⟩ := s₁
  obtain ⟨i₂, r₂, d₂⟩ := s₂
  obtain ⟨i₃, r₃, d₃⟩ := s₃
  simp only at h12 h23
  subst h12 h23
  refine W4PrA.same_unitary_coord hF i r₁ d₁ r₂ d₂ r₃ d₃ σ H hH (fun U φ hinj hpres => ?_) P hW
  rw [hH] at hWitt
  exact hWitt U φ hinj hpres

/-- **Step: one special unitary factor** (`tensor:binary-insertion-support`). If the three positions belong to
one unitary factor `SU(σ, H)`, an invariant `P` killed by the weight projectors lies in `J(T)`.

Proof: the weight-space step `P6bPrCubA.triKilled_of_weightKilled` (`tensor:binary-insertion-support`: the
characters of the torus on a module of degree at most two are supported on at most two blocks,
and weight spaces are exact) turns `WeightKilled` into `P6bPrCubA.TriKilled`; the rest is the
coordinate argument `binary_same_unitary_tri`. -/
theorem binary_same_unitary (hF : KProd.InRange Fm 36 12) (s₁ s₂ s₃ : Slot t)
    (h12 : s₁.1 = s₂.1) (h23 : s₂.1 = s₃.1) (σ : K ≃+* K)
    (H : Matrix (Fin (ns s₁.1)) (Fin (ns s₁.1)) K) (hH : Fm s₁.1 = .unitary σ H)
    (hWitt : WittExt (Fm s₁.1)) (P : Submodule K _)
    (hP : ∀ g, ∀ x ∈ P,
      cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) g x ∈ P)
    (hW : WeightKilled (Fm := Fm) 2
      (cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃)) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) :=
  binary_same_unitary_tri hF s₁ s₂ s₃ h12 h23 σ H hH hWitt P hP
    (P6bPrCubA.triKilled_of_weightKilled s₁ s₂ s₃ P hW)

/-- **Step: one special linear factor, coordinate argument** (`tensor:binary-insertion-support`). If the
three positions belong to one factor `SL_n(K)` and every admissible triple kills the invariant
subspace `P` (`P6bPrCubA.TriKilled`), then `P ≤ J(T)`.

Proof (`W4PrA.same_linear_coord`): read `u ∈ P` as a form `F(y₁, y₂, y₃)` of a covector at each
natural position and a vector at each dual position (`W4PrA.linF`). Transvection pairs
`(1 + v_a w_{a'}ᵀ)(1 + v_{a'} w_aᵀ)` on three disjoint index pairs of any pair of biorthogonal bases
`(v, w)` lie in `SL_n(K)` and form admissible triples, so `F` vanishes on distinct members of
biorthogonal bases (`W4PrA.lin_van`). The zero-one changes of basis of `tensor:binary-insertion-support`
(shears with coefficients zero and one) give `F(e_a, e_b, e_c) = ℓ₁(a) δ_bc + ℓ₂(b) δ_ac +
ℓ₃(c) δ_ab`, where a coefficient vanishes when the other two positions have the same type: only
natural–dual evaluation pairings survive, and three natural or three dual positions give `P = 0`
(`W4PrA.lin_coord`; this works directly in every dimension `n ≥ 3`, without restricting to a
symplectic subgroup). Diagonal elements `diag(…, s, …, s⁻¹, …)` of determinant one impose the
twists (`W4PrA.twist_pair`), and the evaluation tensor of equal twists is invariant
(`W4PrA.pairT_lin_mem`). No citation is needed. -/
theorem binary_same_linear_tri (hF : KProd.InRange Fm 36 12) (s₁ s₂ s₃ : Slot t)
    (h12 : s₁.1 = s₂.1) (h23 : s₂.1 = s₃.1) (hL : Fm s₁.1 = .linear) (P : Submodule K _)
    (hP : ∀ g, ∀ x ∈ P,
      cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) g x ∈ P)
    (hW : P6bPrCubA.TriKilled (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂)
      (sRep (Fm := Fm) 2 s₃) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) := by
  obtain ⟨i, r₁, d₁⟩ := s₁
  obtain ⟨i₂, r₂, d₂⟩ := s₂
  obtain ⟨i₃, r₃, d₃⟩ := s₃
  simp only at h12 h23
  subst h12 h23
  exact W4PrA.same_linear_coord hF i r₁ d₁ r₂ d₂ r₃ d₃ hL P hP hW

/-- **Step: one special linear factor** (`tensor:binary-insertion-support`). If the three positions belong to
one factor `SL_n(K)`, an invariant `P` killed by the weight projectors lies in `J(T)`.

Proof: the weight-space step `P6bPrCubA.triKilled_of_weightKilled` (`tensor:binary-insertion-support`: the
characters of the torus on a module of degree at most two are supported on at most two blocks,
and weight spaces are exact) turns `WeightKilled` into `P6bPrCubA.TriKilled`; the rest is the
coordinate argument `binary_same_linear_tri`. -/
theorem binary_same_linear (hF : KProd.InRange Fm 36 12) (s₁ s₂ s₃ : Slot t)
    (h12 : s₁.1 = s₂.1) (h23 : s₂.1 = s₃.1) (hL : Fm s₁.1 = .linear) (P : Submodule K _)
    (hP : ∀ g, ∀ x ∈ P,
      cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) g x ∈ P)
    (hW : WeightKilled (Fm := Fm) 2
      (cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃)) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) :=
  binary_same_linear_tri hF s₁ s₂ s₃ h12 h23 hL P hP
    (P6bPrCubA.triKilled_of_weightKilled s₁ s₂ s₃ P hW)

/-- **`tensor:binary-insertion-support`**, `p = 2`. Let `D` be a product of derived
classical groups (special linear, special unitary, symplectic, even orthogonal) with natural
dimensions at least `36` and Witt indices at least `12`, and `T` a cubic tensor module of basic
`D`-modules (arbitrary twists). If every composition factor of a `D`-submodule `P ≤ T` occurs in
degree at most two, then `P ≤ J(T)`.

Proof (`tensor:binary-insertion-support`): the composition-factor hypothesis gives `WeightKilled`
(`weightKilled_of_occursDeg2`, the exactness of weight spaces of odd-order subgroups); Witt
extension is the cited [Taylor92, Thm 7.4] (`wittExt_of_valid`); the cases are three different
factors (`binary_distinct_factors`), two positions in one factor (`binary_two_factors`), and one
factor of each type (`binary_same_symplectic`, `binary_same_orthogonal`, `binary_same_unitary`,
`binary_same_linear`). The last paragraph of the paper's proof (prime-field descent,
`tensor:binary-insertion-support`) concerns prime-field modules and is not needed over `K`. -/
theorem tensor_binary_insertion_support (hF : KProd.InRange Fm 36 12) (hT : KProd.Types Fm)
    (s₁ s₂ s₃ : Slot t) :
    let ρ₁ := sRep (Fm := Fm) 2 s₁
    let ρ₂ := sRep (Fm := Fm) 2 s₂
    let ρ₃ := sRep (Fm := Fm) 2 s₃
    ∀ P : Submodule K _, (∀ g, ∀ x ∈ P, cubeRep ρ₁ ρ₂ ρ₃ g x ∈ P) →
      (∀ N Q, N ≤ P → IsSimpleSubquot (cubeRep ρ₁ ρ₂ ρ₃) N Q →
        OccursDeg2 (p := 2) (cubeRep ρ₁ ρ₂ ρ₃) N Q) →
      P ≤ pairingSub ρ₁ ρ₂ ρ₃ := by
  intro ρ₁ ρ₂ ρ₃ P hP hocc
  have hW := weightKilled_of_occursDeg2 (p := 2) (cubeRep ρ₁ ρ₂ ρ₃) P hP hocc
  have hWitt : ∀ i, WittExt (Fm i) := fun i => wittExt_of_valid _ (hF i).1
  by_cases hall : s₁.1 = s₂.1 ∧ s₂.1 = s₃.1
  · obtain ⟨h12, h23⟩ := hall
    cases hc : Fm s₁.1 with
    | linear => exact binary_same_linear hF s₁ s₂ s₃ h12 h23 hc P hP hW
    | symplectic J => exact binary_same_symplectic hF s₁ s₂ s₃ h12 h23 J hc (hWitt _) P hP hW
    | unitary σ H => exact binary_same_unitary hF s₁ s₂ s₃ h12 h23 σ H hc (hWitt _) P hP hW
    | orthogonal Q =>
      exact binary_same_orthogonal hF hT s₁ s₂ s₃ h12 h23 Q hc (hWitt _) P hP hW
  · by_cases hdist : s₁.1 ≠ s₂.1 ∧ s₁.1 ≠ s₃.1 ∧ s₂.1 ≠ s₃.1
    · rw [binary_distinct_factors hF s₁ s₂ s₃ hdist.1 hdist.2.1 hdist.2.2 P hW]
      exact bot_le
    · refine binary_two_factors hF hT hWitt s₁ s₂ s₃ ?_ hall P hP hW
      by_contra h
      exact hdist ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)),
        fun e => h (Or.inr (Or.inr e))⟩

omit [Fintype K] in
/-- In characteristic 2 a quadratic form with nondegenerate polar form has even dimension (its
polar form is alternating). -/
theorem even_of_orthogonal_valid {m : ℕ} (Q : QuadraticForm K (Fin m → K))
    (hQ : (ClForm.orthogonal Q).Valid) : Even m := by
  set B : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] K := QuadraticMap.polarBilin Q with hB
  have halt : ∀ x, B x x = 0 := by
    intro x
    simp only [hB, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul]
    rw [← two_mul, CharTwo.two_eq_zero, zero_mul]
  have hnd : ∀ w ∈ (⊤ : Submodule K (Fin m → K)), (∀ u ∈ (⊤ : Submodule K (Fin m → K)),
      B w u = 0) → w = 0 := fun w _ hw => hQ.1 w fun u => hw u trivial
  obtain ⟨k, v, hspan, hgram⟩ := exists_hyp_family B halt ⊤ hnd
  have hsgpt : ∀ j i : Fin k × Bool, hypGram j (hypPt i) = if j = i then (hypSn i : K) else 0 := by
    rintro ⟨j, b⟩ ⟨i, c⟩
    by_cases hji : j = i
    · subst hji; cases b <;> cases c <;> simp [hypGram, hypPt, hypSn]
    · simp [hypGram, hypPt, hji]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun w => B w (v (hypPt i))) hg
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      hgram, hsgpt, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, map_zero, LinearMap.zero_apply] at this
    have hs : (hypSn i : K) ≠ 0 := by unfold hypSn; split <;> simp
    exact (mul_eq_zero.1 this).resolve_right hs
  have := finrank_span_eq_card hli
  rw [hspan, finrank_top, Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at this
  exact ⟨k, by omega⟩

omit [Fintype K] in
/-- In characteristic 2 every valid product has the types of `tensor:binary-insertion-support`. -/
theorem kprod_types_of_valid (hV : ∀ i, (Fm i).Valid) : KProd.Types Fm := by
  intro i
  have hVi := hV i
  revert hVi
  cases Fm i with
  | orthogonal Q => exact fun h => Or.inl (even_of_orthogonal_valid Q h)
  | linear => exact fun _ => Or.inr id
  | symplectic J => exact fun _ => Or.inr id
  | unitary σ H => exact fun _ => Or.inr id

/-- The first assertion of `tensor:binary-cubic-invariants`: a fixed vector
spans a trivial submodule, which lies in `J(T)` by `tensor:binary-insertion-support`; `J(T)` is
the direct sum of the natural parameters (`pairingMap_injective`), which have no fixed vectors
(`sRep_invariants_eq_bot`). -/
theorem binary_invariants_eq_bot (hF : KProd.InRange Fm 36 12) (hT : KProd.Types Fm)
    (s₁ s₂ s₃ : Slot t) :
    (cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃)).invariants
      = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  have hu' : ∀ g, cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃)
      g u = u := hu
  have hP : ∀ g, ∀ x ∈ K ∙ u,
      cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃) g x ∈
        K ∙ u := by
    intro g x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, hu' g]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  have hJ := tensor_binary_insertion_support hF hT s₁ s₂ s₃ (K ∙ u) hP
    (span_fixed_occursDeg2 _ u hu')
  exact fixed_mem_pairingSub_eq_zero _ _ _ (pairingMap_injective hF s₁ s₂ s₃)
    (sRep_invariants_eq_bot hF s₁) (sRep_invariants_eq_bot hF s₂) (sRep_invariants_eq_bot hF s₃)
    u (hJ (Submodule.mem_span_singleton_self u)) hu'

omit [Fintype K] [CharP K 2] in
/-- The canonical element `Σ_k e_k^* ⊗ φ(e_k)` is invariant: for `M ∈ GL_n(K)`,
`Σ_k (M^{-t} e_k) ⊗ φ(M e_k) = Σ_k e_k ⊗ φ(e_k)` (currying, `tensor:insertion-support`). -/
theorem canonical_invariant {n : ℕ} {W : Type*} [AddCommGroup W] [Module K W]
    (M : GL (Fin n) K) (φ : (Fin n → K) →ₗ[K] W) :
    ∑ k, ((dualHom n M : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single k 1) ⊗ₜ[K]
        φ ((M : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single k 1) =
      ∑ k, (Pi.single k (1 : K) : Fin n → K) ⊗ₜ[K] φ (Pi.single k 1) := by
  set E : Fin n → Fin n → (Fin n → K) ⊗[K] W :=
    fun i j => (Pi.single i (1 : K) : Fin n → K) ⊗ₜ[K] φ (Pi.single j 1) with hE
  have hsum : ∀ x : Fin n → K, x = ∑ i, x i • (Pi.single i (1 : K) : Fin n → K) := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext l
    by_cases h : l = i
    · subst h; simp
    · simp [h]
  have hexp : ∀ x y : Fin n → K, x ⊗ₜ[K] φ y = ∑ i, ∑ j, (x i * y j) • E i j := by
    intro x y
    conv_lhs => rw [hsum x, hsum y]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, TensorProduct.smul_tmul_smul]
  have hMM : ∀ i j, ∑ k, ((M⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k i *
      (M : Matrix (Fin n) (Fin n) K) j k = if j = i then 1 else 0 := by
    intro i j
    have := congrFun (congrFun (show (M : Matrix (Fin n) (Fin n) K) *
      ((M⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 by
        rw [← Units.val_mul, mul_inv_cancel]; rfl) j) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdual : (dualHom n M : Matrix (Fin n) (Fin n) K) =
      ((M⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := rfl
  calc ∑ k, ((dualHom n M : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single k 1) ⊗ₜ[K]
        φ ((M : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single k 1)
      = ∑ k, ∑ i, ∑ j, (((M⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k i *
          (M : Matrix (Fin n) (Fin n) K) j k) • E i j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hexp, hdual]
        simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]
    _ = ∑ i, ∑ j, (∑ k, ((M⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k i *
          (M : Matrix (Fin n) (Fin n) K) j k) • E i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
    _ = ∑ i, E i i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hMM, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]

/-- The Hom assertion of `tensor:binary-cubic-invariants` (`family:char2-invariant-tools`): for a stable
even orthogonal derived group `Ω(Q)` in characteristic 2,
`Hom_{Ω(Q)}(V^{[a]}, V^{[b]} ⊗ V^{[c]}) = 0`. The canonical element of `φ` is a fixed vector of
the cubic module `(V^{[a]})^* ⊗ V^{[b]} ⊗ V^{[c]}` of the one-factor product, which is zero by
`binary_invariants_eq_bot`. -/
theorem orth_hom_cubic_zero {m : ℕ} (Q : QuadraticForm K (Fin m → K))
    (hQ : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable) (a b c : ℕ)
    (φ : (Fin m → K) →ₗ[K] (Fin m → K) ⊗[K] (Fin m → K))
    (hφ : ∀ g : omegaG Q, φ ∘ₗ matRep (twistHom 2 m a) g =
      (matRep (twistHom 2 m b)).tprod (matRep (twistHom 2 m c)) g ∘ₗ φ) : φ = 0 := by
  let ns' : Fin 1 → ℕ := fun _ => m
  let Fm' : ∀ i : Fin 1, ClForm K (ns' i) := fun _ => ClForm.orthogonal Q
  have hF' : KProd.InRange Fm' 36 12 := fun _ =>
    ⟨hQ, le_trans (by norm_num) hS.1, (ClForm.orthogonal Q).wittGE_mono hS.2 (by norm_num)⟩
  have hT' : KProd.Types Fm' := fun _ => Or.inl (even_of_orthogonal_valid Q hQ)
  have hinv := binary_invariants_eq_bot hF' hT' (0, a, true) (0, b, false) (0, c, false)
  let u : (Fin m → K) ⊗[K] ((Fin m → K) ⊗[K] (Fin m → K)) :=
    ∑ k, (Pi.single k (1 : K) : Fin m → K) ⊗ₜ[K] φ (Pi.single k 1)
  have hu : u ∈ (cubeRep (sRep (Fm := Fm') 2 (0, a, true)) (sRep (Fm := Fm') 2 (0, b, false))
      (sRep (Fm := Fm') 2 (0, c, false))).invariants := by
    intro g
    let g₀ : omegaG Q := g 0
    have key : ∀ k, (cubeRep (sRep (Fm := Fm') 2 (0, a, true)) (sRep (Fm := Fm') 2 (0, b, false))
        (sRep (Fm := Fm') 2 (0, c, false))) g
          ((Pi.single k (1 : K) : Fin m → K) ⊗ₜ[K] φ (Pi.single k 1)) =
        ((dualHom m (twistHom 2 m a (g₀ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K) *ᵥ
            Pi.single k 1) ⊗ₜ[K]
          φ ((twistHom 2 m a (g₀ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ
            Pi.single k 1) := by
      intro k
      have h1 := congrArg (fun f => f (Pi.single k 1)) (hφ g₀)
      simp only [LinearMap.comp_apply, matRep_apply] at h1
      rw [h1, cubeRep, Representation.tprod_apply, TensorProduct.map_tmul]
      rfl
    simp only [u, map_sum, key]
    exact canonical_invariant _ φ
  rw [hinv, Submodule.mem_bot] at hu
  apply LinearMap.pi_ext
  intro j x
  have hj : (TensorProduct.lid K ((Fin m → K) ⊗[K] (Fin m → K)) ∘ₗ
      TensorProduct.map (LinearMap.proj j) LinearMap.id) u = φ (Pi.single j 1) := by
    simp [u, map_sum, Pi.single_apply]
  rw [hu, map_zero] at hj
  have hx : (Pi.single j x : Fin m → K) = x • Pi.single j 1 := by
    ext l; by_cases h : l = j <;> simp [h]
  rw [hx, map_smul, ← hj, smul_zero, LinearMap.zero_apply]

/-- **`tensor:binary-cubic-invariants`**. Under the hypotheses of
`tensor:binary-insertion-support`, `T^D = 0`; in particular, for a stable even orthogonal derived
group `D` with natural module `V` and Frobenius exponents `a, b, c`,
`Hom_D(V^{[a]}, V^{[b]} ⊗ V^{[c]}) = 0`.

Proof (`tensor:binary-cubic-invariants`): the first assertion is `binary_invariants_eq_bot`; the Hom
assertion is the first one for the one-factor product `Ω(Q)` and the cubic module
`(V^{[a]})^* ⊗ V^{[b]} ⊗ V^{[c]}`, through the canonical element `Σ_k e_k^* ⊗ φ(e_k)`
(`orth_hom_cubic_zero`; the paper uses the polar self-duality of `V^{[a]}` instead of the dual
slot). -/
theorem tensor_binary_cubic_invariants (hF : KProd.InRange Fm 36 12) (hT : KProd.Types Fm) :
    (∀ s₁ s₂ s₃ : Slot t,
      (cubeRep (sRep (Fm := Fm) 2 s₁) (sRep (Fm := Fm) 2 s₂) (sRep (Fm := Fm) 2 s₃)).invariants
        = ⊥) ∧
    ∀ {m : ℕ} (Q : QuadraticForm K (Fin m → K)), (ClForm.orthogonal Q).Valid →
      (ClForm.orthogonal Q).Stable → ∀ a b c : ℕ,
      ∀ φ : (Fin m → K) →ₗ[K] (Fin m → K) ⊗[K] (Fin m → K),
        (∀ g : omegaG Q, φ ∘ₗ matRep (twistHom 2 m a) g =
          (matRep (twistHom 2 m b)).tprod (matRep (twistHom 2 m c)) g ∘ₗ φ) → φ = 0 :=
  ⟨binary_invariants_eq_bot hF hT, fun Q hQ hS a b c φ hφ => orth_hom_cubic_zero Q hQ hS a b c φ hφ⟩

end CharTwoCubic

end GroupIso.Classical
