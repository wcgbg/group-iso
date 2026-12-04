import GroupIso.MatrixGroup.LC.LinkCore
import GroupIso.MatrixGroup.LC.SelNonalt
import GroupIso.MatrixGroup.LC.CoordsCard
import GroupIso.MatrixGroup.LC.CoordsTransport
import GroupIso.MatrixGroup.LC.CoordsCent
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# `thm:large-component`, item 4: facts about the classical groups used for natural coordinates

`matrix:local-structural-input-its-construction`, `thm:large-component`. Elementary facts about a classical group `T ≤ GL(a, K)` in
natural coordinates (`IsClassicalMatrixGroup`), over a finite field `K` of characteristic `p`,
used by the coordinate algorithm `W3Coords.coordAlg`:

* `classical_witt`: in natural dimension `a ≥ 2 w + 4` the form has Witt index at least `w`
  (alternating forms: `a/2`; Hermitian forms over finite fields: `⌊a/2⌋`; quadratic forms with
  nondegenerate polar form: at least `(a - 2)/2`), so `IsClassicalMatrixGroup a₀ 0 T` gives
  `IsClassicalMatrixGroup a₀ w T` (`thm:large-component`).
* `classical_transport`: the classical groups in natural coordinates are preserved by a field
  isomorphism applied to the entries and by conjugation in `GL(a, K)` (natural coordinates are
  unique up to a semilinear change, `matrix:local-structural-input-its-construction`); the Witt index is not transported.
* `classical_fp_centralizer`: an `F_p`-linear map of `K^a` commuting with a classical group of
  dimension `a ≥ 68` is a scalar of `K`; so `K` is the endomorphism field of the natural module
  over `F_p` (`matrix:local-structural-input-its-construction`: "the endomorphism field `K` of `X` is its defining matrix
  field").
* `classical_card_dvd`: for `a ≥ 64`, `p^{[K : F_p] a + 2}` divides `|T|` (an elementary abelian
  unipotent subgroup, as in `classical_nonalternating`, `transport:structural-guarantees-recursive-data`).
* `alt_card_not_dvd`: for `m ≤ n + 2`, `p^{n+2}` does not divide `|Alt_m|` (Legendre).

All proved, with no cited axiom.
-/

namespace GroupIso.MatrixGroup.W3Coords

open Matrix Module

/-- **Witt index in the stable range.** A classical group in natural coordinates of dimension
`a ≥ 2 w + 4` has forms of Witt index at least `w`.

Proof: the Witt index bounds of `GroupIso.Deg2.R2b.exists_witt_hf` (every
vector is isotropic for an alternating form; every two-dimensional space contains an isotropic
vector for a Hermitian form over a finite field) and `GroupIso.Deg2.R2b.omega_witt`
(Chevalley–Warning). -/
theorem classical_witt {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] {a a₀ w : ℕ} (ha : 2 * w + 4 ≤ a) {T : Subgroup (GL (Fin a) K)}
    (hT : IsClassicalMatrixGroup a₀ 0 T) : IsClassicalMatrixGroup a₀ w T := by
  obtain ⟨ha₀, hcases⟩ := hT
  refine ⟨ha₀, ?_⟩
  rcases hcases with h | ⟨B, hBu, hskew, hdiag, -, h⟩ | ⟨σ, hσ1, hσ2, B, hBu, hBh, -, h⟩ |
    ⟨Q, hQu, -, h⟩
  · exact Or.inl h
  · -- symplectic: every vector is isotropic, Witt index `a/2`
    have hsym := GroupIso.Deg2.R2b.sp_hsym hskew
    have halt : ∀ v, GroupIso.Deg2.R2b.hf (RingHom.id K) B v v = 0 := fun v => by
      rw [GroupIso.Deg2.R2b.hf_id]; exact GroupIso.Deg2.R2b.dot_self_alt hskew hdiag v
    obtain ⟨W, hW, hWa⟩ := GroupIso.Deg2.R2b.exists_witt_hf hsym 1 fun U hU => by
      have : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU; exact zero_ne_one hU
      obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
      exact ⟨u, huU, hu0, halt u⟩
    exact Or.inr (Or.inl ⟨B, hBu, hskew, hdiag, ⟨W, by omega, hW⟩, h⟩)
  · -- unitary: every two-dimensional space contains an isotropic vector
    set f := Module.finrank (ZMod p) K
    have hK : Fintype.card K = p ^ f := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    obtain ⟨heven, hσr⟩ := LCSel.involution_eq_of_finite (p := p) σ hσ1 hσ2
    have hr : 2 ≤ p ^ (f / 2) := by
      have h2 : 1 ≤ f / 2 := by
        obtain ⟨m, hm⟩ := heven
        have : 1 ≤ f := Module.finrank_pos
        omega
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ = p ^ 1 := (pow_one _).symm
        _ ≤ p ^ (f / 2) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos h2
    have hq : Fintype.card K = p ^ (f / 2) * p ^ (f / 2) := by
      rw [hK, ← pow_add]
      congr 1
      obtain ⟨m, hm⟩ := heven
      omega
    set τ : K →+* K := σ.toRingHom with hτ
    have hτσ : ∀ x, τ x = σ x := fun _ => rfl
    have hσσ : ∀ c, τ (τ c) = c := fun c => congrArg (fun e : K ≃+* K => e c) hσ2
    have hBh' : (B.map τ)ᵀ = B := hBh
    have hsym := GroupIso.Deg2.R2b.su_hsym hσσ hBh'
    obtain ⟨W, hW, hWa⟩ := GroupIso.Deg2.R2b.exists_witt_hf hsym 2 fun U hU =>
      GroupIso.Deg2.R2b.su_isotropic hr hq (fun x => by rw [hτσ, hσr]) hsym U hU
    exact Or.inr (Or.inr (Or.inl ⟨σ, hσ1, hσ2, B, hBu, hBh, ⟨W, by omega, hW⟩, h⟩))
  · -- orthogonal: Chevalley–Warning
    obtain ⟨W, hW, hWa⟩ := GroupIso.Deg2.R2b.omega_witt Q
    exact Or.inr (Or.inr (Or.inr ⟨Q, hQu, ⟨W, by omega, hW⟩, h⟩))

/-- **Transport of classical groups.** If `T' ≤ GL(a, K')` is a classical group in natural
coordinates, `σ : K' ≅ K` is a field isomorphism and `N ∈ GL(a, K)`, then the image of `T'` under
`g ↦ N σ(g) N⁻¹` is a classical group in natural coordinates, with the same bound on the
dimension (the Witt index is recovered by `classical_witt`).

Proof (`transport_classical`): the forms transform as `B ↦ σ₁(N⁻¹)ᵀ σ(B) N⁻¹` (with the
conjugated involution `σ₁ = σ ∘ τ ∘ σ⁻¹` in the unitary case) and `Q ↦ N^{-T} σ(Q) N⁻¹`. -/
theorem classical_transport {K K' : Type*} [Field K] [Field K'] {a a₀ : ℕ} (σ : K' ≃+* K)
    (N : GL (Fin a) K) {T' : Subgroup (GL (Fin a) K')} (hT : IsClassicalMatrixGroup a₀ 0 T') :
    IsClassicalMatrixGroup a₀ 0 (T'.map ((MulAut.conj N).toMonoidHom.comp
      (Units.map (RingEquiv.mapMatrix σ :
        Matrix (Fin a) (Fin a) K' ≃+* Matrix (Fin a) (Fin a) K).toMonoidHom))) :=
  transport_classical hT

/-- **The endomorphism field of a natural module** (`matrix:local-structural-input-its-construction`). An `F_p`-linear map of
`K^a` commuting with every element of a classical group `T ≤ GL(a, K)` in natural coordinates,
`a ≥ 68`, is multiplication by a scalar of `K`.

Proof (`CoordsCent.lean`): `T` contains root subgroups `{1 + t N : t ∈ K}` (transvections for
`SL`, symplectic transvections for `Sp`, Siegel transformations for `Ω`, and products of
Eichler transformations with unitary transvections for `SU`), so the map commutes with `t N` for
all `t ∈ K` and is `K`-linear on the images of the `N`, which span `K^a`; a `K`-linear map
commuting with `T` is scalar (`LCLink.classical_centralizer_scalar`). -/
theorem classical_fp_centralizer {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod p) K] {a : ℕ} (ha : 68 ≤ a) {T : Subgroup (GL (Fin a) K)}
    (hT : IsClassicalMatrixGroup 0 0 T) (φ : (Fin a → K) →ₗ[ZMod p] (Fin a → K))
    (hφ : ∀ g ∈ T, ∀ v,
      φ ((g : Matrix (Fin a) (Fin a) K) *ᵥ v) = (g : Matrix (Fin a) (Fin a) K) *ᵥ φ v) :
    ∃ c : K, ∀ v, φ v = c • v := by
  have hT' : IsClassicalMatrixGroup 64 32 T :=
    classical_witt (p := p) (by omega) (⟨by omega, hT.2⟩ : IsClassicalMatrixGroup 64 0 T)
  have htop : homSub φ = ⊤ := by
    obtain ⟨ha', hcases⟩ := hT'
    rcases hcases with h | ⟨B, hBu, hskew, hdiag, -, h⟩ | ⟨σ, hσ1, hσ2, B, hBu, hBh, ⟨U, hU, hUi⟩, h⟩ |
      ⟨Q, hQu, ⟨U, hU, hUs⟩, h⟩
    · exact homSub_sl (by omega) h hφ
    · exact homSub_sp hBu hskew hdiag h hφ
    · exact homSub_su hσ1 hσ2 hBu hBh (by omega) hUi h hφ
    · exact homSub_omega hQu (by omega) hUs h hφ
  exact scalar_of_homSub hT' htop hφ

/-- **A large `p`-subgroup of a classical group.** For a classical group `T ≤ GL(a, K)` in natural
coordinates, `a ≥ 64`, `|K| = p^f`, the order `|T|` is divisible by `p^{f a + 2}`.

Proof (`CoordsCard.lean`): `T` contains an elementary abelian unipotent subgroup `K^P`,
`10 |P| ≥ a² + 2` (`slX` for `SL`, the unipotent radicals `radX` of a totally isotropic family
for `Sp`, `SU`, `Ω`, as in `GroupIso.Deg2.R2b.classical_nonalternating`), and `f |P| ≥ f a + 2`. -/
theorem classical_card_dvd {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] {a a₀ w : ℕ} (ha : 64 ≤ a) {T : Subgroup (GL (Fin a) K)}
    (hT : IsClassicalMatrixGroup a₀ w T) :
    p ^ (Module.finrank (ZMod p) K * a + 2) ∣ Nat.card T := by
  set f := Module.finrank (ZMod p) K with hfdef
  have hK : Fintype.card K = p ^ f := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hf1 : 1 ≤ f := Module.finrank_pos
  obtain ⟨-, hcases⟩ := hT
  rcases hcases with h | ⟨B, hBu, hskew, hdiag, -, h⟩ | ⟨σ, hσ1, hσ2, B, hBu, hBh, -, h⟩ |
    ⟨Q, hQu, -, h⟩
  · exact card_dvd_sl hK hf1 ha T h
  · exact card_dvd_sp hK hf1 ha B hBu hskew hdiag T h
  · obtain ⟨heven, hσr⟩ := LCSel.involution_eq_of_finite (p := p) σ hσ1 hσ2
    have hr : 2 ≤ p ^ (f / 2) := by
      have h2 : 1 ≤ f / 2 := by obtain ⟨m, hm⟩ := heven; omega
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ = p ^ 1 := (pow_one _).symm
        _ ≤ p ^ (f / 2) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos h2
    have hq : Fintype.card K = p ^ (f / 2) * p ^ (f / 2) := by
      rw [hK, ← pow_add]
      congr 1
      obtain ⟨m, hm⟩ := heven
      omega
    exact card_dvd_su hK hf1 ha hr hq σ hσ1 hσ2 hσr B hBu hBh T h
  · exact card_dvd_omega hK hf1 ha Q hQu T h

/-- **The `p`-part of the order of an alternating group.** For `m ≤ n + 2`, `p^{n+2}` does not
divide `|Alt_m|`.

Proof: `|Alt_m|` divides `m!`, whose `p`-adic valuation is less than `m`
(Legendre). -/
theorem alt_card_not_dvd {p : ℕ} (hp : p.Prime) {m n : ℕ} (hm : m ≤ n + 2) :
    ¬ p ^ (n + 2) ∣ Nat.card (alternatingGroup (Fin m)) := by
  intro h
  have hfact : Nat.card (alternatingGroup (Fin m)) ∣ m.factorial := by
    have := Subgroup.card_subgroup_dvd_card (alternatingGroup (Fin m))
    rwa [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin] at this
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h1 : p ^ (n + 2) ∣ 1 := h.trans (by simpa using hfact)
    have := Nat.le_of_dvd one_pos h1
    have h2 : p ^ 1 ≤ p ^ (n + 2) := Nat.pow_le_pow_right hp.pos (by omega)
    have := hp.two_le
    rw [pow_one] at h2
    omega
  · have : Fact p.Prime := ⟨hp⟩
    have h2 : p ^ m ∣ m.factorial := (pow_dvd_pow p hm).trans (h.trans hfact)
    have hfin : FiniteMultiplicity p m.factorial :=
      Nat.finiteMultiplicity_iff.2 ⟨hp.one_lt.ne', Nat.factorial_pos m⟩
    have h3 := hfin.le_multiplicity_of_pow_dvd h2
    have h4 := multiplicity_factorial_lt_of_ne_zero p (Nat.pos_iff_ne_zero.1 hm0)
    omega

end GroupIso.MatrixGroup.W3Coords
