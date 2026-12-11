import GroupIso.Prelim.AffineCocycle
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RepresentationTheory.Invariants
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Classical groups, cohomology on subquotients, enveloping algebras

Shared notions for §6 (`sec:classical-representations`) and Appendix C (`app:classical`).

* **Cohomology in degrees 0, 1, 2** (`family:cohomology-conventions`). The paper writes
  `H^i(G, M) = Ext^i_{F G}(F, M)` and uses `i ≤ 2`; in degree one this is the cocycle quotient of
  `prelim:module-extensions`. We state vanishing elementarily, on a subquotient `N/P` of a representation
  `W` with `P ≤ N` additive subgroups (so `F_p`-subspaces after restriction of scalars, `family:odd-target-models`): `H0QuotZero`, `H1QuotZero`, `H2QuotZero`. Working in `W` modulo `P` avoids quotient
  types, as in `QTMTInst`. `h1QuotZero_top_bot_iff` relates degree one to `AffCocycle`.
* `h1QuotZero_of_h2_fixed` is the quotient test of `family:cohomology-conventions`: `H^1(G, B) = 0` and
  `H^2(G, T) = 0` give `H^1(G, B/T) = 0`, the case of `family:quotient-cocycles` (`Cocycles.lean`) used for pointwise fixed `T`; proved.
* **Classical groups** (`family:classical-groups-over-finite-fields`), as subgroups of `GL (Fin n) K`: `slG`, `spG J`,
  `uG σ H`, `suG σ H`, `oG Q` and `omegaG Q = ⁅O(Q), O(Q)⁆` (`family:classical-groups-over-finite-fields`). `ClForm` packages
  the four derived types with their full groups, validity and the stable range (`family:classical-groups-over-finite-fields`): natural dimension `≥ 64` and Witt index `≥ 32`.
* **Spinor norm and Dickson invariant** (`family:classical-characters`): the Wall-form discriminant
  `wallDet` and `dicksonParity`.
* **Frobenius twists and duals** of matrix representations (`family:cohomology-conventions`): `twistDualHom`.
* **Enveloping algebras** (`family:joint-enveloping-algebras`): `envAlg` (`K`-span of `ρ(D)`) and `envFp`
  (prime-field span, as an additive subgroup).
* **Composition factors** (`family:joint-enveloping-algebras`): simple subquotients `IsSimpleSubquot`, their
  isomorphism `SubquotIso`, and `CompDisjoint`.
-/

namespace GroupIso.Classical

open Matrix

/-! ## Cohomology of subquotients in degrees 0, 1, 2 -/

section Cohomology

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]

/-- An additive subgroup (an `F_p`-subspace after restriction of scalars) invariant under `ρ`. -/
def IsInv (ρ : Representation k G W) (N : AddSubgroup W) : Prop :=
  ∀ g : G, ∀ x ∈ N, ρ g x ∈ N

/-- `(N/P)^G = 0`. -/
def H0QuotZero (ρ : Representation k G W) (N P : AddSubgroup W) : Prop :=
  ∀ x ∈ N, (∀ g : G, ρ g x - x ∈ P) → x ∈ P

/-- `H^1(G, N/P) = 0`: every map `c : G → N` that is a 1-cocycle modulo `P` is a coboundary
modulo `P` (`prelim:module-extensions`, `family:cohomology-conventions`). -/
def H1QuotZero (ρ : Representation k G W) (N P : AddSubgroup W) : Prop :=
  ∀ c : G → W, (∀ g, c g ∈ N) → (∀ g h, c (g * h) - (c g + ρ g (c h)) ∈ P) →
    ∃ b ∈ N, ∀ g, c g - (ρ g b - b) ∈ P

/-- `H^2(G, N/P) = 0`, with inhomogeneous 2-cochains `f : G → G → N`. -/
def H2QuotZero (ρ : Representation k G W) (N P : AddSubgroup W) : Prop :=
  ∀ f : G → G → W, (∀ g h, f g h ∈ N) →
    (∀ g h l, ρ g (f h l) - f (g * h) l + f g (h * l) - f g h ∈ P) →
    ∃ b : G → W, (∀ g, b g ∈ N) ∧ ∀ g h, f g h - (ρ g (b h) - b (g * h) + b g) ∈ P

/-- `W^G = 0`. -/
def H0Zero (ρ : Representation k G W) : Prop := H0QuotZero ρ ⊤ ⊥

/-- `H^1(G, W) = 0`. -/
def H1Zero (ρ : Representation k G W) : Prop := H1QuotZero ρ ⊤ ⊥

/-- `H^2(G, W) = 0`. -/
def H2Zero (ρ : Representation k G W) : Prop := H2QuotZero ρ ⊤ ⊥

/-- Degree one agrees with the affine-cocycle formulation of the preliminaries. -/
theorem h1Zero_iff (ρ : Representation k G W) :
    H1Zero ρ ↔ ∀ c : G → W, AffCocycle ρ c → AffCoboundary ρ c := by
  constructor
  · intro H c hc
    obtain ⟨b, -, hb⟩ := H c (fun _ => AddSubgroup.mem_top _) (fun g h => by
      rw [hc g h, sub_self]; exact AddSubgroup.zero_mem _)
    exact ⟨b, fun g => by simpa [sub_eq_zero] using hb g⟩
  · intro H c _ hc
    obtain ⟨b, hb⟩ := H c (fun g h => by simpa [sub_eq_zero] using hc g h)
    exact ⟨b, AddSubgroup.mem_top _, fun g => by simp [hb g]⟩

/-- **The quotient test** of `family:cohomology-conventions`, a case of `family:quotient-cocycles`
(`family:quotient-cocycles`): for an `F_p`-subspace `T ≤ B`, `H^1(G,B) = 0` and `H^2(G,T) = 0` give
`H^1(G,B/T) = 0`. The paper applies it to `T` fixed pointwise by `G` (a trivial module); the
argument does not need this. -/
theorem h1QuotZero_of_h2_fixed (ρ : Representation k G W) (T : AddSubgroup W)
    (h1 : H1Zero ρ) (h2 : H2QuotZero ρ T ⊥) :
    H1QuotZero ρ ⊤ T := by
  intro c _ hc
  -- the defect `f g h = c(gh) - c g - g c h` is a 2-cocycle with values in `T`
  set f : G → G → W := fun g h => c (g * h) - (c g + ρ g (c h)) with hf
  have hfT : ∀ g h, f g h ∈ T := hc
  have hcoc : ∀ g h l, ρ g (f h l) - f (g * h) l + f g (h * l) - f g h ∈ (⊥ : AddSubgroup W) := by
    intro g h l
    rw [AddSubgroup.mem_bot]
    simp only [hf, map_sub, map_add, map_mul, mul_apply_eq_comp, mul_assoc]
    abel
  obtain ⟨b, hbT, hb⟩ := h2 f hfT hcoc
  have hb' : ∀ g h, f g h = ρ g (b h) - b (g * h) + b g := fun g h => by
    simpa [sub_eq_zero] using hb g h
  -- `c + b` is a genuine cocycle
  have hcoc1 : ∀ g h, (c (g * h) + b (g * h)) - ((c g + b g) + ρ g (c h + b h)) ∈
      (⊥ : AddSubgroup W) := by
    intro g h
    rw [AddSubgroup.mem_bot]
    have := hb' g h
    simp only [hf] at this
    rw [map_add]
    calc c (g * h) + b (g * h) - (c g + b g + (ρ g (c h) + ρ g (b h)))
        = (c (g * h) - (c g + ρ g (c h))) - (ρ g (b h) - b (g * h) + b g) := by abel
      _ = 0 := by rw [this, sub_self]
  obtain ⟨b₀, -, hb₀⟩ := h1 (fun g => c g + b g) (fun _ => AddSubgroup.mem_top _) hcoc1
  refine ⟨b₀, AddSubgroup.mem_top _, fun g => ?_⟩
  have h0 := hb₀ g
  rw [AddSubgroup.mem_bot] at h0
  have : c g - (ρ g b₀ - b₀) = -b g := by
    calc c g - (ρ g b₀ - b₀) = (c g + b g - (ρ g b₀ - b₀)) - b g := by abel
      _ = -b g := by rw [h0, zero_sub]
  rw [this]
  exact T.neg_mem (hbT g)

end Cohomology

/-! ## Matrix representations -/

section MatRep

variable {K : Type*} [Field K] {D : Type*} [Group D]

/-- The representation on column vectors defined by a matrix representation. -/
noncomputable def matRep {n : ℕ} (ρ : D →* GL (Fin n) K) : Representation K D (Fin n → K) :=
  (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).toMonoidHom.comp ((Units.coeHom _).comp ρ)

@[simp] theorem matRep_apply {n : ℕ} (ρ : D →* GL (Fin n) K) (g : D) (v : Fin n → K) :
    matRep ρ g v = (ρ g : Matrix (Fin n) (Fin n) K).mulVec v := rfl

/-- The Frobenius twist `M ↦ M^{[r]}` (entrywise `p^r`-th power, `family:cohomology-conventions`), as a
homomorphism of `GL`. -/
noncomputable def twistHom (p : ℕ) [Fact p.Prime] [CharP K p] (n r : ℕ) :
    GL (Fin n) K →* GL (Fin n) K :=
  Matrix.GeneralLinearGroup.map (iterateFrobenius K p r)

/-- The contragredient `g ↦ g^{-t}` (`prelim:representations-groups-algebras`), as a homomorphism of `GL`. -/
noncomputable def dualHom (n : ℕ) : GL (Fin n) K →* GL (Fin n) K where
  toFun g := ⟨((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ, (g : Matrix (Fin n) (Fin n) K)ᵀ,
    by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel]; simp,
    by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel]; simp⟩
  map_one' := by ext i j; simp [Matrix.one_apply, eq_comm]
  map_mul' g h := by
    ext i j
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- A basic factor action: the natural module, its dual, Frobenius twists of either
(`family:representation-reduction`, `family:odd-target-models`). -/
noncomputable def twistDualHom (p : ℕ) [Fact p.Prime] [CharP K p] (n r : ℕ) (dual : Bool) :
    GL (Fin n) K →* GL (Fin n) K :=
  if dual then (dualHom n).comp (twistHom p n r) else twistHom p n r

end MatRep

/-! ## Classical groups -/

section Groups

variable (K : Type*) [Field K] (n : ℕ)

/-- `SL(n, K) = ker det` (`family:classical-groups-over-finite-fields`). -/
def slG : Subgroup (GL (Fin n) K) := (Matrix.GeneralLinearGroup.det).ker

variable {K n}

/-- The isometry group `{g : (g^σ)ᵀ J g = J}` of a sesquilinear form with Gram matrix `J`. -/
def formStab (σ : K →+* K) (J : Matrix (Fin n) (Fin n) K) : Subgroup (GL (Fin n) K) where
  carrier := {g | ((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * J * g = J}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    rw [Matrix.map_mul, Matrix.transpose_mul]
    calc (h.1.map σ)ᵀ * (g.1.map σ)ᵀ * J * (g.1 * h.1)
        = (h.1.map σ)ᵀ * ((g.1.map σ)ᵀ * J * g.1) * h.1 := by simp only [Matrix.mul_assoc]
      _ = J := by rw [hg, hh]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    have e1 : (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ * (((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ) = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel]
      simp
    have e2 : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    calc (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ * J * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        = (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ * (((g : Matrix (Fin n) (Fin n) K).map σ)ᵀ * J * (g : Matrix (Fin n) (Fin n) K)) *
            ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by rw [hg]
      _ = J := by
        simp only [← Matrix.mul_assoc]
        rw [e1, Matrix.one_mul, Matrix.mul_assoc, e2, Matrix.mul_one]

/-- The symplectic group `Sp(J)` of an alternating form with Gram matrix `J` (`family:classical-groups-over-finite-fields`). -/
def spG (J : Matrix (Fin n) (Fin n) K) : Subgroup (GL (Fin n) K) := formStab (RingHom.id K) J

/-- The unitary group `U(σ, H)` of a `σ`-Hermitian form with Gram matrix `H` (`family:classical-groups-over-finite-fields`). -/
def uG (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) : Subgroup (GL (Fin n) K) :=
  formStab (σ : K →+* K) H

/-- `SU(σ, H) = U(σ, H) ∩ SL` (`family:classical-groups-over-finite-fields`). -/
def suG (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) : Subgroup (GL (Fin n) K) :=
  uG σ H ⊓ slG K n

/-- The orthogonal group `O(Q)` of a quadratic form (`family:classical-groups-over-finite-fields`). -/
def oG (Q : QuadraticForm K (Fin n → K)) : Subgroup (GL (Fin n) K) where
  carrier := {g | ∀ v, Q ((g : Matrix (Fin n) (Fin n) K).mulVec v) = Q v}
  one_mem' := by simp
  mul_mem' {g h} hg hh v := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, ← Matrix.mulVec_mulVec] at *
    rw [hg, hh]
  inv_mem' {g} hg v := by
    simp only [Set.mem_ofPred_eq] at *
    have e : (g : Matrix (Fin n) (Fin n) K).mulVec
        (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]; simp
    conv_rhs => rw [← e]
    rw [hg]

/-- `Ω(Q) = [O(Q), O(Q)]` (`family:classical-groups-over-finite-fields`: in the stable range this is the subgroup `Ω`). -/
def omegaG (Q : QuadraticForm K (Fin n → K)) : Subgroup (GL (Fin n) K) := ⁅oG Q, oG Q⁆

/-- The Dickson parity `Δ(g) = rank(I - g) mod 2` (`family:classical-characters`), as a proposition: `Δ(g) = 0`. -/
def dicksonEven (g : GL (Fin n) K) : Prop := Even (1 - (g : Matrix (Fin n) (Fin n) K)).rank

/-- A preimage under `I - g` (any choice) of a vector in its range. -/
noncomputable def wallPre (g : GL (Fin n) K) (u : LinearMap.range
    (Matrix.toLin' (1 - (g : Matrix (Fin n) (Fin n) K)))) : Fin n → K :=
  Classical.choose u.2

/-- The determinant of the Wall form `χ_g(u, v) = b_Q(x, v)`, `u = (I - g) x`, on `im(I - g)` in a
chosen basis; its square class is the spinor norm `sp(g)` ([Taylor92, Thm 11.32 and the
definition preceding Thm 11.50], `family:classical-characters`). The square class does not depend on the
basis, and `χ_g` does not depend on the preimages `x` for `g ∈ O(Q)`. -/
noncomputable def wallDet [Fintype K] (Q : QuadraticForm K (Fin n → K)) (g : GL (Fin n) K) : K :=
  let W := LinearMap.range (Matrix.toLin' (1 - (g : Matrix (Fin n) (Fin n) K)))
  let b := Module.finBasis K W
  Matrix.det (Matrix.of fun i j => QuadraticMap.polar Q (wallPre g (b i)) (b j))

/-- `ker(det, sp)` in `O(Q)`: determinant one and square spinor norm (`family:classical-characters`). -/
def detSpinKer [Fintype K] (Q : QuadraticForm K (Fin n → K)) : Set (GL (Fin n) K) :=
  {g | g ∈ oG Q ∧ Matrix.GeneralLinearGroup.det g = 1 ∧ IsSquare (wallDet Q g)}

/-- `ker Δ` in `O(Q)` (`family:classical-characters`). -/
def dicksonKer (Q : QuadraticForm K (Fin n → K)) : Set (GL (Fin n) K) :=
  {g | g ∈ oG Q ∧ dicksonEven g}

/-- The four derived classical types of `family:classical-groups-over-finite-fields`, with their defining data. -/
inductive ClForm (K : Type*) [Field K] (n : ℕ) : Type _
  /-- `SL(n, K)` inside `GL(n, K)`. -/
  | linear : ClForm K n
  /-- `Sp(J)`, `J` the Gram matrix of a nondegenerate alternating form. -/
  | symplectic (J : Matrix (Fin n) (Fin n) K) : ClForm K n
  /-- `SU(σ, H)` inside `U(σ, H)`, `σ` the involution of `K/K₀`, `H` Hermitian. -/
  | unitary (σ : K ≃+* K) (H : Matrix (Fin n) (Fin n) K) : ClForm K n
  /-- `Ω(Q)` inside `O(Q)`. -/
  | orthogonal (Q : QuadraticForm K (Fin n → K)) : ClForm K n

namespace ClForm

/-- Validity of the form data: nondegenerate alternating `J`; nontrivial involution `σ` and
nondegenerate Hermitian `H`; nondegenerate quadratic form `Q` (nondegenerate polar form). -/
def Valid : ClForm K n → Prop
  | linear => True
  | symplectic J => Jᵀ = -J ∧ (∀ i, J i i = 0) ∧ IsUnit J.det
  | unitary σ H => σ ≠ RingEquiv.refl K ∧ (∀ x, σ (σ x) = x) ∧ (H.map σ)ᵀ = H ∧ IsUnit H.det
  | orthogonal Q => (QuadraticMap.polarBilin Q).Nondegenerate

/-- The derived classical group (`family:classical-groups-over-finite-fields`). -/
def derived : ClForm K n → Subgroup (GL (Fin n) K)
  | linear => slG K n
  | symplectic J => spG J
  | unitary σ H => suG σ H
  | orthogonal Q => omegaG Q

/-- The containing full classical group: `GL`, `Sp`, `U`, `O` (`family:classical-characters`). -/
def full : ClForm K n → Subgroup (GL (Fin n) K)
  | linear => ⊤
  | symplectic J => spG J
  | unitary σ H => uG σ H
  | orthogonal Q => oG Q

/-- The Witt index is at least `w`: a `w`-dimensional subspace on which the form vanishes
identically (totally singular for a quadratic form) (`family:classical-groups-over-finite-fields`). -/
def WittGE (w : ℕ) : ClForm K n → Prop
  | linear => True
  | symplectic J => ∃ U : Submodule K (Fin n → K), Module.finrank K U = w ∧
      ∀ u ∈ U, ∀ v ∈ U, u ⬝ᵥ J.mulVec v = 0
  | unitary σ H => ∃ U : Submodule K (Fin n → K), Module.finrank K U = w ∧
      ∀ u ∈ U, ∀ v ∈ U, (fun i => σ (u i)) ⬝ᵥ H.mulVec v = 0
  | orthogonal Q => ∃ U : Submodule K (Fin n → K), Module.finrank K U = w ∧ ∀ u ∈ U, Q u = 0

/-- The stable range (`family:classical-groups-over-finite-fields`): natural dimension at least `64`, and Witt index at
least `32` for symplectic, unitary and orthogonal factors. -/
def Stable (F : ClForm K n) : Prop := 64 ≤ n ∧ F.WittGE 32

/-- The derived group is a subgroup of the full group. -/
theorem derived_le_full (F : ClForm K n) : F.derived ≤ F.full := by
  cases F with
  | linear => exact le_top
  | symplectic J => exact le_rfl
  | unitary σ H => exact inf_le_left
  | orthogonal Q =>
    exact Subgroup.commutator_le.2 fun a ha b hb =>
      (oG Q).mul_mem ((oG Q).mul_mem ((oG Q).mul_mem ha hb) ((oG Q).inv_mem ha)) ((oG Q).inv_mem hb)

/-- Whether the factor is orthogonal (used for the case distinctions of `family:binary-target-models`). -/
def IsOrthogonal : ClForm K n → Prop
  | orthogonal _ => True
  | _ => False

end ClForm

end Groups

/-! ## Products of classical groups -/

section Products

/-- A classical factor over a finite field of characteristic `p`: field, natural dimension and
form data (`family:representation-reduction`). -/
structure ClFactor (p : ℕ) where
  /-- The defining field. -/
  K : Type
  [field : Field K]
  [fintype : Fintype K]
  [charP : CharP K p]
  /-- The natural dimension over `K`. -/
  n : ℕ
  /-- The classical type and its form. -/
  form : ClForm K n

attribute [instance] ClFactor.field ClFactor.fintype ClFactor.charP

variable {p : ℕ}

/-- The degree `[K : F_p]` of the defining field. -/
noncomputable def ClFactor.deg (F : ClFactor p) : ℕ := Nat.log p (Fintype.card F.K)

/-- The product `D = ∏ Cl(n_i, K_i)` of the derived groups (`family:representation-reduction`). -/
abbrev ClProd {t : ℕ} (F : Fin t → ClFactor p) : Type := (i : Fin t) → (F i).form.derived

/-- The natural representation of the `i`-th factor of `D`. -/
def ClProd.nat {t : ℕ} (F : Fin t → ClFactor p) (i : Fin t) :
    ClProd F →* GL (Fin (F i).n) (F i).K :=
  (F i).form.derived.subtype.comp (Pi.evalMonoidHom _ i)

/-- `d = Σ_i [K_i : F_p] n_i` (`family:classical-groups-over-finite-fields`, `family:representation-reduction`). -/
noncomputable def ClProd.d {t : ℕ} (F : Fin t → ClFactor p) : ℕ := ∑ i, (F i).deg * (F i).n

/-- Every factor valid and in the stable range. -/
def ClProd.Stable {t : ℕ} (F : Fin t → ClFactor p) : Prop :=
  ∀ i, (F i).form.Valid ∧ (F i).form.Stable

end Products

/-! ## Enveloping algebras and composition factors -/

section Algebras

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]

/-- The enveloping algebra `Span_k ρ(G) ≤ End_k(W)` (`family:joint-enveloping-algebras`). For a direct sum this is
the joint enveloping algebra. -/
def envAlg (ρ : Representation k G W) : Submodule k (Module.End k W) :=
  Submodule.span k (Set.range ρ)

/-- The prime-field enveloping algebra `Span_{F_p} ρ(G)`, as the additive subgroup generated by
`ρ(G)` (in characteristic `p`, `F_p`-subspaces are additive subgroups). The scalar ring `k` may be
the defining field, or `ℤ` for modules viewed over `F_p`. -/
def envFp {k : Type*} [CommRing k] [Module k W] (ρ : Representation k G W) :
    AddSubgroup (Module.End k W) :=
  AddSubgroup.closure (Set.range ρ)

/-- `N/P` is a simple subquotient: `P < N` are invariant and nothing invariant lies strictly
between them. -/
structure IsSimpleSubquot (ρ : Representation k G W) (N P : Submodule k W) : Prop where
  le : P < N
  invN : ∀ g, ∀ x ∈ N, ρ g x ∈ N
  invP : ∀ g, ∀ x ∈ P, ρ g x ∈ P
  simple : ∀ X : Submodule k W, P ≤ X → X ≤ N → (∀ g, ∀ x ∈ X, ρ g x ∈ X) → X = P ∨ X = N

/-- An isomorphism of subquotients `N/P ≅ N'/P'`, induced by a linear map `f`. -/
def SubquotIso {W' : Type*} [AddCommGroup W'] [Module k W'] (ρ : Representation k G W)
    (N P : Submodule k W) (ρ' : Representation k G W') (N' P' : Submodule k W') : Prop :=
  ∃ f : W →ₗ[k] W', (∀ x ∈ N, f x ∈ N') ∧ (∀ x ∈ N, f x ∈ P' ↔ x ∈ P) ∧
    (∀ y ∈ N', ∃ x ∈ N, f x - y ∈ P') ∧ ∀ g, ∀ x ∈ N, f (ρ g x) - ρ' g (f x) ∈ P'

/-- Two submodules `U, U'` of representations are composition-disjoint: no simple subquotient of
`U` is isomorphic to a simple subquotient of `U'` (`family:joint-enveloping-algebras`). By the Jordan–Hölder
theorem the simple subquotients are exactly the composition factors. -/
def CompDisjoint {W' : Type*} [AddCommGroup W'] [Module k W'] (ρ : Representation k G W)
    (U : Submodule k W) (ρ' : Representation k G W') (U' : Submodule k W') : Prop :=
  ∀ N P N' P', N ≤ U → N' ≤ U' → IsSimpleSubquot ρ N P → IsSimpleSubquot ρ' N' P' →
    ¬SubquotIso ρ N P ρ' N' P'

end Algebras

end GroupIso.Classical
