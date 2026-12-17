import GroupIso.MTC.Leaves.Restrict
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The factor bound `a [K : F_p] ≤ 2n`

`linear:represented-algebra-outputs` ("The factor bound `a[K:F_p] ≤ 2m` proved above"): the algebra
`F ≤ M(n, p) × M(n, p)` has a faithful representation of dimension `2n`, so every simple factor
`Mat(a, K)` of `F/J` satisfies `a [K : F_p] ≤ 2n`. Hence `|K|^a ≤ p^{2n}`, the budget of the
odd-characteristic semisimple step (`starq_fixed_odd`).

Proof: `Mat(a, K)` contains an element `γ` whose minimal polynomial over `F_p` has degree
`a [K : F_p]` (the image of a primitive element of the field with `p^{a [K:F_p]}` elements under
the regular representation over `K`, `exists_minpoly_natDegree`); a lift `g ∈ F` of `γ` is a root
of the product `P` of the characteristic polynomials of its two components, of degree `2n`
(Cayley–Hamilton, `exists_aeval_E`); so `γ = π(g)` is a root of `P`, and the minimal polynomial
of `γ` divides `P`.
-/

namespace GroupIso.W8ClOdd

open GroupIso.MTC GroupIso.MTC.Leaves GroupIso.FqLA Polynomial

/-! ### An element of `Mat(a, K)` of maximal degree over `F_p` -/

section MaxDeg

variable {F : FieldPres} (hF : F.Valid)

include hF in
theorem finrank_K :
    haveI := Fact.mk hF.prime
    Module.finrank (ZMod F.p) F.K = F.deg := by
  have := Fact.mk hF.prime
  rw [Module.finrank_eq_card_basis (powBasis hF), Fintype.card_fin]

include hF in
/-- **`Mat(a, K)` contains an element of degree `a [K : F_p]` over `F_p`.** -/
theorem exists_minpoly_natDegree {a : ℕ} (ha : 1 ≤ a) :
    haveI := Fact.mk hF.prime
    haveI := Fact.mk hF.irreducible
    ∃ γ : Matrix (Fin a) (Fin a) F.K, (minpoly (ZMod F.p) γ).natDegree = a * F.deg := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  have he : 1 ≤ F.deg := hF.deg_pos
  have : Module.Finite (ZMod F.p) F.K := Module.Finite.of_basis (powBasis hF)
  have : Finite F.K := Module.finite_of_finite (ZMod F.p)
  set L := GaloisField F.p (a * F.deg)
  have hL : Module.finrank (ZMod F.p) L = a * F.deg :=
    GaloisField.finrank F.p (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod F.p) (K := F.K) (L := L)
    (by rw [finrank_K hF, hL]; exact Dvd.intro_left _ rfl)
  let : Algebra F.K L := φ.toRingHom.toAlgebra
  have : IsScalarTower (ZMod F.p) F.K L :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Module.Finite (ZMod F.p) L := Module.finite_of_finrank_pos (by rw [hL]; positivity)
  have : Module.Finite F.K L := Module.Finite.of_restrictScalars_finite (ZMod F.p) F.K L
  have hfr : Module.finrank F.K L = a := by
    have h := Module.finrank_mul_finrank (ZMod F.p) F.K L
    rw [finrank_K hF, hL] at h
    have : F.deg * Module.finrank F.K L = F.deg * a := by rw [h, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  let b := Module.finBasisOfFinrankEq F.K L hfr
  let ρ : L →ₐ[ZMod F.p] Matrix (Fin a) (Fin a) F.K :=
    (Algebra.leftMulMatrix b).restrictScalars (ZMod F.p)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod F.p) L
  refine ⟨ρ α, ?_⟩
  rw [minpoly.algHom_eq ρ (Algebra.leftMulMatrix_injective b) α,
    ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hα,
    IntermediateField.finrank_top', hL]

end MaxDeg

/-! ### Cayley–Hamilton in `E = M(n, p) × M(n, p)` -/

section CayleyHamilton

variable {F : FieldPres} (hF : F.Valid) (hdeg : F.deg = 1)

include hF hdeg in
/-- Over a presented field of degree one, every element of `K` comes from `F_p`. -/
theorem algebraMap_surjective :
    haveI := Fact.mk hF.prime
    Function.Surjective (algebraMap (ZMod F.p) F.K) := by
  have := Fact.mk hF.prime
  intro k
  refine ⟨∑ i, (powBasis hF).repr k i, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← (powBasis hF).sum_repr k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [powBasis_apply, show (i : ℕ) = 0 by omega, pow_zero, Algebra.algebraMap_eq_smul_one]

include hF hdeg in
/-- **Cayley–Hamilton in `E`**: over a presented field of degree one, every element of
`E = M(n) × M(n)` is a root of a monic polynomial of degree `2n` over `F_p`. -/
theorem exists_aeval_E (n : ℕ) (g : E n F.K) :
    haveI := Fact.mk hF.prime
    ∃ P : (ZMod F.p)[X], P.Monic ∧ P.natDegree = 2 * n ∧ aeval g P = 0 := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  let e : (ZMod F.p) ≃ₐ[ZMod F.p] F.K := AlgEquiv.ofBijective (Algebra.ofId (ZMod F.p) F.K)
    ⟨(algebraMap (ZMod F.p) F.K).injective, algebraMap_surjective hF hdeg⟩
  let f := e.mapMatrix (m := Fin n)
  have hroot : ∀ A : Matrix (Fin n) (Fin n) F.K, aeval A (f.symm A).charpoly = 0 := fun A => by
    have h := Polynomial.aeval_algHom_apply f (f.symm A) (f.symm A).charpoly
    rw [AlgEquiv.apply_symm_apply, Matrix.aeval_self_charpoly, map_zero] at h
    exact h
  refine ⟨(f.symm g.1).charpoly * (f.symm g.2).charpoly,
    (Matrix.charpoly_monic _).mul (Matrix.charpoly_monic _), ?_, ?_⟩
  · rw [(Matrix.charpoly_monic _).natDegree_mul (Matrix.charpoly_monic _),
      Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    ring
  · refine Prod.ext ?_ ?_
    · have h := Polynomial.aeval_algHom_apply (AlgHom.fst (ZMod F.p) (Matrix (Fin n) (Fin n) F.K)
        (Matrix (Fin n) (Fin n) F.K)) g ((f.symm g.1).charpoly * (f.symm g.2).charpoly)
      simp only [AlgHom.fst_apply] at h
      rw [Prod.fst_zero, ← h, map_mul, hroot, zero_mul]
    · have h := Polynomial.aeval_algHom_apply (AlgHom.snd (ZMod F.p) (Matrix (Fin n) (Fin n) F.K)
        (Matrix (Fin n) (Fin n) F.K)) g ((f.symm g.1).charpoly * (f.symm g.2).charpoly)
      simp only [AlgHom.snd_apply] at h
      rw [Prod.snd_zero, ← h, map_mul, hroot, mul_zero]

end CayleyHamilton

/-! ### The factor bound -/

section Factor

variable {x : SSQInst} {Q : AlgInst.QuotOut} {π : E x.n x.field.K →+ Q.Target x.field.p}

/-- An additive map that is multiplicative on `F` commutes with sums `Σ c_i g^i` on `F`, in
each component. -/
theorem map_sum_pow (hπ1 : π 1 = 1)
    (hπmul : ∀ y ∈ x.F x.field.dec, ∀ z ∈ x.F x.field.dec, π (y * z) = π y * π z)
    {g : E x.n x.field.K} (hg : g ∈ x.F x.field.dec) (j : Fin Q.t) (d : ℕ) (c : ℕ → ℕ) :
    π (∑ i ∈ Finset.range d, c i • g ^ i) j = ∑ i ∈ Finset.range d, c i • (π g j) ^ i := by
  have hpow : ∀ i : ℕ, π (g ^ i) = π g ^ i := fun i => by
    induction i with
    | zero => rw [pow_zero, pow_zero, hπ1]
    | succ i ih => rw [pow_succ, pow_succ, hπmul _ (pow_mem hg i) _ hg, ih]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, hpow, Pi.smul_apply, Pi.pow_apply]

/-- **The factor bound** (`linear:represented-algebra-outputs`): over a presented field of degree one,
every matrix factor `Mat(a_j, K_j)` of `F/J` satisfies `a_j [K_j : F_p] ≤ 2n`. -/
theorem factor_bound (hF : x.field.Valid) (hdeg : x.field.deg = 1) (hQ : QuotOK x Q)
    (j : Fin Q.t) : Q.a j * (Q.field x.field.p j).deg ≤ 2 * x.n := by
  obtain ⟨-, hQa, hQfield, -, -, π, -, hπ1, hπmul, hπsurj, -⟩ := hQ
  have := Fact.mk hF.prime
  have := Fact.mk (hQfield j).prime
  have := Fact.mk (hQfield j).irreducible
  obtain ⟨γ, hγ⟩ := exists_minpoly_natDegree (hQfield j) (hQa j)
  obtain ⟨g, hgF, hg⟩ := hπsurj (Pi.single j γ)
  obtain ⟨P, hPm, hPd, hP⟩ := exists_aeval_E hF hdeg x.n g
  have hP' : aeval g P = ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).val • g ^ i := by
    rw [aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.cast_smul_eq_nsmul (ZMod x.field.p), ZMod.natCast_zmod_val]
  have h1 := map_sum_pow hπ1 hπmul hgF j (P.natDegree + 1) fun i => (P.coeff i).val
  rw [← hP', hP, map_zero, hg, Pi.single_eq_same] at h1
  let P' : (ZMod (Q.field x.field.p j).p)[X] := P
  have hP'm : P'.Monic := hPm
  have h2 : aeval γ P' = 0 := by
    rw [aeval_eq_sum_range]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h1.symm
    rw [← Nat.cast_smul_eq_nsmul (ZMod (Q.field x.field.p j).p) (P.coeff i).val]
    conv_lhs => rw [← ZMod.natCast_zmod_val (P'.coeff i)]
    rfl
  rw [← hγ, ← hPd]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ h2) hP'm.ne_zero

end Factor

end GroupIso.W8ClOdd
