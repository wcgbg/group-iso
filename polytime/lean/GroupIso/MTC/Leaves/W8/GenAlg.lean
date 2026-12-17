import GroupIso.MTC.Leaves.W8.GenKGens
import GroupIso.MTC.Leaves.W8.FormNF
import GroupIso.Classical.OddWhole.UGen.Moves

/-!
# Generators of the isometry groups of the normal forms: the algorithm

For `GroupIso.W8MTC.normal_gens` (`lem:semisimple-quotient`). `ngAlg ronU x`:

* chooses a convenient form `N'` congruent to the normal form `nfMat σ B` (`formNL`): `hypE r` in
  the nonalternating symmetric case with even `r` (`oeB`, `lem:semisimple-quotient`), and `hypT r`
  otherwise (the alternating case, the nonalternating symmetric case with odd `r`, `lem:semisimple-quotient`, and the Hermitian case);
* lists generators of the isometry group of `N'` (`gensNL`: `gsEL` or `gensL`, with the
  generators of `K^×` of `kgL`, `lem:semisimple-quotient`, and `t0 = θ^l/(θ^l + σ(θ^l))`, `lem:semisimple-quotient`: "Add `t e` to `f_0` with `t + t^σ = 1`");
* computes `P` with `P^{σt} N' P = nfMat σ N' = nfMat σ B` by `form_normal` (`nfAlg`) and
  conjugates the generators by `P` (`lem:semisimple-quotient`: "conjugating back through the computed changes
  of basis").

`ngAlg_spec`: the specification of `normal_gens`.
-/

namespace GroupIso.W8MTC

open GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.FqLA Matrix

/-! ### Definitions -/

/-- The first `l` with `θ^l + σ(θ^l) ≠ 0`. -/
def l0L (F : FieldPres) (sig : FVec) : ℕ :=
  W7MTC.firstT F.deg 0 fun l => nzL F (addE (thetaL l) (sigE F sig (thetaL l)))

/-- `t0 = θ^l / (θ^l + σ(θ^l))`, so that `t0 + σ(t0) = 1` when `σ ≠ 1`. -/
def t0L (F : FieldPres) (sig : FVec) : FElt :=
  mulE F (thetaL (l0L F sig)) (invE F (addE (thetaL (l0L F sig)) (sigE F sig (thetaL (l0L F sig)))))

/-- The instance with first form `N`. -/
def withB (x : HermInst) (N : FMat) : HermInst := ⟨x.p, x.poly, x.r, x.sig, N, x.B'⟩

/-- The nonalternating symmetric case with even `r`. -/
def oeB (x : HermInst) : Bool := sigIdL x.F x.sig && !(altL x x.B) && x.r % 2 == 0

/-- The form `N'`. -/
def formNL (x : HermInst) : FMat := if oeB x then hypEL x.r else hypTL x.r

/-- Generators of the isometry group of `N'`. -/
def gensNL (ronU : AlgInst → List FMat) (x : HermInst) : List FMat :=
  if oeB x then gsEL x.F (sigN x) (kgL ronU x.p x.poly) (t0L x.F (sigN x)) x.r
  else gensL x.F (sigN x) (kgL ronU x.p x.poly) (t0L x.F (sigN x)) (sigIdL x.F x.sig) x.r 0

/-- `P⁻¹ h P`. -/
def conjIL (F : FieldPres) (r : ℕ) (P h : FMat) : FMat :=
  matMul F r (matMul F r (invMat F r P) h) P

/-- **The algorithm of `normal_gens`.** -/
def ngAlg (ronU : AlgInst → List FMat) (x : HermInst) : List FMat :=
  (gensNL ronU x).map (conjIL x.F x.r (nfAlg (withB x (formNL x))))

/-! ### Field facts -/

section Field

/-- In a finite field of characteristic two every element is a square. -/
theorem exists_mul_self_eq {K : Type*} [Field K] [Finite K] (h2 : (2 : K) = 0) (c : K) :
    ∃ a, a * a = c := by
  have hinj : Function.Injective fun a : K => a * a := by
    intro a b h
    have h' : (a + b) * (a + b) = 0 := by
      simp only at h
      linear_combination h + (a * b + b * b) * h2
    have := mul_self_eq_zero.1 h'
    linear_combination this - b * h2
  exact Finite.injective_iff_surjective.1 hinj c

variable {F : FieldPres} [Fact F.p.Prime] [Fact (Irreducible F.toPoly)]

/-- The `θ^l` generate `K` additively. -/
theorem closure_thetaSet (hF : F.Valid) : AddSubgroup.closure (thetaSet F) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  rw [← (powBasis hF).sum_repr a]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [← ZMod.natCast_zmod_val ((powBasis hF).repr a i), Nat.cast_smul_eq_nsmul]
  have hmem : powBasis hF i ∈ thetaSet F := ⟨i, i.isLt, by rw [powBasis_apply]⟩
  exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure hmem) _

/-- **`t0 + σ(t0) = 1`** for `σ ≠ 1` (`lem:semisimple-quotient`). -/
theorem t0L_spec (hF : F.Valid) (hp : F.p = 2) (h2 : (2 : F.K) = 0) {σ : F.K →+* F.K}
    (hσσ : ∀ a, σ (σ a) = a) {sig : FVec}
    (hsig : ∀ l < F.deg, F.dec (sig.getD l []) = σ (AdjoinRoot.root F.toPoly ^ l))
    (hsl : ∀ e ∈ sig, e.length ≤ F.deg) (hne : σ ≠ RingHom.id F.K) :
    F.dec (t0L F sig) + σ (F.dec (t0L F sig)) = 1 := by
  obtain ⟨l, hl, hl'⟩ := exists_trace_ne hF h2 hne one_ne_zero
  simp only [one_mul] at hl'
  have hex : ∃ i < F.deg, (fun l => nzL F (addE (thetaL l) (sigE F sig (thetaL l)))) i = true := by
    refine ⟨l, hl, (nzL_iff hF _).2 ?_⟩
    rw [dec_addE, dec_sigE hF σ sig hsig hsl, dec_thetaL]
    exact hl'
  obtain ⟨-, hp0⟩ := firstT_spec (d := 0) hex
  rw [nzL_iff hF, dec_addE, dec_sigE hF σ sig hsig hsl, dec_thetaL] at hp0
  set θl := AdjoinRoot.root F.toPoly ^ l0L F sig
  set d := θl + σ θl with hd
  have hσd : σ d = d := by rw [hd, map_add, hσσ, add_comm]
  have hdi : F.dec (invE F (addE (thetaL (l0L F sig)) (sigE F sig (thetaL (l0L F sig))))) = d⁻¹ := by
    rw [dec_invE hF, dec_addE, dec_sigE hF σ sig hsig hsl, dec_thetaL]
    exact eq_inv_of_mul_eq_one_left (isq_sq_mul hF hp hp0)
  rw [t0L, dec_mulE hF, dec_thetaL, hdi, map_mul, map_inv₀, hσd, ← add_mul]
  exact mul_inv_cancel₀ hp0

end Field

/-! ### Forms -/

section Forms

variable {K : Type*} [Field K]

theorem hypT_eq_hypMat {r : ℕ} (hr : r % 2 = 0) : hypT (K := K) r = hypMat r := by
  ext i j
  simp only [hypT, hypMat, of_apply, hTN]
  congr 1
  apply propext
  constructor
  · rintro (⟨h1, h2⟩ | ⟨-, h3, h4⟩)
    · exact ⟨h1, fun h => h2 (congrArg Fin.val h)⟩
    · omega
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h1, fun h => h2 (Fin.ext h)⟩

theorem even_of_isUnit_hypMat {r : ℕ} (h : IsUnit (hypMat (K := K) r)) : r % 2 = 0 := by
  by_contra hr
  have hr0 : 0 < r := by omega
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h
  apply h
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨r - 1, by omega⟩ fun j => ?_
  simp only [hypMat, of_apply]
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  have := j.isLt
  apply h2
  ext
  simp only
  omega

theorem conjT_hypE {σ : K →+* K} (r : ℕ) : conjT σ (hypE (K := K) r) = hypE r := by
  ext i j
  simp only [conjT_apply, hypE, of_apply]
  have hsym : (hTN r j i ∨ ((j : ℕ) = 1 ∧ (i : ℕ) = 1)) ↔ (hTN r i j ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 1)) := by
    rw [hTN_symm]; tauto
  by_cases h : hTN r i j ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 1)
  · rw [ite_eq_left (hsym.2 h), ite_eq_left h, map_one]
  · rw [ite_eq_right (fun h' => h (hsym.1 h')), ite_eq_right h, map_zero]

theorem isUnit_hypE {n : ℕ} (hn : n % 2 = 0) : IsUnit (hypE (K := K) (n + 2)) := by
  rw [← rx_bigN_hypE hn]
  exact isUnit_rx (bigN_unit (isUnit_hypT n))

theorem isUnit_hypE' {r : ℕ} (hr : r % 2 = 0) (hr2 : 2 ≤ r) : IsUnit (hypE (K := K) r) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  exact isUnit_hypE (by omega)

theorem GenHyp.gen_hypE' {σ : K →+* K} {As : Set Kˣ} {Cs : Set K} {t0 : K}
    (hyp : GenHyp σ As Cs t0 true) (hid : ∀ a, σ a = a) {r : ℕ} (hr : r % 2 = 0) (hr2 : 2 ≤ r) :
    (∀ M ∈ gsE σ As Cs t0 r, IsIsom σ (hypE r) M) ∧
      ∀ g : (Matrix (Fin r) (Fin r) K)ˣ, IsIsom σ (hypE r) (g : Matrix (Fin r) (Fin r) K) →
        g ∈ genS (gsE σ As Cs t0 r) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  exact hyp.gen_hypE hid (by omega)

end Forms

end GroupIso.W8MTC
