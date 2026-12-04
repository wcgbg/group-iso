import GroupIso.Deg2.Cl2.Forms

/-!
# The supplied coordinates of the argument spaces

Supporting mathematics for `ClassicalQTMTInst.ActionOK` (`sec:deg2-classical`: "with all changes of
coordinates and twist data supplied"). The instance lists, for every argument space `V_i`, a twist
`r` and the matrix `E` of an `F_p`-isomorphism `e : V_i → K^n` in the power-basis coordinates of
the presented field `K` (`ClassicalFactor.coordMap`).

* `coordMap_eq`, `coordHom`: in characteristic `P`, `e` is additive (so `F_p`-linear), with
  `e(v)_a = Σ_k (E v)_{a f + k} θ^k`.
* `coordMap_smul`, `coordMap_sum`: `e` commutes with `F_p`-scalars and finite sums.
* `frobR`, `frobV`: the Frobenius twist `a ↦ a^{p^r}` of `K` and of `K^n`, with
  `M^{[r]} (v^{[r]}) = (M v)^{[r]}` (`frobV_mulVec`).
-/

namespace GroupIso.Deg2.Cl2

open GroupIso.Classical Matrix

variable {F : ClassicalFactor}

/-! ### The coordinate map -/

section Coord

variable {P d : ℕ} [NeZero P]

/-- In the characteristic of `K`, the coordinates are read through the algebra map `F_p → K`. -/
theorem coordMap_self (E : FMat) (v : Fin d → ZMod F.field.p) (a : Fin F.n) [NeZero F.field.p] :
    F.coordMap E v a = ∑ k : Fin F.field.deg,
      ((((decMat (decFp F.field.p) (F.n * F.field.deg) d E).mulVec v) (finProdFinEquiv (a, k)) :
        ZMod F.field.p) : F.K) * AdjoinRoot.root F.field.toPoly ^ (k : ℕ) := by
  simp only [ClassicalFactor.coordMap, ZMod.natCast_zmod_val]

theorem coordMap_add (hP : F.field.p = P) (E : FMat) (v w : Fin d → ZMod P) :
    F.coordMap E (v + w) = F.coordMap E v + F.coordMap E w := by
  subst hP
  funext a
  simp only [ClassicalFactor.coordMap, ZMod.natCast_zmod_val, Matrix.mulVec_add, Pi.add_apply,
    map_add, add_mul, Finset.sum_add_distrib]

theorem coordMap_zero (hP : F.field.p = P) (E : FMat) :
    F.coordMap E (0 : Fin d → ZMod P) = 0 := by
  subst hP
  funext a
  simp [ClassicalFactor.coordMap]

/-- **The coordinate map is additive** (so `F_p`-linear) in characteristic `P`. -/
noncomputable def coordHom (hP : F.field.p = P) (E : FMat) :
    (Fin d → ZMod P) →+ (Fin F.n → F.K) where
  toFun := F.coordMap E
  map_zero' := coordMap_zero hP E
  map_add' := coordMap_add hP E

@[simp] theorem coordHom_apply (hP : F.field.p = P) (E : FMat) (v : Fin d → ZMod P) :
    coordHom hP E v = F.coordMap E v := rfl

theorem coordMap_smul (E : FMat) (c : ZMod F.field.p) (v : Fin d → ZMod F.field.p)
    [NeZero F.field.p] :
    F.coordMap E (c • v) = (c : F.K) • F.coordMap E v := by
  funext a
  simp only [ClassicalFactor.coordMap, ZMod.natCast_zmod_val, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem coordMap_sum (hP : F.field.p = P) (E : FMat) {ι : Type*} (s : Finset ι)
    (v : ι → Fin d → ZMod P) :
    F.coordMap E (∑ x ∈ s, v x) = ∑ x ∈ s, F.coordMap E (v x) :=
  map_sum (coordHom hP E) v s

end Coord

/-! ### Frobenius twists -/

section Frob

variable [Fact F.field.p.Prime] [Fact (Irreducible F.field.toPoly)] [CharP F.K F.field.p]
  [Finite F.K]

/-- The Frobenius twist `a ↦ a^{p^r}` of the defining field, as a ring automorphism. -/
noncomputable def frobR (r : ℕ) : F.K ≃+* F.K :=
  RingEquiv.ofBijective (iterateFrobenius F.K F.field.p r)
    (Finite.injective_iff_bijective.1 (iterateFrobenius F.K F.field.p r).injective)

theorem frobR_apply (r : ℕ) (a : F.K) : frobR r a = a ^ (F.field.p ^ r) :=
  iterateFrobenius_def F.field.p r a

/-- The Frobenius twist of `K^n`, coordinatewise. -/
noncomputable def frobV (r : ℕ) : (Fin F.n → F.K) ≃+ (Fin F.n → F.K) :=
  AddEquiv.piCongrRight fun _ => (frobR (F := F) r).toAddEquiv

theorem frobV_apply (r : ℕ) (v : Fin F.n → F.K) (a : Fin F.n) : frobV r v a = frobR r (v a) :=
  rfl

/-- `M^{[r]} v^{[r]} = (M v)^{[r]}`. -/
theorem frobV_mulVec (r : ℕ) (M : Matrix (Fin F.n) (Fin F.n) F.K) (v : Fin F.n → F.K) :
    (M.map (· ^ (F.field.p ^ r))) *ᵥ frobV r v = frobV r (M *ᵥ v) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, frobV_apply, map_sum, map_mul, Matrix.map_apply,
    frobR_apply]

end Frob

end GroupIso.Deg2.Cl2
