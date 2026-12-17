import GroupIso.Deg2.Classical
import GroupIso.Classical.Basic
import Mathlib.FieldTheory.Finite.Basic
import GroupIso.Algo.FqLinAlg.Spec

/-!
# The factors of an explicit central product as classical forms

Supporting mathematics for the setup step of `prop:deg2-classical` (`app:classical-transporter`, with
the conventions of `family:classical-groups-over-finite-fields`). A factor of an explicit central product
(`ClassicalFactor`, `def:explicit-classical-central-product`) is a classical group
of the shape used by `family:representation-reduction` (`ClForm`, `family:classical-groups-over-finite-fields`):

* `toClForm F`: the classical form of a factor: `SL`; `Sp(J)`; `SU(σ, σ(J))` with
  `σ(a) = a^{p^{f/2}}` (`sigmaE`); `Ω(Q)` with `Q(v) = vᵀ A v` (`quadQ`);
* `toClForm_derived`: its derived group is the group of the factor;
* `toClForm_valid`, `toClForm_stable`: a valid factor in the stable range gives a valid form in
  the stable range;
* `toClFactor`: the factor as a `ClFactor` of `family:representation-reduction`.
-/

namespace GroupIso.Deg2.Cl2

open GroupIso.Classical Matrix

variable (F : ClassicalFactor)

section Defs

variable [Fact F.field.p.Prime] [Fact (Irreducible F.field.toPoly)]

/-- The involution `σ(a) = a^{p^{f/2}}` of the defining field, as a ring automorphism (the
identity if the Frobenius power is not bijective, which does not happen for valid factors). -/
noncomputable def sigmaE [CharP F.K F.field.p] : F.K ≃+* F.K :=
  open scoped _root_.Classical in
  if h : Function.Bijective (iterateFrobenius F.K F.field.p (F.field.deg / 2)) then
    RingEquiv.ofBijective _ h else RingEquiv.refl _

/-- The quadratic form `Q(v) = vᵀ A v` of an orthogonal factor. -/
noncomputable def quadQ : QuadraticForm F.K (Fin F.n → F.K) :=
  LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' F.K F.formMat)

/-- **The classical form of a factor** (`family:classical-groups-over-finite-fields`): `SL`; `Sp(J)`; `SU(σ, σ(J))` (the
Gram matrix of the factor is `J` for the form `uᵀ J σ(v)`, linear in the first variable; `ClForm`
uses `σ(u)ᵀ H v`, so `H = σ(J)`); `Ω(Q)`. -/
noncomputable def toClForm [CharP F.K F.field.p] : ClForm F.K F.n :=
  match F.type with
  | .SL => .linear
  | .SU => .unitary (sigmaE F) (F.formMat.map (sigmaE F))
  | .Sp => .symplectic F.formMat
  | .Omega => .orthogonal (quadQ F)

end Defs

/-! ### Matrix identities -/

section MatrixLemmas

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Two matrices with the same bilinear form are equal. -/
theorem eq_of_forall_dot {M N : Matrix (Fin n) (Fin n) K}
    (h : ∀ u v : Fin n → K, u ⬝ᵥ M *ᵥ v = u ⬝ᵥ N *ᵥ v) : M = N := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single] using this

theorem dot_mulVec_mulVec (A M B : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) :
    (A *ᵥ u) ⬝ᵥ M *ᵥ (B *ᵥ v) = u ⬝ᵥ (Aᵀ * M * B) *ᵥ v := by
  rw [← vecMul_transpose, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul,
    vecMul_vecMul, dotProduct_mulVec, Matrix.mul_assoc]

end MatrixLemmas

/-! ### The field of a factor -/

section Field

variable {F} [Fact F.field.p.Prime] [Fact (Irreducible F.field.toPoly)]

omit [Fact (Irreducible F.field.toPoly)] in
theorem card_K [Fintype F.K] (hF : F.field.Valid) : Fintype.card F.K = F.field.p ^ F.field.deg := by
  rw [Module.card_fintype (FqLA.powBasis hF), ZMod.card, Fintype.card_fin]

variable [CharP F.K F.field.p]

theorem bij_frob [Finite F.K] :
    Function.Bijective (iterateFrobenius F.K F.field.p (F.field.deg / 2)) :=
  Finite.injective_iff_bijective.1 (iterateFrobenius F.K F.field.p _).injective

theorem sigmaE_apply [Finite F.K] (a : F.K) : sigmaE F a = F.sigma a := by
  unfold sigmaE
  split_ifs with h
  · rfl
  · exact absurd bij_frob h

theorem sigmaE_sigmaE [Fintype F.K] (hF : F.field.Valid) (he : Even F.field.deg) (a : F.K) :
    sigmaE F (sigmaE F a) = a := by
  rw [sigmaE_apply, sigmaE_apply, ClassicalFactor.sigma, ClassicalFactor.sigma, ← pow_mul,
    ← pow_add, ← two_mul, Nat.two_mul_div_two_of_even he, ← card_K hF, FiniteField.pow_card]

theorem sigmaE_ne_refl [Fintype F.K] (hF : F.field.Valid) (he : Even F.field.deg) :
    sigmaE F ≠ RingEquiv.refl F.K := by
  intro h
  have hf : 1 ≤ F.field.deg / 2 := by
    obtain ⟨k, hk⟩ := he
    have := hF.deg_pos
    omega
  have hp := hF.prime.one_lt
  have hq : 1 < F.field.p ^ (F.field.deg / 2) := Nat.one_lt_pow (by omega) hp
  set q := F.field.p ^ (F.field.deg / 2)
  have hdeg := Polynomial.natDegree_X_pow_sub_X (R := F.K) hq
  have hne : (Polynomial.X ^ q - Polynomial.X : Polynomial F.K) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hle := Polynomial.card_le_degree_of_subset_roots (p := Polynomial.X ^ q - Polynomial.X)
    (Z := Finset.univ) (fun a _ => by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero]
      have := congrArg (fun e : F.K ≃+* F.K => e a) h
      simp only [RingEquiv.refl_apply] at this
      rw [sigmaE_apply] at this
      exact this)
  rw [Finset.card_univ, card_K hF, hdeg] at hle
  have : F.field.deg / 2 < F.field.deg := Nat.div_lt_self hF.deg_pos (by norm_num)
  have := Nat.pow_lt_pow_right hp this
  omega

end Field

/-! ### The derived group -/

section Derived

variable [Fact F.field.p.Prime] [Fact (Irreducible F.field.toPoly)]

theorem quadQ_apply (v : Fin F.n → F.K) : quadQ F v = F.quad v := by
  simp [quadQ, ClassicalFactor.quad, Matrix.toLinearMap₂'_apply']

theorem oG_quadQ : oG (quadQ F) = F.orth := by
  ext g
  constructor
  · intro h u _
    have := h u
    rwa [quadQ_apply, quadQ_apply] at this
  · intro h v
    rw [quadQ_apply, quadQ_apply]
    exact h v v

theorem spG_formMat : spG F.formMat = isometryGroup F.bilin := by
  ext g
  have e : ((g : Matrix (Fin F.n) (Fin F.n) F.K).map (RingHom.id F.K)) = g := by
    ext; rfl
  change ((g : Matrix (Fin F.n) (Fin F.n) F.K).map (RingHom.id F.K))ᵀ * F.formMat * g =
    F.formMat ↔ ∀ u v, F.bilin (g *ᵥ u) (g *ᵥ v) = F.bilin u v
  rw [e]
  simp only [ClassicalFactor.bilin, dot_mulVec_mulVec]
  constructor
  · intro h u v
    rw [h]
  · exact eq_of_forall_dot

variable {F} [CharP F.K F.field.p] [Fintype F.K]

omit [Fintype F.K] in
theorem sigma_mulVec (A : Matrix (Fin F.n) (Fin F.n) F.K) (v : Fin F.n → F.K) :
    (fun i => sigmaE F ((A *ᵥ v) i)) = A.map (sigmaE F) *ᵥ fun i => sigmaE F (v i) := by
  funext i
  exact RingHom.map_mulVec (sigmaE F : F.K →+* F.K) A v i

theorem uG_sigma (hF : F.field.Valid) (he : Even F.field.deg) :
    uG (sigmaE F) (F.formMat.map (sigmaE F)) = isometryGroup F.herm := by
  set s := sigmaE F with hs
  have hss : ∀ a, s (s a) = a := sigmaE_sigmaE hF he
  have hmm : ∀ M : Matrix (Fin F.n) (Fin F.n) F.K, (M.map s).map s = M := fun M => by
    ext; simp [hss]
  have hherm : ∀ u v, F.herm u v = u ⬝ᵥ F.formMat *ᵥ fun i => s (v i) := fun u v => by
    simp [ClassicalFactor.herm, hs, sigmaE_apply]
  ext g
  change ((g : Matrix (Fin F.n) (Fin F.n) F.K).map ((s : F.K →+* F.K)))ᵀ * F.formMat.map s * g =
    F.formMat.map s ↔ ∀ u v, F.herm (g *ᵥ u) (g *ᵥ v) = F.herm u v
  simp only [RingEquiv.coe_toRingHom]
  have key : ∀ u v, F.herm (g *ᵥ u) (g *ᵥ v) =
      u ⬝ᵥ ((g : Matrix _ _ F.K)ᵀ * F.formMat * (g : Matrix _ _ F.K).map s) *ᵥ fun i => s (v i) := by
    intro u v
    rw [hherm, sigma_mulVec, ← dot_mulVec_mulVec]
  have hiff : ((g : Matrix (Fin F.n) (Fin F.n) F.K).map s)ᵀ * F.formMat.map s * g =
      F.formMat.map s ↔ (g : Matrix _ _ F.K)ᵀ * F.formMat * (g : Matrix _ _ F.K).map s =
        F.formMat := by
    constructor
    · intro h
      have := congrArg (fun M => M.map s) h
      simp only [Matrix.map_mul, Matrix.transpose_map, hmm] at this
      exact this
    · intro h
      have := congrArg (fun M => M.map s) h
      simp only [Matrix.map_mul, Matrix.transpose_map, hmm] at this
      exact this
  rw [hiff]
  constructor
  · intro h u v
    rw [key, h, hherm]
  · intro h
    refine eq_of_forall_dot fun u w => ?_
    have := h u (fun i => s (w i))
    rw [key, hherm] at this
    simpa [hss] using this

/-- **The derived group of the form is the group of the factor.** -/
theorem toClForm_derived (hF : F.field.Valid) (hform : F.FormOK) :
    (toClForm F).derived = F.group := by
  unfold toClForm ClassicalFactor.group
  unfold ClassicalFactor.FormOK at hform
  cases hT : F.type with
  | SL => rfl
  | SU =>
    rw [hT] at hform
    change uG _ _ ⊓ _ = _
    rw [uG_sigma hF hform.1]
    rfl
  | Sp => exact spG_formMat F
  | Omega =>
    change ⁅oG (quadQ F), oG (quadQ F)⁆ = _
    rw [oG_quadQ]

end Derived

/-! ### Validity and the stable range -/

section Valid

variable {F} [Fact F.field.p.Prime] [Fact (Irreducible F.field.toPoly)] [CharP F.K F.field.p]
  [Fintype F.K]

/-- A subspace of dimension at least `k` contains one of dimension exactly `k`. -/
theorem exists_sub_finrank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) [FiniteDimensional K W] {k : ℕ} (hk : k ≤ Module.finrank K W) :
    ∃ U : Submodule K V, U ≤ W ∧ Module.finrank K U = k := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hk
  refine ⟨Submodule.span K (Set.range (W.subtype ∘ f)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (f i).2
  · rw [finrank_span_eq_card (hf.map' W.subtype (Submodule.ker_subtype W)), Fintype.card_fin]

theorem herm_single (a b : Fin F.n) :
    F.herm (Pi.single a 1) (Pi.single b 1) = F.formMat a b := by
  have h1 : (fun i => F.sigma ((Pi.single b (1 : F.K) : Fin F.n → F.K) i)) = Pi.single b 1 := by
    funext i
    rw [← sigmaE_apply]
    by_cases h : i = b
    · subst h; simp
    · simp [h]
  rw [ClassicalFactor.herm, h1]
  simp [Matrix.mulVec_single]

/-- **Validity of the form** (`family:classical-groups-over-finite-fields`). -/
theorem toClForm_valid (hF : F.field.Valid) (hform : F.FormOK) : (toClForm F).Valid := by
  unfold toClForm
  unfold ClassicalFactor.FormOK at hform
  cases hT : F.type with
  | SL => trivial
  | SU =>
    rw [hT] at hform
    obtain ⟨he, hh, hdet⟩ := hform
    have hss := sigmaE_sigmaE hF he
    refine ⟨sigmaE_ne_refl hF he, hss, ?_, ?_⟩
    · ext a b
      simp only [Matrix.transpose_apply, Matrix.map_apply, hss]
      have := hh (Pi.single a 1) (Pi.single b 1)
      rw [herm_single, herm_single, ← sigmaE_apply] at this
      exact this
    · have : (F.formMat.map (sigmaE F)).det = sigmaE F F.formMat.det := by
        have := RingHom.map_det (sigmaE F : F.K →+* F.K) F.formMat
        simp only [RingEquiv.coe_toRingHom] at this
        rw [this]
        rfl
      rw [this]
      exact hdet.map _
  | Sp =>
    rw [hT] at hform
    obtain ⟨halt, hdet⟩ := hform
    have hd : ∀ i, F.formMat i i = 0 := fun i => by
      have := halt (Pi.single i 1)
      simpa [ClassicalFactor.bilin, Matrix.mulVec_single] using this
    refine ⟨?_, hd, hdet⟩
    ext a b
    have := halt (Pi.single a 1 + Pi.single b 1)
    simp only [ClassicalFactor.bilin, Matrix.mulVec_add, dotProduct_add,
      add_dotProduct, Matrix.mulVec_single] at this
    simp [hd] at this
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    linear_combination this
  | Omega =>
    rw [hT] at hform
    have hpol : ∀ u v, QuadraticMap.polarBilin (quadQ F) u v = F.polar u v := fun u v => by
      simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ClassicalFactor.polar,
        quadQ_apply]
    refine ⟨fun u hu => hform u fun v => by rw [← hpol]; exact hu v, fun v hv => hform v
      fun u => ?_⟩
    have hsym : F.polar v u = F.polar u v := by
      simp only [ClassicalFactor.polar, add_comm v u]
      ring
    rw [hsym, ← hpol]
    exact hv u

/-- **The stable range** (`family:classical-groups-over-finite-fields`). -/
theorem toClForm_stable (hF : F.field.Valid) (hform : F.FormOK) (hs : F.Stable) :
    (toClForm F).Stable := by
  refine ⟨hs.1, ?_⟩
  have h2 := hs.2
  unfold toClForm
  unfold ClassicalFactor.FormOK at hform
  cases hT : F.type with
  | SL => trivial
  | SU =>
    rw [hT] at h2 hform
    obtain ⟨W, hW, hiso⟩ := h2
    obtain ⟨U, hUW, hU⟩ := exists_sub_finrank W hW
    refine ⟨U, hU, fun u hu v hv => ?_⟩
    have hss := sigmaE_sigmaE hF hform.1
    have h0 := hiso u (hUW hu) v (hUW hv)
    have hh0 : u ⬝ᵥ F.formMat *ᵥ (fun j => sigmaE F (v j)) = 0 := by
      rw [← h0]
      simp [ClassicalFactor.herm, sigmaE_apply]
    have e1 : F.formMat.map (sigmaE F) *ᵥ v =
        ⇑(sigmaE F) ∘ (F.formMat *ᵥ fun j => sigmaE F (v j)) := by
      have := sigma_mulVec F.formMat (fun j => sigmaE F (v j))
      simp only [hss] at this
      rw [← this]
      rfl
    have e2 := RingHom.map_dotProduct (sigmaE F : F.K →+* F.K) u
      (F.formMat *ᵥ fun j => sigmaE F (v j))
    simp only [RingEquiv.coe_toRingHom] at e2
    rw [e1]
    change (⇑(sigmaE F) ∘ u) ⬝ᵥ _ = 0
    rw [← e2, hh0, map_zero]
  | Sp =>
    rw [hT] at h2
    obtain ⟨W, hW, hiso⟩ := h2
    obtain ⟨U, hUW, hU⟩ := exists_sub_finrank W hW
    exact ⟨U, hU, fun u hu v hv => hiso u (hUW hu) v (hUW hv)⟩
  | Omega =>
    rw [hT] at h2
    obtain ⟨W, hW, hiso⟩ := h2
    obtain ⟨U, hUW, hU⟩ := exists_sub_finrank W hW
    exact ⟨U, hU, fun u hu => by rw [quadQ_apply]; exact hiso u (hUW hu)⟩

end Valid

/-! ### The factor as a `ClFactor`, and perfectness -/

section ClFactor

variable {F}

/-- The `F_p`-algebra structure of the defining field gives its characteristic. -/
theorem charP_K [Fact F.field.p.Prime] [Fact (Irreducible F.field.toPoly)] :
    CharP F.K F.field.p :=
  charP_of_injective_algebraMap (algebraMap (ZMod F.field.p) F.K).injective _

/-- A finite enumeration of the defining field (through the power basis). -/
noncomputable abbrev fintypeK [Fact F.field.p.Prime] (hF : F.field.Valid) : Fintype F.K :=
  Fintype.ofEquiv _ (FqLA.coord hF).symm.toEquiv

/-- **A valid factor as a classical factor of `family:representation-reduction`.** -/
noncomputable def toClFactor (F : ClassicalFactor) (p : ℕ) (hF : F.Valid) (hp : F.field.p = p) :
    ClFactor p :=
  letI : Fact F.field.p.Prime := ⟨hF.field.prime⟩
  letI : Fact (Irreducible F.field.toPoly) := ⟨hF.field.irreducible⟩
  letI : CharP F.K F.field.p := charP_K
  { K := F.K
    fintype := fintypeK hF.field
    charP := hp ▸ inferInstance
    n := F.n
    form := toClForm F }

theorem toClFactor_derived {p : ℕ} (hF : F.Valid) (hp : F.field.p = p) :
    (toClFactor F p hF hp).form.derived = F.group := by
  have : Fact F.field.p.Prime := ⟨hF.field.prime⟩
  have : Fact (Irreducible F.field.toPoly) := ⟨hF.field.irreducible⟩
  have : CharP F.K F.field.p := charP_K
  let _ := fintypeK hF.field
  exact toClForm_derived hF.field hF.form

theorem toClFactor_valid {p : ℕ} (hF : F.Valid) (hp : F.field.p = p) (hs : F.Stable) :
    (toClFactor F p hF hp).form.Valid ∧ (toClFactor F p hF hp).form.Stable := by
  have : Fact F.field.p.Prime := ⟨hF.field.prime⟩
  have : Fact (Irreducible F.field.toPoly) := ⟨hF.field.irreducible⟩
  have : CharP F.K F.field.p := charP_K
  let _ := fintypeK hF.field
  exact ⟨toClForm_valid hF.field hF.form, toClForm_stable hF.field hF.form hs⟩

end ClFactor

end GroupIso.Deg2.Cl2
