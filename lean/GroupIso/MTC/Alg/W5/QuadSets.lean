import GroupIso.MTC.Alg.W5.QuadFlag

/-!
# The solution sets of the quadratic step

`cor:form-tuples-char2`. For an instance `x` of `cor:form-tuples-char2`, with decoded matrices
`A_i, B_i` and coefficient matrices `F_j, G_j` of the quadratic forms `f_j = qf F_j`,
`g_j = qf G_j`:

* `SolAug x`, `AutAug x`: the solution set and the automorphism group of the augmented matrix
  tuples `(A, P_f)`, `(B, P_g)` (`cor:form-tuples-char2`), with `P_φ = M + Mᵗ` the polar matrix of
  `φ = qf M`; `AugSpec x`: the complete-coset specification for them.
* `mem_SolSet_iff`, `mem_AutSet_iff`: the solution set and automorphism group of `x` in terms of
  matrices (`f_j = g_j ∘ Lᵗ` is `qf F_j = qf (L G_j Lᵗ)`).
* `mul_mem_SolSet_iff` (`cor:form-tuples-char2`): for `L₀` in `SolAug x` and `U` in `AutAug x`,
  `L₀ U` solves `x` exactly when `β_U(0) = t`, in diagonal coordinates: `cvec G U` equals
  `dvec F G L₀⁻¹`.
* `mem_AutSet_iff_cvec` (`cor:form-tuples-char2`): `K = Stab_{H,β}(0)`.
* `SolSet_subset`: every solution of `x` solves the augmented tuples, and lies in `L₀ H`.
-/

namespace GroupIso.W5MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.FqLA Matrix

variable (x : FormInst)

/-- The `n × n` matrices over `F_q`. -/
abbrev MK : Type := Matrix (Fin x.n) (Fin x.n) x.field.K

/-- The decoded matrix `A_i`. -/
noncomputable abbrev dA (i : ℕ) : Matrix (Fin x.n) (Fin x.n) x.field.K :=
  decMat x.field.dec x.n x.n (x.A.getD i [])

/-- The decoded matrix `B_i`. -/
noncomputable abbrev dB (i : ℕ) : Matrix (Fin x.n) (Fin x.n) x.field.K :=
  decMat x.field.dec x.n x.n (x.B.getD i [])

/-- The coefficient matrix `F_j` of `f_j`. -/
noncomputable abbrev dF (j : ℕ) : Matrix (Fin x.n) (Fin x.n) x.field.K :=
  decMat x.field.dec x.n x.n (x.f.getD j [])

/-- The coefficient matrix `G_j` of `g_j`. -/
noncomputable abbrev dG (j : ℕ) : Matrix (Fin x.n) (Fin x.n) x.field.K :=
  decMat x.field.dec x.n x.n (x.g.getD j [])

/-- The solution set of the augmented matrix tuples `(A, P_f)` and `(B, P_g)`. -/
def SolAug : Set (GL (Fin x.n) x.field.K) :=
  {L | (∀ i < x.A.length, dA x i = (L : MK x) * dB x i * (L : MK x)ᵀ) ∧
    ∀ j < x.g.length, dF x j + (dF x j)ᵀ =
      (L : MK x) * (dG x j + (dG x j)ᵀ) * (L : MK x)ᵀ}

/-- The automorphism group of the augmented matrix tuple `(B, P_g)`. -/
def AutAug : Set (GL (Fin x.n) x.field.K) :=
  {U | (∀ i < x.A.length, (U : MK x) * dB x i * (U : MK x)ᵀ = dB x i) ∧
    ∀ j < x.g.length, (U : MK x) * (dG x j + (dG x j)ᵀ) * (U : MK x)ᵀ =
      dG x j + (dG x j)ᵀ}

/-- The complete-coset specification for the augmented matrix tuples. -/
def AugSpec : MatCosetOut → Prop
  | none => ∀ L, L ∉ SolAug x
  | some (w, gs) =>
    ∃ L₀ : GL (Fin x.n) x.field.K, decMat x.field.dec x.n x.n w = L₀ ∧ L₀ ∈ SolAug x ∧
      ∃ gs' : List (GL (Fin x.n) x.field.K),
        List.Forall₂ (fun l (U : GL (Fin x.n) x.field.K) => decMat x.field.dec x.n x.n l = U) gs
          gs' ∧
        ∀ U, U ∈ Subgroup.closure {U | U ∈ gs'} ↔ U ∈ AutAug x

/-- The coefficient matrices `G_j`, indexed by `Fin r`. -/
noncomputable abbrev Gs : Fin x.g.length → Matrix (Fin x.n) (Fin x.n) x.field.K :=
  decMats (F := x.field) x.n x.g x.g.length

/-- The coefficient matrices `F_j`, indexed by `Fin r`. -/
noncomputable abbrev Fs : Fin x.g.length → Matrix (Fin x.n) (Fin x.n) x.field.K :=
  decMats (F := x.field) x.n x.f x.g.length

variable {x}

/-! ### Matrix algebra -/

section Alg

variable {K : Type*} [CommRing K] {n : ℕ}

theorem conj_conj (P Q Y : Matrix (Fin n) (Fin n) K) :
    P * (Q * Y * Qᵀ) * Pᵀ = (P * Q) * Y * (P * Q)ᵀ := by
  rw [transpose_mul]; simp only [Matrix.mul_assoc]

theorem conj_cancel {P Q : Matrix (Fin n) (Fin n) K} (h : P * Q = 1)
    (Y : Matrix (Fin n) (Fin n) K) :
    P * (Q * Y * Qᵀ) * Pᵀ = Y := by
  rw [conj_conj, h, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- `qf X = qf (L Y Lᵗ)` exactly when `qf (L⁻¹ X L⁻ᵗ) = qf Y`. -/
theorem qf_conj_iff {L Li : Matrix (Fin n) (Fin n) K} (h1 : L * Li = 1) (h2 : Li * L = 1)
    (X Y : Matrix (Fin n) (Fin n) K) : qf X = qf (L * Y * Lᵀ) ↔ qf (Li * X * Liᵀ) = qf Y := by
  constructor
  · intro h
    have := congrArg (fun p => polyComp p Liᵀ) h
    simp only [qf_polyComp, transpose_transpose] at this
    rwa [conj_cancel h2] at this
  · intro h
    have := congrArg (fun p => polyComp p Lᵀ) h
    simp only [qf_polyComp, transpose_transpose] at this
    rw [conj_cancel h1] at this
    exact this

/-- With equal polar matrices, `qf X = qf Y` exactly when the diagonals agree. -/
theorem qf_eq_iff_diag {X Y : Matrix (Fin n) (Fin n) K} (hP : X + Xᵀ = Y + Yᵀ) :
    qf X = qf Y ↔ ∀ l, X l l = Y l l := by
  rw [qf_eq_iff]; exact ⟨fun h => h.2, fun h => ⟨hP, h⟩⟩

end Alg

/-! ### The solution sets of `x` -/

theorem mem_SolSet_iff (hfg : x.f.length = x.g.length) (L : GL (Fin x.n) x.field.K) :
    L ∈ x.SolSet x.field.dec ↔
      (∀ i < x.A.length, dA x i = (L : MK x) * dB x i * (L : MK x)ᵀ) ∧
      ∀ j < x.g.length, qf (dF x j) = qf ((L : MK x) * dG x j * (L : MK x)ᵀ) := by
  simp only [FormInst.SolSet, Set.mem_ofPred_eq, decTuple, decQFTuple, decQF_eq, qf_polyComp,
    transpose_transpose, Fin.forall_iff, hfg]

theorem mem_AutSet_iff (hfg : x.f.length = x.g.length) (U : GL (Fin x.n) x.field.K) :
    U ∈ x.AutSet x.field.dec ↔
      (∀ i < x.A.length, (U : MK x) * dB x i * (U : MK x)ᵀ = dB x i) ∧
      ∀ j < x.g.length, qf ((U : MK x) * dG x j * (U : MK x)ᵀ) = qf (dG x j) := by
  simp only [FormInst.AutSet, Set.mem_ofPred_eq, decTuple, decQFTuple, decQF_eq, qf_polyComp,
    transpose_transpose, Fin.forall_iff, hfg]

theorem coe_inv_mul (L : GL (Fin x.n) x.field.K) :
    ((L⁻¹ : GL (Fin x.n) x.field.K) : MK x) * (L : MK x) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem coe_mul_inv (L : GL (Fin x.n) x.field.K) :
    (L : MK x) * ((L⁻¹ : GL (Fin x.n) x.field.K) : MK x) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Every solution of `x` solves the augmented matrix tuples. -/
theorem mem_SolAug_of_mem_SolSet (hfg : x.f.length = x.g.length) {L : GL (Fin x.n) x.field.K}
    (hL : L ∈ x.SolSet x.field.dec) : L ∈ SolAug x := by
  rw [mem_SolSet_iff hfg] at hL
  refine ⟨hL.1, fun j hj => ?_⟩
  rw [← polar_conj]
  exact ((qf_eq_iff _ _).1 (hL.2 j hj)).1

/-- Two solutions of the augmented tuples differ by an automorphism. -/
theorem inv_mul_mem_AutAug {L₀ L : GL (Fin x.n) x.field.K} (h₀ : L₀ ∈ SolAug x)
    (h : L ∈ SolAug x) : L₀⁻¹ * L ∈ AutAug x := by
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · rw [Units.val_mul, ← conj_conj, ← h.1 i hi, h₀.1 i hi, conj_cancel (coe_inv_mul L₀)]
  · rw [Units.val_mul, ← conj_conj, ← h.2 j hj, h₀.2 j hj, conj_cancel (coe_inv_mul L₀)]

theorem mul_mem_SolAug {L₀ U : GL (Fin x.n) x.field.K} (h₀ : L₀ ∈ SolAug x) (hU : U ∈ AutAug x) :
    ∀ i < x.A.length,
      dA x i = ((L₀ * U : GL _ _) : MK x) * dB x i * ((L₀ * U : GL _ _) : MK x)ᵀ :=
  fun i hi => by rw [Units.val_mul, ← conj_conj, hU.1 i hi, h₀.1 i hi]

/-- **`L₀ U` solves `x` exactly when `β_U(0) = t`** (`cor:form-tuples-char2`), in the diagonal
coordinates of `𝒟^{⊕r}`. -/
theorem mul_mem_SolSet_iff (hfg : x.f.length = x.g.length) {L₀ U : GL (Fin x.n) x.field.K}
    (h₀ : L₀ ∈ SolAug x) (hU : U ∈ AutAug x) :
    L₀ * U ∈ x.SolSet x.field.dec ↔
      cvec (Gs x) (U : MK x) = dvec (Fs x) (Gs x) ((L₀⁻¹ : GL (Fin x.n) x.field.K) : MK x) := by
  rw [mem_SolSet_iff hfg]
  have hj : ∀ j < x.g.length,
      (qf (dF x j) = qf (((L₀ * U : GL _ _) : MK x) * dG x j *
        ((L₀ * U : GL _ _) : MK x)ᵀ) ↔
        ∀ l, (((L₀⁻¹ : GL (Fin x.n) x.field.K) : MK x) * dF x j *
          ((L₀⁻¹ : GL (Fin x.n) x.field.K) : MK x)ᵀ) l l =
          ((U : MK x) * dG x j * (U : MK x)ᵀ) l l) := by
    intro j hj
    rw [Units.val_mul, ← conj_conj, qf_conj_iff (coe_mul_inv L₀) (coe_inv_mul L₀)]
    apply qf_eq_iff_diag
    rw [polar_conj, h₀.2 j hj, conj_cancel (coe_inv_mul L₀), polar_conj, hU.2 j hj]
  constructor
  · rintro ⟨-, h2⟩
    funext s
    obtain ⟨⟨l, j⟩, rfl⟩ := blkE.surjective s
    rw [cvec_blkE, dvec_blkE]
    exact congrArg (· - _) ((hj j j.2).1 (h2 j j.2) l).symm
  · intro h
    refine ⟨mul_mem_SolAug h₀ hU, fun j hjr => (hj j hjr).2 fun l => ?_⟩
    have := congrFun h (blkE (l, ⟨j, hjr⟩))
    rw [cvec_blkE, dvec_blkE] at this
    exact (sub_left_inj.1 this).symm

/-- **`K = Stab_{H,β}(0)`** (`cor:form-tuples-char2`): the automorphisms of `x` are the automorphisms
of the augmented tuple with `β_U(0) = 0`. -/
theorem mem_AutSet_iff_cvec (hfg : x.f.length = x.g.length) (U : GL (Fin x.n) x.field.K) :
    U ∈ x.AutSet x.field.dec ↔ U ∈ AutAug x ∧ cvec (Gs x) (U : MK x) = 0 := by
  rw [mem_AutSet_iff hfg]
  have hj : ∀ j < x.g.length,
      (qf ((U : MK x) * dG x j * (U : MK x)ᵀ) = qf (dG x j) ↔
        (U : MK x) * (dG x j + (dG x j)ᵀ) * (U : MK x)ᵀ = dG x j + (dG x j)ᵀ ∧
        ∀ l, ((U : MK x) * dG x j * (U : MK x)ᵀ) l l = dG x j l l) := by
    intro j _
    rw [qf_eq_iff, polar_conj]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun j hjr => ((hj j hjr).1 (h2 j hjr)).1⟩, ?_⟩
    funext s
    obtain ⟨⟨l, j⟩, rfl⟩ := blkE.surjective s
    rw [cvec_blkE, Pi.zero_apply, sub_eq_zero]
    exact ((hj j j.2).1 (h2 j j.2)).2 l
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun j hjr => (hj j hjr).2 ⟨h2 j hjr, fun l => ?_⟩⟩
    have := congrFun h3 (blkE (l, ⟨j, hjr⟩))
    rw [cvec_blkE, Pi.zero_apply, sub_eq_zero] at this
    exact this

end GroupIso.W5MTC
