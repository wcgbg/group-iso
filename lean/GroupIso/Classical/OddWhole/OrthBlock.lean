import GroupIso.Classical.OddWhole.OrthBase

/-!
# Orthogonal factors: block calculus for `V = E ⊕ E^∨ ⊕ Z`

Helpers for `GroupIso.Classical.odd_whole_hom_orthogonal` (`family:odd-whole-hom`). A bijection
`σ : (Σ A, Fin (bd m k A)) ≃ Fin n` splits the coordinates of `K^n` into three blocks `E`, `F`
(`= E^∨`) and `Z` of sizes `m`, `m`, `k` (`family:odd-whole-hom`). `blk σ A B M` is the `(A, B)` block
of an `n × n` matrix, `asm σ b` assembles a matrix from its blocks, and `blk_mul` is block
multiplication. All proved.
-/

namespace GroupIso.Classical.P6Orth

open Matrix

/-- The three blocks `E`, `E^∨`, `Z` of `V = E ⊕ E^∨ ⊕ Z` (`family:odd-whole-hom`). -/
inductive Blk
  | E
  | F
  | Z
  deriving DecidableEq

instance : Fintype Blk := ⟨{.E, .F, .Z}, fun x => by cases x <;> simp⟩

/-- The block sizes: `dim E = dim E^∨ = m`, `dim Z = k`. -/
abbrev bd (m k : ℕ) : Blk → ℕ
  | .E => m
  | .F => m
  | .Z => k

theorem Blk.sum_eq {M : Type*} [AddCommMonoid M] (f : Blk → M) :
    ∑ C, f C = f .E + f .F + f .Z := by
  have : (Finset.univ : Finset Blk) = {.E, .F, .Z} := rfl
  rw [this, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    add_assoc]

section Calc

variable {K : Type*} {m k n : ℕ} (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

/-- The `(A, B)` block of an `n × n` matrix. -/
def blk (A B : Blk) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin (bd m k A)) (Fin (bd m k B)) K :=
  Matrix.of fun a b => M (σ ⟨A, a⟩) (σ ⟨B, b⟩)

/-- The `A` block of a vector. -/
def vblk (A : Blk) (v : Fin n → K) : Fin (bd m k A) → K := fun a => v (σ ⟨A, a⟩)

/-- The matrix with given blocks. -/
def asm (b : ∀ A B : Blk, Matrix (Fin (bd m k A)) (Fin (bd m k B)) K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => b (σ.symm i).1 (σ.symm j).1 (σ.symm i).2 (σ.symm j).2

/-- The vector with given blocks. -/
def vasm (v : ∀ A : Blk, Fin (bd m k A) → K) : Fin n → K := fun i => v (σ.symm i).1 (σ.symm i).2

@[simp] theorem blk_apply (A B : Blk) (M : Matrix (Fin n) (Fin n) K) (a b) :
    blk σ A B M a b = M (σ ⟨A, a⟩) (σ ⟨B, b⟩) := rfl

@[simp] theorem vblk_apply (A : Blk) (v : Fin n → K) (a) : vblk σ A v a = v (σ ⟨A, a⟩) := rfl

@[simp] theorem blk_asm (b : ∀ A B : Blk, Matrix (Fin (bd m k A)) (Fin (bd m k B)) K)
    (A B : Blk) : blk σ A B (asm σ b) = b A B := by
  ext a c
  simp only [blk, asm, Matrix.of_apply]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp] theorem vblk_vasm (v : ∀ A : Blk, Fin (bd m k A) → K) (A : Blk) :
    vblk σ A (vasm σ v) = v A := by
  funext a
  simp only [vblk, vasm]
  rw [Equiv.symm_apply_apply]

theorem mat_ext {M N : Matrix (Fin n) (Fin n) K} (h : ∀ A B, blk σ A B M = blk σ A B N) :
    M = N := by
  ext i j
  obtain ⟨⟨A, a⟩, rfl⟩ := σ.surjective i
  obtain ⟨⟨B, b⟩, rfl⟩ := σ.surjective j
  exact congrFun (congrFun (h A B) a) b

theorem mat_ext_iff {M N : Matrix (Fin n) (Fin n) K} :
    M = N ↔ ∀ A B, blk σ A B M = blk σ A B N :=
  ⟨fun h _ _ => h ▸ rfl, mat_ext σ⟩

theorem vec_ext {v w : Fin n → K} (h : ∀ A, vblk σ A v = vblk σ A w) : v = w := by
  funext i
  obtain ⟨⟨A, a⟩, rfl⟩ := σ.surjective i
  exact congrFun (h A) a

theorem asm_blk (M : Matrix (Fin n) (Fin n) K) : asm σ (fun A B => blk σ A B M) = M :=
  mat_ext σ fun A B => by rw [blk_asm]

theorem sum_fin_n {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ i, f i = ∑ x : (Σ A : Blk, Fin (bd m k A)), f (σ x) :=
  (Equiv.sum_comp σ f).symm

variable [CommRing K]

/-- Block multiplication. -/
theorem blk_mul (M N : Matrix (Fin n) (Fin n) K) (A B : Blk) :
    blk σ A B (M * N) = blk σ A .E M * blk σ .E B N + blk σ A .F M * blk σ .F B N +
      blk σ A .Z M * blk σ .Z B N := by
  ext a b
  simp only [blk_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [sum_fin_n σ, Fintype.sum_sigma, Blk.sum_eq]

/-- Block multiplication of a vector. -/
theorem vblk_mulVec (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (A : Blk) :
    vblk σ A (M *ᵥ v) = blk σ A .E M *ᵥ vblk σ .E v + blk σ A .F M *ᵥ vblk σ .F v +
      blk σ A .Z M *ᵥ vblk σ .Z v := by
  funext a
  simp only [vblk_apply, Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [sum_fin_n σ, Fintype.sum_sigma, Blk.sum_eq]
  rfl

omit [CommRing K] in
@[simp] theorem blk_transpose (M : Matrix (Fin n) (Fin n) K) (A B : Blk) :
    blk σ A B Mᵀ = (blk σ B A M)ᵀ := by
  ext a b; rfl

@[simp] theorem blk_add (M N : Matrix (Fin n) (Fin n) K) (A B : Blk) :
    blk σ A B (M + N) = blk σ A B M + blk σ A B N := by
  ext a b; rfl

@[simp] theorem blk_sub (M N : Matrix (Fin n) (Fin n) K) (A B : Blk) :
    blk σ A B (M - N) = blk σ A B M - blk σ A B N := by
  ext a b; rfl

@[simp] theorem blk_neg (M : Matrix (Fin n) (Fin n) K) (A B : Blk) :
    blk σ A B (-M) = -blk σ A B M := by
  ext a b; rfl

@[simp] theorem blk_smul (c : K) (M : Matrix (Fin n) (Fin n) K) (A B : Blk) :
    blk σ A B (c • M) = c • blk σ A B M := by
  ext a b; rfl

@[simp] theorem blk_zero (A B : Blk) : blk σ A B (0 : Matrix (Fin n) (Fin n) K) = 0 := by
  ext a b; rfl

theorem blk_one_self (A : Blk) : blk σ A A (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext a b
  simp only [blk_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Sigma.mk.injEq,
    heq_eq_eq, true_and]

theorem blk_one_ne {A B : Blk} (h : A ≠ B) : blk σ A B (1 : Matrix (Fin n) (Fin n) K) = 0 := by
  ext a b
  simp only [blk_apply, Matrix.zero_apply]
  refine Matrix.one_apply_ne fun he => h ?_
  have := congrArg Sigma.fst (σ.injective he)
  exact this

@[simp] theorem blk_one_EE : blk σ .E .E (1 : Matrix (Fin n) (Fin n) K) = 1 := blk_one_self σ _
@[simp] theorem blk_one_FF : blk σ .F .F (1 : Matrix (Fin n) (Fin n) K) = 1 := blk_one_self σ _
@[simp] theorem blk_one_ZZ : blk σ .Z .Z (1 : Matrix (Fin n) (Fin n) K) = 1 := blk_one_self σ _
@[simp] theorem blk_one_EF : blk σ .E .F (1 : Matrix (Fin n) (Fin n) K) = 0 := blk_one_ne σ (by decide)
@[simp] theorem blk_one_EZ : blk σ .E .Z (1 : Matrix (Fin n) (Fin n) K) = 0 := blk_one_ne σ (by decide)
@[simp] theorem blk_one_FE : blk σ .F .E (1 : Matrix (Fin n) (Fin n) K) = 0 := blk_one_ne σ (by decide)
@[simp] theorem blk_one_FZ : blk σ .F .Z (1 : Matrix (Fin n) (Fin n) K) = 0 := blk_one_ne σ (by decide)
@[simp] theorem blk_one_ZE : blk σ .Z .E (1 : Matrix (Fin n) (Fin n) K) = 0 := blk_one_ne σ (by decide)
@[simp] theorem blk_one_ZF : blk σ .Z .F (1 : Matrix (Fin n) (Fin n) K) = 0 := blk_one_ne σ (by decide)

theorem blk_map {L : Type*} [CommRing L] (f : K →+* L) (M : Matrix (Fin n) (Fin n) K) (A B : Blk) :
    blk σ A B (M.map f) = (blk σ A B M).map f := by
  ext a b; rfl

@[simp] theorem vblk_add (v w : Fin n → K) (A : Blk) : vblk σ A (v + w) = vblk σ A v + vblk σ A w :=
  rfl

@[simp] theorem vblk_sub (v w : Fin n → K) (A : Blk) : vblk σ A (v - w) = vblk σ A v - vblk σ A w :=
  rfl

@[simp] theorem vblk_neg (v : Fin n → K) (A : Blk) : vblk σ A (-v) = -vblk σ A v := rfl

@[simp] theorem vblk_smul (c : K) (v : Fin n → K) (A : Blk) : vblk σ A (c • v) = c • vblk σ A v :=
  rfl

@[simp] theorem vblk_zero (A : Blk) : vblk σ A (0 : Fin n → K) = 0 := rfl

end Calc

/-! ## `3 × 3` block matrices -/

section Mk9

variable {K : Type*} [CommRing K] {m k n : ℕ} (σ : (Σ A : Blk, Fin (bd m k A)) ≃ Fin n)

/-- The matrix with blocks `[[a₁₁, a₁₂, a₁₃], [a₂₁, a₂₂, a₂₃], [a₃₁, a₃₂, a₃₃]]` in the order
`E, F, Z`. -/
def mk9 (a₁₁ a₁₂ : Matrix (Fin m) (Fin m) K) (a₁₃ : Matrix (Fin m) (Fin k) K)
    (a₂₁ a₂₂ : Matrix (Fin m) (Fin m) K) (a₂₃ : Matrix (Fin m) (Fin k) K)
    (a₃₁ a₃₂ : Matrix (Fin k) (Fin m) K) (a₃₃ : Matrix (Fin k) (Fin k) K) :
    Matrix (Fin n) (Fin n) K :=
  asm σ fun A B => match A, B with
    | .E, .E => a₁₁
    | .E, .F => a₁₂
    | .E, .Z => a₁₃
    | .F, .E => a₂₁
    | .F, .F => a₂₂
    | .F, .Z => a₂₃
    | .Z, .E => a₃₁
    | .Z, .F => a₃₂
    | .Z, .Z => a₃₃

/-- The vector with blocks `(v₁, v₂, v₃)`. -/
def mk3 (v₁ v₂ : Fin m → K) (v₃ : Fin k → K) : Fin n → K :=
  vasm σ fun A => match A with
    | .E => v₁
    | .F => v₂
    | .Z => v₃

variable {σ}
variable {a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : Matrix (Fin m) (Fin m) K}
  {a₁₃ a₂₃ b₁₃ b₂₃ : Matrix (Fin m) (Fin k) K} {a₃₁ a₃₂ b₃₁ b₃₂ : Matrix (Fin k) (Fin m) K}
  {a₃₃ b₃₃ : Matrix (Fin k) (Fin k) K}

omit [CommRing K] in
@[simp] theorem blk_mk9_EE : blk σ .E .E (mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃) = a₁₁ :=
  blk_asm σ _ .E .E
omit [CommRing K] in
@[simp] theorem blk_mk9_EF : blk σ .E .F (mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃) = a₁₂ :=
  blk_asm σ _ .E .F
omit [CommRing K] in
@[simp] theorem blk_mk9_EZ : blk σ .E .Z (mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃) = a₁₃ :=
  blk_asm σ _ .E .Z
omit [CommRing K] in
@[simp] theorem blk_mk9_FE : blk σ .F .E (mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃) = a₂₁ :=
  blk_asm σ _ .F .E
omit [CommRing K] in
@[simp] theorem blk_mk9_FF : blk σ .F .F (mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃) = a₂₂ :=
  blk_asm σ _ .F .F
omit [CommRing K] in
@[simp] theorem blk_mk9_FZ : blk σ .F .Z (mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃) = a₂₃ :=
  blk_asm σ _ .F .Z
omit [CommRing K] in
@[simp] theorem blk_mk9_ZE : blk σ .Z .E (mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃) = a₃₁ :=
  blk_asm σ _ .Z .E
omit [CommRing K] in
@[simp] theorem blk_mk9_ZF : blk σ .Z .F (mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃) = a₃₂ :=
  blk_asm σ _ .Z .F
omit [CommRing K] in
@[simp] theorem blk_mk9_ZZ : blk σ .Z .Z (mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃) = a₃₃ :=
  blk_asm σ _ .Z .Z

omit [CommRing K] in
@[simp] theorem vblk_mk3_E (v₁ v₂ : Fin m → K) (v₃ : Fin k → K) : vblk σ .E (mk3 σ v₁ v₂ v₃) = v₁ :=
  vblk_vasm σ _ .E
omit [CommRing K] in
@[simp] theorem vblk_mk3_F (v₁ v₂ : Fin m → K) (v₃ : Fin k → K) : vblk σ .F (mk3 σ v₁ v₂ v₃) = v₂ :=
  vblk_vasm σ _ .F
omit [CommRing K] in
@[simp] theorem vblk_mk3_Z (v₁ v₂ : Fin m → K) (v₃ : Fin k → K) : vblk σ .Z (mk3 σ v₁ v₂ v₃) = v₃ :=
  vblk_vasm σ _ .Z

omit [CommRing K] in
variable (σ) in
/-- Every matrix is the `3 × 3` block matrix of its blocks. -/
theorem eq_mk9 (M : Matrix (Fin n) (Fin n) K) :
    M = mk9 σ (blk σ .E .E M) (blk σ .E .F M) (blk σ .E .Z M) (blk σ .F .E M) (blk σ .F .F M)
      (blk σ .F .Z M) (blk σ .Z .E M) (blk σ .Z .F M) (blk σ .Z .Z M) := by
  refine mat_ext σ fun A B => ?_
  cases A <;> cases B <;> simp

omit [CommRing K] in
variable (σ) in
/-- Every vector is the vector of its blocks. -/
theorem eq_mk3 (v : Fin n → K) : v = mk3 σ (vblk σ .E v) (vblk σ .F v) (vblk σ .Z v) := by
  refine vec_ext σ fun A => ?_
  cases A <;> simp

omit [CommRing K] in
theorem mk9_inj :
    mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ = mk9 σ b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ ↔
      a₁₁ = b₁₁ ∧ a₁₂ = b₁₂ ∧ a₁₃ = b₁₃ ∧ a₂₁ = b₂₁ ∧ a₂₂ = b₂₂ ∧ a₂₃ = b₂₃ ∧ a₃₁ = b₃₁ ∧
        a₃₂ = b₃₂ ∧ a₃₃ = b₃₃ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg (blk σ .E .E) h
    · simpa using congrArg (blk σ .E .F) h
    · simpa using congrArg (blk σ .E .Z) h
    · simpa using congrArg (blk σ .F .E) h
    · simpa using congrArg (blk σ .F .F) h
    · simpa using congrArg (blk σ .F .Z) h
    · simpa using congrArg (blk σ .Z .E) h
    · simpa using congrArg (blk σ .Z .F) h
    · simpa using congrArg (blk σ .Z .Z) h
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

theorem mk9_mul :
    mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ * mk9 σ b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ =
      mk9 σ (a₁₁ * b₁₁ + a₁₂ * b₂₁ + a₁₃ * b₃₁) (a₁₁ * b₁₂ + a₁₂ * b₂₂ + a₁₃ * b₃₂)
        (a₁₁ * b₁₃ + a₁₂ * b₂₃ + a₁₃ * b₃₃) (a₂₁ * b₁₁ + a₂₂ * b₂₁ + a₂₃ * b₃₁)
        (a₂₁ * b₁₂ + a₂₂ * b₂₂ + a₂₃ * b₃₂) (a₂₁ * b₁₃ + a₂₂ * b₂₃ + a₂₃ * b₃₃)
        (a₃₁ * b₁₁ + a₃₂ * b₂₁ + a₃₃ * b₃₁) (a₃₁ * b₁₂ + a₃₂ * b₂₂ + a₃₃ * b₃₂)
        (a₃₁ * b₁₃ + a₃₂ * b₂₃ + a₃₃ * b₃₃) := by
  refine mat_ext σ fun A B => ?_
  cases A <;> cases B <;> simp [blk_mul]

theorem mk9_mulVec (v₁ v₂ : Fin m → K) (v₃ : Fin k → K) :
    mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ *ᵥ mk3 σ v₁ v₂ v₃ =
      mk3 σ (a₁₁ *ᵥ v₁ + a₁₂ *ᵥ v₂ + a₁₃ *ᵥ v₃) (a₂₁ *ᵥ v₁ + a₂₂ *ᵥ v₂ + a₂₃ *ᵥ v₃)
        (a₃₁ *ᵥ v₁ + a₃₂ *ᵥ v₂ + a₃₃ *ᵥ v₃) := by
  refine vec_ext σ fun A => ?_
  cases A <;> simp [vblk_mulVec]

omit [CommRing K] in
theorem mk9_transpose :
    (mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃)ᵀ =
      mk9 σ a₁₁ᵀ a₂₁ᵀ a₃₁ᵀ a₁₂ᵀ a₂₂ᵀ a₃₂ᵀ a₁₃ᵀ a₂₃ᵀ a₃₃ᵀ := by
  refine mat_ext σ fun A B => ?_
  cases A <;> cases B <;> simp

theorem mk9_map {L : Type*} [CommRing L] (f : K →+* L) :
    (mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃).map f =
      mk9 σ (a₁₁.map f) (a₁₂.map f) (a₁₃.map f) (a₂₁.map f) (a₂₂.map f) (a₂₃.map f) (a₃₁.map f)
        (a₃₂.map f) (a₃₃.map f) := by
  refine mat_ext σ fun A B => ?_
  cases A <;> cases B <;> simp [blk_map]

theorem mk9_add :
    mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ + mk9 σ b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ =
      mk9 σ (a₁₁ + b₁₁) (a₁₂ + b₁₂) (a₁₃ + b₁₃) (a₂₁ + b₂₁) (a₂₂ + b₂₂) (a₂₃ + b₂₃) (a₃₁ + b₃₁)
        (a₃₂ + b₃₂) (a₃₃ + b₃₃) := by
  refine mat_ext σ fun A B => ?_
  cases A <;> cases B <;> simp

theorem mk9_sub :
    mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ - mk9 σ b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ =
      mk9 σ (a₁₁ - b₁₁) (a₁₂ - b₁₂) (a₁₃ - b₁₃) (a₂₁ - b₂₁) (a₂₂ - b₂₂) (a₂₃ - b₂₃) (a₃₁ - b₃₁)
        (a₃₂ - b₃₂) (a₃₃ - b₃₃) := by
  refine mat_ext σ fun A B => ?_
  cases A <;> cases B <;> simp

theorem mk9_smul (c : K) :
    c • mk9 σ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ =
      mk9 σ (c • a₁₁) (c • a₁₂) (c • a₁₃) (c • a₂₁) (c • a₂₂) (c • a₂₃) (c • a₃₁) (c • a₃₂)
        (c • a₃₃) := by
  refine mat_ext σ fun A B => ?_
  cases A <;> cases B <;> simp

theorem mk9_one : (1 : Matrix (Fin n) (Fin n) K) = mk9 σ 1 0 0 0 1 0 0 0 1 := by
  refine mat_ext σ fun A B => ?_
  cases A <;> cases B <;> simp

theorem mk9_zero : (0 : Matrix (Fin n) (Fin n) K) = mk9 σ 0 0 0 0 0 0 0 0 0 := by
  refine mat_ext σ fun A B => ?_
  cases A <;> cases B <;> simp

theorem mk3_add (v₁ v₂ w₁ w₂ : Fin m → K) (v₃ w₃ : Fin k → K) :
    mk3 σ v₁ v₂ v₃ + mk3 σ w₁ w₂ w₃ = mk3 σ (v₁ + w₁) (v₂ + w₂) (v₃ + w₃) := by
  refine vec_ext σ fun A => ?_
  cases A <;> simp

theorem mk3_sub (v₁ v₂ w₁ w₂ : Fin m → K) (v₃ w₃ : Fin k → K) :
    mk3 σ v₁ v₂ v₃ - mk3 σ w₁ w₂ w₃ = mk3 σ (v₁ - w₁) (v₂ - w₂) (v₃ - w₃) := by
  refine vec_ext σ fun A => ?_
  cases A <;> simp

theorem mk3_smul (c : K) (v₁ v₂ : Fin m → K) (v₃ : Fin k → K) :
    c • mk3 σ v₁ v₂ v₃ = mk3 σ (c • v₁) (c • v₂) (c • v₃) := by
  refine vec_ext σ fun A => ?_
  cases A <;> simp

omit [CommRing K] in
theorem mk3_inj {v₁ v₂ w₁ w₂ : Fin m → K} {v₃ w₃ : Fin k → K} :
    mk3 σ v₁ v₂ v₃ = mk3 σ w₁ w₂ w₃ ↔ v₁ = w₁ ∧ v₂ = w₂ ∧ v₃ = w₃ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (vblk σ .E) h, by simpa using congrArg (vblk σ .F) h,
      by simpa using congrArg (vblk σ .Z) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

end Mk9

end GroupIso.Classical.P6Orth
