import GroupIso.ThreeTensor.TTI2.Deep.G1.Coord

/-!
# Step G2: linear maps of a triple tensor product, factor by factor

Not a section of the paper: a tool for the alternating case of Step G2 (`tensor:degree-two-exit`), where the factor `V_k` of `Z = V_0 ⊗ V_1 ⊗ V_2` is replaced by the
catalogue module `R` and `Z` is presented as a subquotient of `Z' = R ⊗ V_j ⊗ V_l` through
`ε ⊗ 1 ⊗ 1`.

Vectors of a triple tensor product with factor dimensions `n 0, n 1, n 2` are functions on the
triples of indices (`W4Deep.Tri n`, laid out by `W4Deep.eG`). A family of three matrices, given by
their entries at natural indices (`A i a c`, `i < 3`), acts factor by factor (`tmapN`):
`(tmapN A u)(a) = Σ_c A 0 a₀ c₀ · (A 1 a₁ c₁ · A 2 a₂ c₂) · u(c)`. Natural indices avoid casts
between factors of equal but not definitionally equal dimensions.

* `tmapN_tmapN`: composition is factorwise multiplication (`mulN`);
* `tmapN_congr`: the map depends only on the entries within range;
* `mulVec_root_eq`: the action of a tensor module `V_0 ⊗ V_1 ⊗ V_2` is `tmapN` of the entries
  of the three matrices (`rv`).
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.W4Deep (Tri eG eG_apply mulVec_root)
open GroupIso.ThreeTensor.TTI (rootShape)

variable {F : Type*} [CommRing F]

/-- The entry of a rectangular matrix at natural indices (`0` outside the range). -/
def rv {a b : ℕ} (A : Matrix (Fin a) (Fin b) F) (i j : ℕ) : F :=
  if h : i < a ∧ j < b then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

@[simp] theorem rv_fin {a b : ℕ} (A : Matrix (Fin a) (Fin b) F) (i : Fin a) (j : Fin b) :
    rv A i j = A i j := by
  simp [rv]

/-- **The factorwise action** of three matrices given by their entries `A i a c`. -/
def tmapN (A : ℕ → ℕ → ℕ → F) (n n' : ℕ → ℕ) : (Tri n' → F) →ₗ[F] (Tri n → F) where
  toFun u a := ∑ c : Tri n', A 0 a.1 c.1 * (A 1 a.2.1 c.2.1 * A 2 a.2.2 c.2.2) * u c
  map_add' u v := by
    funext a
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t u := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring

theorem tmapN_apply (A : ℕ → ℕ → ℕ → F) (n n' : ℕ → ℕ) (u : Tri n' → F) (a : Tri n) :
    tmapN A n n' u a = ∑ c : Tri n', A 0 a.1 c.1 * (A 1 a.2.1 c.2.1 * A 2 a.2.2 c.2.2) * u c :=
  rfl

/-- The factorwise product of two families, through the middle dimensions `m`. -/
def mulN (m : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → F) : ℕ → ℕ → ℕ → F :=
  fun i a c => ∑ b : Fin (m i), A i a b * B i b c

/-- **Composition is factorwise multiplication.** -/
theorem tmapN_tmapN (A B : ℕ → ℕ → ℕ → F) (n m n' : ℕ → ℕ) (u : Tri n' → F) :
    tmapN A n m (tmapN B m n' u) = tmapN (mulN m A B) n n' u := by
  funext a
  simp only [tmapN_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have key : ∑ b : Tri m, A 0 a.1 b.1 * (A 1 a.2.1 b.2.1 * A 2 a.2.2 b.2.2) *
      (B 0 b.1 c.1 * (B 1 b.2.1 c.2.1 * B 2 b.2.2 c.2.2)) =
      mulN m A B 0 a.1 c.1 * (mulN m A B 1 a.2.1 c.2.1 * mulN m A B 2 a.2.2 c.2.2) := by
    simp only [mulN, Fintype.sum_prod_type]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ =>
      Finset.sum_congr rfl fun b2 _ => by ring
  rw [← key, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- `tmapN` depends only on the entries within range. -/
theorem tmapN_congr {A B : ℕ → ℕ → ℕ → F} {n n' : ℕ → ℕ}
    (h : ∀ i < 3, ∀ a < n i, ∀ c < n' i, A i a c = B i a c) : tmapN A n n' = tmapN B n n' := by
  refine LinearMap.ext fun u => funext fun a => ?_
  simp only [tmapN_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h 0 (by norm_num) _ a.1.2 _ c.1.2, h 1 (by norm_num) _ a.2.1.2 _ c.2.1.2,
    h 2 (by norm_num) _ a.2.2.2 _ c.2.2.2]

/-- The family of the identity matrices. -/
def idN : ℕ → ℕ → ℕ → F := fun _ a c => if a = c then 1 else 0

theorem tmapN_idN (n : ℕ → ℕ) (u : Tri n → F) : tmapN idN n n u = u := by
  funext a
  rw [tmapN_apply, Finset.sum_eq_single a]
  · simp [idN]
  · intro c _ hc
    have : ¬ ((a.1 : ℕ) = c.1 ∧ (a.2.1 : ℕ) = c.2.1 ∧ (a.2.2 : ℕ) = c.2.2) := by
      rintro ⟨h0, h1, h2⟩
      exact hc (Prod.ext (Fin.ext h0.symm) (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))
    simp only [idN]
    by_cases h0 : (a.1 : ℕ) = c.1
    · by_cases h1 : (a.2.1 : ℕ) = c.2.1
      · have h2 : ¬ (a.2.2 : ℕ) = c.2.2 := fun h2 => this ⟨h0, h1, h2⟩
        simp [h2]
      · simp [h1]
    · simp [h0]
  · simp

/-- The family with the matrix `X` at the position `k` and identities elsewhere. -/
def posN (k : ℕ) (X : ℕ → ℕ → F) : ℕ → ℕ → ℕ → F :=
  fun i a c => if i = k then X a c else if a = c then 1 else 0

/-- The family of the entries of three square matrices. -/
def actN {d : ℕ → ℕ} (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) F) : ℕ → ℕ → ℕ → F :=
  fun i a c => rv (M i) a c

/-- **The action of `V_0 ⊗ V_1 ⊗ V_2`** is `tmapN` of the entries of the three matrices. -/
theorem mulVec_root_eq (p : ℕ) (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) F)
    (u : Fin (shapeDim d rootShape) → F) :
    (fun a => (shapeMat p d M rootShape *ᵥ u) (eG d a)) =
      tmapN (actN M) d d (fun c => u (eG d c)) := by
  funext a
  rw [mulVec_root, tmapN_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [actN]

/-! ### Products with position families -/

section Pos

variable {k : ℕ}

/-- The product of two position families. -/
theorem mulN_posN_posN (hk : k < 3) {n m n' : ℕ → ℕ} (hn : ∀ i < 3, i ≠ k → n i ≤ m i)
    (X Y : ℕ → ℕ → F) :
    ∀ i < 3, ∀ a < n i, ∀ c < n' i, mulN m (posN k X) (posN k Y) i a c =
      posN k (fun a c => ∑ b : Fin (m k), X a b * Y b c) i a c := by
  intro i hi a ha c hc
  simp only [mulN, posN]
  by_cases hik : i = k
  · subst hik; simp
  · simp only [hik, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨a, lt_of_lt_of_le ha (hn i hi hik)⟩]
    · simp
    · intro b _ hb
      have : a ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
      simp [this]
    · simp

/-- `tmapN` of a position family is additive in the matrix at the position. -/
theorem tmapN_posN_add (hk : k < 3) (X Y : ℕ → ℕ → F) (n n' : ℕ → ℕ) (u : Tri n' → F) :
    tmapN (posN k (X + Y)) n n' u = tmapN (posN k X) n n' u + tmapN (posN k Y) n n' u := by
  funext a
  simp only [tmapN_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  interval_cases k <;> simp [posN] <;> split_ifs <;> ring

/-- `tmapN` of the zero matrix at the position vanishes. -/
theorem tmapN_posN_zero (hk : k < 3) (n n' : ℕ → ℕ) (u : Tri n' → F) :
    tmapN (posN k (0 : ℕ → ℕ → F)) n n' u = 0 := by
  funext a
  simp only [tmapN_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  interval_cases k <;> simp [posN]

end Pos

/-! ### Families modified at one position -/

section Upd

variable {k : ℕ}

/-- The family `A` with the matrix at the position `k` replaced by `X`. -/
def upd (k : ℕ) (A : ℕ → ℕ → ℕ → F) (X : ℕ → ℕ → F) : ℕ → ℕ → ℕ → F :=
  fun i => if i = k then X else A i

theorem posN_eq_upd (X : ℕ → ℕ → F) : posN k X = upd k idN X := by
  funext i a c
  simp only [posN, upd]
  split_ifs <;> simp_all [idN]

/-- Products of modified families are modified products. -/
theorem mulN_upd (m : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → F) (X Y : ℕ → ℕ → F) :
    mulN m (upd k A X) (upd k B Y) =
      upd k (mulN m A B) (fun a c => ∑ b : Fin (m k), X a b * Y b c) := by
  funext i a c
  simp only [mulN, upd]
  split_ifs with h
  · subst h; rfl
  · rfl

omit [CommRing F] in
/-- Families agreeing within range away from `k`, modified at `k`, agree within range. -/
theorem upd_congr {n n' : ℕ → ℕ} {A A' : ℕ → ℕ → ℕ → F} {X X' : ℕ → ℕ → F}
    (hA : ∀ i < 3, i ≠ k → ∀ a < n i, ∀ c < n' i, A i a c = A' i a c)
    (hX : ∀ a < n k, ∀ c < n' k, X a c = X' a c) :
    ∀ i < 3, ∀ a < n i, ∀ c < n' i, upd k A X i a c = upd k A' X' i a c := by
  intro i hi a ha c hc
  simp only [upd]
  split_ifs with h
  · subst h; exact hX a ha c hc
  · exact hA i hi h a ha c hc

/-- `tmapN` is additive in the matrix at the position `k`. -/
theorem tmapN_upd_add (hk : k < 3) (A : ℕ → ℕ → ℕ → F) (X Y : ℕ → ℕ → F) (n n' : ℕ → ℕ)
    (u : Tri n' → F) :
    tmapN (upd k A (X + Y)) n n' u = tmapN (upd k A X) n n' u + tmapN (upd k A Y) n n' u := by
  funext a
  simp only [tmapN_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  interval_cases k <;> simp [upd] <;> ring

end Upd

end GroupIso.W11DeepG2
