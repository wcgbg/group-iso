import GroupIso.Classical.F2ClCoh.KronCoord
import GroupIso.MTC.Alg.Arith

/-!
# The linear algebra of `tensor:insertion-support` (iii): list algorithms and decoding

The algorithmic clause of `tensor:insertion-support` (iii) (`tensor:insertion-support`): "Bases of these
spaces, the pairing maps, their images and kernels, and the indicated coordinate identifications
are computable by linear equations on the input matrices". The field `F_q` is given by a
presentation `F : FieldPres`, the modules by the matrices of the generators of `D`, and all
spaces are in the Kronecker coordinates of `KronCoord.lean`.

* `kronQ`: the Kronecker product of two matrices over `F_q` (`decMat_kronQ`).
* `invQ`: a basis of the common fixed space of a list of matrices, as the kernel of the stacked
  `C - 1` (`mem_spanVecs_invQ`).
* `homQ`: a basis of the matrices `X` with `X A = C X` for a list of pairs `(A, C)`, flattened,
  as the kernel of the linear equations on the entries of `X` (`mem_spanVecs_homQ`).
* `col1`, `col2`, `col3`: the insertions `κ_{i,η}(e_x)` of a basis vector, and `jCols`, `colMat`:
  the matrix of `𝒥_T` in the bases `e_x ⊗ η` (`decVec_col1`, …).
* `kap1`, `kap2`, `kap3`, `kapAll`: the maps `κ_{i,η} ∘ f` (`kap1_decode`, …).

Not a numbered environment; all proved.
-/

namespace GroupIso.F2ClCoh

open GroupIso.FqLA GroupIso.MTC.Alg Matrix GroupIso.Classical
open scoped TensorProduct

/-! ### The algorithms -/

section Defs

variable (F : FieldPres)

/-- `-e`, as `(p - 1) e`. -/
def negE (e : FElt) : FElt := scaleE (F.p - 1) e

/-- `a - b`. -/
def subE (a b : FElt) : FElt := addE a (negE F b)

/-- The Kronecker product of an `a × a` and a `b × b` matrix over `F_q` (index `j + b i`). -/
def kronQ (a b : ℕ) (A B : FMat) : FMat :=
  (List.range (a * b)).map fun i => (List.range (a * b)).map fun j =>
    mulE F (entry A (i / b) (j / b)) (entry B (i % b) (j % b))

/-- The equations `(C - 1) x = 0` for all `C` in the list. -/
def invRows (c : ℕ) (Cs : List FMat) : FMat :=
  Cs.flatMap fun C => (List.range c).map fun i => (List.range c).map fun v =>
    subE F (entry C i v) (if v = i then [1] else [])

/-- A basis of the common fixed space of the `c × c` matrices `Cs`. -/
def invQ (c : ℕ) (Cs : List FMat) : List FVec :=
  kernel F (invRows F c Cs).length c (invRows F c Cs)

/-- The equation `(X A - C X)_{i j} = 0` on the flattened `c × d` matrix `X` (entry `(i', j')` at
index `j' + d i'`). -/
def hRow (c d : ℕ) (A C : FMat) (i j : ℕ) : FVec :=
  (List.range (c * d)).map fun v =>
    subE F (if v / d = i then entry A (v % d) j else []) (if v % d = j then entry C i (v / d) else [])

/-- All equations `X A = C X`, over the pairs `(A, C)`. -/
def hRows (c d : ℕ) (ACs : List (FMat × FMat)) : FMat :=
  ACs.flatMap fun AC => (List.range c).flatMap fun i => (List.range d).map fun j =>
    hRow F c d AC.1 AC.2 i j

/-- A basis of `{X : X A = C X for all (A, C)}`, flattened. -/
def homQ (c d : ℕ) (ACs : List (FMat × FMat)) : List FVec :=
  kernel F (hRows F c d ACs).length (c * d) (hRows F c d ACs)

end Defs

/-- `κ_{1,η}(e_x) = e_x ⊗ η`. -/
def col1 (n₁ n₂ n₃ : ℕ) (η : FVec) (x : ℕ) : FVec :=
  (List.range (n₁ * (n₂ * n₃))).map fun r =>
    if r / (n₂ * n₃) = x then η.getD (r % (n₂ * n₃)) [] else []

/-- `κ_{2,η}(e_y)`. -/
def col2 (n₁ n₂ n₃ : ℕ) (η : FVec) (y : ℕ) : FVec :=
  (List.range (n₁ * (n₂ * n₃))).map fun r =>
    if r % (n₂ * n₃) / n₃ = y then η.getD (r % (n₂ * n₃) % n₃ + n₃ * (r / (n₂ * n₃))) [] else []

/-- `κ_{3,η}(e_z)`. -/
def col3 (n₁ n₂ n₃ : ℕ) (η : FVec) (z : ℕ) : FVec :=
  (List.range (n₁ * (n₂ * n₃))).map fun r =>
    if r % (n₂ * n₃) % n₃ = z then η.getD (r % (n₂ * n₃) / n₃ + n₂ * (r / (n₂ * n₃))) [] else []

/-- **The columns of the matrix of `𝒥_T`**: the insertions `κ_{i,η}(e_x)` for `η` in the given
bases of `B₁, B₂, B₃` and `e_x` the standard basis of `T_i`. -/
def jCols (n₁ n₂ n₃ : ℕ) (B₁ B₂ B₃ : List FVec) : List FVec :=
  (B₁.flatMap fun η => (List.range n₁).map (col1 n₁ n₂ n₃ η)) ++
    ((B₂.flatMap fun η => (List.range n₂).map (col2 n₁ n₂ n₃ η)) ++
      (B₃.flatMap fun η => (List.range n₃).map (col3 n₁ n₂ n₃ η)))

/-- The `N × |cs|` matrix with columns `cs`. -/
def colMat (N : ℕ) (cs : List FVec) : FMat :=
  (List.range N).map fun r => cs.map fun c => c.getD r []

section Kap

variable (F : FieldPres)

/-- `κ_{1,η} ∘ f`, an `N × w` matrix, for `f` a flattened `n₁ × w` matrix. -/
def kap1 (n₁ n₂ n₃ w : ℕ) (η f : FVec) : FMat :=
  (List.range (n₁ * (n₂ * n₃))).map fun r => (List.range w).map fun u =>
    mulE F (f.getD (u + w * (r / (n₂ * n₃))) []) (η.getD (r % (n₂ * n₃)) [])

/-- `κ_{2,η} ∘ f`, for `f` a flattened `n₂ × w` matrix. -/
def kap2 (n₁ n₂ n₃ w : ℕ) (η f : FVec) : FMat :=
  (List.range (n₁ * (n₂ * n₃))).map fun r => (List.range w).map fun u =>
    mulE F (η.getD (r % (n₂ * n₃) % n₃ + n₃ * (r / (n₂ * n₃))) [])
      (f.getD (u + w * (r % (n₂ * n₃) / n₃)) [])

/-- `κ_{3,η} ∘ f`, for `f` a flattened `n₃ × w` matrix. -/
def kap3 (n₁ n₂ n₃ w : ℕ) (η f : FVec) : FMat :=
  (List.range (n₁ * (n₂ * n₃))).map fun r => (List.range w).map fun u =>
    mulE F (η.getD (r % (n₂ * n₃) / n₃ + n₂ * (r / (n₂ * n₃))) [])
      (f.getD (u + w * (r % (n₂ * n₃) % n₃)) [])

/-- **The maps `κ_{i,η} ∘ f`** for `η` in the bases of `B_i` and `f` in the bases of
`Hom_D(U, T_i)`. -/
def kapAll (n₁ n₂ n₃ w : ℕ) (B₁ B₂ B₃ H₁ H₂ H₃ : List FVec) : List FMat :=
  (B₁.flatMap fun η => H₁.map (kap1 F n₁ n₂ n₃ w η)) ++
    ((B₂.flatMap fun η => H₂.map (kap2 F n₁ n₂ n₃ w η)) ++
      (B₃.flatMap fun η => H₃.map (kap3 F n₁ n₂ n₃ w η)))

end Kap

/-! ### Decoding -/

section Decode

variable {F : FieldPres} [Fact F.p.Prime] [Fact (Irreducible F.toPoly)]

theorem dec_negE (hF : F.Valid) (e : FElt) : F.dec (negE F e) = -F.dec e := by
  have h1 : 1 ≤ F.p := hF.prime.one_le
  rw [negE, dec_scaleE, Nat.cast_sub h1, natCast_p, Nat.cast_one]
  ring

theorem dec_subE (hF : F.Valid) (a b : FElt) : F.dec (subE F a b) = F.dec a - F.dec b := by
  rw [subE, dec_addE, dec_negE hF, sub_eq_add_neg]

theorem dec_ite (P : Prop) [Decidable P] (e : FElt) :
    F.dec (if P then e else []) = if P then F.dec e else 0 := by
  split_ifs <;> simp

theorem decMat_kronQ (hF : F.Valid) (a b : ℕ) (A B : FMat) :
    decMat F.dec (a * b) (a * b) (kronQ F a b A B) =
      kronMat (decMat F.dec a a A) (decMat F.dec b b B) := by
  ext s s'
  rw [decMat, kronQ, getD_getD_map_range _ _ _ _ s.2 s'.2, dec_mulE hF]
  rfl

/-- A stacked system vanishes iff every row does. -/
theorem decMat_mulVec_eq_zero_iff {m : ℕ} (R : FMat) (x : Fin m → F.K) :
    decMat F.dec R.length m R *ᵥ x = 0 ↔ ∀ row ∈ R, ∑ j : Fin m, F.dec (row.getD j []) * x j = 0 := by
  rw [List.forall_mem_iff_getElem, funext_iff]
  refine ⟨fun h i hi => ?_, fun h i => ?_⟩
  · have := h ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, decMat, Pi.zero_apply, List.getD_eq_getElem _ _ hi] at this
    exact this
  · have := h i i.2
    simp only [Matrix.mulVec, dotProduct, decMat, Pi.zero_apply, List.getD_eq_getElem _ _ i.2]
    exact this

theorem mem_kernel_span_iff (hF : F.Valid) {m : ℕ} (R : FMat) (x : Fin m → F.K) :
    x ∈ spanVecs F.dec m (kernel F R.length m R) ↔
      ∀ row ∈ R, ∑ j : Fin m, F.dec (row.getD j []) * x j = 0 := by
  rw [kernel_span hF, LinearMap.mem_ker, Matrix.mulVecLin_apply, decMat_mulVec_eq_zero_iff]

theorem invRow_sum (hF : F.Valid) {c : ℕ} (C : FMat) (i : Fin c) (x : Fin c → F.K) :
    ∑ v : Fin c, F.dec (((List.range c).map fun k =>
        subE F (entry C i k) (if k = i then [1] else [])).getD v []) * x v =
      (decMat F.dec c c C *ᵥ x) i - x i := by
  rw [Finset.sum_congr rfl (fun v _ => by
      rw [getD_map_range _ _ _ v.2, dec_subE hF, dec_ite, sub_mul]), Finset.sum_sub_distrib]
  congr 1
  simp only [ite_mul, zero_mul, Fin.val_inj, dec_one, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- **The fixed space.** -/
theorem mem_spanVecs_invQ (hF : F.Valid) (c : ℕ) (Cs : List FMat) (x : Fin c → F.K) :
    x ∈ spanVecs F.dec c (invQ F c Cs) ↔ ∀ C ∈ Cs, decMat F.dec c c C *ᵥ x = x := by
  rw [invQ, mem_kernel_span_iff hF, invRows]
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · intro h C hC
    funext i
    have := h _ ⟨C, hC, i, i.2, rfl⟩
    rw [invRow_sum hF C i x, sub_eq_zero] at this
    exact this
  · rintro h _ ⟨C, hC, i, hi, rfl⟩
    rw [invRow_sum hF C ⟨i, hi⟩ x, h C hC, sub_self]

theorem fpf_val {a b : ℕ} (i : Fin a) (j : Fin b) :
    ((finProdFinEquiv (i, j) : Fin (a * b)) : ℕ) = j + b * i := by
  simp

theorem fpf_div {a b : ℕ} (i : Fin a) (j : Fin b) :
    ((finProdFinEquiv (i, j) : Fin (a * b)) : ℕ) / b = i := by
  rw [fpf_val]
  have hb : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0
  rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt j.2, zero_add]

theorem fpf_mod {a b : ℕ} (i : Fin a) (j : Fin b) :
    ((finProdFinEquiv (i, j) : Fin (a * b)) : ℕ) % b = j := by
  rw [fpf_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]

/-- **The intertwining matrices.** -/
theorem mem_spanVecs_homQ (hF : F.Valid) (c d : ℕ) (ACs : List (FMat × FMat))
    (x : Fin (c * d) → F.K) :
    x ∈ spanVecs F.dec (c * d) (homQ F c d ACs) ↔
      ∀ AC ∈ ACs, unflat x * decMat F.dec d d AC.1 = decMat F.dec c c AC.2 * unflat x := by
  rw [homQ, mem_kernel_span_iff hF, hRows]
  have key : ∀ (A C : FMat) (i : Fin c) (j : Fin d),
      ∑ v : Fin (c * d), F.dec ((hRow F c d A C i j).getD v []) * x v =
        (unflat x * decMat F.dec d d A - decMat F.dec c c C * unflat x) i j := by
    intro A C i j
    rw [sum_finProd, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [hRow, getD_map_range _ _ _ (finProdFinEquiv _).2, dec_subE hF, dec_ite, fpf_div,
      fpf_mod, sub_mul, Finset.sum_sub_distrib, unflat, Matrix.of_apply, Fin.val_inj]
    congr 1
    · rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact Finset.sum_congr rfl fun j' _ => by simp only [decMat, entry]; ring
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact Finset.sum_congr rfl fun i' _ => by simp only [decMat, entry]
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · intro h AC hAC
    ext i j
    rw [← sub_eq_zero, ← Matrix.sub_apply, ← key, h _ ⟨AC, hAC, i, i.2, j, j.2, rfl⟩]
  · rintro h _ ⟨AC, hAC, i, hi, j, hj, rfl⟩
    rw [key AC.1 AC.2 ⟨i, hi⟩ ⟨j, hj⟩, h AC hAC, sub_self, Matrix.zero_apply]

end Decode

end GroupIso.F2ClCoh
