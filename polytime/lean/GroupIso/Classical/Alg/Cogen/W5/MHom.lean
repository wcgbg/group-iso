import GroupIso.Classical.Alg.Cogen.W5.Univ
import GroupIso.Classical.Alg.Cogen.Odd

/-!
# The input module as a `HomSum`

A helper for `W3Cogen.oddModel_of_fieldData` (`family:representation-reduction`), namespace
`GroupIso.Classical.W5Cogen`: "The semisimple types are already summands of the input matrix
spaces" (`family:representation-reduction`). For a valid instance of `family:representation-reduction` and a
classical witness `(Fs, Φ)`, the input module `M` (degree at most two, over `F_p`) is a `HomSum` of
the factors (`mHomSum`): its component `V_a ⊗ V_b` of the shape (natural or dual modules, Frobenius
twists being trivial over `F_p`) is `Hom_{F_p}(X, Y)` with `Y = V_a` and `X = V_b^*`, each a basic
module over `F_p` (restriction of scalars along `F_p → K_i`, through the identification `ψ_i` of
the witness, `isBasicRep_natGL`); components of degree one and zero take trivial `X` or `Y`.
`mEquiv` is the coordinate isomorphism `F_p^{dim M} ≅ B` (blocks of the components, Kronecker
coordinates inside a block), and it is equivariant (`mEquiv_repM`).
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical

/-! ### Block coordinates of a tensor module -/

section Blocks

variable {P : ℕ} {d : ℕ → ℕ}

/-- The first coordinate of the component `j` of a tensor module. -/
def compOff (d : ℕ → ℕ) (Z : TensorShape) (j : ℕ) : ℕ := ((Z.take j).map (compDim d)).sum

theorem compOff_zero (Z : TensorShape) : compOff d Z 0 = 0 := by simp [compOff]

theorem compOff_cons_succ (c : Component) (Z : TensorShape) (j : ℕ) :
    compOff d (c :: Z) (j + 1) = compDim d c + compOff d Z j := by
  simp [compOff, List.take_succ_cons]

theorem shapeDim_cons (c : Component) (Z : TensorShape) :
    shapeDim d (c :: Z) = compDim d c + shapeDim d Z := by
  simp [shapeDim]

theorem compOff_add_lt : ∀ (Z : TensorShape) (j : ℕ) (hj : j < Z.length) (r : ℕ),
    r < compDim d Z[j] → compOff d Z j + r < shapeDim d Z
  | [], _, hj, _, _ => absurd hj (by simp)
  | c :: Z, 0, _, r, hr => by
    rw [compOff_zero, Nat.zero_add, shapeDim_cons]
    exact lt_of_lt_of_le (hr : r < compDim d c) (Nat.le_add_right _ _)
  | c :: Z, j + 1, hj, r, hr => by
    rw [compOff_cons_succ, shapeDim_cons, Nat.add_assoc]
    exact Nat.add_lt_add_left (compOff_add_lt Z j (by simpa using hj) r hr) _

theorem vget_castAdd {a b : ℕ} (v : Fin (a + b) → ZMod P) {k : ℕ} (hk : k < a) :
    vget (fun r : Fin a => v (Fin.castAdd b r)) k = vget v k := by
  simp only [vget, hk, dite_true, show k < a + b by omega]
  rfl

theorem vget_natAdd {a b : ℕ} (v : Fin (a + b) → ZMod P) (k : ℕ) :
    vget (fun r : Fin b => v (Fin.natAdd a r)) k = vget v (a + k) := by
  by_cases hk : k < b
  · simp only [vget, hk, dite_true, show a + k < a + b by omega]
    rfl
  · simp only [vget, hk, dite_false, show ¬ a + k < a + b by omega]

theorem blockSum_mulVec_castAdd {a b : ℕ} (A : Matrix (Fin a) (Fin a) (ZMod P))
    (B : Matrix (Fin b) (Fin b) (ZMod P)) (v : Fin (a + b) → ZMod P) (r : Fin a) :
    (blockSum A B *ᵥ v) (Fin.castAdd b r) = (A *ᵥ fun r' => v (Fin.castAdd b r')) r := by
  simp [blockSum, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.reindex_apply,
    Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

theorem blockSum_mulVec_natAdd {a b : ℕ} (A : Matrix (Fin a) (Fin a) (ZMod P))
    (B : Matrix (Fin b) (Fin b) (ZMod P)) (v : Fin (a + b) → ZMod P) (r : Fin b) :
    (blockSum A B *ᵥ v) (Fin.natAdd a r) = (B *ᵥ fun r' => v (Fin.natAdd a r')) r := by
  simp [blockSum, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.reindex_apply,
    Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

/-- **The action of a tensor module on the block of a component.** -/
theorem shapeMat_mulVec_blk (p : ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod P)) :
    ∀ (Z : TensorShape) (v : Fin (shapeDim d Z) → ZMod P) (j : ℕ) (hj : j < Z.length) (r : ℕ)
      (hr : r < compDim d Z[j]),
      vget (shapeMat p d M Z *ᵥ v) (compOff d Z j + r) =
        (compMat p d M Z[j] *ᵥ fun r' => vget v (compOff d Z j + r')) ⟨r, hr⟩
  | [], _, _, hj, _, _ => absurd hj (by simp)
  | c :: Z, v, 0, _, r, hr => by
    have hr0 : r < compDim d c := hr
    revert v
    change ∀ v : Fin (compDim d c + shapeDim d Z) → ZMod P,
      vget (blockSum (compMat p d M c) (shapeMat p d M Z) *ᵥ v) (compOff d (c :: Z) 0 + r) =
        (compMat p d M c *ᵥ fun r' => vget v (compOff d (c :: Z) 0 + r')) ⟨r, hr0⟩
    intro v
    simp only [compOff_zero, Nat.zero_add]
    have hlt : r < compDim d c + shapeDim d Z := lt_of_lt_of_le hr0 (Nat.le_add_right _ _)
    have e : (⟨r, hlt⟩ : Fin (compDim d c + shapeDim d Z)) =
        Fin.castAdd (shapeDim d Z) ⟨r, hr0⟩ := rfl
    simp only [vget, hlt, dite_true]
    rw [e, blockSum_mulVec_castAdd]
    congr 1
    funext r'
    have : (r' : ℕ) < compDim d c + shapeDim d Z := lt_of_lt_of_le r'.2 (Nat.le_add_right _ _)
    simp only [this, dite_true]
    rfl
  | c :: Z, v, j + 1, hj, r, hr => by
    have hj' : j < Z.length := by simpa using hj
    have hr' : r < compDim d Z[j] := hr
    have hlt := compOff_add_lt Z j hj' r hr'
    have IH := shapeMat_mulVec_blk p M Z
    revert v
    change ∀ v : Fin (compDim d c + shapeDim d Z) → ZMod P,
      vget (blockSum (compMat p d M c) (shapeMat p d M Z) *ᵥ v) (compOff d (c :: Z) (j + 1) + r) =
        (compMat p d M Z[j] *ᵥ fun r' => vget v (compOff d (c :: Z) (j + 1) + r')) ⟨r, hr'⟩
    intro v
    have hlt2 : compDim d c + (compOff d Z j + r) < compDim d c + shapeDim d Z := by omega
    have h1 : vget (blockSum (compMat p d M c) (shapeMat p d M Z) *ᵥ v)
        (compOff d (c :: Z) (j + 1) + r) =
        vget (shapeMat p d M Z *ᵥ fun r' => v (Fin.natAdd (compDim d c) r'))
          (compOff d Z j + r) := by
      rw [compOff_cons_succ, Nat.add_assoc]
      simp only [vget, hlt, hlt2, dite_true]
      have e : (⟨compDim d c + (compOff d Z j + r), hlt2⟩ : Fin (compDim d c + shapeDim d Z)) =
          Fin.natAdd (compDim d c) ⟨compOff d Z j + r, hlt⟩ := rfl
      rw [e, blockSum_mulVec_natAdd]
    rw [h1, IH _ j hj' r hr']
    congr 2
    funext r'
    rw [vget_natAdd, compOff_cons_succ, Nat.add_assoc]

/-- The entry of a Kronecker product applied to a vector. -/
theorem kron_mulVec_finProd {R : Type*} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R)
    (B : Matrix (Fin b) (Fin b) R) (w : Fin (a * b) → R) (x : Fin a) (y : Fin b) :
    (kron A B *ᵥ w) (finProdFinEquiv (x, y)) =
      ∑ x', ∑ y', A x x' * B y y' * w (finProdFinEquiv (x', y')) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [kron, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

theorem kron_apply_finProd' {R : Type*} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R)
    (B : Matrix (Fin b) (Fin b) R) (i i' : Fin a) (j j' : Fin b) :
    kron A B (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = A i i' * B j j' := by
  simp [kron, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

/-- A degree-one component in Kronecker coordinates. -/
theorem kron_one_mulVec {R : Type*} [CommRing R] {a : ℕ} (F : Matrix (Fin a) (Fin a) R)
    (w : Fin (a * 1) → R) (A : Matrix (Fin a) (Fin 1) R)
    (hw : ∀ x, w (finProdFinEquiv (x, 0)) = A x 0) (x : Fin a) :
    (kron F (1 : Matrix (Fin 1) (Fin 1) R) *ᵥ w) (finProdFinEquiv (x, 0)) = (F * A) x 0 := by
  rw [kron_mulVec_finProd]
  simp only [Fin.sum_univ_one, Matrix.one_apply_eq, mul_one, Matrix.mul_apply, hw]

/-- A degree-two component in Kronecker coordinates: `A ↦ F₁ A F₂ᵀ`. -/
theorem kron_kron_mulVec {R : Type*} [CommRing R] {a b : ℕ} (F₁ : Matrix (Fin a) (Fin a) R)
    (F₂ : Matrix (Fin b) (Fin b) R) (w : Fin (a * (b * 1)) → R) (A : Matrix (Fin a) (Fin b) R)
    (hw : ∀ x y, w (finProdFinEquiv (x, finProdFinEquiv (y, 0))) = A x y) (x : Fin a) (y : Fin b) :
    (kron F₁ (kron F₂ (1 : Matrix (Fin 1) (Fin 1) R)) *ᵥ w)
        (finProdFinEquiv (x, finProdFinEquiv (y, 0))) = (F₁ * A * F₂ᵀ) x y := by
  have inner : ∀ x', ∑ z' : Fin (b * 1), F₁ x x' * kron F₂ (1 : Matrix (Fin 1) (Fin 1) R)
      (finProdFinEquiv (y, 0)) z' * w (finProdFinEquiv (x', z')) =
      ∑ y', F₁ x x' * F₂ y y' * A x' y' := by
    intro x'
    rw [← Equiv.sum_comp (finProdFinEquiv (m := b) (n := 1)) (fun z' => F₁ x x' *
      kron F₂ (1 : Matrix (Fin 1) (Fin 1) R) (finProdFinEquiv (y, 0)) z' *
        w (finProdFinEquiv (x', z'))), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, kron_apply_finProd', Matrix.one_apply_eq, mul_one]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [show (0 : Fin 1) = 0 from rfl, hw]
  rw [kron_mulVec_finProd, Finset.sum_congr rfl fun x' _ => inner x']
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x' _ => by ring

end Blocks

/-! ### The components as `Hom` summands -/

variable (I : ReprRedInst) [Fact I.p.Prime]

omit [Fact I.p.Prime] in
theorem natGL_apply' {i : ℕ} (hi : i < I.t) (g : I.grp) : I.natGL i g = (g : I.Amb) ⟨i, hi⟩ := by
  unfold ReprRedInst.natGL
  simp only [hi, ↓reduceDIte]
  rfl

/-- The action of `D` on a tensor factor over `F_p` (the natural module or its dual; Frobenius twists
are trivial over `F_p`). -/
noncomputable def facRep (f : Factor) : I.grp →* GL (Fin (I.d f.idx)) (ZMod I.p) :=
  if f.dual then (dualHom _).comp (I.natGL f.idx) else I.natGL f.idx

/-- `a = dim Y` for a component. -/
def cA : Component → ℕ
  | [] => 1
  | f :: _ => I.d f.idx

/-- `b = dim X` for a component. -/
def cB : Component → ℕ
  | _ :: f :: _ => I.d f.idx
  | _ => 1

/-- `Y` for a component: the first factor, or trivial. -/
noncomputable def compY : (c : Component) → I.grp →* GL (Fin (cA I c)) (ZMod I.p)
  | [] => 1
  | f :: _ => facRep I f

/-- `X` for a component: the dual of the second factor, or trivial. -/
noncomputable def compX : (c : Component) → I.grp →* GL (Fin (cB I c)) (ZMod I.p)
  | [] => 1
  | [_] => 1
  | _ :: f :: _ => (dualHom _).comp (facRep I f)

omit [Fact I.p.Prime] in
theorem compDim_eq (c : Component) (hc : c.length ≤ 2) : compDim I.d c = cA I c * cB I c := by
  match c, hc with
  | [], _ => rfl
  | [f], _ => simp [compDim, cA, cB]
  | [f, f'], _ => simp [compDim, cA, cB]

/-- The factor matrices of `shapeMat` are the matrices of `facRep` (over `F_p`). -/
theorem factorMat_eq (g : I.grp) (f : Factor) :
    factorMat I.p I.d (fun i => ((I.natGL i g : GL _ _) : Matrix (Fin (I.d i)) (Fin (I.d i))
      (ZMod I.p))) f = ((facRep I f g : GL _ _) : Matrix _ _ (ZMod I.p)) := by
  have hmap : ((I.natGL f.idx g : GL _ _) : Matrix (Fin (I.d f.idx)) (Fin (I.d f.idx))
      (ZMod I.p)).map (· ^ (I.p ^ f.twist)) = (I.natGL f.idx g : GL _ _) := by
    ext a b
    simp [ZMod.pow_card_pow]
  unfold factorMat facRep
  simp only [hmap]
  split
  · simp only [MonoidHom.comp_apply, dualHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.coe_units_inv]
  · rfl

/-- **The action on a component, in Kronecker coordinates**: `A ↦ ρ_Y(g) A ρ_X(g)^{-1}`. -/
theorem compMat_mulVec (g : I.grp) (c : Component) (hc : c.length ≤ 2)
    (A : Matrix (Fin (cA I c)) (Fin (cB I c)) (ZMod I.p)) (w : Fin (compDim I.d c) → ZMod I.p)
    (hw : ∀ (x : Fin (cA I c)) (y : Fin (cB I c)), vget w (x * cB I c + y) = A x y)
    (x : Fin (cA I c)) (y : Fin (cB I c)) :
    vget (compMat I.p I.d (fun i => ((I.natGL i g : GL _ _) : Matrix (Fin (I.d i)) (Fin (I.d i))
      (ZMod I.p))) c *ᵥ w) (x * cB I c + y) =
      (((compY I c g : GL (Fin (cA I c)) (ZMod I.p)) : Matrix (Fin (cA I c)) (Fin (cA I c))
        (ZMod I.p)) * A * ((dualHom (cB I c) (compX I c g) : GL (Fin (cB I c)) (ZMod I.p)) :
          Matrix (Fin (cB I c)) (Fin (cB I c)) (ZMod I.p))ᵀ) x y := by
  match c, hc with
  | [], _ =>
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain rfl : x = 0 := by simp only [cA] at hx; omega
    obtain rfl : y = 0 := by simp only [cB] at hy; omega
    have h0 := hw ⟨0, hx⟩ ⟨0, hy⟩
    rw [show ((dualHom (cB I []) ((compX I []) g) : GL (Fin (cB I [])) (ZMod I.p)) :
        Matrix (Fin (cB I [])) (Fin (cB I [])) (ZMod I.p)) = 1 by simp [compX],
      show ((compY I [] g : GL (Fin (cA I [])) (ZMod I.p)) :
        Matrix (Fin (cA I [])) (Fin (cA I [])) (ZMod I.p)) = 1 by simp [compY]]
    rw [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, ← hw]
    show vget ((1 : Matrix (Fin (compDim I.d [])) (Fin (compDim I.d [])) (ZMod I.p)) *ᵥ w) _ = _
    rw [Matrix.one_mulVec]
  | [f], _ =>
    have h1 : (0 : ℕ) < cB I [f] := Nat.one_pos
    have hy : y = ⟨0, h1⟩ := Fin.ext (by have := y.2; simp [cB] at this; omega)
    subst hy
    have hlt : ∀ x' : Fin (cA I [f]), (x' : ℕ) * cB I [f] + 0 < compDim I.d [f] := by
      intro x'
      have := x'.2
      simp only [cA, cB] at this ⊢
      simpa [compDim] using this
    have hidx : ∀ x' : Fin (cA I [f]), (⟨(x' : ℕ) * cB I [f] + 0, hlt x'⟩ :
        Fin (compDim I.d [f])) = finProdFinEquiv (m := I.d f.idx) (n := 1) (x', 0) :=
      fun x' => Fin.ext (by simp [cB, finProdFinEquiv_apply_val])
    have hw' : ∀ x' : Fin (cA I [f]), (w : Fin (I.d f.idx * 1) → ZMod I.p)
        (finProdFinEquiv (m := I.d f.idx) (n := 1) (x', 0)) = A x' ⟨0, h1⟩ := fun x' => by
      have h := hw x' ⟨0, h1⟩
      simp only [vget, hlt x', dite_true] at h
      rw [hidx] at h
      exact h
    simp only [vget, hlt x, dite_true]
    rw [hidx]
    refine (kron_one_mulVec (a := I.d f.idx) _ (w : Fin (I.d f.idx * 1) → ZMod I.p) A hw'
      x).trans ?_
    rw [show ((dualHom (cB I [f]) ((compX I [f]) g) : GL (Fin (cB I [f])) (ZMod I.p)) :
        Matrix (Fin (cB I [f])) (Fin (cB I [f])) (ZMod I.p)) = 1 by simp [compX],
      Matrix.transpose_one, Matrix.mul_one]
    exact congrFun (congrFun (congrArg (fun F : Matrix (Fin (cA I [f])) (Fin (cA I [f])) (ZMod I.p) => F * A)
      (factorMat_eq I g f)) x) _
  | [f, f'], _ =>
    have hlt : ∀ (x' : Fin (cA I [f, f'])) (y' : Fin (cB I [f, f'])),
        (x' : ℕ) * cB I [f, f'] + y' < compDim I.d [f, f'] := by
      intro x' y'
      rw [compDim_eq I [f, f'] (by simp)]
      have := x'.2; have := y'.2
      calc (x' : ℕ) * cB I [f, f'] + y' < (x' + 1) * cB I [f, f'] := by rw [Nat.succ_mul]; omega
        _ ≤ cA I [f, f'] * cB I [f, f'] := Nat.mul_le_mul_right _ (by omega)
    have hidx : ∀ (x' : Fin (cA I [f, f'])) (y' : Fin (cB I [f, f'])),
        (⟨(x' : ℕ) * cB I [f, f'] + y', hlt x' y'⟩ : Fin (compDim I.d [f, f'])) =
        finProdFinEquiv (m := I.d f.idx) (n := I.d f'.idx * 1)
          (x', finProdFinEquiv (m := I.d f'.idx) (n := 1) (y', 0)) :=
      fun x' y' => Fin.ext (by simp [cB, finProdFinEquiv_apply_val]; ring)
    have hw' : ∀ (x' : Fin (cA I [f, f'])) (y' : Fin (cB I [f, f'])),
        (w : Fin (I.d f.idx * (I.d f'.idx * 1)) → ZMod I.p)
          (finProdFinEquiv (m := I.d f.idx) (n := I.d f'.idx * 1)
            (x', finProdFinEquiv (m := I.d f'.idx) (n := 1) (y', 0))) = A x' y' :=
      fun x' y' => by
        have h := hw x' y'
        simp only [vget, hlt x' y', dite_true] at h
        rw [hidx] at h
        exact h
    simp only [vget, hlt x y, dite_true]
    rw [hidx]
    refine (kron_kron_mulVec (a := I.d f.idx) (b := I.d f'.idx) _ _
      (w : Fin (I.d f.idx * (I.d f'.idx * 1)) → ZMod I.p) A hw' x y).trans ?_
    rw [factorMat_eq, factorMat_eq]
    simp only [compY, compX]
    rfl

end GroupIso.Classical.W5Cogen
