import GroupIso.ThreeTensor.TTI2.Deep.T.T1

/-!
# Step T0: permuting the argument positions

The first part of Step T0 of Algorithm `tensor:algorithm` (`tensor:T0`): "Permute the
argument positions, their presentations, and the reference dimensions `a_i` together so that
`dim_{F_p} A_1 = min_i dim_{F_p} A_i`." Every permutation of three positions is a power of the
cyclic rotation, so it suffices to rotate once or twice.

The rotated comparison `rotC f` of an ordinary comparison `f` (`tensor:G7`)
lists the arguments `V₁, V₂, V₀` of `f` as its modules `0, 1, 2` (with the
same group and the same original spaces, which are the modules `3, 4, 5` when `f` lists six
modules), the tensors `T(v₀, v₁, v₂) ↦ T'(v₁, v₂, v₀)` in the Kronecker coordinates of
`V₁ ⊗ V₂ ⊗ V₀` (`rotV`), no translations, `N = Z` and `P = 0`, and the reference dimensions
rotated in the same way.

* `rotL`, `rotIdx`, `rotV`, `rotI`, `rotC`: the rotation of lists, of coordinates, of listed
  vectors, of instances and of calls.
* `decVec_rotV`, `mulVec_rotS`: the rotated vectors decode to the rotated tensors (`rotS`), and
  the actions correspond: `M' (rotS u) = rotS (M u)` for the matrices `M'` of the rotated
  modules (`shapeMat` on `rootShape`).
* `rotRep`, `repOK_rotRep`: a representation consistent with the listed matrices of `J` gives one
  of `rotI J`.
-/

namespace GroupIso.W13T

open Matrix
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf instM)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (Tri eG eG_val mulVec_root shapeDim_root)

/-! ### Lists -/

/-- The rotation of the first three entries of a list: `[l₁, l₂, l₀] ++ l.drop 3`. -/
def rotL {α : Type*} (e : α) (l : List α) : List α :=
  [l.getD 1 e, l.getD 2 e, l.getD 0 e] ++ l.drop 3

theorem length_rotL {α : Type*} (e : α) {l : List α} (h : 3 ≤ l.length) :
    (rotL e l).length = l.length := by
  simp [rotL]; omega

theorem getD_rotL_add {α : Type*} (e : α) (l : List α) (i : ℕ) :
    (rotL e l).getD (i + 3) e = l.getD (i + 3) e := by
  simp only [rotL, List.getD_eq_getElem?_getD]
  rw [show i + 3 = 3 + i by omega, List.getElem?_append_right (by simp)]
  simp [List.getElem?_drop]

/-! ### Coordinates -/

/-- The index in the Kronecker coordinates of `V₀ ⊗ V₁ ⊗ V₂` of the coordinate `t` of
`V₁ ⊗ V₂ ⊗ V₀`. -/
def rotIdx (d0 d1 d2 t : ℕ) : ℕ := t / d0 + d1 * d2 * (t % d0)

/-- **The rotated tensor**, listed in the Kronecker coordinates of `V₁ ⊗ V₂ ⊗ V₀`. -/
def rotV (d0 d1 d2 : ℕ) (x : FVec) : FVec :=
  (List.range (d0 * d1 * d2)).map fun t => x.getD (rotIdx d0 d1 d2 t) []

/-- **The rotated instance**: the arguments `V₁, V₂, V₀`, the same group, further modules and
budget, the rotated tensors, `P = 0`, `N = Z` (spanned by the unit vectors) and no
translations. -/
def rotI (J : QTMTInst) : QTMTInst where
  field := J.field
  m := J.m
  gens := J.gens
  dims := rotL 0 J.dims
  reps := J.reps.map (rotL [])
  shape := rootShape
  P := []
  N := GroupIso.W10DeepG2.unitRows (J.d 0 * J.d 1 * J.d 2)
  c := []
  x := rotV (J.d 0) (J.d 1) (J.d 2) J.x
  y := rotV (J.d 0) (J.d 1) (J.d 2) J.y
  budget := J.budget

/-- **The rotated call**, with the reference dimensions rotated as well. -/
def rotC (f : CallSt) : CallSt := (rotI f.1, (rotL 0 f.2.1, f.2.2))

section Basic

variable (J : QTMTInst)

@[simp] theorem rotI_field : (rotI J).field = J.field := rfl
@[simp] theorem rotI_m : (rotI J).m = J.m := rfl
@[simp] theorem rotI_gens : (rotI J).gens = J.gens := rfl
@[simp] theorem rotI_shape : (rotI J).shape = rootShape := rfl
@[simp] theorem rotI_P : (rotI J).P = [] := rfl
@[simp] theorem rotI_c : (rotI J).c = [] := rfl
@[simp] theorem rotI_budget : (rotI J).budget = J.budget := rfl
theorem rotI_H : (rotI J).H = J.H := rfl
theorem rotI_d0 : (rotI J).d 0 = J.d 1 := rfl
theorem rotI_d1 : (rotI J).d 1 = J.d 2 := rfl
theorem rotI_d2 : (rotI J).d 2 = J.d 0 := rfl

theorem rotI_d_add (i : ℕ) : (rotI J).d (i + 3) = J.d (i + 3) := getD_rotL_add 0 J.dims i

theorem rotI_dims_length (h : 3 ≤ J.dims.length) : (rotI J).dims.length = J.dims.length :=
  length_rotL 0 h

theorem rotI_D : (rotI J).D = J.d 0 * J.d 1 * J.d 2 := by
  show shapeDim (rotI J).d rootShape = _
  rw [shapeDim_root, rotI_d0, rotI_d1, rotI_d2]; ring

end Basic

/-! ### The rotated tensors -/

section Tensor

variable (J : QTMTInst)

/-- The coordinates of `V₀ ⊗ V₁ ⊗ V₂` of a coordinate `(a', b', c')` of `V₁ ⊗ V₂ ⊗ V₀`. -/
def rotT (t : Tri (rotI J).d) : Tri J.d := (t.2.2, t.1, t.2.1)

/-- The rotation of coordinates, as an equivalence. -/
def rotTE : Tri (rotI J).d ≃ Tri J.d where
  toFun := rotT J
  invFun t := (t.2.1, t.2.2, t.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The rotated tensor** `T'(v₁, v₂, v₀) = T(v₀, v₁, v₂)`, in coordinates. -/
noncomputable def rotS {K : Type*} (u : Fin (shapeDim J.d rootShape) → K) :
    Fin (shapeDim (rotI J).d rootShape) → K :=
  fun s => u (eG J.d (rotT J ((eG (rotI J).d).symm s)))

theorem rotS_eG {K : Type*} (u : Fin (shapeDim J.d rootShape) → K) (t : Tri (rotI J).d) :
    rotS J u (eG (rotI J).d t) = u (eG J.d (rotT J t)) := by
  simp only [rotS, Equiv.symm_apply_apply]

theorem rotS_injective {K : Type*} : Function.Injective (rotS (K := K) J) := by
  intro u v h
  funext s
  obtain ⟨t, rfl⟩ := (eG J.d).surjective s
  have := congrFun h (eG (rotI J).d ((rotTE J).symm t))
  rw [rotS_eG, rotS_eG] at this
  exact this

theorem rotS_zero {K : Type*} [Zero K] : rotS J (0 : Fin (shapeDim J.d rootShape) → K) = 0 := rfl

theorem rotIdx_eG (t : Tri (rotI J).d) :
    rotIdx (J.d 0) (J.d 1) (J.d 2) (eG (rotI J).d t) = eG J.d (rotT J t) := by
  rw [eG_val, eG_val]
  simp only [rotIdx, rotT]
  have hc : (t.2.2 : ℕ) < J.d 0 := t.2.2.2
  have e : (t.2.2 : ℕ) + (rotI J).d 2 * t.2.1 + (rotI J).d 1 * (rotI J).d 2 * t.1 =
      t.2.2 + J.d 0 * (t.2.1 + J.d 2 * t.1) := by
    show (t.2.2 : ℕ) + J.d 0 * t.2.1 + J.d 2 * J.d 0 * t.1 = _
    ring
  have hd0 : 0 < J.d 0 := lt_of_le_of_lt (Nat.zero_le _) hc
  rw [e, Nat.add_mul_div_left _ _ hd0, Nat.div_eq_of_lt hc, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hc]
  ring

theorem eG_lt (d : ℕ → ℕ) (t : Tri d) : (eG d t : ℕ) < d 0 * d 1 * d 2 := by
  calc (eG d t : ℕ) < shapeDim d rootShape := (eG d t).2
    _ = _ := shapeDim_root d

variable {p : ℕ}

/-- **The rotated listed vector decodes to the rotated tensor.** -/
theorem decVec_rotV (v : FVec) :
    decVec (decFp p) (shapeDim (rotI J).d rootShape) (rotV (J.d 0) (J.d 1) (J.d 2) v) =
      rotS J (decVec (decFp p) (shapeDim J.d rootShape) v) := by
  funext s
  obtain ⟨t, rfl⟩ := (eG (rotI J).d).surjective s
  rw [rotS_eG]
  simp only [decVec, rotV]
  have hlt : (eG (rotI J).d t : ℕ) < J.d 0 * J.d 1 * J.d 2 := by
    have := eG_lt (rotI J).d t
    rw [rotI_d0, rotI_d1, rotI_d2] at this
    calc _ < J.d 1 * J.d 2 * J.d 0 := this
      _ = _ := by ring
  rw [GroupIso.GroupIsoSec.ModAlg.getD_map_range _ _ _ hlt, rotIdx_eG]

/-- **The actions correspond**: if the matrices `M'` of the rotated modules are those of the
modules `1, 2, 0`, then `M' (rotS u) = rotS (M u)`. -/
theorem mulVec_rotS {K : Type*} [CommRing K] (M : (i : ℕ) → Matrix (Fin (J.d i)) (Fin (J.d i)) K)
    (M' : (i : ℕ) → Matrix (Fin ((rotI J).d i)) (Fin ((rotI J).d i)) K)
    (h0 : M' 0 = M 1) (h1 : M' 1 = M 2) (h2 : M' 2 = M 0) (u : Fin (shapeDim J.d rootShape) → K) :
    shapeMat p (rotI J).d M' rootShape *ᵥ rotS J u = rotS J (shapeMat p J.d M rootShape *ᵥ u) := by
  funext s
  obtain ⟨t, rfl⟩ := (eG (rotI J).d).surjective s
  rw [mulVec_root, rotS_eG, mulVec_root]
  rw [← (rotTE J).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [rotS_eG, h0, h1, h2]
  change _ = M 0 t.2.2 c.2.2 * (M 1 t.1 c.1 * M 2 t.2.1 c.2.1) * u (eG J.d (c.2.2, c.1, c.2.1))
  simp only [rotT]
  ring

end Tensor

/-! ### Representations -/

section Rep

variable (J : QTMTInst) {K : Type*} [CommRing K]

/-- The identification of the matrices of a further module `i + 3` of `J` and of `rotI J`. -/
def castM (i : ℕ) : Matrix (Fin (J.d (i + 3))) (Fin (J.d (i + 3))) K ≃+*
    Matrix (Fin ((rotI J).d (i + 3))) (Fin ((rotI J).d (i + 3))) K :=
  Matrix.reindexRingEquiv K (finCongr (rotI_d_add J i).symm)

/-- **The representation of the rotated instance**: the representations of the modules `1, 2, 0`
of `J` on the modules `0, 1, 2`, and those of the further modules. -/
def rotRep (ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) K) :
    (i : ℕ) → (rotI J).H →* Matrix (Fin ((rotI J).d i)) (Fin ((rotI J).d i)) K
  | 0 => ρ 1
  | 1 => ρ 2
  | 2 => ρ 0
  | i + 3 => (castM J i).toMonoidHom.comp (ρ (i + 3))

theorem rotRep_zero (ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) K) :
    rotRep J ρ 0 = ρ 1 := rfl
theorem rotRep_one (ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) K) :
    rotRep J ρ 1 = ρ 2 := rfl
theorem rotRep_two (ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) K) :
    rotRep J ρ 2 = ρ 0 := rfl

theorem homOnGens_comp {m : ℕ} {M N : Type*} [Monoid M] [Monoid N] {gens : List (List ℕ)}
    {vals : List M} {ρ : genGroup m gens →* M} (h : HomOnGens gens vals ρ) (φ : M →* N) :
    HomOnGens gens (vals.map φ) (φ.comp ρ) := by
  intro j hj σ hσ
  rw [MonoidHom.comp_apply, h j hj σ hσ]
  by_cases hjl : j < vals.length
  · rw [List.getD_eq_getElem _ _ hjl, List.getD_eq_getElem _ _ (by simpa using hjl),
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hjl),
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hjl), map_one]

theorem decMat_cast (dec : FElt → K) {n n' : ℕ} (e : n = n') (A : FMat) :
    Matrix.reindexRingEquiv K (finCongr e) (decMat dec n n A) = decMat dec n' n' A := by
  subst e
  ext i j
  rfl

/-- **The rotated representation is consistent with the listed matrices** of the rotated
instance. -/
theorem repOK_rotRep (dec : FElt → K) (h3 : 3 ≤ J.dims.length)
    {ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) K} (hρ : J.RepOK dec ρ) :
    (rotI J).RepOK dec (rotRep J ρ) := by
  intro i hi
  rw [rotI_dims_length J h3] at hi
  show HomOnGens J.gens ((J.reps.map (rotL [])).map fun r =>
    decMat dec ((rotI J).d i) ((rotI J).d i) (r.getD i [])) (rotRep J ρ i)
  rw [List.map_map]
  match i, hi with
  | 0, _ => exact hρ 1 (by omega)
  | 1, _ => exact hρ 2 (by omega)
  | 2, _ => exact hρ 0 (by omega)
  | i + 3, hi =>
    have h := homOnGens_comp (hρ (i + 3) hi) (castM (K := K) J i).toMonoidHom
    rw [List.map_map] at h
    have e : ((fun r => decMat dec ((rotI J).d (i + 3)) ((rotI J).d (i + 3)) (r.getD (i + 3) [])) ∘
        rotL []) = ((castM (K := K) J i).toMonoidHom ∘
          fun r => decMat dec (J.d (i + 3)) (J.d (i + 3)) (r.getD (i + 3) [])) := by
      funext r
      simp only [Function.comp_apply]
      rw [getD_rotL_add, castM]
      exact (decMat_cast dec _ _).symm
    rw [e]
    exact h

end Rep

end GroupIso.W13T
