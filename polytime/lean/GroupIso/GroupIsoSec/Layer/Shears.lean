import GroupIso.GroupIsoSec.Layer.Coords
import GroupIso.GroupIsoSec.Layer.Pairs
import GroupIso.GroupIsoSec.Layer.ShearsAux
import GroupIso.Algo.FpLinAlg.Spec
import GroupIso.Algo.FpLinAlg.PolyTime

/-!
# The shears: generators of the kernel of `pairOfAut`

`group:main` (proof of `group:main`): "The kernel on `A, Q` consists of `(u, q) ↦ (u + z(q), q)`
for `z ∈ Z¹(Q, A)`. A basis of `Z¹(Q, A)` therefore supplies the remaining generators of
`Aut(G)`."

In `G` itself, with `A = E(G)`, the shear of `z` is `x ↦ ζ(x) x`, where `ζ : G → A` satisfies
`ζ(xy) = ζ(x) · x ζ(y) x⁻¹` and `ζ(A) = 1`, so that no section is needed. In the coordinates of
`Layer/Coords.lean` these conditions are a homogeneous linear system over `F_p` in the `a·|G|`
coordinates of `ζ`, whose kernel basis (`FpLA.kernel`) gives the generators.

## Main definitions

* `thetaEntry T x i j`: coordinate `i` of `x bⱼ x⁻¹`, the matrix of conjugation by `x` on `E(G)`.
* `shearMat T`: the linear system: for `x, y ∈ G`, `ζ(xy) - ζ(x) - θₓ ζ(y) = 0`; for `u ∈ E(G)`,
  `ζ(u) = 0`.
* `shearGens T`: the shears `x ↦ ζ(x) x` of a basis of its kernel, listed on `0, …, n - 1`.

* `zetaOf T v`: the map `ζ : G → F_p^a` of a vector `v`, `ζ(x)ᵢ = v_{x a + i}`.

## Main results

* `shearGens_polyTime`: polynomial time.
* `shearM_mulVec_eq_zero_iff`: the kernel of `shearMat` consists of the vectors of the maps
  `ζ ∈ zetaSub c` (`Layer/ShearsAux.lean`), in the coordinates `c` of `coords_spec`.
* `shearGens_spec`: the listed maps are automorphisms generating the kernel of `pairOfAut`.
-/

namespace GroupIso.Layer

open CayleyTable GroupIsoSec Turing.MultiTapeTM

section Defs

variable (T : CayleyTable)

/-- Coordinate `i` of `x bⱼ x⁻¹`: the entry `(i, j)` of conjugation by `x` on `E(G)`. -/
def thetaEntry (x i j : ℕ) : ℕ :=
  (coordL T (basisL T) (primeL T)
    (T.mulD (T.mulD x ((basisL T).getD j 0)) (invElt T x))).getD i 0

/-- The part `ζ(xy)ᵢ` of the coefficient of the equation `(x, y, i)` at column `col`. -/
def coefA (a x y i col : ℕ) : ℕ := if col == T.mulD x y * a + i then 1 else 0

/-- The part `-ζ(x)ᵢ`, modulo `p`. -/
def coefB (a x i col : ℕ) : ℕ := primeL T - (if col == x * a + i then 1 else 0)

/-- The part `-Σⱼ θₓ[i, j] ζ(y)ⱼ`, modulo `p`. -/
def coefC (a x y i col : ℕ) : ℕ :=
  primeL T - (if col / a == y then thetaEntry T x i (col % a) else 0)

/-- The coefficient at column `col = z a + j` of the equation `(x, y, i)`,
`ζ(xy)ᵢ - ζ(x)ᵢ - Σⱼ θₓ[i, j] ζ(y)ⱼ = 0`, modulo `p`. -/
def cocCoef (a x y i col : ℕ) : ℕ :=
  (coefA T a x y i col + coefB T a x i col + coefC T a x y i col) % primeL T

/-- The row of the equation `(x, y, i)`, `r = x n a + y a + i`. -/
def shearRow1 (r : ℕ) : FVec :=
  (List.range (T.length * (basisL T).length)).map fun col =>
    [cocCoef T (basisL T).length (r / (T.length * (basisL T).length))
      (r / (basisL T).length % T.length) (r % (basisL T).length) col]

/-- The column of `ζ(u)ᵢ`, `u` the element `r / a` of `E(G)`, `i = r % a`. -/
def shearCol2 (r : ℕ) : ℕ :=
  (eacharL T).getD (r / (basisL T).length) 0 * (basisL T).length + r % (basisL T).length

/-- The row of the equation `ζ(u)ᵢ = 0`, `u` the element `r / a` of `E(G)`, `i = r % a`. -/
def shearRow2 (r : ℕ) : FVec :=
  (List.range (T.length * (basisL T).length)).map fun col =>
    [if col == shearCol2 T r then 1 else 0]

/-- The linear system of the crossed homomorphisms `ζ : G → E(G)` vanishing on `E(G)`, in the
coordinates `ζ(x)ᵢ` at column `x a + i`: rows `(x, y, i)` at `x n a + y a + i`, then rows
`(u, i)` for the elements `u` of `E(G)`. -/
def shearMat : FMat :=
  (List.range (T.length * T.length * (basisL T).length)).map (shearRow1 T) ++
    (List.range ((eacharL T).length * (basisL T).length)).map (shearRow2 T)

/-- The number of rows of `shearMat`. -/
def shearRows : ℕ :=
  T.length * T.length * (basisL T).length + (eacharL T).length * (basisL T).length

/-- Entry `j` of a vector over `F_p`. -/
def vecEntry (k : FVec) (j : ℕ) : ℕ := (k.getD j []).headD 0

/-- The coordinates `ζ(x)` in a solution vector `k`. -/
def shearCoords (k : FVec) (x : ℕ) : List ℕ :=
  (List.range (basisL T).length).map fun i => vecEntry k (x * (basisL T).length + i)

/-- The shear `x ↦ ζ(x) x` of a solution vector `k`. -/
def shearPerm (k : FVec) : List ℕ :=
  (List.range T.length).map fun x => T.mulD (vecElt T (basisL T) (shearCoords T k x)) x

/-- The shears of a basis of the solutions. -/
def shearGens : List (List ℕ) :=
  (FpLA.kernel (primeL T) (shearRows T) (T.length * (basisL T).length) (shearMat T)).map
    (shearPerm T)

end Defs

/-! ### Polynomial time -/

section PolyTime

theorem primeL_polyTime : ComputableInPolyTime primeL encTable encUnary := by
  have := lastDerL_polyTime
  unfold primeL; polytime

@[fun_prop] theorem primeL_polyTime' {γ : Type} {enc : γ ↪ List Bool} {T : γ → CayleyTable}
    (hT : ComputableInPolyTime T enc encTable) :
    ComputableInPolyTime (fun x => primeL (T x)) enc encUnary := primeL_polyTime.comp hT

@[fun_prop] theorem coordL_polyTime' {γ : Type} {enc : γ ↪ List Bool} {T : γ → CayleyTable}
    {B : γ → List ℕ} {p u : γ → ℕ} (hT : ComputableInPolyTime T enc encTable)
    (hB : ComputableInPolyTime B enc encL) (hp : ComputableInPolyTime p enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x => coordL (T x) (B x) (p x) (u x)) enc encL :=
  coordL_polyTime.comp (g := fun x => (T x, B x, p x, u x)) (hT.prod (hB.prod (hp.prod hu)))

theorem thetaEntry_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × ℕ × ℕ × ℕ => thetaEntry x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encTable (encPair encUnary (encPair encUnary encUnary))) encUnary := by
  have := basisL_polyTime
  have := primeL_polyTime
  have hc := @coordL_polyTime'
  unfold thetaEntry; polytime

theorem cocCoef_polyTime : ComputableInPolyTime
    (fun q : (CayleyTable × ℕ × ℕ × ℕ × ℕ) × ℕ =>
      cocCoef q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2)
    (encPair (encPair encTable (encPair encUnary (encPair encUnary (encPair encUnary
      encUnary)))) encUnary) encUnary := by
  have := primeL_polyTime
  · have h2 : ComputableInPolyTime
        (fun q : (CayleyTable × ℕ × ℕ × ℕ × ℕ) × ℕ =>
          thetaEntry q.1.1 q.1.2.2.1 q.1.2.2.2.2 (q.2 % q.1.2.1))
        (encPair (encPair encTable (encPair encUnary (encPair encUnary (encPair encUnary
          encUnary)))) encUnary) encUnary :=
      thetaEntry_polyTime.comp (g := fun q : (CayleyTable × ℕ × ℕ × ℕ × ℕ) × ℕ =>
        (q.1.1, q.1.2.2.1, q.1.2.2.2.2, q.2 % q.1.2.1)) (by polytime)
    have h3 : ComputableInPolyTime (fun q : (CayleyTable × ℕ × ℕ × ℕ × ℕ) × ℕ =>
        coefC q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2)
        (encPair (encPair encTable (encPair encUnary (encPair encUnary (encPair encUnary
          encUnary)))) encUnary) encUnary := by unfold coefC; polytime
    have h1 : ComputableInPolyTime (fun q : (CayleyTable × ℕ × ℕ × ℕ × ℕ) × ℕ =>
        coefA q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2)
        (encPair (encPair encTable (encPair encUnary (encPair encUnary (encPair encUnary
          encUnary)))) encUnary) encUnary := by unfold coefA; polytime
    have h4 : ComputableInPolyTime (fun q : (CayleyTable × ℕ × ℕ × ℕ × ℕ) × ℕ =>
        coefB q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.2 q.2)
        (encPair (encPair encTable (encPair encUnary (encPair encUnary (encPair encUnary
          encUnary)))) encUnary) encUnary := by unfold coefB; polytime
    unfold cocCoef; polytime

@[fun_prop] theorem cocCoef_polyTime' {γ : Type} {enc : γ ↪ List Bool} {T : γ → CayleyTable}
    {a x y i col : γ → ℕ} (hT : ComputableInPolyTime T enc encTable)
    (ha : ComputableInPolyTime a enc encUnary) (hx : ComputableInPolyTime x enc encUnary)
    (hy : ComputableInPolyTime y enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hcol : ComputableInPolyTime col enc encUnary) :
    ComputableInPolyTime (fun z => cocCoef (T z) (a z) (x z) (y z) (i z) (col z)) enc encUnary :=
  cocCoef_polyTime.comp (g := fun z => ((T z, a z, x z, y z, i z), col z))
    ((hT.prod (ha.prod (hx.prod (hy.prod hi)))).prod hcol)

theorem shearRow1_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × ℕ => shearRow1 x.1 x.2) (encPair encTable encUnary) encFVec := by
  have := basisL_polyTime
  unfold shearRow1; polytime

theorem shearCol2_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × ℕ => shearCol2 x.1 x.2) (encPair encTable encUnary) encUnary := by
  have := basisL_polyTime
  have := eacharL_polyTime
  unfold shearCol2
  have h : ComputableInPolyTime (fun x : CayleyTable × ℕ =>
      (eacharL x.1).getD (x.2 / (basisL x.1).length) 0) (encPair encTable encUnary) encUnary :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0
  polytime

theorem shearRow2_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × ℕ => shearRow2 x.1 x.2) (encPair encTable encUnary) encFVec := by
  have := basisL_polyTime
  have := shearCol2_polyTime
  unfold shearRow2; polytime

theorem shearMat_polyTime : ComputableInPolyTime shearMat encTable encFMat := by
  have := basisL_polyTime
  have := eacharL_polyTime
  have h1 := shearRow1_polyTime
  have h2 := shearRow2_polyTime
  unfold shearMat; polytime

theorem vecEntry_polyTime : ComputableInPolyTime (fun x : FVec × ℕ => vecEntry x.1 x.2)
    (encPair encFVec encUnary) encUnary := by
  unfold vecEntry
  fun_prop

theorem shearCoords_polyTime : ComputableInPolyTime
    (fun x : (CayleyTable × FVec) × ℕ => shearCoords x.1.1 x.1.2 x.2)
    (encPair (encPair encTable encFVec) encUnary) encL := by
  have := basisL_polyTime
  have h : ComputableInPolyTime (fun q : ((CayleyTable × FVec) × ℕ) × ℕ =>
      vecEntry q.1.1.2 (q.1.2 * (basisL q.1.1.1).length + q.2))
      (encPair (encPair (encPair encTable encFVec) encUnary) encUnary) encUnary :=
    vecEntry_polyTime.comp (g := fun q : ((CayleyTable × FVec) × ℕ) × ℕ =>
      (q.1.1.2, q.1.2 * (basisL q.1.1.1).length + q.2)) (by polytime)
  unfold shearCoords; polytime

theorem shearPerm_polyTime : ComputableInPolyTime
    (fun x : CayleyTable × FVec => shearPerm x.1 x.2) (encPair encTable encFVec) encL := by
  have := basisL_polyTime
  have := shearCoords_polyTime
  unfold shearPerm; polytime

theorem shearGens_polyTime : ComputableInPolyTime shearGens encTable (encList encL) := by
  have := basisL_polyTime
  have := eacharL_polyTime
  have := primeL_polyTime
  have := shearMat_polyTime
  have hk : ComputableInPolyTime (fun T : CayleyTable => FpLA.kernel (primeL T) (shearRows T)
      (T.length * (basisL T).length) (shearMat T)) encTable (encList encFVec) :=
    FpLA.kernel_polyTime.comp (g := fun T : CayleyTable =>
      (primeL T, shearRows T, T.length * (basisL T).length, shearMat T))
      (by unfold shearRows; polytime)
  have hp := shearPerm_polyTime
  unfold shearGens; polytime

end PolyTime

/-! ### Correctness -/

section ShearCorrect

open Matrix

/-! ### Index arithmetic -/

/-- Division with remainder, from the decomposition. -/
theorem shear_div_mod {a q r n : ℕ} (hr : r < a) (h : r + a * q = n) : n / a = q ∧ n % a = r :=
  (Nat.div_mod_unique (by omega)).2 ⟨h, hr⟩

/-- The index `x a + l` determines `x` and `l < a`. -/
theorem shear_idx_iff {a x z l i : ℕ} (hl : l < a) (hi : i < a) :
    l + a * x = z * a + i ↔ x = z ∧ l = i := by
  constructor
  · intro h
    have h1 := shear_div_mod hl h
    have h2 := shear_div_mod hi (show i + a * z = z * a + i by ring)
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  · rintro ⟨rfl, rfl⟩; ring

/-- Subtraction from `p` is negation in `F_p`. -/
theorem shear_natCast_sub {p t : ℕ} (h : t ≤ p) : ((p - t : ℕ) : ZMod p) = -(t : ZMod p) := by
  rw [Nat.cast_sub h, ZMod.natCast_self, zero_sub]

/-! ### The coordinates of the basis -/

section Basis

variable {T : CayleyTable}

/-- The elements of the greedy basis lie in `E(G)`. -/
theorem shear_basisL_mem {z : ℕ} (hz : z ∈ basisL T) : z ∈ eacharL T := by
  have key : ∀ (l L : List ℕ), (∀ z ∈ L, z ∈ eacharL T) →
      (∀ z ∈ l, z ∈ eacharL T) → ∀ z ∈ l.foldl (basisStep T) L, z ∈ eacharL T := by
    intro l
    induction l with
    | nil => intro L hL _; exact hL
    | cons x l ih =>
      intro L hL hl
      refine ih _ (fun z hz => ?_) (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      unfold basisStep at hz
      split at hz
      · exact hL z hz
      · rcases List.mem_append.1 hz with hz | hz
        · exact hL z hz
        · rw [List.mem_singleton] at hz; subst hz; exact hl _ List.mem_cons_self
  exact key _ [] (by simp) (fun z hz => hz) z hz

variable [Group (TableGroup T)] (hmul : ∀ x y : TableGroup T, (x * y).1 = T.mulD x.1 y.1)
include hmul

/-- `vecElt` of the unit vector `e_j` is the basis element `b_j`. -/
theorem shear_vecElt_single {p : ℕ} [Fact p.Prime] (j : Fin (basisL T).length) :
    vecElt T (basisL T) (List.ofFn fun i =>
      ((Pi.single j (1 : ZMod p) : Fin (basisL T).length → ZMod p) i).val) =
      (basisL T).getD j 0 := by
  let B := basisL T
  let v := List.ofFn fun i =>
    ((Pi.single j (1 : ZMod p) : Fin (basisL T).length → ZMod p) i).val
  have hvi : ∀ i < B.length, v.getD i 0 = if i = (j : ℕ) then 1 else 0 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simp [v, B] at hi ⊢; exact hi)]
    simp only [v, List.getElem_ofFn]
    by_cases h : i = (j : ℕ)
    · simp [h, ZMod.val_one]
    · have : (⟨i, hi⟩ : Fin (basisL T).length) ≠ j := fun e => h (congrArg Fin.val e)
      simp [this, h]
  have hBlt : B.getD j 0 < T.length := by
    rw [List.getD_eq_getElem _ _ j.2]
    exact lt_of_mem_eacharL (shear_basisL_mem (List.getElem_mem j.2))
  have hid : idElt T < T.length := by rw [idElt_eq hmul]; exact (1 : TableGroup T).2
  have h1 : ∀ z < T.length, T.mulD z (idElt T) = z := fun z hz => by
    have e := mulD_eq hmul (elt T z hz) 1
    rw [mul_one, elt_val] at e
    rw [idElt_eq hmul]; exact e
  have h2 : ∀ z < T.length, T.mulD (idElt T) z = z := fun z hz => by
    have e := mulD_eq hmul 1 (elt T z hz)
    rw [one_mul, elt_val] at e
    rw [idElt_eq hmul]; exact e
  have key : ∀ k ≤ B.length, (List.range k).foldl
      (fun acc i => T.mulD acc (powL T (B.getD i 0) (v.getD i 0))) (idElt T) =
        if (j : ℕ) < k then B.getD j 0 else idElt T := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
        hvi k (by omega)]
      by_cases hjk : k = (j : ℕ)
      · rw [ite_eq_left hjk, ite_eq_right (by omega), ite_eq_left (by omega)]
        show T.mulD (idElt T) (T.mulD (idElt T) (B.getD k 0)) = _
        rw [hjk, h2 _ hBlt, h2 _ hBlt]
      · rw [ite_eq_right hjk]
        show T.mulD _ (idElt T) = _
        by_cases hj : (j : ℕ) < k
        · rw [ite_eq_left hj, ite_eq_left (by omega), h1 _ hBlt]
        · rw [ite_eq_right hj, ite_eq_right (by omega), h1 _ hid]
  rw [vecElt, key _ le_rfl, ite_eq_left j.2]

variable {c : eachar (TableGroup T) ≃* Multiplicative (Fin (basisL T).length → ZMod (primeL T))}
  (hvec : ∀ w : Fin (basisL T).length → ZMod (primeL T),
    vecElt T (basisL T) (List.ofFn fun i => (w i).val) =
      ((c.symm (Multiplicative.ofAdd w) : eachar (TableGroup T)) : TableGroup T).1)
  (hcrd : ∀ u : eachar (TableGroup T), coordL T (basisL T) (primeL T) (u : TableGroup T).1 =
    List.ofFn fun i => (Multiplicative.toAdd (c u) i).val)

include hvec in
/-- The basis element `b_j` has coordinates `e_j`. -/
theorem shear_basisL_getD [Fact (primeL T).Prime] (j : Fin (basisL T).length) :
    (basisL T).getD j 0 = ((c.symm (Multiplicative.ofAdd (Pi.single j 1)) :
      eachar (TableGroup T)) : TableGroup T).1 := by
  rw [← hvec, shear_vecElt_single hmul]

include hvec hcrd in
/-- `thetaEntry` is the matrix of conjugation on `E(G)` in the coordinates `c`. -/
theorem thetaEntry_eq [Fact (primeL T).Prime] (x : TableGroup T) (i j : Fin (basisL T).length) :
    thetaEntry T x.1 i j = (shearTheta c x (Pi.single j 1) i).val := by
  have e : T.mulD (T.mulD x.1 ((basisL T).getD j 0)) (invElt T x.1) =
      ((conjA x (c.symm (Multiplicative.ofAdd (Pi.single j 1))) : eachar (TableGroup T)) :
        TableGroup T).1 := by
    rw [shear_basisL_getD hmul hvec, invElt_eq hmul, ← hmul, ← hmul, conjA_apply]
  rw [thetaEntry, e, hcrd, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rfl

end Basis

/-! ### The linear system -/

section Rows

variable (T : CayleyTable)

/-- The map `ζ : G → F_p^a` of a solution vector: `ζ(x)_i` is coordinate `x a + i`. -/
def zetaOf {a p : ℕ} (v : Fin (T.length * a) → ZMod p) (x : TableGroup T) (i : Fin a) :
    ZMod p :=
  v (finProdFinEquiv ((x : Fin T.length), i))

/-- `zetaOf` as a linear map. -/
def zetaLin (a p : ℕ) :
    (Fin (T.length * a) → ZMod p) →ₗ[ZMod p] (TableGroup T → Fin a → ZMod p) where
  toFun := zetaOf T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The solution vector of a map `ζ : G → F_p^a`. -/
def vecOfZeta {a p : ℕ} (ζ : TableGroup T → Fin a → ZMod p) :
    Fin (T.length * a) → ZMod p :=
  fun j => ζ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

/-- `vecOfZeta` is inverse to `zetaOf`. -/
theorem zetaOf_vecOfZeta {a p : ℕ} (ζ : TableGroup T → Fin a → ZMod p) :
    zetaOf T (vecOfZeta T ζ) = ζ := by
  funext x i
  simp [zetaOf, vecOfZeta]

/-- The column of `(x, l)` is `l + a x`. -/
theorem shear_finProdFinEquiv_val {n a : ℕ} (x : Fin n) (l : Fin a) :
    (finProdFinEquiv (x, l) : ℕ) = l.1 + a * x.1 := by
  rw [finProdFinEquiv_apply_val]

/-- The product `M v` row by row, with the columns `x a + l` split. -/
theorem shear_mulVec_split {R a p : ℕ} (M : Matrix (Fin R) (Fin (T.length * a)) (ZMod p))
    (v : Fin (T.length * a) → ZMod p) (r : Fin R) :
    (M *ᵥ v) r = ∑ x : TableGroup T, ∑ l : Fin a,
      M r (finProdFinEquiv ((x : Fin T.length), l)) * zetaOf T v x l := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rfl

variable {T}

/-- The rows `(x, y, i)` of `shearMat`. -/
theorem shearMat_getD_lt {r : ℕ} (hr : r < T.length * T.length * (basisL T).length) :
    (shearMat T).getD r [] = shearRow1 T r := by
  rw [shearMat, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_left (by simpa using hr), List.getElem_map, List.getElem_range]

/-- The rows `(u, i)` of `shearMat`. -/
theorem shearMat_getD_ge {s : ℕ} (hs : s < (eacharL T).length * (basisL T).length) :
    (shearMat T).getD (T.length * T.length * (basisL T).length + s) [] = shearRow2 T s := by
  rw [shearMat, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_right (by simp), List.getElem_map]
  simp

/-- The entries of `shearRow1`. -/
theorem shearRow1_getD (r : ℕ) {j : ℕ} (hj : j < T.length * (basisL T).length) :
    (shearRow1 T r).getD j [] = [cocCoef T (basisL T).length (r / (T.length * (basisL T).length))
      (r / (basisL T).length % T.length) (r % (basisL T).length) j] := by
  rw [shearRow1, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getElem_range]

/-- The entries of `shearRow2`. -/
theorem shearRow2_getD (s : ℕ) {j : ℕ} (hj : j < T.length * (basisL T).length) :
    (shearRow2 T s).getD j [] = [if j == shearCol2 T s then 1 else 0] := by
  rw [shearRow2, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getElem_range]

/-- The coefficient of the equation `(x, y, i)` at column `j`, in `F_p`. -/
theorem cocCoef_cast [Fact (primeL T).Prime] (a x y i j : ℕ)
    (hθ : j / a = y → thetaEntry T x i (j % a) ≤ primeL T) :
    ((cocCoef T a x y i j : ℕ) : ZMod (primeL T)) =
      (if j = T.mulD x y * a + i then 1 else 0) - (if j = x * a + i then 1 else 0) -
        (if j / a = y then (thetaEntry T x i (j % a) : ZMod (primeL T)) else 0) := by
  have hp : 1 ≤ primeL T := (Fact.out : (primeL T).Prime).one_lt.le
  have hB : (if (j == x * a + i) = true then 1 else 0) ≤ primeL T := by split <;> omega
  have hC : (if (j / a == y) = true then thetaEntry T x i (j % a) else 0) ≤ primeL T := by
    split
    · next h => exact hθ (by simpa using h)
    · omega
  unfold cocCoef coefA coefB coefC
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, shear_natCast_sub hB, shear_natCast_sub hC]
  simp only [beq_iff_eq]
  push_cast
  ring

end Rows

/-- The index bound `q a + i < k a`. -/
theorem shear_lt_mul {q k i a : ℕ} (hq : q < k) (hi : i < a) : q * a + i < k * a :=
  calc q * a + i < q * a + a := by omega
    _ = (q + 1) * a := by ring
    _ ≤ k * a := Nat.mul_le_mul_right _ hq

/-- An additive endomorphism of `F_p^a` is given by its matrix. -/
theorem shear_addHom_apply_eq_sum {p a : ℕ} (φ : (Fin a → ZMod p) →+ (Fin a → ZMod p))
    (w : Fin a → ZMod p) (i : Fin a) : φ w i = ∑ l, φ (Pi.single l 1) i * w l := by
  have h := congrFun (LinearMap.toMatrix'_mulVec (φ.toZModLinearMap p) w) i
  rw [Matrix.mulVec, dotProduct] at h
  simp only [LinearMap.toMatrix'_apply] at h
  exact h.symm

/-- A double sum against an indicator of one point. -/
theorem shear_sum_sum_ite_and {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [CommRing R] (z : α) (i : β) (w : α → β → R) :
    ∑ x, ∑ l, (if x = z ∧ l = i then (1 : R) else 0) * w x l = w z i := by
  rw [Fintype.sum_eq_single z (fun x hx => by simp [hx]), Fintype.sum_eq_single i
    (fun l hl => by simp [hl])]
  simp

/-- A double sum against an indicator of one row. -/
theorem shear_sum_sum_ite_left {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [CommRing R] (z : α) (θ : β → R) (w : α → β → R) :
    ∑ x, ∑ l, (if x = z then θ l else 0) * w x l = ∑ l, θ l * w z l := by
  rw [Fintype.sum_eq_single z (fun x hx => by simp [hx])]
  simp

/-- The decoded matrix of `shearMat`. -/
def shearM (T : CayleyTable) :
    Matrix (Fin (shearRows T)) (Fin (T.length * (basisL T).length)) (ZMod (primeL T)) :=
  decMat (decFp (primeL T)) (shearRows T) (T.length * (basisL T).length) (shearMat T)

/-- Elements of a table group are equal when their labels are. -/
theorem shear_tableGroup_eq_iff {T : CayleyTable} (u w : TableGroup T) : u = w ↔ u.1 = w.1 :=
  ⟨fun h => h ▸ rfl, ext_val⟩

section Entries

variable {T : CayleyTable} [Group (TableGroup T)]
  (hmul : ∀ x y : TableGroup T, (x * y).1 = T.mulD x.1 y.1) [Fact (primeL T).Prime]
  {c : eachar (TableGroup T) ≃* Multiplicative (Fin (basisL T).length → ZMod (primeL T))}
  (hvec : ∀ w : Fin (basisL T).length → ZMod (primeL T),
    vecElt T (basisL T) (List.ofFn fun i => (w i).val) =
      ((c.symm (Multiplicative.ofAdd w) : eachar (TableGroup T)) : TableGroup T).1)
  (hcrd : ∀ u : eachar (TableGroup T), coordL T (basisL T) (primeL T) (u : TableGroup T).1 =
    List.ofFn fun i => (Multiplicative.toAdd (c u) i).val)

include hmul hvec hcrd in
/-- The entries of the rows `(x, y, i)`: `ζ(xy)ᵢ - ζ(x)ᵢ - Σⱼ θₓ[i, j] ζ(y)ⱼ`. -/
theorem shearM_entry1 (x y : TableGroup T) (i : Fin (basisL T).length) (r : Fin (shearRows T))
    (hr : r.1 = (x.1 * T.length + y.1) * (basisL T).length + i.1) (x' : TableGroup T)
    (l : Fin (basisL T).length) :
    shearM T r (finProdFinEquiv ((x' : Fin T.length), l)) =
      (if x' = x * y ∧ l = i then 1 else 0) - (if x' = x ∧ l = i then 1 else 0) -
        (if x' = y then shearTheta c x (Pi.single l 1) i else 0) := by
  have hx := x.2
  have hy := y.2
  have hi := i.2
  have hl := l.2
  have h1 := shear_lt_mul hx hy
  have hrlt : r.1 < T.length * T.length * (basisL T).length := hr ▸ shear_lt_mul h1 hi
  have hra := shear_div_mod hi (show i.1 + (basisL T).length * (x.1 * T.length + y.1) = r.1 by
    rw [hr]; ring)
  have hxn := shear_div_mod hy (show y.1 + T.length * x.1 = x.1 * T.length + y.1 by ring)
  have hrna : r.1 / (T.length * (basisL T).length) = x.1 := by
    rw [mul_comm T.length, ← Nat.div_div_eq_div_mul, hra.1, hxn.1]
  have hjv : ((finProdFinEquiv ((x' : Fin T.length), l)) : ℕ) = l.1 + (basisL T).length * x'.1 :=
    shear_finProdFinEquiv_val _ _
  have hj := shear_div_mod hl hjv.symm
  show decFp (primeL T) (((shearMat T).getD r.1 []).getD
    (finProdFinEquiv ((x' : Fin T.length), l)).1 []) = _
  rw [shearMat_getD_lt hrlt, shearRow1_getD _ (finProdFinEquiv _).2, hrna, hra.1, hxn.2, hra.2]
  unfold decFp
  simp only [List.headD_cons]
  rw [cocCoef_cast _ _ _ _ _ (fun _ => by rw [hj.2, thetaEntry_eq hmul hvec hcrd x i l]; exact
    (ZMod.val_lt _).le), hj.1, hj.2, hjv, ← hmul, thetaEntry_eq hmul hvec hcrd x i l,
    ZMod.natCast_zmod_val]
  simp only [shear_idx_iff hl hi, shear_tableGroup_eq_iff, Fin.ext_iff]

omit [Group (TableGroup T)] hmul in
/-- The entries of the rows `(u, i)`, `u ∈ E(G)`: `ζ(u)ᵢ`. -/
theorem shearM_entry2 {t : ℕ} (ht : t < (eacharL T).length) (i : Fin (basisL T).length)
    (r : Fin (shearRows T))
    (hr : r.1 = T.length * T.length * (basisL T).length + (t * (basisL T).length + i.1))
    (x' : TableGroup T) (l : Fin (basisL T).length) :
    shearM T r (finProdFinEquiv ((x' : Fin T.length), l)) =
      if x'.1 = (eacharL T)[t] ∧ l = i then 1 else 0 := by
  have hi := i.2
  have hl := l.2
  have hs : t * (basisL T).length + i.1 < (eacharL T).length * (basisL T).length :=
    shear_lt_mul ht hi
  have hti := shear_div_mod hi (show i.1 + (basisL T).length * t = t * (basisL T).length + i.1 by
    ring)
  have hjv : ((finProdFinEquiv ((x' : Fin T.length), l)) : ℕ) = l.1 + (basisL T).length * x'.1 :=
    shear_finProdFinEquiv_val _ _
  show decFp (primeL T) (((shearMat T).getD r.1 []).getD
    (finProdFinEquiv ((x' : Fin T.length), l)).1 []) = _
  rw [hr, shearMat_getD_ge hs, shearRow2_getD _ (finProdFinEquiv _).2, hjv]
  unfold decFp shearCol2
  simp only [List.headD_cons, hti.1, hti.2, List.getD_eq_getElem _ _ ht, beq_iff_eq]
  push_cast
  simp only [shear_idx_iff hl hi, Fin.ext_iff]

include hmul hvec hcrd in
/-- The value of the row `(x, y, i)`. -/
theorem shearM_row1 (v : Fin (T.length * (basisL T).length) → ZMod (primeL T))
    (x y : TableGroup T) (i : Fin (basisL T).length) (r : Fin (shearRows T))
    (hr : r.1 = (x.1 * T.length + y.1) * (basisL T).length + i.1) :
    (shearM T *ᵥ v) r =
      zetaOf T v (x * y) i - zetaOf T v x i - shearTheta c x (zetaOf T v y) i := by
  rw [shear_mulVec_split, Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun l _ => by
    rw [shearM_entry1 hmul hvec hcrd x y i r hr x' l]]
  simp only [sub_mul, Finset.sum_sub_distrib, shear_sum_sum_ite_and, shear_sum_sum_ite_left]
  rw [shear_addHom_apply_eq_sum (shearTheta c x)]

omit [Group (TableGroup T)] hmul in
/-- The value of the row `(u, i)`, `u ∈ E(G)`. -/
theorem shearM_row2 (v : Fin (T.length * (basisL T).length) → ZMod (primeL T)) {t : ℕ}
    (ht : t < (eacharL T).length) (i : Fin (basisL T).length) (r : Fin (shearRows T))
    (hr : r.1 = T.length * T.length * (basisL T).length + (t * (basisL T).length + i.1))
    (u : TableGroup T) (hu : u.1 = (eacharL T)[t]) :
    (shearM T *ᵥ v) r = zetaOf T v u i := by
  rw [shear_mulVec_split, Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun l _ => by
    rw [shearM_entry2 ht i r hr x' l]]
  rw [← hu]
  simp only [← shear_tableGroup_eq_iff]
  exact shear_sum_sum_ite_and u i _

include hmul hvec hcrd in
/-- **The kernel of `shearMat`** is the space of the maps `ζ : G → F_p^a` with
`ζ(xy) = ζ(x) + θₓ ζ(y)` and `ζ(E(G)) = 0`. -/
theorem shearM_mulVec_eq_zero_iff (v : Fin (T.length * (basisL T).length) → ZMod (primeL T)) :
    shearM T *ᵥ v = 0 ↔ zetaOf T v ∈ zetaSub c := by
  have hR : shearRows T = T.length * T.length * (basisL T).length +
      (eacharL T).length * (basisL T).length := rfl
  constructor
  · intro h
    refine ⟨fun x y => funext fun i => ?_, fun u hu => funext fun i => ?_⟩
    · have hlt := shear_lt_mul (shear_lt_mul x.2 y.2) i.2
      have e := shearM_row1 hmul hvec hcrd v x y i ⟨_, by rw [hR]; omega⟩ rfl
      rw [h, Pi.zero_apply] at e
      rw [Pi.add_apply]
      linear_combination -e
    · have hu' : u.1 ∈ eacharL T := by rw [eacharL_eq hmul]; exact val_mem_subList.2 hu
      obtain ⟨t, ht, hut⟩ := List.getElem_of_mem hu'
      have hlt := shear_lt_mul ht i.2
      have e := shearM_row2 v ht i ⟨_, by rw [hR]; omega⟩ rfl u hut.symm
      rw [h, Pi.zero_apply] at e
      exact e.symm
  · intro hζ
    funext r
    have hr := lt_of_lt_of_eq r.2 hR
    rw [Pi.zero_apply]
    by_cases h1 : r.1 < T.length * T.length * (basisL T).length
    · have ha : 0 < (basisL T).length := Nat.pos_of_ne_zero fun h => by simp [h] at h1
      have hq : r.1 / (basisL T).length < T.length * T.length :=
        (Nat.div_lt_iff_lt_mul ha).2 h1
      have hn : 0 < T.length := Nat.pos_of_ne_zero fun h => by simp [h] at hq
      let x : TableGroup T := ⟨r.1 / (basisL T).length / T.length,
        (Nat.div_lt_iff_lt_mul hn).2 hq⟩
      let y : TableGroup T := ⟨r.1 / (basisL T).length % T.length, Nat.mod_lt _ hn⟩
      let i : Fin (basisL T).length := ⟨r.1 % (basisL T).length, Nat.mod_lt _ ha⟩
      have hr' : r.1 = (x.1 * T.length + y.1) * (basisL T).length + i.1 := by
        have e1 := Nat.div_add_mod r.1 (basisL T).length
        have e2 := Nat.div_add_mod (r.1 / (basisL T).length) T.length
        show r.1 = (r.1 / (basisL T).length / T.length * T.length +
          r.1 / (basisL T).length % T.length) * (basisL T).length + r.1 % (basisL T).length
        nth_rewrite 1 [← e1]
        nth_rewrite 1 [← e2]
        ring
      rw [shearM_row1 hmul hvec hcrd v x y i r hr', hζ.1 x y, Pi.add_apply]
      ring
    · have ha : 0 < (basisL T).length := Nat.pos_of_ne_zero fun h => by simp [h] at hr
      set s := r.1 - T.length * T.length * (basisL T).length
      have hs : s < (eacharL T).length * (basisL T).length := by omega
      have ht : s / (basisL T).length < (eacharL T).length := (Nat.div_lt_iff_lt_mul ha).2 hs
      let i : Fin (basisL T).length := ⟨s % (basisL T).length, Nat.mod_lt _ ha⟩
      have hr' : r.1 = T.length * T.length * (basisL T).length +
          (s / (basisL T).length * (basisL T).length + i.1) := by
        have e1 := Nat.div_add_mod s (basisL T).length
        show r.1 = _ + (s / (basisL T).length * (basisL T).length + s % (basisL T).length)
        rw [mul_comm (s / (basisL T).length), e1]
        omega
      obtain ⟨hlt, hA⟩ := mem_subList.1
        (by rw [← eacharL_eq hmul]; exact List.getElem_mem ht :
          (eacharL T)[s / (basisL T).length] ∈
            subList (eachar (TableGroup T) : Set (TableGroup T)))
      rw [shearM_row2 v ht i r hr' (elt T _ hlt) rfl, hζ.2 _ hA]
      rfl

end Entries

/-- The entries of a well-formed vector over `F_p` are their own values. -/
theorem shear_val_decFp_getD {p n : ℕ} [NeZero p] {k : FVec} (hk : WellFormedVec p 1 n k)
    {j : ℕ} (hj : j < n) : (decFp p (k.getD j [])).val = (k.getD j []).headD 0 := by
  have hj' : j < k.length := hk.1 ▸ hj
  rw [List.getD_eq_getElem _ _ hj']
  obtain ⟨hlen, hlt⟩ := hk.2 _ (List.getElem_mem hj')
  obtain ⟨e, he⟩ := List.length_eq_one_iff.1 hlen
  rw [he]
  have : e < p := hlt e (by rw [he]; exact List.mem_singleton_self e)
  simp [decFp, ZMod.val_natCast, Nat.mod_eq_of_lt this]

/-- **The shears generate the kernel of `pairOfAut`** (`group:main`). For a group table `T`
with nontrivial radical, the lists `shearGens T` are automorphisms of `G`, and they generate the
automorphisms inducing the identity on `A = E(G)` and on `G / A`.

The proof: with the coordinates of `coords_spec`, a vector `k` in the kernel of `shearMat T`
(`FpLA.spanVecs_kernel_eq_ker`) is a map `ζ : G → A` with `ζ(xy) = ζ(x) · x ζ(y) x⁻¹` and
`ζ(A) = 1`, so `ζ` is constant on the cosets of `A`, and `x ↦ ζ(x) x` is an automorphism inducing
the identity on `A` and on `G / A`; `k ↦ (x ↦ ζ_k(x) x)` turns sums into products. Conversely an
automorphism `σ` in the kernel gives `ζ(x) = σ(x) x⁻¹` of this kind, whose coordinate vector is
an `F_p`-combination of the kernel basis, so `σ` is a product of the listed shears
(`shearM_mulVec_eq_zero_iff`, `ker_pairOfAut_le_closure_shears`). -/
theorem shearGens_spec (T : CayleyTable) (hT : IsGroupTable T) (hr : hasRad T = true) :
    letI := hT.group
    ∃ ks : List (TableAut hT),
      List.Forall₂ (fun (l : List ℕ) (σ : TableAut hT) =>
        Represents (n := T.length) (m := T.length) l σ) (shearGens T) ks ∧
      (pairOfAut (G := TableGroup T)).ker ≤ Subgroup.closure {σ | σ ∈ ks} := by
  classical
  let _ := hT.group
  have hmul : ∀ x y : TableGroup T, (x * y).1 = T.mulD x.1 y.1 := fun _ _ => rfl
  have hs : srad (TableGroup T) ≠ ⊥ := fun h => by
    rw [← hasRad_eq_false_iff hT] at h
    rw [h] at hr
    exact Bool.false_ne_true hr
  obtain ⟨hP, c, hvec, hcrd⟩ := coords_spec hmul hs
  have : Fact (primeL T).Prime := ⟨hP ▸ (eachar_elementary hs).1⟩
  set N := T.length * (basisL T).length
  set K := FpLA.kernel (primeL T) (shearRows T) N (shearMat T)
  have hspan : spanVecs (decFp (primeL T)) N K = LinearMap.ker (shearM T).mulVecLin :=
    FpLA.spanVecs_kernel_eq_ker _ _ _
  -- the kernel vectors are crossed homomorphisms
  have hkerZ : ∀ k ∈ K, zetaOf T (decVec (decFp (primeL T)) N k) ∈ zetaSub c := by
    intro k hk
    have hmem : decVec (decFp (primeL T)) N k ∈ LinearMap.ker (shearM T).mulVecLin := by
      rw [← hspan]
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    exact (shearM_mulVec_eq_zero_iff hmul hvec hcrd _).1 hmem
  let σk : FVec → TableAut hT := fun k =>
    if h : zetaOf T (decVec (decFp (primeL T)) N k) ∈ zetaSub c then
      shearHom c (Multiplicative.ofAdd ⟨_, h⟩) else 1
  have hσk : ∀ k (hk : k ∈ K), σk k = shearHom c (Multiplicative.ofAdd ⟨_, hkerZ k hk⟩) :=
    fun k hk => dite_eq_left (hkerZ k hk)
  refine ⟨K.map σk, ?_, ?_⟩
  · show List.Forall₂ _ (K.map (shearPerm T)) _
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro k hk
    have hwf := FpLA.kernel_wellFormed (p := primeL T) _ _ _ k hk
    refine ⟨by simp [shearPerm], fun x => ?_⟩
    suffices key : ∀ x : TableGroup T, (shearPerm T k).getD x.1 0 =
        (shearHom c (Multiplicative.ofAdd ⟨_, hkerZ k hk⟩) x).1 by
      rw [hσk k hk]; exact key x
    intro x
    have hcoords : shearCoords T k x.1 = List.ofFn fun i =>
        (zetaOf T (decVec (decFp (primeL T)) N k) x i).val := by
      apply List.ext_getElem (by simp [shearCoords])
      intro i h1 h2
      have hi : i < (basisL T).length := by simpa [shearCoords] using h1
      have hidx := shear_finProdFinEquiv_val (x : Fin T.length)
        (⟨i, hi⟩ : Fin (basisL T).length)
      simp only [shearCoords, List.getElem_map, List.getElem_range, List.getElem_ofFn, zetaOf,
        decVec, vecEntry]
      rw [shear_val_decFp_getD hwf (finProdFinEquiv _).2, hidx]
      congr 2
      ring
    rw [shearHom_apply, shearPerm, List.getD_eq_getElem _ _ (by simpa using x.2),
      List.getElem_map, List.getElem_range, hcoords, hvec, ← hmul, toAdd_ofAdd]
  · let S : Set (TableGroup T → Fin (basisL T).length → ZMod (primeL T)) :=
      zetaLin T _ _ '' {w | ∃ v ∈ K, decVec (decFp (primeL T)) N v = w}
    refine ker_pairOfAut_le_closure_shears c S ?_ ?_ _ ?_
    · rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact hkerZ k hk
    · intro ζ hζ
      have h0 : shearM T *ᵥ vecOfZeta T ζ = 0 :=
        (shearM_mulVec_eq_zero_iff hmul hvec hcrd _).2 (by rw [zetaOf_vecOfZeta]; exact hζ)
      have hv : vecOfZeta T ζ ∈ spanVecs (decFp (primeL T)) N K := by rw [hspan]; exact h0
      have hmap := Submodule.mem_map_of_mem (f := zetaLin T _ _) hv
      rw [spanVecs, Submodule.map_span] at hmap
      have e : zetaLin T _ _ (vecOfZeta T ζ) = ζ := zetaOf_vecOfZeta T ζ
      rw [e] at hmap
      exact (Set.ext_iff.1 (span_eq_closure (p := primeL T) S) ζ).1 hmap
    · rintro ζ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      show _ ∈ {σ | σ ∈ K.map σk}
      rw [Set.mem_ofPred_eq, List.mem_map]
      exact ⟨k, hk, hσk k hk⟩


end ShearCorrect

end GroupIso.Layer
