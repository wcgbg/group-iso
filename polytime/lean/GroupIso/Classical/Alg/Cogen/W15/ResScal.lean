import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Restriction of scalars of a tensor square: the twisted products

A helper for `W14Cogen.factorEnvCover_alg` (`family:binary-images`), namespace
`GroupIso.W15Cogen`. The input modules of `family:representation-reduction` are written over the
prime field: a natural module `V = K^n` of a factor is the `F_p`-space `F_p^d`, `d = n f`,
`f = [K : F_p]`, and a same-factor tensor product of the input is `V ⊗_{F_p} V`. "Over a splitting
field, a tensor product with two factors is a same-factor square, a same-factor adjoint, a simple
tensor with distinct Frobenius-twist exponents, or a simple external tensor product [...] scalar
restriction preserves semisimplicity since the field extension is separable" (`family:binary-images`); "The relative twist exponents are taken modulo `2f`" (`family:binary-images`). The underlying
fact is the decomposition

  `V ⊗_{F_p} W ≅ ⊕_{j < f} V ⊗_K W^{[j]}`,  `v ⊗ w ↦ (v (w^{[j]})ᵀ)_j`,

which comes from `K ⊗_{F_p} K ≅ K^f`, `a ⊗ b ↦ (a b^{p^j})_j` (Dedekind's independence of the
characters `x ↦ x^{p^j}`). Here it is stated in coordinates. The `F_p`-spaces `V`, `W` are
identified with `K^n` by `F_p`-bijections `c ↦ U c`, `c ↦ V c` given by matrices
`U, V ∈ Mat(n × d, K)` (for instance the coordinate maps `presCoord` of the field data of the
factors); an element of `V ⊗_{F_p} W` is a matrix `X ∈ Mat(d × d, F_p)`, on which a pair of
`F_p`-matrices acts by `X ↦ X₁ X X₂ᵀ`. Then

  `Ψ(X) = (U X (V^{[j]})ᵀ)_{j < f}`

is a bijection `Mat(d × d, F_p) → Mat(n × n, K)^f` (`twistSplit_bijective`), which carries
`X ↦ X₁ X X₂ᵀ` to `Y_j ↦ A₁ Y_j (A₂^{[j]})ᵀ` whenever `U X₁ = A₁ U` and `V X₂ = A₂ V`
(`twistSplit_equivariant`).

* `frob_inj`: the maps `x ↦ x^{p^j}`, `j < f`, are distinct.
* `frob_linIndep`: Dedekind's independence for them.
* `moore_left`, `moore_right`: the Moore matrix `((V_{y l})^{p^j})_{(j, y), l}` is invertible.
* `twistSplit`, `twistSplit_injective`, `twistSplit_bijective`, `twistSplit_equivariant`.

All proved; no citation (the facts are textbook Galois theory of finite fields).
-/

namespace GroupIso.W15Cogen

open Matrix

section

variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] [Fintype L] [CharP L p]

/-- The prime field inside `L`. -/
abbrev cL : ZMod p →+* L := ZMod.castHom (dvd_refl p) L

omit [Fintype L] in
theorem cL_pow_pow (j : ℕ) (c : ZMod p) : (cL c : L) ^ p ^ j = cL c := by
  rw [← map_pow, ZMod.pow_card_pow]

omit [Fintype L] in
theorem pow_pow_sum {ι : Type*} (s : Finset ι) (j : ℕ) (x : ι → L) :
    (∑ i ∈ s, x i) ^ p ^ j = ∑ i ∈ s, x i ^ p ^ j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

omit [CharP L p] in
/-- **The Frobenius powers are distinct**: if `|L| = p^f` and `x^{p^{j₁}} = x^{p^{j₂}}` for all `x`
with `j₁, j₂ < f`, then `j₁ = j₂` (the multiplicative group is cyclic of order `p^f - 1`). -/
theorem frob_inj {f : ℕ} (hf : Fintype.card L = p ^ f) {j₁ j₂ : ℕ} (h₁ : j₁ < f) (h₂ : j₂ < f)
    (h : ∀ x : L, x ^ p ^ j₁ = x ^ p ^ j₂) : j₁ = j₂ := by
  have hp1 := hp.out.one_lt
  have key : ∀ a b : ℕ, a < b → b < f → (∀ x : L, x ^ p ^ a = x ^ p ^ b) → False := by
    intro a b hab hb hx
    have hlt : p ^ a < p ^ b := Nat.pow_lt_pow_right hp1 hab
    have hu : ∀ x : Lˣ, x ^ (p ^ b - p ^ a) = 1 := by
      intro x
      have e := hx (x : L)
      apply Units.ext
      have hx0 : (x : L) ^ p ^ a ≠ 0 := pow_ne_zero _ x.ne_zero
      have : (x : L) ^ p ^ b = (x : L) ^ p ^ a * (x : L) ^ (p ^ b - p ^ a) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [this] at e
      have e' : (x : L) ^ p ^ a * 1 = (x : L) ^ p ^ a * (x : L) ^ (p ^ b - p ^ a) := by
        rw [mul_one]; exact e
      have := mul_left_cancel₀ hx0 e'
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact this.symm
    have hdvd := (FiniteField.forall_pow_eq_one_iff L (p ^ b - p ^ a)).1 hu
    rw [hf] at hdvd
    have hpos : 0 < p ^ b - p ^ a := Nat.sub_pos_of_lt hlt
    have hle := Nat.le_of_dvd hpos hdvd
    have hbf : p ^ b < p ^ f := Nat.pow_lt_pow_right hp1 hb
    have ha1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
    omega
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · exact (key j₁ j₂ hlt h₂ h).elim
  · exact heq
  · exact (key j₂ j₁ hgt h₁ fun x => (h x).symm).elim

omit [CharP L p] in
/-- **Dedekind's independence of the Frobenius powers**: if `|L| = p^f` and
`Σ_{j < f} c_j x^{p^j} = 0` for all `x ∈ L`, then `c = 0`. -/
theorem frob_linIndep {f : ℕ} (hf : Fintype.card L = p ^ f) (c : Fin f → L)
    (h : ∀ x : L, ∑ j : Fin f, c j * x ^ p ^ (j : ℕ) = 0) : c = 0 := by
  let φ : Fin f → (L →* L) := fun j => powMonoidHom (p ^ (j : ℕ))
  have hinj : Function.Injective φ := by
    intro j₁ j₂ hj
    have := frob_inj hf j₁.2 j₂.2 fun x => DFunLike.congr_fun hj x
    exact Fin.ext this
  have hli := (linearIndependent_monoidHom L L).comp φ hinj
  funext j
  refine Fintype.linearIndependent_iff.1 hli c ?_ j
  funext x
  simpa [φ, Finset.sum_apply] using h x

variable {n d : ℕ}

omit [Fintype L] in
/-- A matrix `V ∈ Mat(n × d, L)` whose columns form an `F_p`-basis of `L^n`: `c ↦ V c` is a
bijection `F_p^d → L^n`. -/
def CoordBij (V : Matrix (Fin n) (Fin d) L) : Prop :=
  Function.Bijective fun c : Fin d → ZMod p => V *ᵥ fun l => cL (c l)

/-- The dimension count `d = f n` for coordinates `F_p^d ≅ L^n`, `|L| = p^f`. -/
theorem coordBij_dim {f : ℕ} (hf : Fintype.card L = p ^ f) {V : Matrix (Fin n) (Fin d) L}
    (hV : CoordBij (p := p) V) : d = f * n := by
  have hc := Fintype.card_of_bijective hV
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, hf, ← pow_mul] at hc
  exact Nat.pow_right_injective hp.out.two_le hc

/-- **The Moore matrix has no left kernel**: if the columns of `V` form an `F_p`-basis of `L^n`
and `Σ_{j, y} a_{j y} (V_{y l})^{p^j} = 0` for every column `l`, then `a = 0`. -/
theorem moore_left {f : ℕ} (hf : Fintype.card L = p ^ f) {V : Matrix (Fin n) (Fin d) L}
    (hV : CoordBij (p := p) V) (a : Fin f → Fin n → L)
    (h : ∀ l, ∑ j : Fin f, ∑ y : Fin n, a j y * V y l ^ p ^ (j : ℕ) = 0) : a = 0 := by
  let φ : (Fin n → L) → L := fun z => ∑ j : Fin f, ∑ y : Fin n, a j y * z y ^ p ^ (j : ℕ)
  have hφV : ∀ c : Fin d → ZMod p, φ (V *ᵥ fun l => cL (c l)) = 0 := by
    intro c
    have e : ∀ (j : Fin f) (y : Fin n), (V *ᵥ fun l => cL (c l)) y ^ p ^ (j : ℕ) =
        ∑ l, V y l ^ p ^ (j : ℕ) * cL (c l) := by
      intro j y
      rw [Matrix.mulVec, dotProduct, pow_pow_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_pow, cL_pow_pow]
    simp only [φ, e, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have := h l
    calc ∑ j : Fin f, ∑ y : Fin n, a j y * (V y l ^ p ^ (j : ℕ) * cL (c l))
        = (∑ j : Fin f, ∑ y : Fin n, a j y * V y l ^ p ^ (j : ℕ)) * cL (c l) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
      _ = 0 := by rw [this, zero_mul]
  have hφ : ∀ z, φ z = 0 := by
    intro z
    obtain ⟨c, rfl⟩ := hV.2 z
    exact hφV c
  funext j y₀
  have hy : (fun j => a j y₀) = 0 := by
    refine frob_linIndep hf _ fun t => ?_
    have := hφ (Pi.single y₀ t)
    simp only [φ] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single y₀]
    · simp
    · intro y _ hy
      rw [Pi.single_eq_of_ne hy, zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]
    · simp
  exact congrFun hy j

/-- **The Moore matrix has no right kernel**: if the columns of `V` form an `F_p`-basis of `L^n`
and `Σ_l (V_{y l})^{p^j} w_l = 0` for all `j < f` and `y`, then `w = 0`. -/
theorem moore_right {f : ℕ} (hf : Fintype.card L = p ^ f) {V : Matrix (Fin n) (Fin d) L}
    (hV : CoordBij (p := p) V) (w : Fin d → L)
    (h : ∀ (j : Fin f) (y : Fin n), ∑ l, V y l ^ p ^ (j : ℕ) * w l = 0) : w = 0 := by
  have hd := coordBij_dim hf hV
  let e : Fin d ≃ Fin f × Fin n :=
    Fintype.equivOfCardEq (by simp [hd])
  let M : Matrix (Fin d) (Fin d) L := fun k l => V (e k).2 l ^ p ^ ((e k).1 : ℕ)
  have hleft : Function.Injective M.vecMul := by
    intro x y hxy
    have hxy' : x ᵥ* M = y ᵥ* M := hxy
    have h0 : (x - y) ᵥ* M = 0 := by rw [Matrix.sub_vecMul, hxy', sub_self]
    have ha := moore_left hf hV (fun j y' => (x - y) (e.symm (j, y'))) fun l => by
      have := congrFun h0 l
      rw [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      rw [← this, ← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y' _ => ?_
      simp [M]
    funext k
    have := congrFun (congrFun ha (e k).1) (e k).2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply, Pi.zero_apply, Pi.sub_apply] at this
    exact sub_eq_zero.1 this
  have hu := Matrix.vecMul_injective_iff_isUnit.1 hleft
  have hright := Matrix.mulVec_injective_iff_isUnit.2 hu
  refine hright ?_
  rw [Matrix.mulVec_zero]
  funext k
  exact h (e k).1 (e k).2

omit [Fintype L] in
/-- **The twisted-product coordinates of `V ⊗_{F_p} W`**: `X ↦ (U X (V^{[j]})ᵀ)_{j < f}`, where
`X ∈ Mat(d × d, F_p)` is read in `L` and `V^{[j]}` is the entrywise `p^j`-th power. -/
noncomputable def twistSplit (f : ℕ) (U V : Matrix (Fin n) (Fin d) L)
    (X : Matrix (Fin d) (Fin d) (ZMod p)) : Fin f → Matrix (Fin n) (Fin n) L :=
  fun j => U * X.map cL * (V.map fun z => z ^ p ^ (j : ℕ))ᵀ

/-- **`Ψ` is injective**: if `Ψ(X) = 0` then `U X = 0` by `moore_right` (row by row), hence `X = 0`
since the columns of `U` are `F_p`-independent. -/
theorem twistSplit_injective {f : ℕ} (hf : Fintype.card L = p ^ f) {U V : Matrix (Fin n) (Fin d) L}
    (hU : CoordBij (p := p) U) (hV : CoordBij (p := p) V) :
    Function.Injective (twistSplit (p := p) f U V) := by
  have hadd : ∀ X Y : Matrix (Fin d) (Fin d) (ZMod p),
      twistSplit (p := p) f U V (X - Y) = twistSplit f U V X - twistSplit f U V Y := by
    intro X Y
    funext j
    have hm : (X - Y).map (cL (p := p) (L := L)) = X.map cL - Y.map cL := by
      ext a b; simp
    simp only [twistSplit, Pi.sub_apply, hm, Matrix.mul_sub, Matrix.sub_mul]
  intro X Y hXY
  rw [← sub_eq_zero]
  set Z := X - Y with hZ
  have h0 : twistSplit (p := p) f U V Z = 0 := by rw [hZ, hadd, hXY, sub_self]
  -- the rows of `U Z` vanish
  have hrow : ∀ x : Fin n, (U * Z.map cL : Matrix (Fin n) (Fin d) L) x = 0 := by
    intro x
    refine moore_right hf hV _ fun j y => ?_
    have := congrFun (congrFun (congrFun h0 j) x) y
    simp only [twistSplit, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Pi.zero_apply, Matrix.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    simp [Matrix.mul_apply]
  -- hence the columns of `Z` vanish
  ext k l
  have hcol : (U *ᵥ fun k' => cL (Z k' l)) = U *ᵥ fun _ => cL 0 := by
    funext x
    have := congrFun (hrow x) l
    simp only [Matrix.mul_apply, Matrix.map_apply, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, map_zero, mul_zero, Finset.sum_const_zero]
    exact this
  have := congrFun (hU.1 hcol) k
  simpa using this

/-- **`Ψ` is bijective** (`V ⊗_{F_p} W ≅ ⊕_{j < f} V ⊗_K W^{[j]}`): it is injective, and both sides
have `p^{d²} = p^{(f n)²}` elements. -/
theorem twistSplit_bijective {f : ℕ} (hf : Fintype.card L = p ^ f) {U V : Matrix (Fin n) (Fin d) L}
    (hU : CoordBij (p := p) U) (hV : CoordBij (p := p) V) :
    Function.Bijective (twistSplit (p := p) f U V) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨twistSplit_injective hf hU hV, ?_⟩
  have hd := coordBij_dim hf hV
  have h1 : Fintype.card (Matrix (Fin d) (Fin d) (ZMod p)) = p ^ (d * d) := by
    rw [show Fintype.card (Matrix (Fin d) (Fin d) (ZMod p)) =
      Fintype.card (Fin d → Fin d → ZMod p) from rfl]
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]
  have h2 : Fintype.card (Fin f → Matrix (Fin n) (Fin n) L) = p ^ (f * (n * n) * f) := by
    rw [show Fintype.card (Fin f → Matrix (Fin n) (Fin n) L) =
      Fintype.card (Fin f → Fin n → Fin n → L) from rfl]
    simp only [Fintype.card_fun, Fintype.card_fin, hf, ← pow_mul]
    congr 1
    ring
  rw [h1, h2, hd]
  congr 1
  ring

omit [Fintype L] in
/-- **`Ψ` is equivariant**: if `U X₁ = A₁ U` and `V X₂ = A₂ V` (the `F_p`-matrices `X₁`, `X₂` act on
the coordinates as `A₁`, `A₂` act on `L^n`), then `Ψ(X₁ X X₂ᵀ)_j = A₁ Ψ(X)_j (A₂^{[j]})ᵀ`. -/
theorem twistSplit_equivariant (f : ℕ) {U V : Matrix (Fin n) (Fin d) L}
    {X₁ X₂ : Matrix (Fin d) (Fin d) (ZMod p)} {A₁ A₂ : Matrix (Fin n) (Fin n) L}
    (h₁ : U * X₁.map cL = A₁ * U) (h₂ : V * X₂.map cL = A₂ * V)
    (X : Matrix (Fin d) (Fin d) (ZMod p)) (j : Fin f) :
    twistSplit (p := p) f U V (X₁ * X * X₂ᵀ) j =
      A₁ * twistSplit f U V X j * (A₂.map fun z => z ^ p ^ (j : ℕ))ᵀ := by
  have hfr : (V.map fun z => z ^ p ^ (j : ℕ)) * X₂.map cL =
      (A₂.map fun z => z ^ p ^ (j : ℕ)) * V.map fun z => z ^ p ^ (j : ℕ) := by
    have e1 : (V.map fun z => z ^ p ^ (j : ℕ)) * X₂.map cL =
        (V * X₂.map cL).map fun z => z ^ p ^ (j : ℕ) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.map_apply]
      rw [pow_pow_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_pow, cL_pow_pow]
    have e2 : (A₂ * V).map (fun z => z ^ p ^ (j : ℕ)) =
        (A₂.map fun z => z ^ p ^ (j : ℕ)) * V.map fun z => z ^ p ^ (j : ℕ) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.map_apply]
      rw [pow_pow_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_pow]
    rw [e1, h₂, e2]
  set Vf := V.map fun z => z ^ p ^ (j : ℕ) with hVf
  set Af := A₂.map fun z => z ^ p ^ (j : ℕ) with hAf
  simp only [twistSplit]
  rw [← hVf, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  have e : U * (X₁.map cL * X.map cL * (X₂.map cL)ᵀ) * Vfᵀ =
      (U * X₁.map cL) * X.map cL * (Vf * X₂.map cL)ᵀ := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [e, h₁, hfr, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

end

end GroupIso.W15Cogen
