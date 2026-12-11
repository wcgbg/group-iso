import GroupIso.Classical.Alg.Cogen.W20.Descent
import GroupIso.Classical.Alg.Cogen.W20.Kill

/-!
# The twisted-product coordinates of a square: generic facts

A helper for `W17Cogen.envCoverK_fqOut_square` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`. Let `L` be a finite field, `|L| = p^f`, and let `F_p^d` carry an action `B`
of a group which becomes the `L`-linear action `A` on `L^n` in the coordinates `U`
(`U B = A U`). The tensor square `Mat(d, F_p)` (`X ↦ B X Bᵀ`) is `⊕_{j < f} L^n ⊗_L (L^n)^{[j]}`
by `Ψ = twistSplit` (`W15Cogen.twistSplit`). This file proves, in these coordinates:

* `psi_fixed_zero`, `psi_hom_zero`: if the image of the group contains the elementary
  transvections, the square has no fixed vectors and no submodule isomorphic to the natural module
  or its dual (`Kill.lean` on each twisted product; the transvections have prime-field entries,
  so they are fixed by the twists);
* `trace_descent_twist`: the descent of `Descent.lean` with scalars depending on the twists: if
  `c ∈ L[G]` acts on `(L^n)^{[i]} ⊗ (L^n)^{[k]}` as a scalar `κ(i, k)`, then `Σ_g Tr(μ c_g) g`
  acts on the component `j` of `Ψ` as `Σ_{l < f} (μ κ(f - l, j + f - l))^{p^l}`.

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open Matrix GroupIso.W15Cogen

variable {p : ℕ} [hp : Fact p.Prime] {L : Type} [Field L] [Fintype L] [CharP L p]

omit [Fintype L] in
theorem trv_map_frob {n : ℕ} (i j : Fin n) (k : ℕ) :
    (trv (K := L) i j).map (fun z => z ^ p ^ k) = trv i j := by
  change (trv (K := L) i j).map (iterateFrobenius L p k) = _
  rw [trv, Matrix.map_add (hf := map_add _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_single (f := iterateFrobenius L p k), map_one]

omit [Fintype L] in
theorem trv_map_fr {n : ℕ} (i j : Fin n) (k : ℕ) :
    (trv (K := L) i j).map (fr (p := p) k) = trv i j :=
  trv_map_frob (p := p) i j k

variable {n d f : ℕ} {G : Type*}

/-- **No fixed vectors in the square** (`n ≥ 4`), when the image of the group contains the
transvections. -/
theorem psi_fixed_zero (hf : Fintype.card L = p ^ f) {U : Matrix (Fin n) (Fin d) L}
    (hU : CoordBij (p := p) U) (B : G → Matrix (Fin d) (Fin d) (ZMod p))
    (A : G → Matrix (Fin n) (Fin n) L) (hBA : ∀ g, U * (B g).map cL = A g * U) (hn : 4 ≤ n)
    (htr : ∀ i j : Fin n, i ≠ j → ∃ g, A g = trv i j) (X : Matrix (Fin d) (Fin d) (ZMod p))
    (hX : ∀ g, B g * X * (B g)ᵀ = X) : X = 0 := by
  apply twistSplit_injective (f := f) hf hU hU
  funext j
  have h0 : twistSplit (p := p) f U U 0 j = 0 := by simp [twistSplit]
  rw [h0]
  refine fixed_eq_zero hn fun i k hik => ?_
  obtain ⟨g, hg⟩ := htr i k hik
  have := twistSplit_equivariant (p := p) f (hBA g) (hBA g) X j
  rw [hX g, hg, trv_map_frob] at this
  exact this.symm

/-- **No natural or dual submodules in the square** (`n ≥ 4`): an additive map `Y` from `F_p^d`
with an action `B'` (coordinates `U'`, `U' B' = A' U'`) to the square, equivariant, is zero when for
every transvection `T_{ij}` some `g` has `A'(g) = T_{ij}` and `A(g) = T_{ij}` (`σ = false`) or
`A(g) = T_{ji}` (`σ = true`). -/
theorem psi_hom_zero (hf : Fintype.card L = p ^ f) {U U' : Matrix (Fin n) (Fin d) L}
    (hU : CoordBij (p := p) U) (hU' : CoordBij (p := p) U')
    (B B' : G → Matrix (Fin d) (Fin d) (ZMod p)) (A A' : G → Matrix (Fin n) (Fin n) L)
    (hBA : ∀ g, U * (B g).map cL = A g * U) (hBA' : ∀ g, U' * (B' g).map cL = A' g * U')
    (hn : 4 ≤ n) (σ : Bool)
    (htr : ∀ i j : Fin n, i ≠ j → ∃ g, A' g = trv i j ∧
      A g = if σ then trv j i else trv i j)
    (Y : (Fin d → ZMod p) →+ Matrix (Fin d) (Fin d) (ZMod p))
    (hY : ∀ g x, Y (B' g *ᵥ x) = B g * Y x * (B g)ᵀ) : Y = 0 := by
  -- the coordinate bijection of the source
  let co : (Fin d → ZMod p) → (Fin n → L) := fun x => U' *ᵥ fun l => cL (x l)
  have hco : Function.Bijective co := hU'
  have hco_add : ∀ x y, co (x + y) = co x + co y := by
    intro x y
    simp only [co, Pi.add_apply, map_add]
    rw [show (fun l => cL (p := p) (L := L) (x l) + cL (y l)) =
      (fun l => cL (x l)) + (fun l => cL (y l)) from rfl, Matrix.mulVec_add]
  let coE : (Fin d → ZMod p) ≃+ (Fin n → L) :=
    { Equiv.ofBijective co hco with map_add' := hco_add }
  have hcoB : ∀ g x, co (B' g *ᵥ x) = A' g *ᵥ co x := by
    intro g x
    have e1 : (fun l => cL (p := p) (L := L) ((B' g *ᵥ x) l)) =
        (B' g).map cL *ᵥ fun l => cL (x l) := by
      funext l
      simp [Matrix.mulVec, dotProduct, map_sum]
    simp only [co]
    rw [e1, Matrix.mulVec_mulVec, hBA', ← Matrix.mulVec_mulVec]
  refine AddMonoidHom.ext fun x => ?_
  apply twistSplit_injective (f := f) hf hU hU
  funext j
  have h0 : twistSplit (p := p) f U U 0 j = 0 := by simp [twistSplit]
  rw [AddMonoidHom.zero_apply, h0]
  -- the map `φ : L^n → Mat(n, L)` on the component `j`
  have hΨadd : ∀ X X' : Matrix (Fin d) (Fin d) (ZMod p),
      twistSplit (p := p) f U U (X + X') j = twistSplit f U U X j + twistSplit f U U X' j := by
    intro X X'
    have hm : (X + X').map (cL (p := p) (L := L)) = X.map cL + X'.map cL := by ext; simp
    simp only [twistSplit, hm, Matrix.mul_add, Matrix.add_mul]
  let φ : (Fin n → L) →+ Matrix (Fin n) (Fin n) L :=
    { toFun := fun v => twistSplit (p := p) f U U (Y (coE.symm v)) j
      map_zero' := by simp only [map_zero, h0]
      map_add' := fun v w => by simp only [map_add, hΨadd] }
  have hφ : φ = 0 := by
    refine hom_eq_zero hn σ φ fun i k hik v => ?_
    obtain ⟨g, hg', hg⟩ := htr i k hik
    obtain ⟨x', rfl⟩ := coE.surjective v
    change twistSplit (p := p) f U U (Y (coE.symm (trv i k *ᵥ co x'))) j = _ *
      twistSplit (p := p) f U U (Y (coE.symm (coE x'))) j * _
    rw [show trv i k *ᵥ co x' = coE (B' g *ᵥ x') by
        rw [← hg', ← hcoB]; rfl,
      AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, hY,
      twistSplit_equivariant (p := p) f (hBA g) (hBA g), hg]
    cases σ <;> simp [trv_map_frob]
  have := congrArg (fun F => F (coE x)) hφ
  simpa [φ] using this

/-- **The descent with scalars depending on the twists** (`family:binary-images`). If `c ∈ L[G]` acts
on every twisted product `X ↦ A(g)^{[i]} X (A(g)^{[k]})ᵀ` as `κ(i, k) ∈ L`, then
`Σ_g Tr(μ c_g) g ∈ F_p[G]` acts on the component `j` of `Ψ` as
`Σ_{l < f} Fr^l(μ κ(f - l, j + (f - l)))`. -/
theorem trace_descent_twist [Algebra (ZMod p) L] (hf : Fintype.card L = p ^ f)
    {U : Matrix (Fin n) (Fin d) L} (B : G → Matrix (Fin d) (Fin d) (ZMod p))
    (A : G → Matrix (Fin n) (Fin n) L) (hBA : ∀ g, U * (B g).map cL = A g * U)
    (s : Finset G) (c : G → L) (κ : ℕ → ℕ → L)
    (hc : ∀ i k : ℕ, ∀ Y : Matrix (Fin n) (Fin n) L,
      ∑ g ∈ s, c g • ((A g).map (fr (p := p) i) * Y * ((A g).map (fr (p := p) k))ᵀ) =
        κ i k • Y)
    (μ : L) (X : Matrix (Fin d) (Fin d) (ZMod p)) (j : Fin f) :
    twistSplit (p := p) f U U
        (∑ g ∈ s, Algebra.trace (ZMod p) L (μ * c g) • (B g * X * (B g)ᵀ)) j =
      (∑ l ∈ Finset.range f, fr (p := p) l (μ * κ (f - l) (j + (f - l)))) •
        twistSplit (p := p) f U U X j := by
  rw [twistSplit_sum_smul]
  set Y := twistSplit (p := p) f U U X j
  have heq : ∀ g, twistSplit (p := p) f U U (B g * X * (B g)ᵀ) j =
      A g * Y * ((A g).map (fr (p := p) j))ᵀ := fun g =>
    twistSplit_equivariant f (hBA g) (hBA g) X j
  simp only [heq, cL_trace hf, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlf : l < f := Finset.mem_range.1 hl
  have key := hc (f - l) (j + (f - l)) (Y.map (fr (p := p) (f - l)))
  have key' := congrArg (fun M => M.map (fr (p := p) l)) key
  have e1 : l + (f - l) = f * 1 := by omega
  have e2 : l + (j + (f - l)) = j + f * 1 := by omega
  have hA : ∀ (A : Matrix (Fin n) (Fin n) L) (r : ℕ), A.map (fr (p := p) (r + f * 1)) =
      A.map (fr (p := p) r) := by
    intro A r
    ext a b
    simp only [map_apply]
    rw [← fr_add, fr_period hf]
  have hA0 : ∀ A : Matrix (Fin n) (Fin n) L, A.map (fr (p := p) (f * 1)) = A := by
    intro A
    ext a b
    simp only [map_apply, fr_period hf]
  simp only [frM_sum_smul, frM_smul, Matrix.map_mul, Matrix.transpose_map, frM_frM, e1, e2,
    hA, hA0] at key'
  have hsm : ∀ g, fr (p := p) l (μ * c g) • (A g * Y * ((A g).map (fr (p := p) j))ᵀ) =
      fr (p := p) l μ • (fr (p := p) l (c g) • (A g * Y * ((A g).map (fr (p := p) j))ᵀ)) := by
    intro g
    rw [map_mul, mul_smul]
  rw [Finset.sum_congr rfl fun g _ => hsm g, ← Finset.smul_sum, key', map_mul, mul_smul]

end GroupIso.W20CogenSL
