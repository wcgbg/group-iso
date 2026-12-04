import GroupIso.MatrixGroup.Nonalt.Sp
import GroupIso.MatrixGroup.Linear
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The orthogonal groups `Ω` modulo their centres are not alternating

`omega_nonalt`: for a quadratic form `Q(x) = xᵀ Q x` on `K^a`, `a ≥ 64`, over a finite field,
with nondegenerate polar form `β(x, y) = xᵀ (Q + Qᵀ) y`, the group `Ω = [O(Q), O(Q)]` modulo its
centre is not alternating.

* `exists_singular_three` (Chevalley–Warning): every three-dimensional subspace contains a
  singular vector `u ≠ 0`; so a maximal totally singular subspace has dimension at least
  `(a - 2)/2` (`omega_witt`), and it has a dual totally singular family (`omega_family`).
* `sieg u v` (the Siegel transformation `x ↦ x + β(v, x) u - β(u, x) v`, `u, v` singular and
  orthogonal) lies in `O(Q)`; for distinct `i, j, k` the radical element `X_{ij}(t)` is the
  commutator of `sieg e_i f_k` and `X_{kj}(t)` (`omega_comm`), so the radical of a hyperbolic
  family lies in `[O(Q), O(Q)]` (`omega_rad_mem`).
-/

namespace GroupIso.Deg2.R2b

open Matrix Module GroupIso.MatrixGroup
open scoped commutatorElement

variable {K : Type*} [Field K] {a : ℕ}

/-! ### Quadratic forms -/

section Quad

variable (Q : Matrix (Fin a) (Fin a) K)

/-- The polar form `β(x, y) = xᵀ (Q + Qᵀ) y`. -/
abbrev pol (x y : Fin a → K) : K := hf (RingHom.id K) (Q + Qᵀ) x y

variable {Q}

theorem pol_eq (x y : Fin a → K) : pol Q x y = x ⬝ᵥ (Q + Qᵀ) *ᵥ y := rfl

theorem pol_comm (x y : Fin a → K) : pol Q y x = 1 * (RingHom.id K) (pol Q x y) := by
  simp only [pol_eq, RingHom.id_apply, one_mul, add_mulVec, dotProduct_add]
  rw [dotProduct_mulVec y Q x, dotProduct_comm (y ᵥ* Q), ← mulVec_transpose,
    dotProduct_mulVec x Q y, dotProduct_comm (x ᵥ* Q) y, ← mulVec_transpose]
  ring

theorem quad_add (x y : Fin a → K) :
    quadForm Q (x + y) = quadForm Q x + quadForm Q y + pol Q x y := by
  simp only [quadForm, pol_eq, add_mulVec, mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_mulVec y Q x, dotProduct_comm (y ᵥ* Q), ← mulVec_transpose]
  ring

theorem quad_smul (c : K) (x : Fin a → K) : quadForm Q (c • x) = c * c * quadForm Q x := by
  simp only [quadForm, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem quad_neg (x : Fin a → K) : quadForm Q (-x) = quadForm Q x := by
  simp [quadForm, mulVec_neg]

theorem quad_zero : quadForm Q (0 : Fin a → K) = 0 := by simp [quadForm]

theorem pol_self (x : Fin a → K) : pol Q x x = 2 * quadForm Q x := by
  have := quad_add (Q := Q) x x
  rw [← two_smul K x, quad_smul] at this
  linear_combination -this

theorem quad_sub (x y : Fin a → K) :
    quadForm Q (x - y) = quadForm Q x + quadForm Q y - pol Q x y := by
  rw [sub_eq_add_neg, quad_add, quad_neg]
  simp only [pol, hf_neg_right]
  ring

/-- `Q` vanishes on the span of a totally singular family. -/
theorem quad_sum_eq_zero {w : ℕ} {e : Fin w → Fin a → K} (hQe : ∀ i, quadForm Q (e i) = 0)
    (he : ∀ i j, pol Q (e i) (e j) = 0) (c : Fin w → K) (s : Finset (Fin w)) :
    quadForm Q (∑ i ∈ s, c i • e i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, quad_add, quad_smul, hQe, ih]
    simp [he]

end Quad

/-! ### Chevalley–Warning -/

/-- **Singular vectors in dimension three** (Chevalley–Warning): every three-dimensional subspace
of `K^a`, `K` finite, contains a vector `u ≠ 0` with `Q(u) = 0`. -/
theorem exists_singular_three [Fintype K] (Q : Matrix (Fin a) (Fin a) K)
    (U : Submodule K (Fin a → K)) (hU : finrank K U = 3) :
    ∃ u ∈ U, u ≠ 0 ∧ quadForm Q u = 0 := by
  classical
  let b := Module.finBasisOfFinrankEq K U hU
  let v : Fin 3 → Fin a → K := fun i => (b i : Fin a → K)
  have hv : LinearIndependent K v := b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  let P : MvPolynomial (Fin 3) K := ∑ i, ∑ j,
    MvPolynomial.C (v i ⬝ᵥ Q *ᵥ v j) * MvPolynomial.X i * MvPolynomial.X j
  have hdeg : P.totalDegree < Fintype.card (Fin 3) := by
    have h1 : ∀ i j, (MvPolynomial.C (v i ⬝ᵥ Q *ᵥ v j) * MvPolynomial.X i *
        (MvPolynomial.X j : MvPolynomial (Fin 3) K)).totalDegree ≤ 2 := fun i j => by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
    have h2 : P.totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => h1 i j)
    rw [Fintype.card_fin]; omega
  have heval : ∀ x : Fin 3 → K, MvPolynomial.eval x P = quadForm Q (∑ i, x i • v i) := by
    intro x
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, quadForm]
    simp only [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, sum_dotProduct,
      smul_dotProduct, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hCP : CharP K (ringChar K) := ringChar.charP K
  have hdvd := char_dvd_card_solutions (ringChar K) hdeg
  have hp : 1 < ringChar K := (CharP.char_is_prime K (ringChar K)).one_lt
  have hpos : 0 < Fintype.card {x : Fin 3 → K // MvPolynomial.eval x P = 0} :=
    Fintype.card_pos_iff.2 ⟨⟨0, by rw [heval]; simp [quad_zero]⟩⟩
  have hcard := lt_of_lt_of_le hp (Nat.le_of_dvd hpos hdvd)
  obtain ⟨⟨x, hx⟩, hx0⟩ := Fintype.exists_ne_of_one_lt_card hcard ⟨0, by rw [heval]; simp [quad_zero]⟩
  have hx0' : x ≠ 0 := fun h => hx0 (Subtype.ext h)
  refine ⟨∑ i, x i • v i, U.sum_mem fun i _ => U.smul_mem _ (b i).2, fun h => hx0' ?_, ?_⟩
  · exact funext (Fintype.linearIndependent_iff.1 hv x h)
  · rw [← heval]; exact hx

/-! ### Totally singular subspaces and hyperbolic families -/

/-- **Witt index bound for quadratic forms**: some totally singular subspace `W` has
`a < 2 dim W + 3`. -/
theorem omega_witt [Fintype K] (Q : Matrix (Fin a) (Fin a) K) :
    ∃ W : Submodule K (Fin a → K), (∀ x ∈ W, quadForm Q x = 0) ∧ a < 2 * finrank K W + 3 := by
  have := exists_large_ts (K := K) (V := Fin a → K) (fun W => ∀ x ∈ W, quadForm Q x = 0)
    (orth (RingHom.id K) (Q + Qᵀ)) 3
    (fun x hx => by rw [(Submodule.mem_bot K).1 hx, quad_zero])
    (fun W _ => by rw [finrank_fin_fun]; exact finrank_orth W)
    (fun W hW U hU _ hd => by
      obtain ⟨u, huU, hu0, hQu⟩ := exists_singular_three Q U hd
      refine ⟨u, huU, hu0, fun x hx => ?_⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have hyu : pol Q y u = 0 := mem_orth.1 (hU huU) y hy
      rw [quad_add, quad_smul, hW y hy, hQu]
      simp [pol, hyu])
  simpa [finrank_fin_fun] using this

/-- On a totally singular subspace the polar form vanishes. -/
theorem pol_eq_zero_of_ts {Q : Matrix (Fin a) (Fin a) K} {W : Submodule K (Fin a → K)}
    (hW : ∀ x ∈ W, quadForm Q x = 0) {x y : Fin a → K} (hx : x ∈ W) (hy : y ∈ W) :
    pol Q x y = 0 := by
  have := quad_add (Q := Q) x y
  rw [hW _ (W.add_mem hx hy), hW x hx, hW y hy] at this
  linear_combination -this

/-- **Hyperbolic families for quadratic forms**: a totally singular subspace `W` with basis
`e_1, …, e_w` has a dual family `f_1, …, f_w` (`β(e_i, f_j) = δ_ij`) of singular, pairwise
orthogonal vectors. -/
theorem omega_family (Q : Matrix (Fin a) (Fin a) K) (hQu : IsUnit (Q + Qᵀ).det)
    (W : Submodule K (Fin a → K)) (hW : ∀ x ∈ W, quadForm Q x = 0) :
    ∃ e f : Fin (finrank K W) → Fin a → K,
      IsoFam (RingHom.id K) (Q + Qᵀ) e ∧ IsoFam (RingHom.id K) (Q + Qᵀ) f ∧
      IsDual (RingHom.id K) (Q + Qᵀ) e f ∧ (∀ i, quadForm Q (e i) = 0) ∧
      ∀ i, quadForm Q (f i) = 0 := by
  let b := Module.finBasis K W
  let e : Fin (finrank K W) → Fin a → K := fun i => (b i : Fin a → K)
  have he : IsoFam (RingHom.id K) (Q + Qᵀ) e := fun i j => pol_eq_zero_of_ts hW (b i).2 (b j).2
  have hQe : ∀ i, quadForm Q (e i) = 0 := fun i => hW _ (b i).2
  have hli : LinearIndependent K e := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  obtain ⟨f, hd⟩ := exists_dual (σ := RingHom.id K) (fun _ => rfl) hQu hli
  have hsym : ∀ x y, hf (RingHom.id K) (Q + Qᵀ) y x =
      1 * (RingHom.id K) (hf (RingHom.id K) (Q + Qᵀ) x y) := pol_comm
  let c : Fin (finrank K W) → K := fun k => quadForm Q (f k)
  have hQf : ∀ k, quadForm Q (adjF (RingHom.id K) (Q + Qᵀ) 1 e f c k) = 0 := by
    intro k
    have hfe : ∀ j, hf (RingHom.id K) (Q + Qᵀ) (f k) (e j) = if j = k then 1 else 0 :=
      fun j => by
        rw [hsym (e j) (f k), one_mul, RingHom.id_apply]
        exact hd j k
    simp only [adjF]
    rw [quad_sub, quad_sum_eq_zero hQe he]
    simp only [pol, hf_sum_right, hf_smul_right, hfe, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, adjC, c]
    ring
  refine ⟨e, adjF (RingHom.id K) (Q + Qᵀ) 1 e f c, he, fun j k => ?_, adjF_dual he hd c, hQe, hQf⟩
  by_cases hjk : j = k
  · subst hjk
    show pol Q _ _ = 0
    rw [pol_self, hQf, mul_zero]
  · exact hf_adjF_ne (mul_one 1) rfl hsym he hd c hjk

/-! ### Siegel transformations -/

section Siegel

variable (Q : Matrix (Fin a) (Fin a) K)

/-- The Siegel transformation `x ↦ x + β(v, x) u - β(u, x) v`. -/
def sieg (u v : Fin a → K) : Matrix (Fin a) (Fin a) K :=
  1 + vecMulVec u (v ᵥ* (Q + Qᵀ)) - vecMulVec v (u ᵥ* (Q + Qᵀ))

variable {Q}

theorem sieg_mulVec (u v x : Fin a → K) :
    sieg Q u v *ᵥ x = x + pol Q v x • u - pol Q u x • v := by
  rw [sieg, sub_mulVec, add_mulVec, one_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, op_smul_eq_smul, ← dotProduct_mulVec, ← dotProduct_mulVec]
  rfl

theorem mat_ext_mulVec {M N : Matrix (Fin a) (Fin a) K} (h : ∀ x, M *ᵥ x = N *ᵥ x) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext h)

theorem sieg_quad {u v : Fin a → K} (hu : quadForm Q u = 0) (hv : quadForm Q v = 0)
    (huv : pol Q u v = 0) (x : Fin a → K) : quadForm Q (sieg Q u v *ᵥ x) = quadForm Q x := by
  rw [sieg_mulVec, quad_sub, quad_add, quad_smul, quad_smul, hu, hv]
  have h1 : pol Q x u = pol Q u x := by rw [pol_comm u x]; simp
  have h2 : pol Q x v = pol Q v x := by rw [pol_comm v x]; simp
  simp only [pol, hf_add_left, hf_smul_left, hf_smul_right, RingHom.id_apply] at h1 h2 huv ⊢
  rw [h1, h2, huv]
  ring

theorem sieg_mul_sieg_neg {u v : Fin a → K} (hu : quadForm Q u = 0) (hv : quadForm Q v = 0)
    (huv : pol Q u v = 0) : sieg Q u v * sieg Q u (-v) = 1 := by
  refine mat_ext_mulVec fun x => ?_
  have hvu : pol Q v u = 0 := by rw [pol_comm u v, huv]; simp
  have huu : pol Q u u = 0 := by rw [pol_self, hu, mul_zero]
  have hvv : pol Q v v = 0 := by rw [pol_self, hv, mul_zero]
  rw [← mulVec_mulVec, sieg_mulVec, sieg_mulVec, one_mulVec]
  simp only [pol, hf_add_right, hf_sub_right, hf_smul_right, hf_neg_left, hf_neg_right]
    at hvu huu hvv huv ⊢
  rw [hvu, huu, hvv, huv]
  module

theorem sieg_neg_mul_sieg {u v : Fin a → K} (hu : quadForm Q u = 0) (hv : quadForm Q v = 0)
    (huv : pol Q u v = 0) : sieg Q u (-v) * sieg Q u v = 1 := by
  have := sieg_mul_sieg_neg (Q := Q) (u := u) (v := -v) hu (by rw [quad_neg, hv])
    (by simp [pol, huv])
  rwa [neg_neg] at this

/-- The Siegel transformation as an element of `O(Q)`. -/
def siegGL {u v : Fin a → K} (hu : quadForm Q u = 0) (hv : quadForm Q v = 0)
    (huv : pol Q u v = 0) : GL (Fin a) K :=
  ⟨sieg Q u v, sieg Q u (-v), sieg_mul_sieg_neg hu hv huv, sieg_neg_mul_sieg hu hv huv⟩

theorem siegGL_mem {u v : Fin a → K} (hu : quadForm Q u = 0) (hv : quadForm Q v = 0)
    (huv : pol Q u v = 0) : siegGL hu hv huv ∈ orthSub Q :=
  fun x => sieg_quad hu hv huv x

end Siegel

/-! ### Elementary radical elements -/

/-- The elementary skew matrix `t (E_kj - E_jk)`. -/
def elemS {w : ℕ} (t : K) (k j : Fin w) : Matrix (Fin w) (Fin w) K := fun r c =>
  if r = k ∧ c = j then t else if r = j ∧ c = k then -t else 0

theorem elemS_skew {w : ℕ} (t : K) {k j : Fin w} (hkj : k ≠ j) :
    IsSkew (RingHom.id K) 1 (elemS t k j) := by
  intro r c
  simp only [elemS, RingHom.id_apply, one_mul]
  split_ifs <;> simp_all

theorem radN_elem (Q : Matrix (Fin a) (Fin a) K) {w : ℕ} (e : Fin w → Fin a → K) (t : K)
    {k j : Fin w} (hkj : k ≠ j) (x : Fin a → K) :
    radN (RingHom.id K) (Q + Qᵀ) e (elemS t k j) *ᵥ x =
      (t * pol Q (e j) x) • e k - (t * pol Q (e k) x) • e j := by
  rw [radN_mulVec]
  have hrow : ∀ r, ∑ m, elemS t k j r m * pol Q (e m) x =
      if r = k then t * pol Q (e j) x else if r = j then -t * pol Q (e k) x else 0 := by
    intro r
    by_cases hrk : r = k
    · subst hrk
      simp [elemS, hkj]
    · by_cases hrj : r = j
      · subst hrj
        simp [elemS, hrk]
      · simp [elemS, hrk, hrj]
  simp only [hrow, ite_smul, zero_smul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_filter, Finset.sum_ite_eq', Finset.filter_filter]
  have : Finset.univ.filter (fun r => ¬ r = k ∧ r = j) = {j} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨hkj.symm, rfl⟩
  rw [this, Finset.sum_singleton]
  simp [neg_smul, sub_eq_add_neg]

theorem radX_elem_mulVec (Q : Matrix (Fin a) (Fin a) K) {w : ℕ} {e : Fin w → Fin a → K}
    (he : IsoFam (RingHom.id K) (Q + Qᵀ) e) (t : K) {k j : Fin w} (hkj : k ≠ j)
    (x : Fin a → K) :
    ((radX (RingHom.id K) (Q + Qᵀ) e he (elemS t k j) : GL (Fin a) K) :
      Matrix (Fin a) (Fin a) K) *ᵥ x = x + (t * pol Q (e j) x) • e k - (t * pol Q (e k) x) • e j := by
  rw [radX_val, add_mulVec, one_mulVec, radN_elem Q e t hkj, add_sub_assoc]

theorem radX_elem_orth (Q : Matrix (Fin a) (Fin a) K) {w : ℕ} {e : Fin w → Fin a → K}
    (he : IsoFam (RingHom.id K) (Q + Qᵀ) e) (hQe : ∀ i, quadForm Q (e i) = 0) (t : K)
    {k j : Fin w} (hkj : k ≠ j) :
    radX (RingHom.id K) (Q + Qᵀ) e he (elemS t k j) ∈ orthSub Q := by
  intro x
  rw [radX_elem_mulVec Q he t hkj, quad_sub, quad_add, quad_smul, quad_smul, hQe, hQe]
  have h1 : pol Q x (e k) = pol Q (e k) x := by rw [pol_comm (e k) x]; simp
  have h2 : pol Q x (e j) = pol Q (e j) x := by rw [pol_comm (e j) x]; simp
  have h3 : pol Q (e k) (e j) = 0 := he k j
  simp only [pol, hf_add_left, hf_smul_left, hf_smul_right, RingHom.id_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]
  ring

/-! ### The radical lies in `[O(Q), O(Q)]` -/

section Comm

variable {Q : Matrix (Fin a) (Fin a) K} {w : ℕ} {e f : Fin w → Fin a → K}

/-- **The commutator identity** `sieg(e_i, f_k) X_{kj}(t) = X_{ij}(t) X_{kj}(t) sieg(e_i, f_k)`
for distinct `i, j, k`. -/
theorem omega_comm (he : IsoFam (RingHom.id K) (Q + Qᵀ) e)
    (hd : IsDual (RingHom.id K) (Q + Qᵀ) e f) (t : K) {i j k : Fin w} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    sieg Q (e i) (f k) *
        ((radX (RingHom.id K) (Q + Qᵀ) e he (elemS t k j) : GL (Fin a) K) :
          Matrix (Fin a) (Fin a) K) =
      ((radX (RingHom.id K) (Q + Qᵀ) e he (elemS t i j) : GL (Fin a) K) :
          Matrix (Fin a) (Fin a) K) *
        ((radX (RingHom.id K) (Q + Qᵀ) e he (elemS t k j) : GL (Fin a) K) :
          Matrix (Fin a) (Fin a) K) * sieg Q (e i) (f k) := by
  have hee : ∀ a b, hf (RingHom.id K) (Q + Qᵀ) (e a) (e b) = 0 := he
  have hef : ∀ a b, hf (RingHom.id K) (Q + Qᵀ) (e a) (f b) = if a = b then 1 else 0 := hd
  have hfe : ∀ a b, hf (RingHom.id K) (Q + Qᵀ) (f a) (e b) = if b = a then 1 else 0 :=
    fun a b => by
      have h := pol_comm (Q := Q) (e b) (f a)
      simp only [pol] at h
      rw [h, hef b a]; simp
  refine mat_ext_mulVec fun x => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sieg_mulVec, sieg_mulVec,
    radX_elem_mulVec Q he t hjk.symm, radX_elem_mulVec Q he t hjk.symm,
    radX_elem_mulVec Q he t hij]
  simp only [pol, hf_add_right, hf_sub_right, hf_smul_right, hee, hef, hfe, hik, hjk,
    ite_true, ite_false, mul_zero, mul_one, sub_zero, add_zero]
  module

theorem exists_third {w : ℕ} (hw : 3 ≤ w) (i j : Fin w) : ∃ k, i ≠ k ∧ j ≠ k := by
  have : ({i, j} : Finset (Fin w)).card < (Finset.univ : Finset (Fin w)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_two (by omega)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, fun h => hk.1 h.symm, fun h => hk.2 h.symm⟩

/-- **Elementary radical elements are commutators**: for `i ≠ j` and `w ≥ 3`,
`X_{ij}(t) ∈ [O(Q), O(Q)]`. -/
theorem omega_elem_mem (hw : 3 ≤ w) (he : IsoFam (RingHom.id K) (Q + Qᵀ) e)
    (hd : IsDual (RingHom.id K) (Q + Qᵀ) e f) (hQe : ∀ i, quadForm Q (e i) = 0)
    (hQf : ∀ i, quadForm Q (f i) = 0) (t : K) {i j : Fin w} (hij : i ≠ j) :
    radX (RingHom.id K) (Q + Qᵀ) e he (elemS t i j) ∈ ⁅orthSub Q, orthSub Q⁆ := by
  obtain ⟨k, hik, hjk⟩ := exists_third hw i j
  have hpol : pol Q (e i) (f k) = 0 := by
    have := hd i k; simp only [hik, ite_false] at this; exact this
  let L := siegGL (hQe i) (hQf k) hpol
  let X := radX (RingHom.id K) (Q + Qᵀ) e he (elemS t k j)
  have hL : L ∈ orthSub Q := siegGL_mem _ _ _
  have hX : X ∈ orthSub Q := radX_elem_orth Q he hQe t hjk.symm
  have hLX : L * X = radX (RingHom.id K) (Q + Qᵀ) e he (elemS t i j) * X * L :=
    Units.ext (omega_comm he hd t hij hik hjk)
  have hcomm : ⁅L, X⁆ = radX (RingHom.id K) (Q + Qᵀ) e he (elemS t i j) := by
    rw [commutatorElement_def, hLX]
    group
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator hL hX

end Comm

/-- The radical as a homomorphism from the additive group of matrices. -/
def radHom {σ : K →+* K} {G : Matrix (Fin a) (Fin a) K} {w : ℕ} (e : Fin w → Fin a → K)
    (he : IsoFam σ G e) : Multiplicative (Matrix (Fin w) (Fin w) K) →* GL (Fin a) K where
  toFun S := radX σ G e he (Multiplicative.toAdd S)
  map_one' := radX_zero he
  map_mul' _ _ := (radX_mul he _ _).symm

/-- An alternating matrix is the sum of elementary ones. -/
theorem alt_eq_sum {w : ℕ} {S : Matrix (Fin w) (Fin w) K} (hS : IsSkew (RingHom.id K) 1 S)
    (hS0 : ∀ i, S i i = 0) :
    S = ∑ p : Pairs w, elemS (S p.1.1 p.1.2) p.1.1 p.1.2 := by
  ext r c
  rw [Matrix.sum_apply]
  rcases lt_trichotomy r c with h | rfl | h
  · rw [Finset.sum_eq_single ⟨(r, c), h⟩]
    · simp [elemS]
    · rintro ⟨⟨p₁, p₂⟩, hp⟩ - hne
      simp only [elemS]
      split_ifs with h1 h2
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) hne
      · obtain ⟨rfl, rfl⟩ := h2; exact absurd (h.trans hp) (lt_irrefl _)
      · rfl
    · simp
  · rw [hS0, Finset.sum_eq_zero]
    rintro ⟨⟨p₁, p₂⟩, hp⟩ -
    simp only [elemS]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1; exact absurd hp (lt_irrefl _)
    · obtain ⟨rfl, rfl⟩ := h2; exact absurd hp (lt_irrefl _)
    · rfl
  · rw [Finset.sum_eq_single ⟨(c, r), h⟩]
    · have := hS c r
      simp only [RingHom.id_apply, one_mul] at this
      simp [elemS, h.ne', this]
    · rintro ⟨⟨p₁, p₂⟩, hp⟩ - hne
      simp only [elemS]
      split_ifs with h1 h2
      · obtain ⟨rfl, rfl⟩ := h1; exact absurd (h.trans hp) (lt_irrefl _)
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h2; rfl) hne
      · rfl
    · simp

/-- **The radical of a hyperbolic family lies in `Ω = [O(Q), O(Q)]`.** -/
theorem omega_rad_mem {Q : Matrix (Fin a) (Fin a) K} {w : ℕ} {e f : Fin w → Fin a → K}
    (hw : 3 ≤ w) (he : IsoFam (RingHom.id K) (Q + Qᵀ) e)
    (hd : IsDual (RingHom.id K) (Q + Qᵀ) e f) (hQe : ∀ i, quadForm Q (e i) = 0)
    (hQf : ∀ i, quadForm Q (f i) = 0) {S : Matrix (Fin w) (Fin w) K}
    (hS : IsSkew (RingHom.id K) 1 S) (hS0 : ∀ i, S i i = 0) :
    radX (RingHom.id K) (Q + Qᵀ) e he S ∈ ⁅orthSub Q, orthSub Q⁆ := by
  have h1 : radX (RingHom.id K) (Q + Qᵀ) e he S =
      radHom e he (Multiplicative.ofAdd (∑ p : Pairs w, elemS (S p.1.1 p.1.2) p.1.1 p.1.2)) := by
    rw [← alt_eq_sum hS hS0]; rfl
  rw [h1]
  induction (Finset.univ : Finset (Pairs w)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ofAdd_zero, map_one]; exact Subgroup.one_mem _
  | insert q s hq ih =>
    rw [Finset.sum_insert hq, ofAdd_add, map_mul]
    exact Subgroup.mul_mem _ (omega_elem_mem hw he hd hQe hQf _ (ne_of_lt q.2)) ih

/-! ### The theorem -/

/-- **The groups `Ω_a(K, Q)`, `a ≥ 64`, are not alternating modulo their centres.** -/
theorem omega_nonalt [Fintype K] {p f : ℕ} [Fact p.Prime] (hK : Fintype.card K = p ^ f)
    (hf1 : 1 ≤ f) (ha : 64 ≤ a) (Q : Matrix (Fin a) (Fin a) K) (hQu : IsUnit (Q + Qᵀ).det)
    (T : Subgroup (GL (Fin a) K)) (hT : T = ⁅orthSub Q, orthSub Q⁆) :
    GroupIso.Deg2.IsNonalternating (↥T ⧸ Subgroup.center ↥T) := by
  obtain ⟨W, hW, hWa⟩ := omega_witt Q
  obtain ⟨e, f', he, hfi, hd, hQe, hQf⟩ := omega_family Q hQu W hW
  have hsym : ∀ x y, hf (RingHom.id K) (Q + Qᵀ) y x =
      1 * (RingHom.id K) (hf (RingHom.id K) (Q + Qᵀ) x y) := pol_comm
  have hd' : IsDual (RingHom.id K) (Q + Qᵀ) f' e := fun i j => by
    rw [hsym (e j) (f' i), hd j i]; simp [eq_comm]
  have hw3 : 3 ≤ finrank K W := by omega
  obtain ⟨hw1, hw2⟩ := pairs_bounds ha (w := finrank K W) (by omega)
  subst hT
  exact nonalt_of_family hK hf1 (mul_one 1) rfl (fun _ => rfl) hsym he hfi hd _
    (fun S hS hS0 => omega_rad_mem hw3 he hd hQe hQf hS hS0)
    (fun S hS hS0 => omega_rad_mem hw3 hfi hd' hQf hQe hS hS0) hw1 hw2

end GroupIso.Deg2.R2b
