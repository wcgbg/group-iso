import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.GradeInst

/-!
# Degree two with trivial coefficients: the subspaces `X` by equations

`group:degree-two`. The grades of `Deg2Triv/Loop.lean` live on the cochains
inflated from `R/M` (`infl M`) and, for the grade through `λ`, on those also in the kernel of `κ`
(`kapZero M'`). On flattened 2-cochains (`Grade/Cochain.lean`: the value at `(u, w)` has the
coordinates `(u n + w) D + a`), both are kernels of explicit equations:

* `inflEqs`: `f(t₁)_a - f(t₂)_a = 0` for all tuples `t₁, t₂` that agree modulo `M` in each
  coordinate (`relL`); `inflEqs_ker`.
* `kzEqs`: `f(u, c)_a - f(c, u)_a = 0` for `c ∈ M'`; `kzEqs_ker`.

The intersections `N ∩ X`, `P ∩ X` are then spans of `preimSpan` lists
(`map_preimSpan_nil`, Fact `transport:preimage-quotient`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg6

open Turing.MultiTapeTM GroupIso.CayleyTable Matrix GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3 GroupIso.GroupIsoSec.CohomAlg4
  GroupIso.Layer

/-! ### Definitions -/

/-- `b = a z` for some listed `z`: `a⁻¹ b ∈ M` when `M` lists a subgroup. -/
def relL (T : CayleyTable) (M : List ℕ) (a b : ℕ) : Bool := M.any fun z => T.mulD a z == b

/-- Row `k = (t₁ L + t₂) D + a` of the equations of the cochains inflated from `R/M`, for
`L = n^2` tuples and values of dimension `D`. -/
def inflRow (p n L D : ℕ) (T : CayleyTable) (M : List ℕ) (k : ℕ) : FVec :=
  if relL T M (k / D / L / n) (k / D % L / n) && relL T M (k / D / L % n) (k / D % L % n) then
    dRow p (L * D) (k / D / L * D + k % D) (k / D % L * D + k % D)
  else zeroV (L * D)

/-- The equations of the cochains inflated from `R/M`. -/
def inflEqs (p n L D : ℕ) (T : CayleyTable) (M : List ℕ) : FMat :=
  (List.range (L * L * D)).map (inflRow p n L D T M)

/-- Row `k = (u n + c) D + a` of the equations `f(u, c) = f(c, u)` for `c ∈ M'`. -/
def kzRow (p n L D : ℕ) (M' : List ℕ) (k : ℕ) : FVec :=
  if memL M' (k / D % n) then dRow p (L * D) k ((k / D % n * n + k / D / n) * D + k % D)
  else zeroV (L * D)

/-- The equations of the kernel of `κ`. -/
def kzEqs (p n L D : ℕ) (M' : List ℕ) : FMat := (List.range (n * n * D)).map (kzRow p n L D M')

/-! ### Indices -/

section Index

theorem idx2 {B x y : ℕ} (hy : y < B) : (x * B + y) / B = x ∧ (x * B + y) % B = y := by
  have hB : 0 < B := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hy, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

theorem idx3 {B C x y z : ℕ} (hy : y < B) (hz : z < C) :
    ((x * B + y) * C + z) / C / B = x ∧ ((x * B + y) * C + z) / C % B = y ∧
      ((x * B + y) * C + z) % C = z := by
  obtain ⟨e1, e2⟩ := idx2 (x := x * B + y) hz
  obtain ⟨e3, e4⟩ := idx2 (x := x) hy
  rw [e1, e3, e4]
  exact ⟨rfl, rfl, e2⟩

theorem idx2_eta (B k : ℕ) : k = k / B * B + k % B := by
  rw [Nat.mul_comm]; exact (Nat.div_add_mod k B).symm

theorem lt_of_idx {X B C x y z : ℕ} (hx : x < X) (hy : y < B) (hz : z < C) :
    (x * B + y) * C + z < X * B * C := by
  have h1 : x * B + y < X * B := by nlinarith
  nlinarith

theorem cochainIndex_pr {n j : ℕ} (hj : j = 2) (u w : Fin n) :
    cochainIndex n (pr u w : Fin j → Fin n) = u * n + w := by
  subst hj
  rw [cochainIndex_two]
  rfl

end Index

/-! ### The equations -/

section Sem

variable {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 2) {hQ : IsGroupTable I.base.Q}
include hI hj

omit hI in
theorem pair_lt (u w : TableGroup I.base.Q) (a : Fin I.D) :
    (u.1 * I.base.Q.length + w.1) * I.D + a < I.base.Q.length ^ I.j * I.D := by
  rw [hj, pow_two]
  have h1 : u.1 * I.base.Q.length + w.1 < I.base.Q.length * I.base.Q.length := by
    have := u.2; have := w.2; nlinarith
  have ha := a.2
  nlinarith

/-- The flattened cochain at the pair `(u, w)`. -/
theorem cE_symm_pr (f : I.Cochain hQ) (u w : TableGroup I.base.Q) (a : Fin I.D)
    (h : (u.1 * I.base.Q.length + w.1) * I.D + a < I.base.Q.length ^ I.j * I.D) :
    (cE hI hQ).symm f ⟨(u.1 * I.base.Q.length + w.1) * I.D + a, h⟩ = f (pr u w) a := by
  have e : cochainIndex I.base.Q.length (pr u w : Fin I.j → TableGroup I.base.Q) =
      u.1 * I.base.Q.length + w.1 := cochainIndex_pr hj u w
  have h' : cochainIndex I.base.Q.length (pr u w : Fin I.j → TableGroup I.base.Q) * I.D + a <
      I.base.Q.length ^ I.j * I.D := by rw [e]; exact h
  have := cE_symm_apply I hI hQ f (pr u w) a h'
  simp only [e] at this
  exact this

omit hI hj in
theorem relL_iff {M : List ℕ} {K : letI := hQ.group; Subgroup (TableGroup I.base.Q)}
    (hMK : M = subList (K : Set (TableGroup I.base.Q))) (a b : TableGroup I.base.Q) :
    relL I.base.Q M a.1 b.1 = true ↔ (letI := hQ.group; (a⁻¹ * b).1 ∈ M) := by
  let _ := hQ.group
  simp only [relL, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨z, hz, hab⟩
    obtain ⟨hzn, hzK⟩ := mem_subList.1 (hMK ▸ hz)
    have e : a * elt I.base.Q z hzn = b := Fin.ext hab
    rw [hMK, val_mem_subList, ← e, inv_mul_cancel_left]
    exact hzK
  · intro h
    refine ⟨_, h, ?_⟩
    show (a * (a⁻¹ * b)).1 = b.1
    rw [mul_inv_cancel_left]

omit hj in
theorem pos_n : 0 < I.base.Q.length := by
  obtain ⟨e, he, -⟩ := hI.base.table.identity_inverse
  omega

/-- **The equations of the inflated cochains.** -/
theorem inflEqs_ker {M : List ℕ} {K : letI := hQ.group; Subgroup (TableGroup I.base.Q)}
    (hMK : M = subList (K : Set (TableGroup I.base.Q))) (f : I.Cochain hQ) :
    decMat (decFp I.base.p) (I.base.Q.length ^ I.j * I.base.Q.length ^ I.j * I.D)
        (I.base.Q.length ^ I.j * I.D)
        (inflEqs I.base.p I.base.Q.length (I.base.Q.length ^ I.j) I.D I.base.Q M) *ᵥ
        (cE hI hQ).symm f = 0 ↔ f ∈ infl I hQ M := by
  let _ := hQ.group
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  set n := I.base.Q.length
  set L := n ^ I.j
  have hL : L = n * n := by simp only [L, hj, pow_two]
  have hn := pos_n hI
  have hrow : ∀ k (hk : k < L * L * I.D),
      (decMat (decFp I.base.p) (L * L * I.D) (L * I.D)
        (inflEqs I.base.p n L I.D I.base.Q M) *ᵥ (cE hI hQ).symm f) ⟨k, hk⟩ =
        rowVal (inflRow I.base.p n L I.D I.base.Q M k) ((cE hI hQ).symm f) := by
    intro k hk
    rw [mulVec_eq_rowVal, inflEqs, getD_map_range _ _ hk]
  -- the value of a row with indices `t₁ = u₀ n + u₁`, `t₂ = w₀ n + w₁`
  have hval : ∀ (u0 u1 w0 w1 : TableGroup I.base.Q) (a : Fin I.D),
      rowVal (inflRow I.base.p n L I.D I.base.Q M
        (((u0.1 * n + u1.1) * L + (w0.1 * n + w1.1)) * I.D + a)) ((cE hI hQ).symm f) =
      if relL I.base.Q M u0.1 w0.1 && relL I.base.Q M u1.1 w1.1 then
        f (pr u0 u1) a - f (pr w0 w1) a else 0 := by
    intro u0 u1 w0 w1 a
    have ht1 : u0.1 * n + u1.1 < L := by rw [hL]; have := u0.2; have := u1.2; nlinarith
    have ht2 : w0.1 * n + w1.1 < L := by rw [hL]; have := w0.2; have := w1.2; nlinarith
    obtain ⟨e1, e2, e3⟩ := idx3 (x := u0.1 * n + u1.1) ht2 a.2
    obtain ⟨e4, e5⟩ := idx2 (x := u0.1) u1.2
    obtain ⟨e6, e7⟩ := idx2 (x := w0.1) w1.2
    rw [inflRow, e1, e2, e3, e4, e5, e6, e7]
    split_ifs
    · rw [rowVal_dRow (pair_lt hj u0 u1 a) (pair_lt hj w0 w1 a), cE_symm_pr hI hj,
        cE_symm_pr hI hj]
    · exact rowVal_zRow _
  constructor
  · intro h q q' hqq'
    funext a
    have hq := pr_eta hj q
    have hq' := pr_eta hj q'
    set u0 := q ⟨0, by omega⟩
    set u1 := q ⟨1, by omega⟩
    set w0 := q' ⟨0, by omega⟩
    set w1 := q' ⟨1, by omega⟩
    have hk : ((u0.1 * n + u1.1) * L + (w0.1 * n + w1.1)) * I.D + a < L * L * I.D := by
      have ht1 : u0.1 * n + u1.1 < L := by rw [hL]; have := u0.2; have := u1.2; nlinarith
      have ht2 : w0.1 * n + w1.1 < L := by rw [hL]; have := w0.2; have := w1.2; nlinarith
      exact lt_of_idx ht1 ht2 a.2
    have e := hrow _ hk
    rw [h, hval] at e
    have hc0 := (relL_iff hMK u0 w0).2 (hqq' ⟨0, by omega⟩)
    have hc1 := (relL_iff hMK u1 w1).2 (hqq' ⟨1, by omega⟩)
    rw [hc0, hc1, Bool.and_self] at e
    simp only [↓reduceIte, Pi.zero_apply] at e
    rw [hq, hq']
    exact (sub_eq_zero.1 e.symm)
  · intro hf
    funext k
    obtain ⟨k, hk⟩ := k
    rw [hrow k hk, Pi.zero_apply]
    have hD : 0 < I.D := by
      rcases Nat.eq_zero_or_pos I.D with h0 | h0
      · rw [h0, Nat.mul_zero] at hk; omega
      · exact h0
    have ha : k % I.D < I.D := Nat.mod_lt _ hD
    have ht1 : k / I.D / L < L := by
      rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
      calc k < L * L * I.D := hk
        _ = L * (I.D * L) := by ring
    have ht2 : k / I.D % L < L := Nat.mod_lt _ (by rw [hL]; exact Nat.mul_pos hn hn)
    have hu0 : k / I.D / L / n < n := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq ht1 hL)
    have hu1 : k / I.D / L % n < n := Nat.mod_lt _ hn
    have hw0 : k / I.D % L / n < n := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq ht2 hL)
    have hw1 : k / I.D % L % n < n := Nat.mod_lt _ hn
    set u0 : TableGroup I.base.Q := ⟨k / I.D / L / n, hu0⟩
    set u1 : TableGroup I.base.Q := ⟨k / I.D / L % n, hu1⟩
    set w0 : TableGroup I.base.Q := ⟨k / I.D % L / n, hw0⟩
    set w1 : TableGroup I.base.Q := ⟨k / I.D % L % n, hw1⟩
    set a : Fin I.D := ⟨k % I.D, ha⟩
    have hkeq : k = ((u0.1 * n + u1.1) * L + (w0.1 * n + w1.1)) * I.D + a := by
      simp only [u0, u1, w0, w1, a]
      rw [← idx2_eta n (k / I.D / L), ← idx2_eta n (k / I.D % L), ← idx2_eta L (k / I.D),
        ← idx2_eta I.D k]
    rw [show inflRow I.base.p n L I.D I.base.Q M k = inflRow I.base.p n L I.D I.base.Q M
      (((u0.1 * n + u1.1) * L + (w0.1 * n + w1.1)) * I.D + a) from congrArg _ hkeq, hval]
    split_ifs with hc
    · rw [Bool.and_eq_true] at hc
      have := hf (pr u0 u1) (pr w0 w1) fun t => by
        simp only [pr]
        split_ifs
        · exact (relL_iff hMK u0 w0).1 hc.1
        · exact (relL_iff hMK u1 w1).1 hc.2
      rw [this, sub_self]
    · rfl

/-- **The equations of the kernel of `κ`.** -/
theorem kzEqs_ker {M' : List ℕ} (f : I.Cochain hQ) :
    decMat (decFp I.base.p) (I.base.Q.length * I.base.Q.length * I.D)
        (I.base.Q.length ^ I.j * I.D)
        (kzEqs I.base.p I.base.Q.length (I.base.Q.length ^ I.j) I.D M') *ᵥ
        (cE hI hQ).symm f = 0 ↔ f ∈ kapZero I hQ M' := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  set n := I.base.Q.length
  set L := n ^ I.j
  have hn := pos_n hI
  have hrow : ∀ k (hk : k < n * n * I.D),
      (decMat (decFp I.base.p) (n * n * I.D) (L * I.D)
        (kzEqs I.base.p n L I.D M') *ᵥ (cE hI hQ).symm f) ⟨k, hk⟩ =
        rowVal (kzRow I.base.p n L I.D M' k) ((cE hI hQ).symm f) := by
    intro k hk
    rw [mulVec_eq_rowVal, kzEqs, getD_map_range _ _ hk]
  have hval : ∀ (u c : TableGroup I.base.Q) (a : Fin I.D),
      rowVal (kzRow I.base.p n L I.D M' ((u.1 * n + c.1) * I.D + a)) ((cE hI hQ).symm f) =
      if memL M' c.1 then f (pr u c) a - f (pr c u) a else 0 := by
    intro u c a
    obtain ⟨e1, e2, e3⟩ := idx3 (x := u.1) c.2 a.2
    rw [kzRow, e1, e2, e3]
    split_ifs
    · rw [rowVal_dRow (pair_lt hj u c a) (pair_lt hj c u a), cE_symm_pr hI hj, cE_symm_pr hI hj]
    · exact rowVal_zRow _
  constructor
  · intro h u c hc
    funext a
    have hk : (u.1 * n + c.1) * I.D + a < n * n * I.D := lt_of_idx u.2 c.2 a.2
    have e := hrow _ hk
    rw [h, hval, (memL_iff.2 hc : memL M' c.1 = true)] at e
    simp only [↓reduceIte, Pi.zero_apply] at e
    exact sub_eq_zero.1 e.symm
  · intro hf
    funext k
    obtain ⟨k, hk⟩ := k
    rw [hrow k hk, Pi.zero_apply]
    have hD : 0 < I.D := by
      rcases Nat.eq_zero_or_pos I.D with h0 | h0
      · rw [h0, Nat.mul_zero] at hk; omega
      · exact h0
    have hu : k / I.D / n < n := by
      rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
      calc k < n * n * I.D := hk
        _ = n * (I.D * n) := by ring
    set u : TableGroup I.base.Q := ⟨k / I.D / n, hu⟩
    set c : TableGroup I.base.Q := ⟨k / I.D % n, Nat.mod_lt _ hn⟩
    set a : Fin I.D := ⟨k % I.D, Nat.mod_lt _ hD⟩
    have hkeq : k = (u.1 * n + c.1) * I.D + a := by
      simp only [u, c, a]
      rw [← idx2_eta n (k / I.D), ← idx2_eta I.D k]
    rw [show kzRow I.base.p n L I.D M' k = kzRow I.base.p n L I.D M'
      ((u.1 * n + c.1) * I.D + a) from congrArg _ hkeq, hval]
    split_ifs with hc
    · rw [hf u c (memL_iff.1 hc), sub_self]
    · rfl

omit hj in
/-- **Intersections with a kernel**: the span of `preimSpan S E []` is `span S ∩ X` when `E` cuts
out `X`. -/
theorem map_preimSpan_nil {R : ℕ} (S : List FVec) (E : FMat)
    (X : Submodule (ZMod I.base.p) (I.Cochain hQ))
    (hX : ∀ f, decMat (decFp I.base.p) R (I.base.Q.length ^ I.j * I.D) E *ᵥ (cE hI hQ).symm f = 0 ↔
      f ∈ X) :
    (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D)
        (preimSpan I.base.p R (I.base.Q.length ^ I.j * I.D) S E [])).map (cE hI hQ).toLinearMap =
      (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) S).map (cE hI hQ).toLinearMap ⊓
        X := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [spanVecs_preimSpan, Submodule.map_inf _ (cE hI hQ).injective]
  congr 1
  have hbot : spanVecs (decFp I.base.p) R [] = ⊥ := by
    rw [spanVecs, Submodule.span_eq_bot]
    rintro _ ⟨v, hv, rfl⟩
    simp at hv
  rw [hbot]
  ext f
  rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_bot, Matrix.mulVecLin_apply]
  exact hX f

end Sem

end GroupIso.GroupIsoSec.CohomAlg6
